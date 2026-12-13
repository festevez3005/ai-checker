"""
¿Qué ve la IA de tu web?
Herramienta educativa de Crawla (https://crawla.agency/) para el calendario de adviento.

Idea central: los crawlers de IA (GPTBot, ClaudeBot, PerplexityBot, etc.) en general
leen el HTML inicial que devuelve el servidor y NO ejecutan JavaScript. Esta app hace
exactamente eso a propósito: pide la página con un request HTTP simple, sin navegador,
y muestra qué queda a la vista y qué no.

Es una simulación orientativa, no una medición exacta: cada asistente funciona distinto
y cambia con el tiempo.
"""

import html as html_lib
import ipaddress
import json
import re
import socket
import time
import unicodedata
from urllib.parse import urljoin, urlparse
from urllib.robotparser import RobotFileParser

import requests
import streamlit as st
from bs4 import BeautifulSoup, NavigableString

# ---------------------------------------------------------------------------
# Configuración general
# ---------------------------------------------------------------------------

USER_AGENT = "CrawlaAIViewer/1.0 (+https://crawla.agency)"
REQUEST_HEADERS = {
    "User-Agent": USER_AGENT,
    "Accept": "text/html,application/xhtml+xml;q=0.9,*/*;q=0.5",
    "Accept-Language": "es,en;q=0.8",
}
TIMEOUT_SECONDS = 10                 # tiempo máximo por página
MAX_HTML_BYTES = 3 * 1024 * 1024     # 3 MB: lo que pase de ahí no se lee
MAX_ROBOTS_BYTES = 512 * 1024        # 512 KB para robots.txt
MAX_REDIRECTS = 5
ALLOWED_PORTS = {80, 443}            # solo puertos web estándar (protección SSRF)
CACHE_TTL_SECONDS = 600              # 10 minutos, solo en memoria, para no repetir requests
MAX_TEXT_PREVIEW = 20_000            # caracteres que mostramos en el área de texto

# Crawlers de IA que revisamos en robots.txt.
# (nombre del bot, empresa, para qué sirve, explicación en lenguaje llano)
AI_BOTS = [
    ("GPTBot", "OpenAI", "Entrenamiento",
     "Junta contenido de la web para entrenar los modelos de OpenAI."),
    ("OAI-SearchBot", "OpenAI", "Búsqueda",
     "Indexa páginas para que aparezcan como fuentes en las búsquedas de ChatGPT."),
    ("ChatGPT-User", "OpenAI", "Consultas de usuarios",
     "Entra a una página cuando alguien se lo pide a ChatGPT en una conversación."),
    ("ClaudeBot", "Anthropic", "Entrenamiento",
     "Junta contenido de la web para entrenar los modelos de Claude."),
    ("Claude-SearchBot", "Anthropic", "Búsqueda",
     "Indexa páginas para mejorar los resultados de búsqueda de Claude."),
    ("Claude-User", "Anthropic", "Consultas de usuarios",
     "Entra a una página cuando alguien se lo pide a Claude en una conversación."),
    ("PerplexityBot", "Perplexity", "Búsqueda",
     "Indexa páginas para mostrarlas como fuentes en las respuestas de Perplexity."),
    ("Perplexity-User", "Perplexity", "Consultas de usuarios",
     "Entra a una página cuando alguien hace una pregunta en Perplexity."),
]
# Bot de referencia, para comparar: Google sí renderiza JavaScript.
REFERENCE_BOTS = [
    ("Googlebot", "Google", "Buscador (referencia)",
     "El robot de Google. A diferencia de los de IA, sí ejecuta JavaScript, en una etapa aparte."),
]

# IDs típicos del contenedor donde una app de JavaScript "monta" todo el contenido.
APP_CONTAINER_IDS = {"root", "app", "__next", "__nuxt", "___gatsby", "svelte", "main-app", "q-app"}

# Etiquetas de bloque: al extraer texto les agregamos saltos de línea para que se lea prolijo.
BLOCK_TAGS = [
    "p", "div", "section", "article", "header", "footer", "nav", "aside", "main",
    "h1", "h2", "h3", "h4", "h5", "h6", "li", "ul", "ol", "dl", "dt", "dd",
    "table", "tr", "td", "th", "blockquote", "pre", "figure", "figcaption",
    "form", "fieldset", "address", "details", "summary", "br", "hr",
]

# Etiquetas cuyo contenido no es texto legible para una IA.
NON_TEXT_TAGS = ["script", "style", "noscript", "template", "svg", "iframe", "object", "embed"]


class FetchError(Exception):
    """Error con un mensaje ya pensado para mostrarle a la persona."""


# ---------------------------------------------------------------------------
# Seguridad: validación de URLs (protección SSRF)
# ---------------------------------------------------------------------------

def normalize_url(raw: str) -> str:
    """Limpia lo que pegó la persona y agrega https:// si falta."""
    raw = (raw or "").strip()
    if not raw:
        raise FetchError("Pegá una URL para empezar.")
    if not re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*://", raw):
        raw = "https://" + raw
    return raw


def check_url_is_safe(url: str) -> None:
    """
    Verifica que la URL sea http/https y que NO apunte a la red interna
    (localhost, IPs privadas, link-local, etc.). Se llama antes de cada request,
    incluidas las redirecciones.

    Nota: entre esta verificación y el request, el DNS podría cambiar de respuesta
    (DNS rebinding). Para una herramienta educativa pública es un riesgo bajo;
    si se quisiera blindar del todo, habría que conectar a la IP ya validada.
    """
    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https"):
        raise FetchError("Solo se pueden analizar direcciones que empiecen con http:// o https://.")
    if parsed.username or parsed.password:
        raise FetchError("La URL no puede incluir usuario ni contraseña.")

    host = parsed.hostname
    if not host:
        raise FetchError("La URL no parece válida. Probá con algo como https://tusitio.com")

    try:
        port = parsed.port or (443 if parsed.scheme == "https" else 80)
    except ValueError:
        raise FetchError("El puerto de la URL no es válido.")
    if port not in ALLOWED_PORTS:
        raise FetchError("Por seguridad, solo analizamos sitios en los puertos web habituales (80 y 443).")

    host_l = host.lower().rstrip(".")
    blocked_suffixes = (".localhost", ".local", ".internal", ".lan", ".home.arpa")
    if host_l == "localhost" or host_l.endswith(blocked_suffixes):
        raise FetchError("Por seguridad, no analizamos direcciones locales ni de redes internas.")

    try:
        infos = socket.getaddrinfo(host, port, proto=socket.IPPROTO_TCP)
    except (socket.gaierror, UnicodeError):
        raise FetchError("No encontramos ese dominio. ¿Está bien escrito?")

    for info in infos:
        ip = ipaddress.ip_address(info[4][0].split("%")[0])
        if ip.version == 6 and ip.ipv4_mapped:
            ip = ip.ipv4_mapped
        # is_global descarta privadas, loopback, link-local, reservadas, CGNAT, etc.
        if not ip.is_global or ip.is_multicast:
            raise FetchError("Por seguridad, no analizamos direcciones locales ni de redes internas.")


# ---------------------------------------------------------------------------
# Descarga (sin JavaScript, a propósito)
# ---------------------------------------------------------------------------

def _read_limited(resp: requests.Response, max_bytes: int, deadline: float):
    """Lee la respuesta de a pedazos, con tope de tamaño y de tiempo total."""
    chunks, total, truncated = [], 0, False
    for chunk in resp.iter_content(chunk_size=64 * 1024):
        if time.monotonic() > deadline:
            raise FetchError("El sitio tardó más de 10 segundos en responder. Probá de nuevo en un rato.")
        if not chunk:
            continue
        chunks.append(chunk)
        total += len(chunk)
        if total >= max_bytes:
            truncated = True
            break
    resp.close()
    return b"".join(chunks)[:max_bytes], truncated


@st.cache_data(ttl=CACHE_TTL_SECONDS, max_entries=200, show_spinner=False)
def fetch(url: str, max_bytes: int) -> dict:
    """
    Pide una URL como lo haría un crawler simple: un GET, sin ejecutar nada.
    Sigue redirecciones a mano para validar cada destino (SSRF).
    El resultado queda en memoria unos minutos (st.cache_data) y no se guarda en ningún lado.
    Si hay un error se lanza FetchError, y los errores no quedan cacheados.
    """
    current = url
    redirects = []
    deadline = time.monotonic() + TIMEOUT_SECONDS

    for _ in range(MAX_REDIRECTS + 1):
        check_url_is_safe(current)
        try:
            resp = requests.get(
                current,
                headers=REQUEST_HEADERS,
                timeout=TIMEOUT_SECONDS,
                allow_redirects=False,
                stream=True,
            )
        except requests.exceptions.Timeout:
            raise FetchError("El sitio tardó más de 10 segundos en responder. Probá de nuevo en un rato.")
        except requests.exceptions.SSLError:
            raise FetchError("El sitio tiene un problema con su certificado de seguridad (HTTPS), así que no pudimos entrar.")
        except requests.exceptions.ConnectionError:
            raise FetchError("No pudimos conectarnos con el sitio. Puede estar caído o la dirección puede tener un error.")
        except requests.exceptions.RequestException:
            raise FetchError("Algo falló al intentar abrir la página. Revisá la URL y probá de nuevo.")

        if resp.status_code in (301, 302, 303, 307, 308) and resp.headers.get("Location"):
            next_url = urljoin(current, resp.headers["Location"])
            resp.close()
            redirects.append(next_url)
            current = next_url
            continue

        content_type = resp.headers.get("Content-Type", "")
        charset_match = re.search(r"charset=([\w.:-]+)", content_type, re.I)
        try:
            body, truncated = _read_limited(resp, max_bytes, deadline)
        except FetchError:
            raise
        except requests.exceptions.RequestException:
            raise FetchError("Se cortó la conexión mientras leíamos la página. Probá de nuevo.")

        return {
            "status": resp.status_code,
            "final_url": current,
            "redirects": redirects,
            "content_type": content_type.lower(),
            "charset": charset_match.group(1) if charset_match else None,
            "body": body,
            "truncated": truncated,
        }

    raise FetchError("La página redirige demasiadas veces (más de 5). Puede haber un bucle de redirecciones.")


def check_page_response(page: dict) -> None:
    """Traduce los códigos HTTP problemáticos a mensajes claros."""
    status = page["status"]
    messages = {
        401: "La página pide usuario y contraseña (error 401). Lo que está detrás de un login tampoco lo ve una IA.",
        403: ("El sitio rechazó la visita (error 403). Muchos sitios bloquean herramientas automáticas, "
              "así que es posible que a algunos asistentes de IA les pase lo mismo."),
        404: "Esa página no existe (error 404). Revisá que la URL esté bien copiada.",
        410: "Esa página fue eliminada (error 410).",
        429: ("El sitio nos pidió que bajemos el ritmo (error 429, demasiadas visitas). "
              "Esperá un par de minutos y probá de nuevo."),
    }
    if status in messages:
        raise FetchError(messages[status])
    if status >= 500:
        raise FetchError(f"El servidor del sitio tuvo un error (código {status}). Puede estar caído; probá más tarde.")
    if status >= 400:
        raise FetchError(f"El sitio respondió con un error (código {status}), así que no pudimos analizar la página.")

    ctype = page["content_type"]
    if ctype and "html" not in ctype:
        kind = ctype.split(";")[0]
        raise FetchError(f"Esa dirección no devuelve una página web, sino otro tipo de archivo ({kind}). Probá con la URL de una página.")


# ---------------------------------------------------------------------------
# Análisis del HTML
# ---------------------------------------------------------------------------

def clean_spaces(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def fmt_int(n: int) -> str:
    """Número con punto de miles, como se escribe en Argentina: 12.345."""
    return f"{n:,}".replace(",", ".")


def count_words(text: str) -> int:
    return len(re.findall(r"\w+", text or ""))


def normalize_for_search(text: str) -> str:
    """Normaliza para comparar frases: sin mayúsculas, sin tildes, comillas y espacios unificados."""
    text = html_lib.unescape(text or "")
    # Secuencias tipo é que aparecen en datos JSON dentro de scripts.
    text = re.sub(r"\\u([0-9a-fA-F]{4})", lambda m: chr(int(m.group(1), 16)), text)
    text = unicodedata.normalize("NFKD", text)
    text = "".join(c for c in text if not unicodedata.combining(c))
    text = text.casefold()
    text = re.sub(r"[“”«»„]", '"', text)
    text = re.sub(r"[‘’´`]", "'", text)
    return clean_spaces(text)


def collect_schema_types(node, out: list) -> None:
    """Junta todos los @type de un bloque JSON-LD, incluidos los anidados y los de @graph."""
    if isinstance(node, dict):
        t = node.get("@type")
        if isinstance(t, str):
            out.append(t)
        elif isinstance(t, list):
            out.extend(str(x) for x in t)
        for value in node.values():
            collect_schema_types(value, out)
    elif isinstance(node, list):
        for item in node:
            collect_schema_types(item, out)


def analyze_html(body: bytes, charset, base_url: str, phrase: str) -> dict:
    soup = BeautifulSoup(body, "lxml", from_encoding=charset)
    raw_html = body.decode(soup.original_encoding or "utf-8", errors="replace")
    html_size = max(len(body), 1)

    # --- Estructura (antes de tocar el documento) ---
    title = clean_spaces(soup.title.get_text()) if soup.title else ""
    meta_desc_tag = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
    meta_description = clean_spaces(meta_desc_tag.get("content", "")) if meta_desc_tag else ""
    headings = [
        (h.name, clean_spaces(h.get_text(" ")))
        for h in soup.find_all(["h1", "h2", "h3"])
    ]
    html_tag = soup.find("html")
    lang = html_tag.get("lang", "") if html_tag else ""

    # --- Imágenes y contenido no textual ---
    images = soup.find_all("img")
    imgs_no_alt = [img for img in images if img.get("alt") is None]
    imgs_empty_alt = [img for img in images if img.get("alt") is not None and not img.get("alt").strip()]
    no_alt_examples = []
    for img in imgs_no_alt[:10]:
        src = img.get("src") or img.get("data-src") or ""
        no_alt_examples.append(urljoin(base_url, src) if src else "(imagen sin dirección visible)")
    media_counts = {
        "video": len(soup.find_all("video")),
        "audio": len(soup.find_all("audio")),
        "canvas": len(soup.find_all("canvas")),
        "iframe": len(soup.find_all("iframe")),
    }

    # --- Datos estructurados (JSON-LD y microdata) ---
    schema_types, jsonld_blocks, jsonld_invalid = [], 0, 0
    for tag in soup.find_all("script", attrs={"type": re.compile(r"application/ld\+json", re.I)}):
        jsonld_blocks += 1
        try:
            data = json.loads(tag.string or tag.get_text() or "", strict=False)
            collect_schema_types(data, schema_types)
        except (json.JSONDecodeError, TypeError):
            jsonld_invalid += 1
    unique_types = list(dict.fromkeys(schema_types))  # sin repetidos, en orden de aparición
    microdata_items = len(soup.find_all(attrs={"itemscope": True}))

    # --- Scripts y noscript (antes de borrarlos) ---
    scripts = soup.find_all("script")
    external_scripts = sum(1 for s in scripts if s.get("src"))
    inline_script_chars = sum(len(s.get_text() or "") for s in scripts if not s.get("src"))
    noscript_texts = [clean_spaces(n.get_text(" ")) for n in soup.find_all("noscript")]
    noscript_js_warning = any(
        re.search(r"javascript|enable|habilit|activ", t, re.I) for t in noscript_texts if t
    )

    # --- Texto visible: sacamos lo que no es texto legible ---
    for tag in soup.find_all(NON_TEXT_TAGS):
        tag.decompose()

    # Contenedores de app vacíos (se miran después de sacar los scripts de adentro).
    empty_app_containers = []
    for el in soup.find_all(id=True):
        el_id = str(el.get("id", "")).lower()
        if el_id in APP_CONTAINER_IDS and count_words(el.get_text(" ")) < 20:
            empty_app_containers.append(el.get("id"))

    # Saltos de línea en etiquetas de bloque para que el texto se lea prolijo.
    for tag in soup.find_all(BLOCK_TAGS):
        tag.insert_before(NavigableString("\n"))
        tag.insert_after(NavigableString("\n"))
    root = soup.body or soup
    lines = [re.sub(r"[ \t\xa0]+", " ", line).strip() for line in root.get_text("").splitlines()]
    visible_text = "\n".join(line for line in lines if line)
    words = count_words(visible_text)
    text_ratio = len(visible_text.encode("utf-8")) / html_size

    # --- Frase clave ---
    phrase_result = None
    phrase = clean_spaces(phrase)
    if phrase:
        needle = normalize_for_search(phrase)
        if needle and needle in normalize_for_search(visible_text):
            phrase_result = "visible"
        elif needle and needle in normalize_for_search(raw_html):
            phrase_result = "code_only"   # está en el HTML, pero dentro de código o metadatos
        else:
            phrase_result = "missing"

    return {
        "title": title,
        "meta_description": meta_description,
        "headings": headings,
        "lang": lang,
        "images_total": len(images),
        "images_no_alt": len(imgs_no_alt),
        "images_empty_alt": len(imgs_empty_alt),
        "no_alt_examples": no_alt_examples,
        "media_counts": media_counts,
        "schema_types": unique_types,
        "jsonld_blocks": jsonld_blocks,
        "jsonld_invalid": jsonld_invalid,
        "microdata_items": microdata_items,
        "scripts_total": len(scripts),
        "external_scripts": external_scripts,
        "inline_script_share": inline_script_chars / html_size,
        "noscript_count": len(noscript_texts),
        "noscript_js_warning": noscript_js_warning,
        "empty_app_containers": empty_app_containers,
        "visible_text": visible_text,
        "words": words,
        "text_ratio": text_ratio,
        "html_size": html_size,
        "phrase": phrase,
        "phrase_result": phrase_result,
    }


# ---------------------------------------------------------------------------
# Heurísticas de dependencia de JavaScript
# ---------------------------------------------------------------------------

def js_dependency_signals(a: dict) -> dict:
    """
    Suma puntos por cada señal: fuerte = 2, leve = 1.
    0-1 punto: verde · 2-3: amarillo · 4 o más: rojo.
    Son pistas, no pruebas: un sitio puede tener varias señales y estar bien, o al revés.
    """
    signals = []  # (puntos, texto)

    if a["words"] < 100:
        signals.append((2, f"Hay muy poco texto en el HTML inicial: apenas {a['words']} palabras."))
    elif a["words"] < 300:
        signals.append((1, f"El texto del HTML inicial es bastante corto ({a['words']} palabras)."))

    if a["text_ratio"] < 0.02 and a["html_size"] > 50_000:
        signals.append((1, f"El texto ocupa menos del 2% del código de la página "
                           f"({a['text_ratio']:.1%}). El resto es código, estilos o datos.".replace(".", ",", 1)))

    if a["empty_app_containers"]:
        ids = ", ".join(f'id="{i}"' for i in a["empty_app_containers"])
        signals.append((2, f"Hay un contenedor típico de aplicaciones de JavaScript ({ids}) "
                           "que llega vacío: el contenido probablemente se 'monta' después, en el navegador."))

    if a["inline_script_share"] > 0.4:
        signals.append((1, f"Los scripts ocupan {a['inline_script_share']:.0%} del HTML: "
                           "la página trae más código que contenido."))
    elif a["external_scripts"] >= 20:
        signals.append((1, f"La página carga {a['external_scripts']} archivos de JavaScript externos."))

    if a["noscript_js_warning"]:
        signals.append((1, "La página tiene un aviso para quien no usa JavaScript "
                           "(etiqueta noscript). Suele indicar que sin JS se ve incompleta."))

    if a["phrase_result"] == "missing":
        signals.append((2, "La frase que pegaste no aparece en el HTML inicial."))
    elif a["phrase_result"] == "code_only":
        signals.append((1, "La frase que pegaste está en el código, pero no en el texto visible."))

    score = sum(points for points, _ in signals)
    if score >= 4:
        level = "rojo"
    elif score >= 2:
        level = "amarillo"
    else:
        level = "verde"
    return {"score": score, "level": level, "signals": signals}


# ---------------------------------------------------------------------------
# robots.txt
# ---------------------------------------------------------------------------

def check_robots(page_url: str) -> dict:
    """
    Lee el robots.txt del dominio y pregunta, bot por bot, si puede entrar a la URL.
    Criterios (según el estándar RFC 9309):
      - 404 u otro error 4xx: no hay reglas, todo permitido.
      - error 5xx o sin conexión: no sabemos (y los bots suelen asumir "no pasar").
    """
    parsed = urlparse(page_url)
    robots_url = f"{parsed.scheme}://{parsed.netloc}/robots.txt"
    all_bots = AI_BOTS + REFERENCE_BOTS
    result = {"robots_url": robots_url, "note": "", "rows": []}

    def fill(state):
        result["rows"] = [(bot, company, purpose, desc, state) for bot, company, purpose, desc in all_bots]

    try:
        resp = fetch(robots_url, MAX_ROBOTS_BYTES)
    except FetchError as e:
        result["note"] = f"No pudimos leer el robots.txt: {e}"
        fill("desconocido")
        return result

    status = resp["status"]
    if status in (401, 403):
        result["note"] = (f"El servidor no nos dejó ver el robots.txt (error {status}). Según el estándar, "
                          "eso cuenta como 'sin restricciones', pero puede ser señal de que el sitio bloquea bots en general.")
        fill("permitido")
        return result
    if 400 <= status < 500:
        result["note"] = "El sitio no tiene robots.txt, así que no hay reglas que bloqueen a ningún bot."
        fill("permitido")
        return result
    if status >= 500:
        result["note"] = (f"El robots.txt devolvió un error del servidor ({status}). "
                          "En ese caso muchos bots prefieren no entrar hasta poder leerlo.")
        fill("desconocido")
        return result

    text = resp["body"].decode("utf-8", errors="replace")
    parser = RobotFileParser()
    parser.parse(text.splitlines())
    for bot, company, purpose, desc in all_bots:
        state = "permitido" if parser.can_fetch(bot, page_url) else "bloqueado"
        result["rows"].append((bot, company, purpose, desc, state))
    return result


# ---------------------------------------------------------------------------
# Resumen final
# ---------------------------------------------------------------------------

def build_summary(a: dict, js: dict, robots: dict) -> tuple:
    """Devuelve (líneas del resumen, sugerencia concreta)."""
    lines = []

    if js["level"] == "verde":
        lines.append(f"Una IA que lea el HTML de tu página puede ver unas **{fmt_int(a['words'])} palabras**, "
                     "y no encontramos señales fuertes de que dependa de JavaScript.")
    elif js["level"] == "amarillo":
        lines.append(f"Una IA puede leer unas **{fmt_int(a['words'])} palabras** de tu página, pero hay algunas señales "
                     "de que parte del contenido podría cargarse con JavaScript.")
    else:
        lines.append(f"Una IA que no ejecuta JavaScript ve una versión muy incompleta de tu página "
                     f"(**{fmt_int(a['words'])} palabras**).")

    if a["phrase_result"] == "visible":
        lines.append("Tu frase clave está en el HTML inicial: bien ahí, eso sí lo puede leer.")
    elif a["phrase_result"] == "code_only":
        lines.append("Tu frase clave aparece en el código, pero no en el texto visible, así que no todas las IAs la van a tomar.")
    elif a["phrase_result"] == "missing":
        lines.append("Tu frase clave **no aparece** en el HTML inicial: lo más probable es que una IA no la vea.")

    blocked = [r[0] for r in robots["rows"] if r[4] == "bloqueado" and r[2] != "Buscador (referencia)"]
    blocked_search = [r[0] for r in robots["rows"] if r[4] == "bloqueado" and r[2] in ("Búsqueda", "Consultas de usuarios")]
    if blocked:
        lines.append(f"Tu robots.txt le cierra la puerta a: {', '.join(blocked)}.")

    missing = []
    if not a["title"]:
        missing.append("título")
    if not a["meta_description"]:
        missing.append("meta description")
    if not any(level == "h1" for level, _ in a["headings"]):
        missing.append("H1")
    if missing and len(lines) < 4:
        lines.append(f"A la estructura le falta: {', '.join(missing)}.")

    # Una sola sugerencia, la más importante.
    if a["phrase_result"] == "missing" or js["level"] == "rojo":
        tip = ("Preguntale a quien desarrolla tu sitio si se puede renderizar del lado del servidor (SSR) "
               "o generar las páginas como estáticas, para que el contenido importante venga en el HTML inicial.")
    elif blocked_search:
        tip = ("Revisá con tu equipo si querés bloquear a esos bots: los de búsqueda y los de consultas de usuarios "
               "son los que permiten que tu sitio aparezca citado en las respuestas de los asistentes.")
    elif missing:
        tip = ("Sumá un título, una meta description y un H1 claros: es lo primero que mira cualquier lector "
               "automático para entender de qué se trata la página.")
    elif a["images_total"] and a["images_no_alt"] / a["images_total"] > 0.3:
        tip = "Agregá texto alternativo (alt) a las imágenes importantes: es la única forma de que una IA sepa qué muestran."
    elif not a["schema_types"]:
        tip = ("Sumá datos estructurados (por ejemplo Organization, LocalBusiness o Service) para contarle "
               "a las máquinas, en su idioma, quién sos y qué hacés.")
    else:
        tip = ("Tu página está bien encaminada. Un buen próximo paso: pedirle a ChatGPT o a Claude que resuma "
               "esta URL y comparar su respuesta con lo que viste acá.")

    return lines[:3], tip


# ---------------------------------------------------------------------------
# Interfaz
# ---------------------------------------------------------------------------

def explain(text: str) -> None:
    """Expander de '¿Qué significa esto?' para los términos técnicos."""
    with st.expander("¿Qué significa esto?"):
        st.markdown(text)


def render_results(url: str, phrase: str) -> None:
    with st.spinner("Leyendo tu página como la leería un asistente de IA…"):
        page = fetch(url, MAX_HTML_BYTES)
        check_page_response(page)
        a = analyze_html(page["body"], page["charset"], page["final_url"], phrase)
        js = js_dependency_signals(a)
        robots = check_robots(page["final_url"])

    if page["redirects"]:
        st.caption(f"La dirección redirigió a: {page['final_url']}")
    if page["truncated"]:
        st.warning("La página pesa más de 3 MB, así que analizamos solo los primeros 3 MB. "
                   "Algunos asistentes también cortan las páginas muy pesadas.")

    # 1. Lo que lee la IA
    st.header("📖 Lo que lee la IA")
    col1, col2 = st.columns(2)
    col1.metric("Palabras en el HTML inicial", fmt_int(a["words"]))
    col2.metric("Peso del HTML", f"{fmt_int(round(a['html_size'] / 1024))} KB")
    st.caption("Este es el texto que aparece en el código que manda tu servidor, sin ejecutar JavaScript "
               "y sin scripts ni estilos. Si algo que ves en tu página no está acá, una IA probablemente tampoco lo vea.")
    with st.expander("Ver el texto completo que puede leer la IA"):
        if a["visible_text"]:
            preview = a["visible_text"][:MAX_TEXT_PREVIEW]
            st.text_area("Texto que puede leer la IA", preview, height=350, label_visibility="collapsed")
            if len(a["visible_text"]) > MAX_TEXT_PREVIEW:
                st.caption(f"Mostramos los primeros {fmt_int(MAX_TEXT_PREVIEW)} caracteres.")
        else:
            st.write("No encontramos texto visible. Para una IA, esta página está prácticamente en blanco.")
    explain("**HTML** es el código con el que está escrita una página web: lo primero que tu servidor "
            "le entrega a quien la visita. **JavaScript** es un lenguaje que corre en el navegador y puede "
            "agregar o cambiar contenido después. Los asistentes de IA, en general, leen solo el HTML: "
            "no esperan a que corra el JavaScript.")

    # 2. La frase clave
    if a["phrase"]:
        st.header("🔑 Tu frase clave")
        st.markdown(f"> {a['phrase']}")
        if a["phrase_result"] == "visible":
            st.success("Aparece en el HTML inicial. Una IA la puede leer.")
        elif a["phrase_result"] == "code_only":
            st.warning("Aparece en el código de la página, pero no como texto visible (por ejemplo, dentro de un "
                       "script o de un metadato). Algunos asistentes podrían no tomarla.")
        else:
            st.error("No aparece en el HTML inicial. Probablemente se carga con JavaScript, así que una IA no la vería.")
        st.caption("Comparamos sin distinguir mayúsculas ni tildes. Si la frase en tu sitio está escrita un poco "
                   "distinta, probá pegando solo un fragmento.")

    # 3. Estructura
    st.header("🧱 Estructura")
    st.markdown(f"**Título (title):** {a['title'] or '⚠️ No tiene'}")
    st.markdown(f"**Meta description:** {a['meta_description'] or '⚠️ No tiene'}")
    if a["headings"]:
        st.markdown("**Títulos y subtítulos, en orden:**")
        indent = {"h1": "", "h2": "    ", "h3": "        "}
        st.markdown("\n".join(
            f"{indent[level]}- **{level.upper()}** · {text or '(vacío)'}" for level, text in a["headings"]
        ))
    else:
        st.warning("No encontramos títulos H1, H2 ni H3 en el HTML inicial.")
    h1_count = sum(1 for level, _ in a["headings"] if level == "h1")
    if h1_count == 0:
        st.caption("⚠️ La página no tiene H1, el título principal.")
    elif h1_count > 1:
        st.caption(f"La página tiene {h1_count} H1. No es un error grave, pero lo ideal es uno solo, bien claro.")
    st.caption("Leé solo esta lista: ¿se entiende de qué trata la página? Así la 'resume' una máquina en un vistazo.")
    explain("El **title** es el nombre de la página que aparece en la pestaña del navegador y en Google. "
            "La **meta description** es un resumen corto que no se ve en la página pero sí lo leen buscadores y "
            "asistentes. **H1, H2 y H3** son los títulos y subtítulos: el H1 es el principal y los demás "
            "ordenan las secciones, como el índice de un libro.")

    # 4. Imágenes
    st.header("🖼️ Imágenes")
    c1, c2, c3 = st.columns(3)
    c1.metric("Imágenes", a["images_total"])
    c2.metric("Sin texto alternativo", a["images_no_alt"])
    c3.metric("Con alt vacío", a["images_empty_alt"])
    st.caption("Una IA no 've' una imagen: solo lee su texto alternativo (alt). Si la imagen tiene texto "
               "adentro (un precio, un eslogan), ese texto queda invisible. El alt vacío está bien para "
               "imágenes decorativas.")
    if a["no_alt_examples"]:
        with st.expander("Ver imágenes sin texto alternativo"):
            st.markdown("\n".join(f"- {src}" for src in a["no_alt_examples"]))
            if a["images_no_alt"] > len(a["no_alt_examples"]):
                st.caption("Mostramos las primeras 10.")
    m = a["media_counts"]
    extras = [f"{n} {name}" for name, n in
              [("video(s)", m["video"]), ("audio(s)", m["audio"]), ("canvas", m["canvas"]), ("iframe(s)", m["iframe"])] if n]
    if extras:
        st.info("También encontramos: " + ", ".join(extras) + ". Su contenido no es legible para una IA, "
                "salvo que tenga una transcripción o un texto que lo describa en la página.")

    # 5. Datos estructurados
    st.header("🏷️ Datos estructurados")
    if a["schema_types"]:
        st.success(f"Encontramos {a['jsonld_blocks']} bloque(s) de JSON-LD.")
        st.markdown("**Tipos de schema declarados:** " + ", ".join(f"`{t}`" for t in a["schema_types"]))
    elif a["jsonld_blocks"]:
        st.warning("Hay bloques de JSON-LD, pero no declaran ningún tipo (@type).")
    else:
        st.warning("No encontramos datos estructurados en formato JSON-LD.")
    if a["jsonld_invalid"]:
        st.caption(f"⚠️ {a['jsonld_invalid']} bloque(s) de JSON-LD tienen errores y no se pueden leer.")
    if a["microdata_items"] and not a["schema_types"]:
        st.caption(f"Sí hay {a['microdata_items']} elemento(s) con microdata, otro formato de datos estructurados.")
    explain("Los **datos estructurados** (o **schema**) son una ficha escondida en el código que le dice a las "
            "máquinas, en un formato estándar, qué es cada cosa: 'esto es una empresa', 'esto es un producto con "
            "este precio', 'esto es una pregunta frecuente'. **JSON-LD** es la forma más común de escribirla, y "
            "**@type** indica qué tipo de cosa se describe.")

    # 6. Señales de dependencia de JavaScript
    st.header("🚦 ¿Tu página depende de JavaScript?")
    if js["level"] == "verde":
        st.success("🟢 Pinta bien: la mayor parte del contenido parece estar en el HTML inicial.")
    elif js["level"] == "amarillo":
        st.warning("🟡 Hay algunas señales de que parte del contenido podría depender de JavaScript.")
    else:
        st.error("🔴 Hay varias señales de que buena parte del contenido se arma con JavaScript. "
                 "Es probable que muchos asistentes de IA vean una versión muy incompleta.")
    if js["signals"]:
        st.markdown("**Lo que nos llamó la atención:**")
        st.markdown("\n".join(f"- {'❗ ' if p == 2 else ''}{text}" for p, text in js["signals"]))
    else:
        st.markdown("No encontramos ninguna de las señales que buscamos.")
    st.caption("Esto es una estimación con pistas simples, no un veredicto. Para confirmarlo, abrí tu página con "
               "JavaScript desactivado en el navegador y fijate qué queda.")
    explain("Muchas páginas modernas mandan un HTML casi vacío y después usan **JavaScript** para armar el "
            "contenido en el navegador. Para una persona da igual, porque su navegador ejecuta todo. Pero los "
            "asistentes de IA, en general, no ejecutan JavaScript: leen lo que llega primero. Google sí lo hace, "
            "en una etapa aparte, por eso una página puede andar bien en Google y ser casi invisible para una IA. "
            "Suele quedar afuera: lo que aparece tras un clic, el scroll infinito, los datos que se cargan desde "
            "otro servidor y lo que está detrás de un login.")

    # 7. robots.txt
    st.header("🤖 ¿Qué bots pueden entrar? (robots.txt)")
    st.caption(f"Leímos: {robots['robots_url']}")
    if robots["note"]:
        st.info(robots["note"])
    icons = {"permitido": "✅ Permitido", "bloqueado": "⛔ Bloqueado", "desconocido": "❔ Sin datos"}
    table = ["| Bot | Empresa | Para qué sirve | Estado |", "|---|---|---|---|"]
    for bot, company, purpose, desc, state in robots["rows"]:
        table.append(f"| **{bot}** | {company} | {purpose}: {desc} | {icons[state]} |")
    st.markdown("\n".join(table))
    st.caption("Bloquear a los bots de entrenamiento es una decisión válida y no te saca de las respuestas. "
               "Bloquear a los de búsqueda o de consultas, en cambio, puede hacer que tu sitio no aparezca citado. "
               "Los bots que actúan por pedido de una persona no siempre se rigen por robots.txt; cada empresa "
               "lo explica en su documentación.")
    explain("El **robots.txt** es un archivo público, en la raíz de tu dominio, donde dejás instrucciones "
            "para los robots: a cuáles dejás pasar y a qué partes del sitio. Es un pedido, no una cerradura: "
            "los bots serios lo respetan. Ojo: este chequeo usa un lector simple y puede no interpretar bien "
            "reglas con comodines (* o $).")

    # 8. Resumen final
    st.header("📝 En resumen")
    lines, tip = build_summary(a, js, robots)
    with st.container(border=True):
        st.markdown("\n\n".join(lines))
        st.markdown(f"👉 **Nuestra sugerencia:** {tip}")


def main() -> None:
    st.set_page_config(page_title="¿Qué ve la IA de tu web? · Crawla", page_icon="🎄", layout="centered")

    st.title("¿Qué ve la IA de tu web?")
    st.write("Pegá la dirección de una página y te mostramos qué parte puede leer un asistente de IA "
             "como ChatGPT, Claude o Perplexity, y qué parte le queda invisible.")
    st.info("**Es una simulación educativa.** Leemos tu página como lo hacen, en general, los robots de IA: "
            "sin ejecutar JavaScript. Cada asistente funciona distinto y cambia con el tiempo, así que tomá "
            "los resultados como una orientación, no como una medición exacta.")

    with st.form("analizar"):
        url_input = st.text_input("URL de la página", placeholder="https://tusitio.com/servicios")
        phrase_input = st.text_area(
            "Una frase importante de esa página (opcional)",
            placeholder="Por ejemplo: la descripción de tu servicio principal",
            height=80,
        )
        st.caption("Si pegás una frase, te decimos si una IA la puede encontrar en tu página.")
        submitted = st.form_submit_button("Analizar mi página", type="primary")

    if submitted:
        try:
            url = normalize_url(url_input)
            render_results(url, phrase_input)
        except FetchError as e:
            st.error(str(e))
        except Exception:
            # Cualquier otra cosa: mensaje amable, sin mostrar detalles técnicos.
            st.error("Algo salió mal al analizar la página. Probá de nuevo o con otra URL.")

    st.divider()
    st.caption("No guardamos las URLs que analizás ni los resultados. "
               "Hecho con 🧡 por [Crawla](https://crawla.agency/) para nuestro calendario de adviento.")


if __name__ == "__main__":
    main()
