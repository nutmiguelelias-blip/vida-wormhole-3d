"""Generador de pelicula cientifica 3D 1080p (24 fps, 114.0 s, H.264 bt709 +faststart + AAC Satie 1888)
y subtitulos sincronizados en espanol (.es.srt):
  - M87-Wormhole-3D-Protocolo-Fe.mp4
  - M87-Wormhole-3D-Protocolo-Fe.es.srt

Integra secuencias reales trazadas en 3D desde raytracer3d_v2_traversal.dll (C++17 RK4 + tetrada ZAMO exacta),
datos medidos de subrings_3d_kerr_teo.json, CAJA-A/B/C (Protocolo Fe Claude Opus 5.5), contraste EHT 2017 M87*
(45,623 visibilidades) e Indice Maestro Lean 4 (742 teoremas verificados, 0 sorry).
Transmite frames RGB24 por tuberia directa a ffmpeg sin escribir secuencias PNG en D:.
"""
from __future__ import annotations

import ctypes
import json
import math
import os
import shutil
import subprocess
import time
from pathlib import Path

import numpy as np
from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def _find_shared_lib(stem: str) -> Path:
    if os.name == "nt":
        return HERE / f"{stem}.dll"
    for ext in (".so", ".dylib"):
        cand = HERE / f"{stem}{ext}"
        if cand.is_file():
            return cand
    return HERE / f"{stem}.so"


DLL_PATH = _find_shared_lib("raytracer3d_v2_traversal")
AUDIO_FLAC = Path(os.environ.get("AUDIO_FLAC", str(HERE / "U2-Satie.flac")))
FFMPEG_EXE = Path(os.environ.get("FFMPEG_EXE") or shutil.which("ffmpeg") or "ffmpeg")
OUT_MP4 = HERE / "M87-Wormhole-3D-Protocolo-Fe.mp4"
OUT_SRT = HERE / "M87-Wormhole-3D-Protocolo-Fe.es.srt"
OUT_AUDIT = ROOT / "evidencia" / "film_3d_audit.json"

W, H = 1920, 1080
FPS = 24
DURATION_S = 114.0
TOTAL_FRAMES = int(DURATION_S * FPS)  # 2736 frames exactos

BG_DARK = (8, 11, 18)
BG_HEADER = (12, 17, 27)
BG_CARD = (15, 21, 33)
BG_CARD_ALT = (18, 25, 39)
BORDER_SLATE = (52, 68, 92)
BORDER_GOLD = (186, 146, 62)
BORDER_CYAN = (56, 148, 178)
BORDER_RED = (185, 74, 82)
BORDER_GREEN = (58, 158, 112)

TXT_WHITE = (238, 243, 250)
TXT_MUTED = (160, 174, 194)
TXT_GOLD = (246, 204, 98)
TXT_CYAN = (108, 212, 245)
TXT_GREEN = (104, 226, 162)
TXT_RED = (248, 118, 122)
TXT_AMBER = (245, 166, 76)


class RenderParamsV2(ctypes.Structure):
    _fields_ = [
        ("width", ctypes.c_int),
        ("height", ctypes.c_int),
        ("mode", ctypes.c_int),
        ("color_mode", ctypes.c_int),
        ("use_signed_ell", ctypes.c_int),
        ("cam_r", ctypes.c_double),
        ("cam_ell", ctypes.c_double),
        ("cam_inc", ctypes.c_double),
        ("cam_az", ctypes.c_double),
        ("cam_yaw", ctypes.c_double),
        ("fov_y", ctypes.c_double),
        ("spin_a", ctypes.c_double),
        ("r0_throat", ctypes.c_double),
        ("q_other", ctypes.c_double),
        ("dPhi", ctypes.c_double),
        ("time_s", ctypes.c_double),
    ]


FONT_CACHE: dict[tuple[str, int], ImageFont.FreeTypeFont] = {}


def get_font(size: int, bold: bool = False, mono: bool = False) -> ImageFont.FreeTypeFont:
    key = ("mono_b" if (mono and bold) else "mono" if mono else "bold" if bold else "reg", size)
    if key in FONT_CACHE:
        return FONT_CACHE[key]
    if mono:
        candidates = [
            r"C:\Windows\Fonts\consolab.ttf" if bold else r"C:\Windows\Fonts\consola.ttf",
            r"C:\Windows\Fonts\consola.ttf",
        ]
    else:
        candidates = [
            r"C:\Windows\Fonts\segoeuib.ttf" if bold else r"C:\Windows\Fonts\segoeui.ttf",
            r"C:\Windows\Fonts\arialbd.ttf" if bold else r"C:\Windows\Fonts\arial.ttf",
        ]
    for c in candidates:
        if Path(c).is_file():
            f = ImageFont.truetype(c, size=size)
            FONT_CACHE[key] = f
            return f
    f = ImageFont.load_default()
    FONT_CACHE[key] = f
    return f


def clamp(x: float, lo: float = 0.0, hi: float = 1.0) -> float:
    return lo if x < lo else (hi if x > hi else x)


def smooth01(x: float) -> float:
    t = clamp(x, 0.0, 1.0)
    return t * t * (3.0 - 2.0 * t)


def wavelength_to_rgb_tuple(lam: float) -> tuple[int, int, int]:
    def g(x: float, mu: float, s1: float, s2: float) -> float:
        d = (x - mu) * (s1 if x < mu else s2)
        return math.exp(-0.5 * d * d)

    X = 1.056 * g(lam, 599.8, 0.0264, 0.0323) + 0.362 * g(lam, 442.0, 0.0624, 0.0374) - 0.065 * g(lam, 501.1, 0.0490, 0.0382)
    Y = 0.821 * g(lam, 568.8, 0.0213, 0.0247) + 0.286 * g(lam, 530.9, 0.0613, 0.0322)
    Z = 1.217 * g(lam, 437.0, 0.0845, 0.0278) + 0.681 * g(lam, 459.0, 0.0385, 0.0725)
    R = max(0.0, 3.2406 * X - 1.5372 * Y - 0.4986 * Z)
    G = max(0.0, -0.9689 * X + 1.8758 * Y + 0.0415 * Z)
    B = max(0.0, 0.0557 * X - 0.2040 * Y + 1.0570 * Z)
    mx = max(1.0, R, G, B)
    R, G, B = (R / mx) ** 0.45, (G / mx) ** 0.45, (B / mx) ** 0.45
    return int(clamp(R) * 245), int(clamp(G) * 245), int(clamp(B) * 245)


class LayoutAuditor:
    def __init__(self) -> None:
        self.max_overflow_px = 0
        self.auto_shrinks = 0


def wrap_paragraph(draw: ImageDraw.ImageDraw, text: str, font: ImageFont.FreeTypeFont, max_w: int) -> list[str]:
    if not text:
        return [""]
    words = text.split(" ")
    lines: list[str] = []
    cur = words[0]
    for w in words[1:]:
        cand = cur + " " + w
        if draw.textlength(cand, font=font) <= max_w:
            cur = cand
        else:
            lines.append(cur)
            cur = w
    lines.append(cur)
    return lines


def draw_card(
    draw: ImageDraw.ImageDraw,
    box: tuple[int, int, int, int],
    title: str,
    items: list[tuple[str, tuple[int, int, int], int, bool, bool]],
    auditor: LayoutAuditor,
    border_color: tuple[int, int, int] = BORDER_SLATE,
    bg_color: tuple[int, int, int] = BG_CARD,
    title_color: tuple[int, int, int] = TXT_GOLD,
    pad: int = 16,
) -> None:
    """Dibuja una tarjeta con ajuste automatico de linea y escala garantizando cero desbordes."""
    x0, y0, x1, y1 = box
    draw.rounded_rectangle([x0, y0, x1, y1], radius=10, fill=bg_color, outline=border_color, width=2)
    max_w = (x1 - x0) - 2 * pad
    avail_h = (y1 - y0) - 2 * pad

    for shrink in range(0, 8):
        if shrink > 0:
            auditor.auto_shrinks += 1
        t_font = get_font(max(13, 20 - shrink), bold=True)
        t_lines = wrap_paragraph(draw, title, t_font, max_w) if title else []
        rendered: list[tuple[str, ImageFont.FreeTypeFont, tuple[int, int, int], int]] = []
        tot_h = 0
        for tl in t_lines:
            bb = draw.textbbox((0, 0), tl, font=t_font)
            lh = (bb[3] - bb[1]) + 6
            rendered.append((tl, t_font, title_color, lh))
            tot_h += lh
        if t_lines:
            tot_h += 6

        for txt, col, sz, bld, mono in items:
            if txt == "---":
                rendered.append(("---", t_font, BORDER_SLATE, 10))
                tot_h += 10
                continue
            f = get_font(max(12, sz - shrink), bold=bld, mono=mono)
            wlines = wrap_paragraph(draw, txt, f, max_w)
            for idx, wl in enumerate(wlines):
                bb = draw.textbbox((0, 0), wl, font=f)
                lh = (bb[3] - bb[1]) + (4 if idx < len(wlines) - 1 else 7)
                rendered.append((wl, f, col, lh))
                tot_h += lh
        if tot_h <= avail_h or shrink == 7:
            if tot_h > avail_h:
                auditor.max_overflow_px = max(auditor.max_overflow_px, tot_h - avail_h)
            cy = y0 + pad
            after_title = len(t_lines)
            for i, (line_str, f, col, lh) in enumerate(rendered):
                if line_str == "---":
                    ly = cy + 4
                    draw.line([(x0 + pad, ly), (x1 - pad, ly)], fill=col, width=1)
                    cy += lh
                    continue
                if cy + lh - 3 <= y1 - 4:
                    draw.text((x0 + pad, cy), line_str, fill=col, font=f)
                cy += lh
                if i + 1 == after_title and after_title > 0:
                    draw.line([(x0 + pad, cy + 1), (x1 - pad, cy + 1)], fill=(42, 56, 76), width=1)
                    cy += 6
            break


def draw_header_and_footer(
    draw: ImageDraw.ImageDraw,
    chap_idx: int,
    chap_title: str,
    t_sec: float,
    footer_note: str,
) -> None:
    # Header bar y = 0..82
    draw.rectangle([0, 0, W, 82], fill=BG_HEADER)
    draw.line([(0, 82), (W, 82)], fill=BORDER_SLATE, width=1)

    badge_txt = f"CAPÍTULO {chap_idx} / 7"
    bf = get_font(15, bold=True)
    bw = int(draw.textlength(badge_txt, font=bf)) + 24
    draw.rounded_rectangle([40, 22, 40 + bw, 58], radius=6, fill=(26, 42, 66), outline=BORDER_CYAN, width=1)
    draw.text((52, 29), badge_txt, fill=TXT_CYAN, font=bf)

    tf = get_font(23, bold=True)
    tx = 40 + bw + 18
    while tf.size > 16 and draw.textlength(chap_title, font=tf) > (1370 - tx):
        tf = get_font(tf.size - 1, bold=True)
    draw.text((tx, 25), chap_title, fill=TXT_WHITE, font=tf)

    rf = get_font(15, bold=True)
    r_txt = "Protocolo Fé · Lean 4: 742 teoremas (0 sorry) · EHT M87*"
    rw = int(draw.textlength(r_txt, font=rf))
    draw.rounded_rectangle([W - 40 - rw - 24, 23, W - 40, 57], radius=6, fill=(24, 30, 44), outline=BORDER_GOLD, width=1)
    draw.text((W - 40 - rw - 12, 29), r_txt, fill=TXT_GOLD, font=rf)

    # Barra de progreso global en y = 964..970 (dejando y = 1004..1080 libre para subtitulos .srt)
    bar_x0, bar_x1 = 40, W - 40
    draw.rounded_rectangle([bar_x0, 964, bar_x1, 970], radius=3, fill=(26, 34, 48))
    prog_w = int((bar_x1 - bar_x0) * clamp(t_sec / DURATION_S))
    if prog_w > 4:
        draw.rounded_rectangle([bar_x0, 964, bar_x0 + prog_w, 970], radius=3, fill=TXT_CYAN)

    ff = get_font(14)
    draw.text((40, 977), footer_note, fill=TXT_MUTED, font=ff)
    t_str = f"t = {t_sec:05.1f} s / {DURATION_S:.1f} s  |  1080p24  |  Made with AI"
    tw = int(draw.textlength(t_str, font=ff))
    draw.text((W - 40 - tw, 977), t_str, fill=TXT_MUTED, font=ff)


R0_WH = 3.0 * math.sqrt(3.0)
RW_3D, RH_3D = 640, 360


def render_3d_frame(lib: ctypes.CDLL, w: int, h: int, **kw) -> Image.Image:
    """Trazado geodesico 3D C++17 en vivo (1:1 por fotograma a 24 fps, cero interpolacion / cero ghosting)."""
    p = RenderParamsV2(
        width=w,
        height=h,
        mode=kw.get("mode", 0),
        color_mode=kw.get("color_mode", 0),
        use_signed_ell=kw.get("use_signed_ell", 0),
        cam_r=kw.get("cam_r", 29.0),
        cam_ell=kw.get("cam_ell", 20.0),
        cam_inc=math.radians(kw.get("inc_deg", 74.0)),
        cam_az=math.radians(kw.get("az_deg", 12.0)),
        cam_yaw=math.radians(kw.get("yaw_deg", 0.0)),
        fov_y=math.radians(kw.get("fov_deg", 44.0)),
        spin_a=kw.get("spin_a", 0.94),
        r0_throat=kw.get("r0_throat", R0_WH),
        q_other=kw.get("q_other", 1.0),
        dPhi=kw.get("dPhi", 0.05),
        time_s=kw.get("time_s", 1.0),
    )
    buf = np.zeros((h, w, 3), dtype=np.uint8)
    rc = lib.render_frame_v2(ctypes.byref(p), buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), 8)
    assert rc == 0
    return Image.fromarray(buf, "RGB")


def prepare_raytracer_assets(lib: ctypes.CDLL) -> dict:
    cache_npz = HERE / "_raytrace_cache_3d.npz"
    if cache_npz.is_file():
        cache_npz.unlink()

    t0 = time.perf_counter()
    print("Calculando laminas 3D estaticas de alta resolucion para Cap. 4 y Cap. 6...", flush=True)
    plate_kerr_map = render_3d_frame(lib, 720, 450, mode=0, color_mode=1, inc_deg=76.0, az_deg=20.0, time_s=1.5)
    plate_teo_map = render_3d_frame(lib, 720, 450, mode=1, color_mode=1, inc_deg=76.0, az_deg=20.0, time_s=1.5)
    plate_kerr_17 = render_3d_frame(lib, 440, 290, mode=0, color_mode=0, inc_deg=17.0, az_deg=12.0, time_s=1.2)
    plate_teo_17 = render_3d_frame(lib, 440, 290, mode=1, color_mode=0, inc_deg=17.0, az_deg=12.0, time_s=1.2)
    dt = time.perf_counter() - t0
    print(f"Laminas 3D listas en {dt:.2f} s. Los 1,176 cuadros de Cap. 1-3 se trazan en vivo a 24 fps nativos.", flush=True)
    return {
        "lib": lib,
        "native_raytraced_frames": 0,
        "raytrace_seconds": dt,
        "plate_kerr_map": plate_kerr_map,
        "plate_teo_map": plate_teo_map,
        "plate_kerr_17": plate_kerr_17,
        "plate_teo_17": plate_teo_17,
    }


def draw_viewport_split_labels(draw: ImageDraw.ImageDraw, vx: int, vy: int, vw: int, vh: int, inc_deg: float) -> None:
    draw.rectangle([vx, vy, vx + vw - 1, vy + vh - 1], outline=BORDER_SLATE, width=2)
    f_lbl = get_font(16, bold=True)
    f_sub = get_font(13)
    # Etiqueta izquierda
    draw.rounded_rectangle([vx + 12, vy + 12, vx + vw // 2 - 14, vy + 66], radius=6, fill=(10, 14, 22), outline=BORDER_GOLD, width=1)
    draw.text((vx + 22, vy + 16), f"IZQ: Agujero Negro Kerr 3D (a/M = 0.94, θ = {inc_deg:.1f}°)", fill=TXT_GOLD, font=f_lbl)
    draw.text((vx + 22, vy + 40), "Horizonte r₊ = 1.341 M · Sombra interior 0 % transmisión", fill=TXT_MUTED, font=f_sub)
    # Etiqueta derecha
    rx0 = vx + vw // 2 + 14
    draw.rounded_rectangle([rx0, vy + 12, vx + vw - 12, vy + 66], radius=6, fill=(10, 14, 22), outline=BORDER_CYAN, width=1)
    draw.text((rx0 + 10, vy + 16), "DER: Gusano Rotante Teo 3D (r₀ = 3√3 M ≈ 5.196 M)", fill=TXT_CYAN, font=f_lbl)
    draw.text((rx0 + 10, vy + 40), "Luz 532 nm del otro lado (ℓ < 0) cruza por b < b_crit", fill=TXT_MUTED, font=f_sub)


def draw_cie_spectrum_widget(draw: ImageDraw.ImageDraw, box: tuple[int, int, int, int], g_factor: float) -> None:
    x0, y0, x1, y1 = box
    draw.rounded_rectangle([x0, y0, x1, y1], radius=10, fill=BG_CARD, outline=BORDER_SLATE, width=2)
    draw.text((x0 + 16, y0 + 12), "Transporte Óptico Simulado CIE 1931 2° (λ_obs = λ_em / g)", fill=TXT_GOLD, font=get_font(17, bold=True))
    bx0, by0, bx1, by1 = x0 + 18, y0 + 44, x1 - 18, y0 + 76
    bw = bx1 - bx0
    for i in range(bw):
        lam = 390.0 + (710.0 - 390.0) * (i / max(1, bw - 1))
        col = wavelength_to_rgb_tuple(lam)
        draw.line([(bx0 + i, by0), (bx0 + i, by1)], fill=col, width=1)
    draw.rectangle([bx0, by0, bx1, by1], outline=(110, 125, 145), width=1)

    def lam_to_x(l_nm: float) -> int:
        return bx0 + int(clamp((l_nm - 390.0) / (710.0 - 390.0)) * bw)

    lam_532_obs = clamp(532.0 / g_factor, 400.0, 700.0)
    lam_590_obs = clamp(590.0 / g_factor, 400.0, 700.0)
    x_g = lam_to_x(lam_532_obs)
    x_a = lam_to_x(lam_590_obs)
    draw.polygon([(x_g, by0 - 2), (x_g - 6, by0 - 11), (x_g + 6, by0 - 11)], fill=TXT_GREEN)
    draw.polygon([(x_a, by1 + 2), (x_a - 6, by1 + 11), (x_a + 6, by1 + 11)], fill=TXT_AMBER)

    f_sm = get_font(14, mono=True)
    draw.text((bx0, by1 + 16), f"g_demo = {g_factor:.3f}  |  532 nm -> {lam_532_obs:.1f} nm  |  590 nm -> {lam_590_obs:.1f} nm", fill=TXT_WHITE, font=f_sm)
    draw.text((bx0, by1 + 38), "Colisión Lean: 532/(266/275) = 590/(59/55) = 550.0 nm (indistinguible sin g)", fill=TXT_MUTED, font=get_font(13))


def draw_throat_embedding_widget(draw: ImageDraw.ImageDraw, box: tuple[int, int, int, int], ell_cur: float, yaw_deg: float) -> None:
    x0, y0, x1, y1 = box
    draw.rounded_rectangle([x0, y0, x1, y1], radius=10, fill=BG_CARD, outline=BORDER_CYAN, width=2)
    draw.text((x0 + 16, y0 + 12), "Diagrama de Inmersión 3D — Garganta Rotante R(ℓ) = √(ℓ² + r₀²)", fill=TXT_CYAN, font=get_font(17, bold=True))

    cx = x0 + 435
    cy = y0 + 150
    scale_z = 3.7
    scale_r = 8.2
    r0 = 5.196

    # Dibujar hiperboloide superior (Universo 1, ell > 0) e inferior (Universo 2, ell < 0)
    ells = np.linspace(-20.0, 20.0, 81)
    pts_left = []
    pts_right = []
    for el in ells:
        rr = math.sqrt(el * el + r0 * r0)
        px_off = int(rr * scale_r)
        py = int(cy - el * scale_z)
        pts_left.append((cx - px_off, py))
        pts_right.append((cx + px_off, py))

    # Costillas horizontales
    for el_rib in (-18, -12, -6, 0, 6, 12, 18):
        rr = math.sqrt(el_rib * el_rib + r0 * r0)
        w_rx = int(rr * scale_r)
        ry = int(cy - el_rib * scale_z)
        col_rib = TXT_GOLD if el_rib > 0 else (TXT_CYAN if el_rib == 0 else TXT_GREEN)
        w_line = 2 if el_rib == 0 else 1
        draw.ellipse([cx - w_rx, ry - 9, cx + w_rx, ry + 9], outline=col_rib, width=w_line)

    draw.line(pts_left, fill=TXT_WHITE, width=2)
    draw.line(pts_right, fill=TXT_WHITE, width=2)

    draw.text((x0 + 18, cy - 82), "Universo 1 (ℓ > 0)\nDisco local 590 nm", fill=TXT_GOLD, font=get_font(14, bold=True))
    draw.text((x0 + 18, cy - 10), "Garganta ℓ = 0\nR = r₀ = 5.196 M", fill=TXT_CYAN, font=get_font(14, bold=True))
    draw.text((x0 + 18, cy + 52), "Universo 2 (ℓ < 0)\nFuente 532 nm", fill=TXT_GREEN, font=get_font(14, bold=True))

    # Posicion actual de la camara ZAMO
    cam_py = int(cy - ell_cur * scale_z)
    draw.ellipse([cx - 8, cam_py - 8, cx + 8, cam_py + 8], fill=(255, 90, 95), outline=TXT_WHITE, width=2)
    # Vector direccion mirada
    look_dy = 22 if yaw_deg < 90.0 else -22
    draw.line([(cx, cam_py), (cx, cam_py + look_dy)], fill=TXT_WHITE, width=2)

    R_cur = math.sqrt(ell_cur * ell_cur + r0 * r0)
    J_wh = 0.94 * r0 * 0.35
    om_cur = 2.0 * J_wh / (R_cur**3)
    side_lbl = "UNIVERSO 1 (ℓ > 0)" if ell_cur > 0.35 else ("PLENA GARGANTA (ℓ ≈ 0)" if abs(ell_cur) <= 0.35 else "UNIVERSO 2 (ℓ < 0)")
    side_col = TXT_GOLD if ell_cur > 0.35 else (TXT_CYAN if abs(ell_cur) <= 0.35 else TXT_GREEN)
    f_m = get_font(14, bold=True, mono=True)
    draw.text((x0 + 18, y1 - 54), f"Estado: {side_lbl}   |   Mirada yaw = {yaw_deg:5.1f}°", fill=side_col, font=f_m)
    draw.text((x0 + 18, y1 - 30), f"ℓ = {ell_cur:+6.2f} M   R(ℓ) = {R_cur:5.2f} M   ω_ZAMO = {om_cur:.4f}/M", fill=TXT_WHITE, font=f_m)


def render_chapter_1(canvas: Image.Image, draw: ImageDraw.ImageDraw, u: float, t_sec: float, assets: dict, aud: LayoutAuditor) -> None:
    draw_header_and_footer(
        draw,
        1,
        "Agujero Negro vs. Agujero de Gusano 3D — Pregunta Científica y Protocolo Fé",
        t_sec,
        "Frontera epistémica: datos EHT reales son radio 1.3 mm (230 GHz); colores 590/532 nm son transporte óptico simulado CIE 1931.",
    )
    t_rt0 = time.perf_counter()
    raw_vp = render_3d_frame(
        assets["lib"],
        RW_3D,
        RH_3D,
        mode=2,
        color_mode=0,
        inc_deg=17.0,
        az_deg=10.0 + 4.0 * u,
        time_s=0.4 + 2.2 * u,
    )
    assets["raytrace_seconds"] += time.perf_counter() - t_rt0
    assets["native_raytraced_frames"] += 1
    vp = raw_vp.resize((1140, 642), Image.Resampling.LANCZOS)
    canvas.paste(vp, (40, 102))
    draw_viewport_split_labels(draw, 40, 102, 1140, 642, 17.0)

    draw_card(
        draw,
        (40, 760, 1180, 948),
        "Por qué importa la vista a 17° (inclinación de M87*)",
        [
            ("• En el contorno exterior de la sombra, un agujero negro de Kerr y una garganta de Teo calibrada pueden ser Gemelos idénticos.", TXT_WHITE, 16, False, False),
            ("• La diferencia física está DENTRO de la sombra (b < b_crit) y en la escalera 3D de subanillos fuera del plano ecuatorial.", TXT_CYAN, 16, True, False),
            ("• Todo se sometió a predicción sellada SHA-256 previa y contraste contra 45,623 visibilidades públicas del EHT 2017.", TXT_MUTED, 15, False, False),
        ],
        aud,
        border_color=BORDER_CYAN,
    )

    draw_card(
        draw,
        (1202, 102, 1880, 536),
        "Pregunta Central y Frontera Científica",
        [
            ("¿Puede un agujero negro ser a la vez agujero blanco o gusano y dejar pasar luz desde otro universo?", TXT_WHITE, 17, True, False),
            ("---", BORDER_SLATE, 12, False, False),
            ("1. NO se afirma haber detectado otro universo ni materia exótica en M87*.", TXT_GOLD, 16, True, False),
            ("2. Radio vs. Óptica: el EHT observa a 1.3 mm; las líneas de 590 nm (ámbar local) y 532 nm (verde hipotético ℓ < 0) modelan corrimiento relativista CIE 1931 2°.", TXT_WHITE, 15, False, False),
            ("3. Verificación abierta en 3 pilares:", TXT_CYAN, 16, True, False),
            ("   • 742 teoremas verificados en Lean 4 (0 sorry).", TXT_GREEN, 15, False, True),
            ("   • Trazador geodésico 3D C++17 RK4 + Physika 0.2.0.", TXT_GREEN, 15, False, True),
            ("   • 3 cajas ciegas Claude Opus 5.5 + EHT 2017 M87*.", TXT_GREEN, 15, False, True),
        ],
        aud,
        border_color=BORDER_GOLD,
    )

    draw_card(
        draw,
        (1202, 554, 1880, 948),
        "Los 3 Nuevos Cierres 3D de Esta Entrega",
        [
            ("Línea 1 — Cruce 3D continuo por la garganta rotante de Teo (ℓ: +20 M → 0 → -20 M) con tétrada ZAMO exacta.", TXT_WHITE, 16, False, False),
            ("Línea 2 — Subanillos 3D giratorios fuera del ecuador (17° y 76°): asimetría por encima/debajo de e^(-γ) y post-mortem formal de PA2.", TXT_CYAN, 16, False, False),
            ("Línea 3 — Índice Maestro Lean 4 sincronizado (742 teoremas, 0 sorry) + guía pública para validar o refutar cada punto.", TXT_GREEN, 16, False, False),
        ],
        aud,
        border_color=BORDER_GREEN,
    )


def render_chapter_2(canvas: Image.Image, draw: ImageDraw.ImageDraw, u: float, t_sec: float, assets: dict, aud: LayoutAuditor) -> None:
    inc_cur = 17.0 + 63.0 * smooth01(u)
    draw_header_and_footer(
        draw,
        2,
        f"Órbita 3D Comparativa (θ = {inc_cur:4.1f}°) — Kerr (a/M = 0.94) vs. Garganta Rotante de Teo",
        t_sec,
        "Trazado geodésico 3D RK4 en C++17 (tiempo de Mino en Kerr + coordenada propia ℓ en Teo) con desplazamiento espectral CIE 1931.",
    )
    t_rt0 = time.perf_counter()
    raw_vp = render_3d_frame(
        assets["lib"],
        RW_3D,
        RH_3D,
        mode=2,
        color_mode=0,
        inc_deg=inc_cur,
        az_deg=14.0 + 26.0 * u,
        time_s=2.6 + 4.2 * u,
    )
    assets["raytrace_seconds"] += time.perf_counter() - t_rt0
    assets["native_raytraced_frames"] += 1
    vp = raw_vp.resize((1140, 642), Image.Resampling.LANCZOS)
    canvas.paste(vp, (40, 102))
    draw_viewport_split_labels(draw, 40, 102, 1140, 642, inc_cur)

    g_demo = 0.82 + 0.42 * math.sin(2.0 * math.pi * u)
    draw_cie_spectrum_widget(draw, (40, 760, 1180, 948), g_demo)

    draw_card(
        draw,
        (1202, 102, 1880, 520),
        "Telemetría Relativista 3D en Vivo",
        [
            (f"Inclinación observador:  θ_obs = {inc_cur:5.1f}°", TXT_CYAN, 17, True, True),
            ("Espín adimensional:      a / M = 0.940", TXT_GOLD, 16, True, True),
            ("Horizontes Kerr:   r₊ = 1.341 M | r₋ = 0.659 M", TXT_WHITE, 15, False, True),
            ("Garganta Teo:      r₀ = 3√3 M ≈ 5.196152 M", TXT_WHITE, 15, False, True),
            ("Error Hamiltoniano Kerr: |H| ≤ 1.06×10⁻⁸", TXT_GREEN, 15, False, True),
            ("Error Hamiltoniano Teo:  |H| ≤ 5.48×10⁻¹⁴", TXT_GREEN, 15, False, True),
            ("---", BORDER_SLATE, 12, False, False),
            ("A 17° (tipo M87*) el gusano ilumina la depresión central. Al subir hacia 80° emerge el arcoíris Doppler asimétrico por rotación del disco y arrastre de marco ω(ℓ) = 2J/R³.", TXT_MUTED, 15, False, False),
        ],
        aud,
        border_color=BORDER_CYAN,
    )

    draw_card(
        draw,
        (1202, 538, 1880, 948),
        "Teorema de Gemelos de Silueta (CAJA-A · KerrTeo.lean)",
        [
            ("• Hallazgo diofántico (Claude Opus 5.5, 23 teoremas): la cónica t² - ts + s² = 3 genera infinitos agujeros negros de Kerr con órbitas fotónicas racionales exactas (ej. M = 59582, a = 35282).", TXT_WHITE, 15, False, False),
            ("• Teorema todo_kerr_tiene_gemelo_teo: para todo Kerr existe un Teo calibrado con idéntico ancho D y centroide δx.", TXT_GOLD, 15, True, False),
            ("• Teorema no_clasificador_topologia: ningún algoritmo determinista sobre (D, δx) recupera si hay horizonte o garganta, ni tras preprocesado reversible.", TXT_CYAN, 15, False, False),
        ],
        aud,
        border_color=BORDER_GOLD,
    )


def render_chapter_3(canvas: Image.Image, draw: ImageDraw.ImageDraw, u: float, t_sec: float, assets: dict, aud: LayoutAuditor) -> None:
    ell_cur = 20.0 - 40.0 * smooth01(u)
    yaw_t = smooth01((-1.5 - ell_cur) / 15.5) if ell_cur < -1.5 else 0.0
    yaw_deg = 180.0 * yaw_t

    draw_header_and_footer(
        draw,
        3,
        f"Vuelo 3D a Través de la Garganta Rotante de Teo (ℓ = {ell_cur:+5.1f} M, a/M = 0.94)",
        t_sec,
        "Tétrada local ZAMO exacta en raytracer3d_v2_traversal.dll: |H(t=0)| = 5.55×10⁻¹⁷ en plena garganta ℓ = 0, |H_max| = 2.68×10⁻¹⁴.",
    )
    inc_deg = 75.0 - 6.0 * math.exp(-0.04 * ell_cur * ell_cur)
    fov_deg = 45.0 + 13.0 * math.exp(-0.06 * ell_cur * ell_cur)
    t_rt0 = time.perf_counter()
    raw_vp = render_3d_frame(
        assets["lib"],
        RW_3D,
        RH_3D,
        mode=1,
        color_mode=0,
        use_signed_ell=1,
        cam_ell=ell_cur,
        inc_deg=inc_deg,
        az_deg=18.0 + 34.0 * u,
        yaw_deg=yaw_deg,
        fov_deg=fov_deg,
        time_s=6.8 + 5.0 * u,
    )
    assets["raytrace_seconds"] += time.perf_counter() - t_rt0
    assets["native_raytraced_frames"] += 1
    vp = raw_vp.resize((1140, 642), Image.Resampling.LANCZOS)
    canvas.paste(vp, (40, 102))
    draw.rectangle([40, 102, 40 + 1140 - 1, 102 + 642 - 1], outline=BORDER_CYAN, width=2)

    # Banner superior dentro del viewport 3D
    banner_col = BORDER_GOLD if ell_cur > 0.5 else (BORDER_CYAN if abs(ell_cur) <= 0.5 else BORDER_GREEN)
    phase_txt = (
        f"FASE 1: Aproximación en Universo 1 (ℓ = {ell_cur:+5.2f} M → garganta)"
        if ell_cur > 0.5
        else (
            f"FASE 2: CRUCE DEL ANILLO DE GARGANTA ROTANTE (ℓ = {ell_cur:+5.2f} M, R = r₀ = 5.20 M)"
            if abs(ell_cur) <= 0.5
            else f"FASE 3: Emergencia en Universo 2 (ℓ = {ell_cur:+5.2f} M, giro ZAMO yaw = {yaw_deg:4.0f}° hacia el portal)"
        )
    )
    draw.rounded_rectangle([54, 114, 1166, 156], radius=6, fill=(10, 15, 24), outline=banner_col, width=2)
    draw.text((68, 123), phase_txt, fill=TXT_WHITE, font=get_font(17, bold=True))

    draw_card(
        draw,
        (40, 760, 1180, 948),
        "El Precio Físico de Cruzar: Violación NEC vs. Horizonte Interno de Cauchy",
        [
            ("• Teorema morris_thorne_flareout_violates_NEC (WormholeBlackHole.lean): abrir una garganta estática (b'(r₀) < 1 en b(r₀) = r₀) cancela Φ' y exige ρ + p_r < 0 (materia exótica que viola la Condición de Energía Nula).", TXT_GOLD, 15, True, False),
            ("• Contraste con Kerr (KerrTeo.lean): un agujero negro de Kerr tiene horizonte interno de Cauchy r₋ = 0.659 M donde 1/|Δ| diverge como 1/ε (factor medido 1.958×10⁵ en r₋ + 10⁻⁶ M, blueshift exponencial e^(κ₋v)), mientras en Teo g_tt < 0 nunca se anula.", TXT_WHITE, 15, False, False),
        ],
        aud,
        border_color=BORDER_GOLD,
    )

    draw_throat_embedding_widget(draw, (1202, 102, 1880, 488), ell_cur, yaw_deg)

    draw_card(
        draw,
        (1202, 506, 1880, 948),
        "Auditoría Numérica de la Tétrada ZAMO en ℓ = 0",
        [
            ("E_ZAMO = 1 / (N(ℓ₀) + ω(ℓ₀) · R₀ sinθ₀ · n_φ)", TXT_CYAN, 15, True, True),
            ("|H(t = 0)| en ℓ = 0:    5.551 × 10⁻¹⁷ (exacto FP64)", TXT_GREEN, 15, True, True),
            ("max |H(t)| en cruce:    2.681 × 10⁻¹⁴ (2000 pasos RK4)", TXT_GREEN, 15, False, True),
            ("Salida rayo testigo:    ℓ_fin = -28.275 M (Universo 2)", TXT_WHITE, 15, False, True),
            ("---", BORDER_SLATE, 12, False, False),
            ("Sin observador ZAMO, las coordenadas estacionarias fallan cuando el arrastre de marco ω(ℓ) compite con el lapso N(ℓ). Con la tétrada ZAMO, el cono de luz H = 0 se conserva a precisión de máquina durante todo el vuelo.", TXT_MUTED, 15, False, False),
        ],
        aud,
        border_color=BORDER_GREEN,
    )


def render_chapter_4(canvas: Image.Image, draw: ImageDraw.ImageDraw, u: float, t_sec: float, assets: dict, aud: LayoutAuditor) -> None:
    draw_header_and_footer(
        draw,
        4,
        "Subanillos 3D Fuera del Ecuador (76°) y Post-Mortem Formal de PA2 (Subrings3DKerrTeo.lean)",
        t_sec,
        "15 nuevos teoremas en Lean 4.36.0 (0 sorry): invariancia vertical 6√3 M vs encogimiento ecuatorial -8.19 % y ruptura de Gemelos 3D.",
    )
    # Dos placas reales 3D color_mode=1 a la izquierda (560x350 cada una, lado a lado)
    w_p, h_p = 558, 348
    im_k = assets["plate_kerr_map"].resize((w_p, h_p), Image.Resampling.LANCZOS)
    im_t = assets["plate_teo_map"].resize((w_p, h_p), Image.Resampling.LANCZOS)
    canvas.paste(im_k, (40, 104))
    canvas.paste(im_t, (622, 104))
    draw.rectangle([40, 104, 40 + w_p - 1, 104 + h_p - 1], outline=BORDER_GOLD, width=2)
    draw.rectangle([622, 104, 622 + w_p - 1, 104 + h_p - 1], outline=BORDER_CYAN, width=2)

    draw.rounded_rectangle([50, 114, 40 + w_p - 10, 162], radius=5, fill=(10, 14, 22), outline=BORDER_GOLD, width=1)
    draw.text((60, 118), "Kerr 3D (76°, a=0.94) — Mapa de Subanillos", fill=TXT_GOLD, font=get_font(16, bold=True))
    draw.text((60, 139), "Ámbar: disco directo n=0 | Cian: subanillos n≥1", fill=TXT_MUTED, font=get_font(13))

    draw.rounded_rectangle([632, 114, 622 + w_p - 10, 162], radius=5, fill=(10, 14, 22), outline=BORDER_CYAN, width=1)
    draw.text((642, 118), "Gusano Teo 3D (76°, a=0.94) — Mapa Bilateral", fill=TXT_CYAN, font=get_font(16, bold=True))
    draw.text((642, 139), "Verde: luz transmitida ℓ<0 | Doble escalera e^(-γ)", fill=TXT_MUTED, font=get_font(13))

    # Abajo izquierda: Post-mortem PA2
    draw_card(
        draw,
        (40, 468, 1180, 948),
        "1. Post-Mortem Honesto del Fallo Sellado PA2 (-8.19 %) — Demostrado en Lean 4",
        [
            ("• Predicción sellada PA2 (FALLA conservada): se predijo cuerda ecuatorial D en [9.80, 10.45] M en Kerr a/M = 0.94; la medición dio D_eq = 9.5411 M (-8.1903 % frente a 6√3 M = 10.3923 M).", TXT_RED, 16, True, False),
            ("• Qué reveló el trazador 3D: la constancia ~4 % de Bardeen aplica al DIÁMETRO VERTICAL MÁXIMO D_vert,max, que vale 9.8338 M a 17° (-5.37 %), 10.3622 M a 76° (-0.29 %) e IDÉNTICAMENTE 6√3 M (0.00 %) a 90° para TODO espín a (alcanzado en r = 3M, α = +2a).", TXT_WHITE, 15, False, False),
            ("• Teoremas polar_diam_sq_schwarzschild_limit y pa2_postmortem_polar_inside_equatorial_below: prueban en enteros exactos que D_vert²(r) ≤ 108 M² globalmente (|a| ≤ M) con máximo en r = 3M dentro de (980², 1045²), mientras α = 0 y D_eq caen bajo 9.80 M.", TXT_GREEN, 15, False, False),
        ],
        aud,
        border_color=BORDER_RED,
    )

    # Derecha: Asimetria por encima/debajo + Ruptura de Gemelos por gradiente 3D
    draw_card(
        draw,
        (1202, 104, 1880, 516),
        "2. Subanillos 3D: Por Encima vs. Por Debajo de e^(-γ)",
        [
            ("En las 6 / 6 direcciones 3D medidas (17° y 76° × prógrado, polar norte y retrógrado) en Teo rotante (a/M = 0.94):", TXT_WHITE, 15, False, False),
            ("• Rama transmitida (ℓ < 0) se acerca a e^(-γ) ESTRICTAMENTE POR ENCIMA.", TXT_GREEN, 15, True, False),
            ("• Rama reflejada exterior se acerca ESTRICTAMENTE POR DEBAJO.", TXT_CYAN, 15, True, False),
            ("• Polar norte 17° (e^(-γ)≈0.04349): n=3→4 0.04392>0.04306 | n=4→5 0.04352>0.04347.", TXT_WHITE, 14, False, True),
            ("• Polar norte 76° (e^(-γ)≈0.04644): n=3→4 0.04663>0.04624 | n=4→5 0.04645>0.04643.", TXT_WHITE, 14, False, True),
            ("• Teorema bilateral_subring_gap_exact: brecha exacta 2·p·κ·ε² > 0 a todo orden finito, colapsando en Gemelos solo en n → ∞.", TXT_GOLD, 15, False, False),
        ],
        aud,
        border_color=BORDER_GREEN,
    )

    draw_card(
        draw,
        (1202, 534, 1880, 948),
        "3. El Gradiente 3D Prógrado–Retrógrado Rompe los Gemelos",
        [
            ("Resolución formal de la conjetura abierta de CAJA-A a θ = 76°, a/M = 0.94:", TXT_WHITE, 15, False, False),
            ("• Kerr 3D: q_pro = 0.04782 > q_retro = 0.04380 (gradiente POSITIVO; RK4 n=3→4: 0.04769 > 0.04311).", TXT_GOLD, 15, True, True),
            ("• Teo 3D (garganta fija): q_pro = 0.02534 < q_retro = 0.08239 (gradiente NEGATIVO invertido por ω = 2J/R³).", TXT_CYAN, 15, True, True),
            ("• Teorema subring_gradient_breaks_silhouette_twins + witness_inc76_breaks_twins: aunque compartan silueta (D, 2δx), el signo de (q_pro - q_retro) separa formalmente Kerr de Teo.", TXT_GREEN, 15, False, False),
        ],
        aud,
        border_color=BORDER_CYAN,
    )


def render_chapter_5(canvas: Image.Image, draw: ImageDraw.ImageDraw, u: float, t_sec: float, assets: dict, aud: LayoutAuditor) -> None:
    draw_header_and_footer(
        draw,
        5,
        "Causalidad de Kruskal, No-Señalización Cuántica (ER=EPR) y Control Mecánico Physika 0.2.0",
        t_sec,
        "Síntesis de Etapa 1 + CAJA-B (HorizonSchurVida.lean, 21 teoremas): todos los aciertos y los fallos honestos G5 y Q4 conservados.",
    )
    # 3 columnas limpias de igual anchura: (40..636), (662..1258), (1284..1880), y = 104..948
    draw_card(
        draw,
        (40, 104, 636, 948),
        "A. Relatividad General: Kruskal vs. Ellis",
        [
            ("Extensión maximal de Kruskal-Szekeres (DEMOSTRADO en Lean 4 + MEDIDO):", TXT_GOLD, 16, True, False),
            ("• Contiene 4 regiones: Exterior I, Agujero Negro II, Otro Exterior III y Agujero Blanco IV.", TXT_WHITE, 15, False, False),
            ("• Inversión temporal T → -T preserva U·V = T² - X² e intercambia exactamente II ↔ IV.", TXT_WHITE, 15, False, False),
            ("• NO atravesable III → I: 0 / 200 curvas causales futuras cruzan de III a I (ΔU ≥ 0, ΔV ≥ 0).", TXT_CYAN, 15, True, False),
            ("• Agujero blanco IV: 50/100 salen a I y 50/100 a III; II atrapa 100/100 hacia UV = 1.", TXT_WHITE, 15, False, False),
            ("• Gusano Ellis-Bronnikov: 50/50 cruzan b < r₀ y 50/50 reflejan b > r₀ (residuo E ≤ 7.65×10⁻¹³), exigiendo ρ + p_r < 0.", TXT_GREEN, 15, False, False),
            ("---", BORDER_SLATE, 12, False, False),
            ("FALLO HONESTO G5 CONSERVADO:", TXT_RED, 15, True, False),
            ("En r = 2.001 M de Schwarzschild, Δt/Δτ = 56.53/33.70 = 1.677 (< 3 predicho; sube a 61.1 en 2.0001 M). Y en rayo nulo de Ellis Δτ = 0 (Δt = Δλ = 20).", TXT_MUTED, 14, False, False),
        ],
        aud,
        border_color=BORDER_GOLD,
    )

    draw_card(
        draw,
        (662, 104, 1258, 948),
        "B. Cuántica |TFD(β)>, GJW y CAJA-B (Schur)",
        [
            ("Espejo cuántico de la no-travesabilidad (Z[i] exacto en Lean 4):", TXT_CYAN, 16, True, False),
            ("• Estado |TFD(β)> globalmente puro (Tr ρ² = 1), reducido térmico mezclado (S(0) = ln 2) con (H_R - H_L)|TFD> = 0.", TXT_WHITE, 15, False, False),
            ("• No-Señalización exacta: 500 unitarias SU(2) (≤ 7.95×10⁻¹⁶) y 50 canales CPTP Kraus (≤ 1.26×10⁻¹⁵) en L no alteran ρ_R.", TXT_GREEN, 15, True, False),
            ("• CAJA-B (21 teoremas): cota de ficha N ≤ 2^k·M, biyección 0-ancilla F_{k,73,36} vs traza, Schur N-modos (err 3.7×10⁻¹⁵), Hayden-Preskill 1.969/2.000 bits en Δk = 3, y abstención prudente (+12 pérdida si se fuerza perfil local).", TXT_WHITE, 15, False, False),
            ("---", BORDER_SLATE, 12, False, False),
            ("FALLO HONESTO Q4 CONSERVADO:", TXT_RED, 15, True, False),
            ("Con acoplamiento bilateral GJW exp(i g Z_L Z_R) en g = π/4, |Δ<Y_R>| = 0.0: la señal real emerge en el eje ortogonal <X_R> = -sech(βΔ/2) (-1.000, -0.887, -0.648).", TXT_MUTED, 14, False, False),
        ],
        aud,
        border_color=BORDER_CYAN,
    )

    draw_card(
        draw,
        (1284, 104, 1880, 948),
        "C. Control Mecánico 3D Physika 0.2.0 (Jolt 5.7)",
        [
            ("Etiqueta estricta: banco newtoniano de cuerpos rígidos (NO resuelve Relatividad General ni cuántica).", TXT_AMBER, 15, True, False),
            ("---", BORDER_SLATE, 12, False, False),
            ("• P1 — Barrera cerrada (z = 0, 25 sondas v_z en [1, 10] m/s): 0 / 25 cruces tanto en substeps = 1 como en substeps = 16 (cero tunneling).", TXT_WHITE, 15, False, False),
            ("• P2 — Garganta toroidal abierta (24 bloques, r₀ = 1.50 m, sonda a_p = 0.20 m): 11 / 11 cruzan limpiamente a z = +5.0 m para impacto b ≤ 1.25 m; 0 / 7 cruzan en el borde [1.375, 2.125] m.", TXT_GREEN, 15, True, False),
            ("• P3 — Atlas bilateral de 73 pares contrarrotativos (+Ω(r) / -Ω(r), 241 cuadros): simetría |φ_R + φ_L| ≤ 3.55×10⁻¹⁵ rad y deriva FP32 ≤ 3.37×10⁻⁵ rad.", TXT_WHITE, 15, False, False),
            ("---", BORDER_SLATE, 12, False, False),
            ("Verifica que nuestro pipeline distingue geométricamente topología cerrada vs. abertura finita con conservación exacta de simetría.", TXT_MUTED, 14, False, False),
        ],
        aud,
        border_color=BORDER_GREEN,
    )


def render_chapter_6(canvas: Image.Image, draw: ImageDraw.ImageDraw, u: float, t_sec: float, assets: dict, aud: LayoutAuditor) -> None:
    draw_header_and_footer(
        draw,
        6,
        "Contraste Ciego contra Datos Públicos EHT 2017 M87* (45,623 Visibilidades Inter-Sitio)",
        t_sec,
        "Datos abiertos Stokes I HOPS netcal (doi:10.25739/g85n-f134, 8 tablas CSV, abril 2017). CAJA-C: SubringsEHT.lean (22 teoremas).",
    )
    # Panel grafico animado a la izquierda: x=40..1180, y=104..948
    gx0, gy0, gx1, gy1 = 40, 104, 1180, 948
    draw.rounded_rectangle([gx0, gy0, gx1, gy1], radius=10, fill=BG_CARD, outline=BORDER_RED, width=2)
    draw.text(
        (gx0 + 22, gy0 + 16),
        "Degradación Empírica Δχ²(η) al Inyectar Flujo Central de Garganta (R_in = 0.75 R₀)",
        fill=TXT_GOLD,
        font=get_font(20, bold=True),
    )
    draw.text(
        (gx0 + 22, gy0 + 46),
        "Anillo base ajustado (η = 0): diámetro 2R₀ = 42.59 µas, V₀ = 0.4164 Jy, primer nulo profundo en ρ ≈ 3.71 Gλ (mediana 0.053 Jy)",
        fill=TXT_MUTED,
        font=get_font(14),
    )

    # Area de ejes: px0=136..1136, py0=110..620 relativo a la pantalla -> y=200..660
    px0, py0, px1, py1 = gx0 + 96, gy0 + 104, gx1 - 44, gy0 + 530
    draw.rectangle([px0, py0, px1, py1], fill=(10, 14, 22), outline=(66, 82, 106), width=1)

    # Datos reales medidos en CAJA-C (eta vs Delta chi^2 %)
    etas = [0.00, 0.05, 0.10, 0.20, 0.35, 0.50]
    dchi_fixed = [0.0, 17.35, 65.81, 140.93, 347.79, 832.28]
    dchi_v0 = [0.0, 7.33, 35.52, 72.23, 346.74, 625.55]
    dchi_all = [0.0, 0.38, 1.19, 10.78, 67.44, 137.32]

    max_y = 420.0  # Mostramos 0..420% con claridad (0.50 se anota arriba)

    def to_xy(eta_v: float, pct_v: float) -> tuple[int, int]:
        xx = px0 + int((eta_v / 0.40) * (px1 - px0))
        yy = py1 - int(clamp(pct_v / max_y, 0.0, 1.0) * (py1 - py0))
        return xx, yy

    # Rejilla horizontal
    f_ax = get_font(13, mono=True)
    for y_tick in (0, 50, 100, 200, 300, 400):
        _, yy = to_xy(0.0, float(y_tick))
        draw.line([(px0, yy), (px1, yy)], fill=(28, 38, 54), width=1)
        lbl = f"+{y_tick}%"
        lw = int(draw.textlength(lbl, font=f_ax))
        draw.text((px0 - lw - 10, yy - 8), lbl, fill=TXT_MUTED, font=f_ax)

    # Umbral +10% chi^2 (linea verde limpia; texto integrado en la caja de leyenda para cero cruces)
    _, y_10 = to_xy(0.0, 10.0)
    draw.line([(px0, y_10), (px1, y_10)], fill=TXT_GREEN, width=1)

    # Rejilla vertical eta in [0.00..0.40]
    for e_tick in (0.00, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40):
        xx, _ = to_xy(e_tick, 0.0)
        draw.line([(xx, py0), (xx, py1)], fill=(24, 32, 46), width=1)
        elbl = f"{e_tick:.2f}"
        ew = int(draw.textlength(elbl, font=f_ax))
        draw.text((xx - ew // 2, py1 + 8), elbl, fill=TXT_MUTED, font=f_ax)
    draw.text((px0 + 330, py1 + 30), "Fracción de flujo central de garganta η = F_centro / F_anillo", fill=TXT_WHITE, font=get_font(14, bold=True))

    # Animacion progresiva de la curva hasta eta_anim
    eta_anim = 0.40 * clamp(u * 1.35, 0.05, 1.0)

    def plot_curve(xs: list[float], ys: list[float], col: tuple[int, int, int], width: int = 3) -> None:
        pts = []
        for i in range(len(xs) - 1):
            if xs[i] > eta_anim:
                break
            x_a, y_a = xs[i], ys[i]
            x_b, y_b = xs[i + 1], ys[i + 1]
            if x_b <= eta_anim:
                if x_a <= 0.40:
                    pts.append(to_xy(min(x_a, 0.40), y_a))
                if x_b <= 0.40:
                    pts.append(to_xy(x_b, y_b))
            else:
                f_seg = (eta_anim - x_a) / max(1e-9, x_b - x_a)
                y_m = y_a + f_seg * (y_b - y_a)
                pts.append(to_xy(x_a, y_a))
                pts.append(to_xy(min(eta_anim, 0.40), y_m))
        if len(pts) >= 2:
            draw.line(pts, fill=col, width=width)
        for xv, yv in zip(xs, ys):
            if xv <= min(eta_anim, 0.40):
                px, py = to_xy(xv, yv)
                draw.ellipse([px - 5, py - 5, px + 5, py + 5], fill=col, outline=TXT_WHITE, width=1)

    plot_curve(etas, dchi_all, TXT_CYAN, width=2)
    plot_curve(etas, dchi_v0, TXT_GOLD, width=3)
    plot_curve(etas, dchi_fixed, TXT_RED, width=3)

    # Leyenda limpia dentro del area superior izquierda del grafico
    lx, ly = px0 + 16, py0 + 14
    draw.rounded_rectangle([lx, ly, lx + 474, ly + 118], radius=6, fill=(14, 20, 31), outline=BORDER_SLATE, width=1)
    draw.text((lx + 12, ly + 8), "Rojo:  Anillo fijo (η=0.35 → +347.79 % | η=0.50 → +832.3 %)", fill=TXT_RED, font=get_font(13, bold=True))
    draw.text((lx + 12, ly + 34), "Oro:   V₀ reoptimizado (η=0.35 → +346.74 %)", fill=TXT_GOLD, font=get_font(13, bold=True))
    draw.text((lx + 12, ly + 60), "Cian:  V₀, R₀, σ_w reopt. (η=0.35 → +67.44 %*)", fill=TXT_CYAN, font=get_font(13, bold=True))
    draw.text((lx + 12, ly + 86), "Verde: Umbral Δχ² = +10 % → η_max = 0.0374 a 0.0583", fill=TXT_GREEN, font=get_font(13, bold=True))

    # Marcador destacado en eta = 0.35
    if eta_anim >= 0.35:
        p35x, p35y = to_xy(0.35, 347.79)
        draw.ellipse([p35x - 8, p35y - 8, p35x + 8, p35y + 8], outline=TXT_RED, width=2)
        draw.rounded_rectangle([p35x - 270, p35y - 44, p35x - 14, p35y - 8], radius=5, fill=(38, 16, 22), outline=BORDER_RED, width=1)
        draw.text((p35x - 260, p35y - 36), "REFUTADO: η = 0.35 → +347.8 % χ²", fill=TXT_RED, font=get_font(14, bold=True))

    # Miniaturas 3D a 17° abajo dentro del panel izquierdo (y = gy0+582 .. gy1-16)
    my = gy0 + 584
    im17_k = assets["plate_kerr_17"].resize((320, 220), Image.Resampling.LANCZOS)
    im17_t = assets["plate_teo_17"].resize((320, 220), Image.Resampling.LANCZOS)
    canvas.paste(im17_k, (gx0 + 24, my))
    canvas.paste(im17_t, (gx0 + 366, my))
    draw.rectangle([gx0 + 24, my, gx0 + 343, my + 219], outline=BORDER_GREEN, width=2)
    draw.rectangle([gx0 + 366, my, gx0 + 685, my + 219], outline=BORDER_RED, width=2)
    draw.rectangle([gx0 + 26, my + 2, gx0 + 341, my + 28], fill=(10, 14, 22))
    draw.text((gx0 + 34, my + 5), "Kerr 17° (nulo oscuro: compatible)", fill=TXT_GREEN, font=get_font(13, bold=True))
    draw.rectangle([gx0 + 368, my + 2, gx0 + 683, my + 28], fill=(10, 14, 22))
    draw.text((gx0 + 376, my + 5), "Teo η≥0.35 17° (rellena nulo: refutado)", fill=TXT_RED, font=get_font(13, bold=True))

    draw_card(
        draw,
        (gx0 + 704, my, gx1 - 18, my + 220),
        "Teoremas Lean CAJA-C",
        [
            ("• nulo_rompe_gemelos: V(e) - V(0) = e·(V_core - V_ring) > 0.", TXT_GREEN, 13, True, False),
            ("• flujo_total_gemelos: en ρ = 0 son indistinguibles.", TXT_WHITE, 13, False, False),
            ("• cierre_cancela_estaciones y bispectro_rompe_gemelos.", TXT_CYAN, 13, False, False),
        ],
        aud,
        border_color=BORDER_CYAN,
        pad=12,
    )

    # Tarjeta derecha: Lectura cientifica y advertencia metodologica honesta
    draw_card(
        draw,
        (1202, 104, 1880, 948),
        "Qué Prueban y Qué NO Prueban las 45,623 Visibilidades",
        [
            ("1. Resultado empírico directo (MEDIDO):", TXT_GOLD, 16, True, False),
            ("   En ρ ≈ 3.71 Gλ (3,716 mediciones), M87* cae a una mediana de 0.053 Jy (mínimo 0.0022 Jy) frente a 0.416 Jy del núcleo compacto.", TXT_WHITE, 15, False, False),
            ("2. Refutación del flujo central brillante:", TXT_RED, 16, True, False),
            ("   Una garganta abierta con emisión central no atenuada (η = 0.35) destruye ese nulo interferométrico (+347.79 % en χ² fijo; +1057.3 % en el control completo N = 51,119).", TXT_WHITE, 15, False, False),
            ("3. Advertencia metodológica obligatoria:", TXT_CYAN, 16, True, False),
            ("   • Nuestro ajuste base usa un anillo gaussiano simétrico solo sobre amplitudes y σ térmico, por lo que ya parte de √χ²_red = 4.328 (no modela el creciente Doppler m=1 ni ganancias sistemáticas).", TXT_MUTED, 15, False, False),
            ("   • Por tanto, η_max ≤ 0.037–0.058 es una cota DEPENDIENTE DEL MODELO SIMÉTRICO, no una cota astrofísica final.", TXT_GOLD, 15, True, False),
            ("4. Cómo atacar o refinar este resultado:", TXT_GREEN, 16, True, False),
            ("   Ajustar un m-ring asimétrico (m=1,2) + fases de cierre con eht-imaging / Comrade.jl sobre 2019-D01-01, o probar una garganta con redshift extremo ΔΦ << -1.", TXT_WHITE, 15, False, False),
        ],
        aud,
        border_color=BORDER_GOLD,
    )


def render_chapter_7(canvas: Image.Image, draw: ImageDraw.ImageDraw, u: float, t_sec: float, assets: dict, aud: LayoutAuditor) -> None:
    if u < 0.50:
        draw_header_and_footer(
            draw,
            7,
            "Índice Maestro de 742 Teoremas en Lean 4 (0 sorry) y Guía Abierta de Refutación",
            t_sec,
            "Compilación limpia verificada en directorios aislados (auditar_indice_maestro_lean.py): ALL_PASS = True.",
        )
        draw_card(
            draw,
            (40, 104, 1010, 948),
            "Ecosistema Formal Sincronizado — 742 Teoremas Verificados por Máquina",
            [
                ("Política estricta (ESTADO.md): no se suman lemas auxiliares al conteo principal.", TXT_GOLD, 15, True, False),
                ("---", BORDER_SLATE, 10, False, False),
                ("• Base canónica V.I.D.A. (conteo-lean.json, 492 públ. + 39 priv.):   531", TXT_WHITE, 15, True, True),
                ("• ReversibleAffineXor.lean (biyección 0-ancilla F_{73,36}, +68 aux):  35", TXT_CYAN, 15, False, True),
                ("• Universe2.lean (óptica relativista CIE/Doppler, Lean 4.37):        31", TXT_CYAN, 15, False, True),
                ("• antivida_hadamard_duality.lean (dualidad ortogonal Hadamard):      22", TXT_CYAN, 15, False, True),
                ("• WormholeBlackHole.lean (Kruskal, NEC, TFD/GJW, Kraus, +11 aux):    42", TXT_GREEN, 15, False, True),
                ("• KerrTeo.lean (CAJA-A Opus 5.5: Kerr, cónica racional, gemelos):    23", TXT_GREEN, 15, False, True),
                ("• HorizonSchurVida.lean (CAJA-B Opus 5.5: Schur N-modos, SafeRound): 21", TXT_GREEN, 15, False, True),
                ("• SubringsEHT.lean (CAJA-C Opus 5.5: subanillos, nulo, bispectro):   22", TXT_GREEN, 15, False, True),
                ("• Subrings3DKerrTeo.lean (Etapa 3D: PA2, encima/debajo, gradiente):  15", TXT_GOLD, 15, True, True),
                ("---", BORDER_SLATE, 10, False, False),
                ("TOTAL CERTIFICADO (#print axioms): 742 teoremas | 0 sorry | 0 axiomas propios", TXT_GOLD, 16, True, True),
                ("Axiomas únicos: {propext, Classical.choice, Quot.sound}. Sobres POSIX sellados SHA-256.", TXT_MUTED, 14, False, False),
            ],
            aud,
            border_color=BORDER_GOLD,
        )

        draw_card(
            draw,
            (1034, 104, 1880, 948),
            "Cómo Validar o Refutar Este Trabajo (3 Pruebas Directas)",
            [
                ("1. Ataque formal en Lean 4.36.0:", TXT_CYAN, 16, True, False),
                ("   Ejecutar auditar_indice_maestro_lean.py. Refuta si aparece un solo sorryAx, native_decide o si una definición entera no respeta la homogeneidad física de Bardeen (1973).", TXT_WHITE, 15, False, False),
                ("2. Ataque geométrico 3D (gargantas multipolares):", TXT_GOLD, 16, True, False),
                ("   En Teo de garganta esférica constante medimos q_pro < q_retro a 76°, opuesto a Kerr (q_pro > q_retro). Reto: construir r₀(θ) multipolar rotante y probar si alguna garganta exótica logra imitar a la vez silueta y gradiente 3D de subanillos.", TXT_WHITE, 15, False, False),
                ("3. Ataque observacional VLBI (EHT 2019-D01-01):", TXT_GREEN, 16, True, False),
                ("   Reemplazar el anillo simétrico por un m-ring asimétrico + fases de cierre sobre las 45,623 visibilidades. Si χ²_red ≈ 1 admite η > 0.10 en 3.71 Gλ, cae nuestra cota simétrica; si exige η < 0.03, endurece la refutación.", TXT_WHITE, 15, False, False),
                ("---", BORDER_SLATE, 10, False, False),
                ("Fallos propios publicados sin editar: G5, Q4, PA2 (-8.19 %), H1a/H3c/H3.", TXT_RED, 14, True, False),
            ],
            aud,
            border_color=BORDER_CYAN,
        )
    else:
        draw_header_and_footer(
            draw,
            7,
            "Créditos Científicos, Observatorios, Herramientas Abiertas y Agradecimientos",
            t_sec,
            "Obra independiente de divulgación y validación formal abierta (Made with AI). Estos créditos no implican respaldo.",
        )
        draw_card(
            draw,
            (40, 104, 1880, 522),
            "Reconocimiento a las Personas y Observatorios Detrás de M87*",
            [
                ("En primer lugar, gracias a la Dra. Katherine “Katie” Bouman y a la Colaboración Event Horizon Telescope (348 autoras y autores verificados en los seis artículos First M87 EHT Results de 2019: ApJL 875 L1–L6, doi:10.3847/2041-8213/ab0ec7, ab0c96; datos públicos 2019-D01-01, doi:10.25739/g85n-f134).", TXT_GOLD, 16, True, False),
                ("Observatorios del arreglo EHT 2017: ALMA · APEX · IRAM 30 m · James Clerk Maxwell Telescope · Gran Telescopio Milimétrico Alfonso Serrano (México) · Submillimeter Array · Submillimeter Telescope · South Pole Telescope.", TXT_WHITE, 15, False, False),
                ("Nota estricta: los datos del EHT son mediciones de radio a 1.3 mm. Los colores 590/532 nm son transporte óptico simulado con datos colorimétricos CIE 1931 2° (CC BY-SA 4.0, doi:10.25039/CIE.DS.xvudnb9b). Película independiente; ningún crédito implica respaldo.", TXT_MUTED, 15, False, False),
            ],
            aud,
            border_color=BORDER_GOLD,
        )

        draw_card(
            draw,
            (40, 540, 1880, 948),
            "Física, Software Abierto, Música de Dominio Público y Coordinación",
            [
                ("• Física de referencia: A. Einstein, K. Schwarzschild, M. Kruskal, G. Szekeres, R. Kerr, J. Bardeen, H. Ellis, K. Bronnikov, M. Morris, K. Thorne, E. Teo, J. Maldacena, L. Susskind, P. Gao, D. Jafferis, A. Wall, D. Page, P. Hayden, J. Preskill, S. Gralla, D. Holz, R. Wald, M. Johnson.", TXT_WHITE, 15, False, False),
                ("• Simulación y verificación: gracias a Ravi Parikh y Voyager (Physika 0.2.0), Jorrit Rouwe (Jolt Physics 5.7.0), Andrew Chael (eht-imaging), la comunidad de Lean 4 (4.36.0 / 4.37.0-rc1 y Mathlib), LLVM/Clang C++17, Python, NumPy, SciPy, Pillow, FFmpeg y x264.", TXT_CYAN, 15, False, False),
                ("• Música: Erik Satie — Gymnopédie No. 1 (1888, dominio público; transcripción de Evin Robertson en Mutopia Project, pista local U2-Satie.flac).", TXT_WHITE, 15, False, False),
                ("• Made with AI: asistido por Claude Opus 5.5 (3 cajas ciegas bajo Protocolo Fé), OpenAI Codex y Google Antigravity / Gemini.", TXT_MUTED, 15, False, False),
                ("• Pregunta, pintura del segundo perfil, protocolo Fé y coordinación al final: Miguel (@VectorMetanoia).", TXT_GOLD, 17, True, False),
            ],
            aud,
            border_color=BORDER_CYAN,
        )


SRT_ENTRIES = [
    (0.4, 5.5, "Dra. Katie Bouman y colaboración EHT: gracias por abrir los datos de M87*.\n¿Puede un agujero negro rotante parecerse a un agujero de gusano atravesable?"),
    (5.6, 10.8, "Los datos del EHT son radio a 1.3 mm; aquí simulamos luz óptica de 590 y 532 nm\n(CIE 1931) y auditamos cada ecuación con 742 teoremas en Lean 4."),
    (11.2, 19.5, "Al orbitar en 3D de 17° a 80° (a/M = 0.94), un Kerr y un gusano de Teo calibrado\npueden compartir la misma silueta exterior: son Gemelos topológicos."),
    (19.6, 27.8, "En CAJA-A (Claude Opus 5.5) se demostró con la cónica t² - ts + s² = 3 que\nningún clasificador recupera la topología usando solo ancho D y centroide δx."),
    (28.2, 36.5, "Volamos ahora en 3D a través de la garganta rotante de Teo: de ℓ = +20 M\nhacia el anillo ℓ = 0 usando una tétrada ZAMO exacta (|H| = 5.55×10⁻¹⁷)."),
    (36.6, 43.0, "Al cruzar ℓ = 0 emergemos en el segundo espacio asintótico (ℓ negativo)\ny giramos 180° para ver el disco verde contrarrotativo y el portal."),
    (43.1, 48.8, "Lean 4 demuestra el precio clásico: abrir la garganta (b'(r₀) menor que 1)\nobliga a violar la Condición de Energía Nula (ρ + p_r menor que 0)."),
    (49.2, 57.0, "Post-mortem del fallo sellado PA2 (-8.19 %): en Kerr a/M = 0.94 la cuerda ecuatorial\ncae a 9.54 M, pero el diámetro vertical máximo a 90° vale exactamente 6√3 M."),
    (57.1, 64.8, "Fuera del ecuador, los subanillos transmitidos convergen a e^(-γ) por encima,\ny el gradiente prógrado-retrógrado invierte su signo entre Kerr y Teo."),
    (65.2, 72.0, "En Kruskal, 0 de 200 curvas causales cruzan III → I. En cuántica TFD,\n500 unitarias SU(2) y 50 canales Kraus confirman No-Señalización exacta."),
    (72.1, 78.8, "Con acoplamiento GJW la señal emerge en X_R (fallo honesto Q4 en Y_R),\ny Physika 0.2.0 valida el control mecánico newtoniano de garganta 3D."),
    (79.2, 87.2, "Contraste contra 45,623 visibilidades públicas del EHT 2017 M87*:\nel nulo observado en 3.71 Gλ (0.053 Jy) refuta una garganta central brillante."),
    (87.3, 94.8, "Un flujo central η = 0.35 empeora χ² en +347.8 %. En el modelo simétrico,\nΔχ² ≤ +10 % acota η_max ≤ 0.037–0.058 (cota dependiente del modelo)."),
    (95.2, 104.3, "Índice Maestro Lean 4: 742 teoremas verificados (0 sorry) y sobres SHA-256.\nPublicamos tres vías directas para validar o refutar cada resultado."),
    (104.6, 113.5, "Gracias a Katie Bouman, EHT, CIE, Ravi Parikh (Physika), Erik Satie (1888)\ny Lean 4. Obra independiente (Made with AI). Coordinación: Miguel."),
]


def fmt_srt_time(sec: float) -> str:
    ms_total = int(round(sec * 1000))
    hh = ms_total // 3600000
    rem = ms_total % 3600000
    mm = rem // 60000
    rem %= 60000
    ss = rem // 1000
    ms = rem % 1000
    return f"{hh:02d}:{mm:02d}:{ss:02d},{ms:03d}"


def write_srt_file() -> None:
    blocks = []
    for idx, (t0, t1, text) in enumerate(SRT_ENTRIES, start=1):
        blocks.append(f"{idx}\n{fmt_srt_time(t0)} --> {fmt_srt_time(t1)}\n{text}\n")
    OUT_SRT.write_text("\n".join(blocks), encoding="utf-8")


def main() -> None:
    assert DLL_PATH.is_file(), f"No existe {DLL_PATH}"
    assert AUDIO_FLAC.is_file(), f"No existe {AUDIO_FLAC}"
    assert FFMPEG_EXE.is_file(), f"No existe {FFMPEG_EXE}"

    write_srt_file()
    print(f"SRT escrito en: {OUT_SRT}", flush=True)

    lib = ctypes.CDLL(str(DLL_PATH))
    lib.render_frame_v2.argtypes = [ctypes.POINTER(RenderParamsV2), ctypes.POINTER(ctypes.c_uint8), ctypes.c_int]
    lib.render_frame_v2.restype = ctypes.c_int
    lib.verify_zamo_throat_3d.argtypes = [ctypes.POINTER(ctypes.c_double)]
    lib.verify_zamo_throat_3d.restype = ctypes.c_int

    zm = (ctypes.c_double * 3)()
    assert lib.verify_zamo_throat_3d(zm) == 0
    zamo_check = {
        "H_err_t0": float(zm[0]),
        "H_err_max": float(zm[1]),
        "ell_end": float(zm[2]),
    }
    assert zamo_check["H_err_t0"] < 1e-14 and zamo_check["H_err_max"] < 1e-9

    assets = prepare_raytracer_assets(lib)
    auditor = LayoutAuditor()

    ffmpeg_cmd = [
        str(FFMPEG_EXE),
        "-y",
        "-loglevel",
        "error",
        "-nostats",
        "-f",
        "rawvideo",
        "-vcodec",
        "rawvideo",
        "-pix_fmt",
        "rgb24",
        "-s",
        f"{W}x{H}",
        "-r",
        str(FPS),
        "-i",
        "-",
        "-i",
        str(AUDIO_FLAC),
        "-vf",
        "scale=in_range=pc:out_range=tv:out_color_matrix=bt709",
        "-af",
        "afade=t=in:st=0:d=2.2,afade=t=out:st=110.2:d=3.8",
        "-c:v",
        "libx264",
        "-preset",
        "medium",
        "-crf",
        "20",
        "-pix_fmt",
        "yuv420p",
        "-colorspace",
        "bt709",
        "-color_primaries",
        "bt709",
        "-color_trc",
        "bt709",
        "-x264-params",
        "colorprim=bt709:transfer=bt709:colormatrix=bt709",
        "-c:a",
        "aac",
        "-b:a",
        "192k",
        "-ar",
        "48000",
        "-movflags",
        "+faststart",
        "-t",
        f"{DURATION_S:.3f}",
        str(OUT_MP4),
    ]

    print(f"Codificando {TOTAL_FRAMES} cuadros 1080p24 por tuberia directa hacia FFmpeg...", flush=True)
    t_enc0 = time.perf_counter()
    ff_log_path = HERE / "_ffmpeg_stderr.log"
    ff_log_file = ff_log_path.open("wb")
    proc = subprocess.Popen(ffmpeg_cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=ff_log_file)
    assert proc.stdin is not None

    chapters = [
        (0.0, 11.0, render_chapter_1),
        (11.0, 28.0, render_chapter_2),
        (28.0, 49.0, render_chapter_3),
        (49.0, 65.0, render_chapter_4),
        (65.0, 79.0, render_chapter_5),
        (79.0, 95.0, render_chapter_6),
        (95.0, 114.0, render_chapter_7),
    ]

    try:
        for f_idx in range(TOTAL_FRAMES):
            t_sec = f_idx / float(FPS)
            canvas = Image.new("RGB", (W, H), BG_DARK)
            draw = ImageDraw.Draw(canvas)

            for c0, c1, fn in chapters:
                if t_sec < c1 or c1 >= DURATION_S:
                    u = clamp((t_sec - c0) / max(1e-6, c1 - c0))
                    fn(canvas, draw, u, t_sec, assets, auditor)
                    break

            arr = np.asarray(canvas, dtype=np.uint8)
            # Fundido suave de entrada (0..1.4s) y de salida (110.8..114.0s)
            if t_sec < 1.4:
                gain = smooth01(t_sec / 1.4)
                arr = (arr.astype(np.float32) * gain).astype(np.uint8)
            elif t_sec > 110.8:
                gain = smooth01((DURATION_S - t_sec) / 3.2)
                arr = (arr.astype(np.float32) * gain).astype(np.uint8)

            proc.stdin.write(arr.tobytes())
            if (f_idx + 1) % 480 == 0 or f_idx + 1 == TOTAL_FRAMES:
                print(f"  Cuadro {f_idx + 1}/{TOTAL_FRAMES} ({100.0*(f_idx+1)/TOTAL_FRAMES:.1f}%)...", flush=True)
    finally:
        proc.stdin.close()
        rc = proc.wait()
        ff_log_file.close()

    if rc != 0:
        err_txt = ff_log_path.read_text(encoding="utf-8", errors="replace")
        raise RuntimeError(f"FFmpeg fallo ({rc}):\n{err_txt[-3000:]}")
    if ff_log_path.is_file():
        ff_log_path.unlink()

    enc_s = time.perf_counter() - t_enc0
    mp4_bytes = OUT_MP4.stat().st_size
    mp4_mb = mp4_bytes / (1024.0 * 1024.0)
    assert auditor.max_overflow_px == 0, f"Se detecto desborde de texto: {auditor.max_overflow_px} px"
    assert mp4_mb < 50.0, f"El archivo MP4 excede 50 MB: {mp4_mb:.2f} MB"

    audit = {
        "mp4_path": str(OUT_MP4),
        "srt_path": str(OUT_SRT),
        "resolution": f"{W}x{H}",
        "fps": FPS,
        "duration_s": DURATION_S,
        "total_frames": TOTAL_FRAMES,
        "size_bytes": mp4_bytes,
        "size_mb": round(mp4_mb, 3),
        "under_50mb_x_limit": mp4_mb < 50.0,
        "max_text_overflow_px": auditor.max_overflow_px,
        "auto_shrink_adjustments": auditor.auto_shrinks,
        "zamo_throat_check": zamo_check,
        "native_raytraced_3d_frames": assets["native_raytraced_frames"] + 4,
        "interpolated_or_blended_3d_frames": 0,
        "raytrace_total_seconds": round(assets["raytrace_seconds"], 2),
        "encode_pipe_total_seconds": round(enc_s, 2),
        "srt_entries_count": len(SRT_ENTRIES),
    }
    OUT_AUDIT.write_text(json.dumps(audit, indent=2, ensure_ascii=False), encoding="utf-8")
    print("PELICULA 3D COMPLETADA:", json.dumps(audit, indent=2, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
