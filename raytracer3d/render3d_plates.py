"""Audita físicamente raytracer3d_wormhole.dll (PR3D) y renderiza láminas 3D multi-ángulo y de origen."""
from __future__ import annotations

import ctypes
import json
import math
import os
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


DLL_PATH = _find_shared_lib("raytracer3d_wormhole")


class RenderParams(ctypes.Structure):
    _fields_ = [
        ("width", ctypes.c_int),
        ("height", ctypes.c_int),
        ("mode", ctypes.c_int),
        ("color_mode", ctypes.c_int),
        ("cam_r", ctypes.c_double),
        ("cam_inc", ctypes.c_double),
        ("cam_az", ctypes.c_double),
        ("fov_y", ctypes.c_double),
        ("spin_a", ctypes.c_double),
        ("r0_throat", ctypes.c_double),
        ("q_other", ctypes.c_double),
        ("dPhi", ctypes.c_double),
        ("time_s", ctypes.c_double),
    ]


def load_font(sz: int, bold: bool = False):
    for p in [
        r"C:\Windows\Fonts\segoeuib.ttf" if bold else r"C:\Windows\Fonts\segoeui.ttf",
        r"C:\Windows\Fonts\arialbd.ttf" if bold else r"C:\Windows\Fonts\arial.ttf",
    ]:
        if Path(p).is_file():
            return ImageFont.truetype(p, size=sz)
    return ImageFont.load_default()


def render_image(lib, w: int, h: int, **kw) -> Image.Image:
    p = RenderParams(
        width=w,
        height=h,
        mode=kw.get("mode", 0),
        color_mode=kw.get("color_mode", 0),
        cam_r=kw.get("cam_r", 30.0),
        cam_inc=math.radians(kw.get("inc_deg", 74.0)),
        cam_az=math.radians(kw.get("az_deg", 18.0)),
        fov_y=math.radians(kw.get("fov_deg", 44.0)),
        spin_a=kw.get("spin_a", 0.94),
        r0_throat=kw.get("r0_throat", 3.0 * math.sqrt(3.0)),
        q_other=kw.get("q_other", 1.0),
        dPhi=kw.get("dPhi", 0.05),
        time_s=kw.get("time_s", 1.25),
    )
    buf = np.zeros((h, w, 3), dtype=np.uint8)
    rc = lib.render_frame(ctypes.byref(p), buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), 2)
    assert rc == 0
    return Image.fromarray(buf, "RGB")


def main() -> None:
    lib = ctypes.CDLL(str(DLL_PATH))
    lib.render_frame.argtypes = [ctypes.POINTER(RenderParams), ctypes.POINTER(ctypes.c_uint8), ctypes.c_int]
    lib.render_frame.restype = ctypes.c_int
    lib.verify_physics_3d.argtypes = [ctypes.POINTER(ctypes.c_double)]
    lib.verify_physics_3d.restype = ctypes.c_int

    metrics = (ctypes.c_double * 5)()
    assert lib.verify_physics_3d(metrics) == 0
    max_h_kerr, max_h_worm, b_crit_meas, b_crit_err, ws_ell_end = [float(metrics[i]) for i in range(5)]

    t0 = time.perf_counter()
    # Lámina 1: Comparativa 3D Principal (Kerr a=0.94 vs Gusano Atravesable Teo/Ellis r0=3√3M vs Mapa de Origen/Subanillos)
    W_TILE, H_TILE = 560, 420
    im_kerr = render_image(lib, W_TILE, H_TILE, mode=0, color_mode=0, inc_deg=76.0, spin_a=0.94)
    im_worm = render_image(lib, W_TILE, H_TILE, mode=1, color_mode=0, inc_deg=76.0, spin_a=0.94, q_other=1.0)
    im_map_bh = render_image(lib, W_TILE, H_TILE, mode=0, color_mode=1, inc_deg=76.0, spin_a=0.94)
    im_map_wh = render_image(lib, W_TILE, H_TILE, mode=1, color_mode=1, inc_deg=76.0, spin_a=0.94, q_other=1.0)

    plate1 = Image.new("RGB", (W_TILE * 2 + 48, H_TILE * 2 + 170), (11, 15, 21))
    d1 = ImageDraw.Draw(plate1)
    ft = load_font(22, bold=True)
    fs = load_font(16)
    fb = load_font(18, bold=True)

    d1.text((20, 14), "Trazado de Rayos 3D Relativista (C++ RK4 + CIE 1931 590/532 nm, inclinacion 76°, spin a/M = 0.94)",
            fill=(235, 240, 246), font=ft)
    d1.text((20, 48), f"Verificacion PR3D: |H_Kerr| <= {max_h_kerr:.2e}  |H_Wormhole| <= {max_h_worm:.2e}  b_crit(a=0) = {b_crit_meas:.6f} M (err {b_crit_err:.2e} M)",
            fill=(155, 168, 182), font=fs)

    tiles = [
        (16, 86, im_kerr, "A. Agujero Negro Kerr 3D (CIE 1931, 590 nm)", "Sombra interior oscura (0% cruce III->I), asimetria Doppler"),
        (32 + W_TILE, 86, im_worm, "B. Gusano Atravesable 3D (r0 = 3√3 M, 590 + 532 nm)", "Mismo borde exterior, pero luz verde del otro lado (ℓ<0) cruza b < r0"),
        (16, 128 + H_TILE, im_map_bh, "C. Mapa de Subanillos en Kerr (dorado n=0 | cian n>=1)", "Escalera exterior de subanillos e^(-π), centro atrapado en r+"),
        (32 + W_TILE, 128 + H_TILE, im_map_wh, "D. Mapa de Origen Bilateral (verde = otro universo ℓ<0)", "Doble escalera e^(-π) y disco contrarrotativo visto por la garganta"),
    ]
    for x, y, sub_im, t_main, t_sub in tiles:
        plate1.paste(sub_im, (x, y))
        d1.rectangle([x, y, x + W_TILE - 1, y + H_TILE - 1], outline=(72, 82, 96), width=2)
        d1.rectangle([x + 6, y + 6, x + W_TILE - 6, y + 54], fill=(11, 15, 21))
        d1.text((x + 14, y + 9), t_main, fill=(242, 204, 96), font=fb)
        d1.text((x + 14, y + 31), t_sub, fill=(195, 205, 216), font=load_font(14))

    p1_path = HERE / "lamina_3d_comparativa.png"
    plate1.save(p1_path, "PNG")

    # Lámina 2: Barrido 3D de ángulos de cámara (inclinación 17° tipo M87*, 55°, 84° casi de canto) en modo Split 50/50
    WT2, HT2 = 420, 340
    angles = [
        (17.0, "Inclinacion 17° (geometria tipo M87*)"),
        (55.0, "Inclinacion 55° (vista oblicua 3D)"),
        (84.0, "Inclinacion 84° (casi de canto, lente fuerte)"),
    ]
    plate2 = Image.new("RGB", (WT2 * 3 + 64, HT2 + 115), (11, 15, 21))
    d2 = ImageDraw.Draw(plate2)
    d2.text((20, 14), " Orbita de Camara 3D — Comparacion Dividida 50/50 (Izq: Agujero Negro Kerr | Der: Gusano Dos Lados)",
            fill=(235, 240, 246), font=load_font(23, bold=True))
    d2.text((20, 46), "A 17° (como M87*) la garganta rellena la depresion central que el EHT observa oscura; a 84° emerge el arcoiris Doppler bilateral.",
            fill=(155, 168, 182), font=load_font(16))

    for idx, (inc, lbl) in enumerate(angles):
        x = 16 + idx * (WT2 + 16)
        y = 82
        sub = render_image(lib, WT2, HT2, mode=2, color_mode=0, inc_deg=inc, spin_a=0.94, q_other=1.0)
        plate2.paste(sub, (x, y))
        d2.rectangle([x, y, x + WT2 - 1, y + HT2 - 1], outline=(72, 82, 96), width=2)
        d2.rectangle([x + 6, y + 6, x + WT2 - 6, y + 34], fill=(11, 15, 21))
        d2.text((x + 12, y + 9), lbl, fill=(121, 192, 255), font=load_font(16, bold=True))

    p2_path = HERE / "galeria_3d_angulos.png"
    plate2.save(p2_path, "PNG")
    elapsed = time.perf_counter() - t0

    html_path = HERE / "Observatorio-3D-Wormhole-BH.html"
    html_txt = html_path.read_text(encoding="utf-8") if html_path.is_file() else ""
    has_external_cdn = any(s in html_txt.lower() for s in ("http://", "https://", "cdn.", "unpkg.", "jsdelivr"))

    audit = {
        "dll_compiled": DLL_PATH.is_file(),
        "max_hamiltonian_err_kerr_3d": max_h_kerr,
        "max_hamiltonian_err_wormhole_3d": max_h_worm,
        "b_crit_a0_measured_3d": b_crit_meas,
        "b_crit_a0_exact": 3.0 * math.sqrt(3.0),
        "b_crit_a0_abs_err": b_crit_err,
        "wormhole_test_ray_crossed_to_ell": ws_ell_end,
        "render_seconds": round(elapsed, 3),
        "plates": [str(p1_path), str(p2_path)],
        "html_exists": html_path.is_file(),
        "html_zero_external_urls": (html_path.is_file() and not has_external_cdn),
        "PR3D_pass": (
            DLL_PATH.is_file()
            and max(max_h_kerr, max_h_worm) < 1e-7
            and b_crit_err < 0.02
            and ws_ell_end < 0.0
            and html_path.is_file()
            and not has_external_cdn
        ),
    }
    (ROOT / "evidencia" / "audit_render3d.json").write_text(json.dumps(audit, indent=2), encoding="utf-8")
    print(json.dumps(audit, indent=2))


if __name__ == "__main__":
    main()
