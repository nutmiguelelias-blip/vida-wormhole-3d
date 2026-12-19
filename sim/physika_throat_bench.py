"""Análogo mecánico newtoniano con Physika 0.2.0 (Jolt 5.7.0).

ADVERTENCIA CIENTÍFICA EXPLÍCITA:
Physika es un motor clásico de cuerpos rígidos y contactos (Jolt 5.7.0).
NO resuelve las ecuaciones de Einstein, horizontes de eventos, curvatura espacial
ni entrelazamiento cuántico. Este banco evalúa las predicciones selladas P1..P3:
- P1: Barrera estática impenetrable en z=0 (25 esferas desde z=-3 m, vz in [1, 10] m/s).
- P2: Garganta abierta de radio r0=1.50 m (anillo de 24 bloques en z=0, barrido b in [0, 2.5] m).
- P3: Atlas bilateral contrarrotativo (73 pares, +Ω(r) en R y -Ω(r) en L, 241 cuadros, substeps 1 y 16).

Nota de disco: los paquetes .vsim temporales se crean en un directorio temporal y se
limpian tras extraer las trayectorias y su huella SHA-256 para respetar el margen de disco en D:.

Uso:
  "D:\\vf-m87-cine-20261216\\repro-env\\Scripts\\python.exe" -B sim/physika_throat_bench.py
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

PHYSIKA_DEPS = Path(r"D:\vf-m87-cine-20261216\deps")
if PHYSIKA_DEPS.is_dir():
    sys.path.insert(0, str(PHYSIKA_DEPS))

import physika as pk  # noqa: E402

if os.name == "nt":
    try:
        import psutil
        psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
    except ImportError:
        pass
    _popen = subprocess.Popen

    def _silent(*a, **kw):
        kw["creationflags"] = kw.get("creationflags", 0) | subprocess.CREATE_NO_WINDOW
        return _popen(*a, **kw)

    subprocess.Popen = _silent

ROOT = Path(__file__).resolve().parent.parent
EVID = ROOT / "evidencia"
EVID.mkdir(parents=True, exist_ok=True)


def run_p1_barrier(tmp_dir: Path, substeps: int) -> dict:
    """25 esferas lanzadas contra una pared estática en z=0 (sin tunneling)."""
    vz_list = np.linspace(1.0, 10.0, 25)
    mat_wall = pk.Material(friction=0.0, restitution=0.8, linear_damping=0.0, angular_damping=0.0)
    mat_ball = pk.Material(friction=0.0, restitution=0.8, linear_damping=0.0, angular_damping=0.0)
    scene = pk.Scene(fps=24, gravity=(0.0, 0.0, 0.0), substeps=substeps, iterations=10)
    # Pared estática en z = 0 (espesor 0.40 m -> cara frontal en z = -0.20 m)
    scene.box("WALL", (80.0, 8.0, 0.40), mass=1.0, static=True, position=(0.0, 0.0, 0.0), material=mat_wall)
    x_positions = (np.arange(25) - 12.0) * 2.0
    for i, (xp, vz) in enumerate(zip(x_positions, vz_list)):
        scene.sphere(
            f"P{i:02d}",
            0.20,
            mass=1.0,
            position=(float(xp), 0.0, -3.0),
            velocity=(0.0, 0.0, float(vz)),
            material=mat_ball,
        )
    vsim = tmp_dir / f"p1_barrier_s{substeps}.vsim"
    n_frames = 97  # 4.0 s: incluso vz=1 m/s alcanza z=0 en 2.6 s
    take = scene.bake(vsim, frames=n_frames, threads=1)
    start = take.poses(0)
    ball_ids = sorted([k for k in start if start[k][0][2] < -1.0], key=lambda u: start[u][0][0])
    assert len(ball_ids) == 25
    max_z = np.full(25, -1e9)
    end_z = np.zeros(25)
    for f in range(n_frames):
        st = take.poses(f)
        for i, bid in enumerate(ball_ids):
            z = float(st[bid][0][2])
            if z > max_z[i]:
                max_z[i] = z
            if f == n_frames - 1:
                end_z[i] = z
    crossed = int(np.sum(max_z > 0.0))
    return {
        "substeps": substeps,
        "frames": n_frames,
        "total_probes": 25,
        "crossed_z_gt_0": crossed,
        "max_z_overall": float(max_z.max()),
        "vz": vz_list.tolist(),
        "max_z": max_z.tolist(),
        "end_z": end_z.tolist(),
    }


def run_p2_throat(tmp_dir: Path, substeps: int = 8) -> dict:
    """Anillo de 24 bloques en z=0 dejando abertura de radio interior r0=1.50 m.
    Cada esfera se evalúa en su propia cámara (o separada en x cada 8 m con su propio anillo)
    para evitar colisiones entre esferas.
    """
    r0 = 1.50
    a_p = 0.20
    vz = 4.0
    b_list = np.linspace(0.0, 2.5, 21)
    n_seg = 24
    thickness_rad = 0.60
    wall_z = 0.40
    # Cada bloque centrado en radio R_mid = r0 + thickness_rad/2 con ancho tangencial ajustado
    r_mid = r0 + thickness_rad / 2.0
    seg_len = 2.0 * r_mid * math.tan(math.pi / n_seg) + 0.04

    mat = pk.Material(friction=0.0, restitution=0.7, linear_damping=0.0, angular_damping=0.0)
    scene = pk.Scene(fps=24, gravity=(0.0, 0.0, 0.0), substeps=substeps, iterations=10)

    probe_offsets = (np.arange(len(b_list)) - 10.0) * 8.0
    for idx, (ox, bv) in enumerate(zip(probe_offsets, b_list)):
        for k in range(n_seg):
            ang = 2.0 * math.pi * k / n_seg
            cx = float(ox) + r_mid * math.cos(ang)
            cy = r_mid * math.sin(ang)
            # Cuaternión de rotación alrededor de Z por ang: (0, 0, sin(ang/2), cos(ang/2))
            qz = math.sin(0.5 * ang)
            qw = math.cos(0.5 * ang)
            scene.box(
                f"R{idx:02d}_{k:02d}",
                (thickness_rad, seg_len, wall_z),
                mass=1.0,
                static=True,
                position=(cx, cy, 0.0),
                orient=(0.0, 0.0, qz, qw),
                material=mat,
            )
        scene.sphere(
            f"B{idx:02d}",
            a_p,
            mass=1.0,
            position=(float(ox) + float(bv), 0.0, -3.0),
            velocity=(0.0, 0.0, vz),
            material=mat,
        )

    vsim = tmp_dir / f"p2_throat_s{substeps}.vsim"
    n_frames = 49  # 2.0 s -> una esfera libre a 4 m/s llega a z = +5.0 m
    take = scene.bake(vsim, frames=n_frames, threads=1)
    start = take.poses(0)
    ball_ids = sorted([k for k in start if start[k][0][2] < -1.0], key=lambda u: start[u][0][0])
    assert len(ball_ids) == len(b_list)

    end_pos = np.zeros((len(b_list), 3))
    max_z = np.full(len(b_list), -1e9)
    for f in range(n_frames):
        st = take.poses(f)
        for i, bid in enumerate(ball_ids):
            pos = st[bid][0]
            if pos[2] > max_z[i]:
                max_z[i] = float(pos[2])
            if f == n_frames - 1:
                end_pos[i] = pos

    rows = []
    inner_ok = True
    rim_ok = True
    for i, (ox, bv) in enumerate(zip(probe_offsets, b_list)):
        crossed = bool(end_pos[i, 2] > 1.0)
        b_val = float(bv)
        if b_val <= 1.20 and not crossed:
            inner_ok = False
        if 1.40 <= b_val <= 2.20 and crossed:
            rim_ok = False
        rows.append({
            "b_m": b_val,
            "b_over_r0": b_val / r0,
            "crossed_z_gt_1": crossed,
            "max_z_m": float(max_z[i]),
            "end_z_m": float(end_pos[i, 2]),
            "end_x_rel_m": float(end_pos[i, 0] - ox),
        })

    return {
        "substeps": substeps,
        "r0_m": r0,
        "probe_radius_m": a_p,
        "geom_clearance_m": r0 - a_p,
        "rows": rows,
        "inner_b_le_120_all_crossed": inner_ok,
        "rim_140_220_none_crossed": rim_ok,
        "pass": inner_ok and rim_ok,
    }


def run_p3_bilateral_rotors(tmp_dir: Path, substeps: int) -> dict:
    """73 pares de esferas contrarrotativas (+Ω(r) en R, -Ω(r) en L) por 241 cuadros (10 s)."""
    radius = np.linspace(6.0, 24.0, 73)
    omega = 20.0 / (radius ** 1.5)
    n_frames = 241
    mat = pk.Material(friction=0.0, restitution=0.0, angular_damping=0.0, linear_damping=0.0)
    scene = pk.Scene(fps=24, gravity=(0.0, 0.0, 0.0), substeps=substeps, iterations=10)
    for i, w in enumerate(omega):
        x = float(i) * 2.0
        # Hoja R (+Ω) en z = +1, Hoja L (-Ω) en z = -1
        scene.sphere(
            f"R{i:03d}", 0.45, mass=1.0, position=(x, 0.0, 1.0),
            orient=(0.0, 0.0, 0.0, 1.0), angular_velocity=(0.0, 0.0, float(w)), material=mat,
        )
        scene.sphere(
            f"L{i:03d}", 0.45, mass=1.0, position=(x, 0.0, -1.0),
            orient=(0.0, 0.0, 0.0, 1.0), angular_velocity=(0.0, 0.0, float(-w)), material=mat,
        )
    vsim = tmp_dir / f"p3_rotors_s{substeps}.vsim"
    take = scene.bake(vsim, frames=n_frames, threads=1)
    start = take.poses(0)
    ids_R = sorted([k for k in start if start[k][0][2] > 0], key=lambda u: start[u][0][0])
    ids_L = sorted([k for k in start if start[k][0][2] < 0], key=lambda u: start[u][0][0])
    assert len(ids_R) == 73 and len(ids_L) == 73

    def extract_phi(ids: list[str]) -> tuple[np.ndarray, float]:
        rot = np.empty((n_frames, 73, 4))
        for f in range(n_frames):
            st = take.poses(f)
            rot[f] = [st[uid][1] for uid in ids]
        norm = np.linalg.norm(rot, axis=-1)
        x, y, z, w = (rot / norm[:, :, None]).transpose(2, 0, 1)
        phi = np.unwrap(np.arctan2(2 * (x * y + w * z), 1 - 2 * (y * y + z * z)), axis=0)
        return phi, float(np.max(np.abs(norm - 1.0)))

    phi_R, norm_err_R = extract_phi(ids_R)
    phi_L, norm_err_L = extract_phi(ids_L)
    t_arr = np.arange(n_frames)[:, None] / 24.0
    exact_R = t_arr * omega[None, :]
    err_R = float(np.max(np.abs(phi_R - exact_R)))
    err_L = float(np.max(np.abs(phi_L + exact_R)))
    asym = float(np.max(np.abs(phi_R + phi_L)))
    digest = hashlib.sha256((phi_R.astype("<f8").tobytes() + phi_L.astype("<f8").tobytes())).hexdigest()
    return {
        "substeps": substeps,
        "pairs": 73,
        "frames": n_frames,
        "max_err_R_rad": err_R,
        "max_err_L_rad": err_L,
        "max_asymmetry_R_plus_L_rad": asym,
        "max_quat_norm_err": max(norm_err_R, norm_err_L),
        "sha256_phases": digest,
        "pass": (asym < 1e-4 and err_R < 1e-4 and err_L < 1e-4),
    }


def main() -> None:
    tmp_root = Path(tempfile.mkdtemp(prefix="physika_wh_", dir=str(ROOT)))
    try:
        p1_s1 = run_p1_barrier(tmp_root, substeps=1)
        p1_s16 = run_p1_barrier(tmp_root, substeps=16)
        p2 = run_p2_throat(tmp_root, substeps=8)
        p3_s1 = run_p3_bilateral_rotors(tmp_root, substeps=1)
        p3_s16 = run_p3_bilateral_rotors(tmp_root, substeps=16)
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)

    out = {
        "engine": "physika 0.2.0 (Jolt 5.7.0, motor clásico de cuerpos rígidos)",
        "disclaimer": "Análogo mecánico newtoniano; NO resuelve Relatividad General ni cuántica.",
        "vsim_cleanup": "Paquetes temporales .vsim eliminados tras extraer trayectorias y SHA-256 (guardia de disco D:).",
        "P1_barrier": {
            "substeps_1": p1_s1,
            "substeps_16": p1_s16,
            "pass": (p1_s1["crossed_z_gt_0"] == 0 and p1_s16["crossed_z_gt_0"] == 0),
        },
        "P2_throat": p2,
        "P3_bilateral_rotors": {
            "substeps_1": p3_s1,
            "substeps_16": p3_s16,
            "pass": (p3_s1["pass"] and p3_s16["pass"]),
        },
    }
    (EVID / "physika_throat_bench.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    summary = {
        "P1_s1_crossed": p1_s1["crossed_z_gt_0"],
        "P1_s16_crossed": p1_s16["crossed_z_gt_0"],
        "P1_pass": out["P1_barrier"]["pass"],
        "P2_inner_ok": p2["inner_b_le_120_all_crossed"],
        "P2_rim_ok": p2["rim_140_220_none_crossed"],
        "P2_pass": p2["pass"],
        "P3_s1_asym": p3_s1["max_asymmetry_R_plus_L_rad"],
        "P3_s16_asym": p3_s16["max_asymmetry_R_plus_L_rad"],
        "P3_pass": out["P3_bilateral_rotors"]["pass"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
