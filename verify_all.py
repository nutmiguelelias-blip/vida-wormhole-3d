#!/usr/bin/env python3
"""Standalone reproducible verification suite for `vida-wormhole-3d`.

Checks (using Python standard library only):
1. Protocolo Fe cryptographic SHA-256 seals for preserved artifacts.
2. Clean isolated Lean 4.36.0 compilation & `#print axioms` audit of all 5
   relativistic/quantum/Avalancha modules (123 certified theorems) plus
   `ReversibleAffineXor` (35 certified theorems) and dependencies (`Bases`,
   `MeasuredBlock`, `SafeRound`) with 0 sorry and standard axioms only.
3. Optional (automatic when `clang++`/`g++` is available) C++17 compilation of
   `raytracer3d/raytracer3d_v2_traversal.cpp` in a temporary directory and exact
   ZAMO throat Hamiltonian check (`|H(0)| < 1e-14`, `max |H(t)| < 1e-9`).
4. Zero-external-URL offline verification of `docs/index.html` (WebGL2 Observatory).

Usage:
    python verify_all.py
    python verify_all.py --lean /path/to/lean --cxx /path/to/clang++ --require-cxx
"""
from __future__ import annotations

import argparse
import ctypes
import glob
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent

FORBIDDEN_TOKENS = ("sorry", "admit", "native_decide", "implemented_by", "unsafe")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS_RE = re.compile(
    r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)

# Exact SHA-256 seals published in PROTOCOLO-VALIDACION-Y-REFUTACION.md
EXPECTED_SHA256: dict[str, str] = {
    "evidencia/PREDICCION-SELLADA.md": "59e3dc13566c130f55b566964e387f8ec2707fda63d0a554870a5cb9d6b05d18",
    "avalancha/PREDICCION-SELLADA-avalancha-bh3d.md": "9d0ea2e7bcccd7081d4f9aaeb91aece71c32fad49974ffb00a94f6b453152ba7",
    "avalancha/CAJA-A-KERR/HIPOTESIS-SELLADAS.md": "e6172fa6b5f6149970a10866ea1548b0ff0f0b62ecfce93c2d7094dea00cec5f",
    "avalancha/CAJA-B-SCHUR-VIDA/HIPOTESIS-SELLADAS.md": "009a1f8499493c3e53d1b893a37873e5bd9885914a7317e24407691e4e5b8f38",
    "avalancha/CAJA-C-SUBRINGS-EHT/HIPOTESIS-SELLADAS.md": "2d3b51d231bc82bf36ec1f17cb136e19b8b87fe1942239382bdf577988f2f0af",
    "lean/deps/ReversibleAffineXor.lean": "fd2ce38867f07997c6b1fac32ed2f0a2f395319a8f7a1178fa55a4ceb15ebfe6",
    "lean/WormholeBlackHole.lean": "2a61596bd036d4c7b3fb89aad58919c7b54febee3435f56ef1cf2c31bd47b44d",
    "lean/KerrTeo.lean": "b1bc0595deae1d305866d5a63237960883113f7b42d2131fc0594709dd9e33db",
    "lean/HorizonSchurVida.lean": "6242f1887da22f2a7006ebb25d7a4664dd0c35ce7b84bb6da898027f308a9f6c",
    "lean/SubringsEHT.lean": "199badbc3b44d25cbb5a4d2570b6fd82134c58cef67cc5c0024a192cab8d1574",
    "lean/Subrings3DKerrTeo.lean": "9ed6b9abb44e1c8738d053f789aa800aa7b96d5788c0df0653dda2cbd7cfd772",
    "evidencia/subrings_3d_kerr_teo.json": "8a330b46cca341dfb428f8ecb8c6e8c7f920d16d057624249f92242b04b26ad2",
    "evidencia/indice-maestro-lean.json": "6e2df873ee40a892d73c556390553f446cb7b2990b4dab2d913ee60b060b8a66",
    "raytracer3d/raytracer3d_v2_traversal.cpp": "bfb48109e11b0230c10426045aa77d57016221239f9892c1ea36663e0260fc54",
    "evidencia/M87-Wormhole-3D-Protocolo-Fe.es.srt": "3a455e29b4d84ab857e810227ea2570cf8101ff4e30ce5f3db37450f5a576819",
}

# Topological compile order -> (relative_path, expected_certified_count_or_None)
LEAN_PIPELINE: list[tuple[str, int | None, bool]] = [
    ("lean/deps/Bases.lean", None, False),
    ("lean/deps/MeasuredBlock.lean", None, False),
    ("lean/deps/SafeRound.lean", None, False),
    ("lean/deps/ReversibleAffineXor.lean", 35, False),
    ("lean/WormholeBlackHole.lean", 42, True),
    ("lean/KerrTeo.lean", 23, True),
    ("lean/HorizonSchurVida.lean", 21, True),
    ("lean/SubringsEHT.lean", 22, True),
    ("lean/Subrings3DKerrTeo.lean", 15, True),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove Lean line comments, nested block comments, and string literals."""
    out: list[str] = []
    n, i, depth = len(text), 0, 0
    while i < n:
        ch = text[i]
        if depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                depth += 1
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def find_lean(cli_lean: str | None) -> Path | None:
    candidates: list[Path] = []
    if cli_lean:
        candidates.append(Path(cli_lean))
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean:
        candidates.append(Path(env_lean))

    exe = "lean.exe" if os.name == "nt" else "lean"
    elan_roots = []
    if os.environ.get("ELAN_HOME"):
        elan_roots.append(Path(os.environ["ELAN_HOME"]))
    elan_roots.append(Path.home() / ".elan")
    if os.name == "nt":
        elan_roots.append(Path("D:/elan"))
        elan_roots.append(Path("C:/elan"))

    for er in elan_roots:
        tc_dir = er / "toolchains"
        if tc_dir.is_dir():
            for match in sorted(tc_dir.glob("*4.36.0*"), reverse=True):
                candidates.append(match / "bin" / exe)

    which_lean = shutil.which("lean")
    if which_lean:
        candidates.append(Path(which_lean))

    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def find_cxx(cli_cxx: str | None) -> Path | None:
    candidates: list[Path] = []
    if cli_cxx:
        candidates.append(Path(cli_cxx))
    if os.environ.get("CXX"):
        candidates.append(Path(os.environ["CXX"]))
    for name in ("clang++", "g++"):
        found = shutil.which(name)
        if found:
            candidates.append(Path(found))
    if os.name == "nt":
        for pat in (
            r"D:\Herramientas\llvm-mingw\*\bin\clang++.exe",
            r"C:\llvm-mingw\*\bin\clang++.exe",
        ):
            for hit in sorted(glob.glob(pat), reverse=True):
                candidates.append(Path(hit))
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def verify_sha256_seals() -> tuple[bool, list[dict]]:
    results = []
    all_ok = True
    for rel, expected in EXPECTED_SHA256.items():
        p = ROOT / rel
        if not p.is_file():
            all_ok = False
            results.append({"file": rel, "pass": False, "error": "missing"})
            continue
        actual = sha256_file(p)
        ok = actual == expected
        all_ok = all_ok and ok
        results.append({"file": rel, "pass": ok, "sha256": actual, "expected": expected})
    return all_ok, results


def verify_lean_modules(lean_bin: Path | None) -> tuple[bool, dict]:
    if lean_bin is None:
        return False, {"error": "Lean 4 binary not found. Install Lean 4.36.0 (elan) or pass --lean."}

    ver_proc = subprocess.run(
        [str(lean_bin), "--version"], capture_output=True, text=True, encoding="utf-8"
    )
    lean_version = (ver_proc.stdout or ver_proc.stderr or "").strip().splitlines()[0]

    modules_report: list[dict] = []
    rel_certified = 0
    total_certified = 0
    all_ok = True

    with tempfile.TemporaryDirectory(prefix="vida_lean_verify_") as td:
        tdp = Path(td)
        env = dict(os.environ, LEAN_PATH=str(tdp), LEAN_NUM_THREADS="1")

        for rel, expected_cert, is_relativistic in LEAN_PIPELINE:
            src = ROOT / rel
            if not src.is_file():
                all_ok = False
                modules_report.append({"module": rel, "pass": False, "error": "missing"})
                continue

            raw_text = src.read_text(encoding="utf-8")
            clean = strip_lean_comments_and_strings(raw_text)
            forb_hits = {
                tok: len(re.findall(rf"\b{tok}\b", clean)) for tok in FORBIDDEN_TOKENS
            }
            custom_axioms = len(re.findall(r"(?m)^\s*axiom\b", clean))
            lex_clean = sum(forb_hits.values()) == 0 and custom_axioms == 0

            (tdp / src.name).write_bytes(src.read_bytes().replace(b"\r\n", b"\n"))
            proc = subprocess.run(
                [str(lean_bin), "-j1", "-o", f"{src.stem}.olean", src.name],
                cwd=td,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            out = (proc.stdout or "") + (proc.stderr or "")
            axioms: set[str] = set()
            checked = 0
            for m in AXIOMS_RE.finditer(out):
                checked += 1
                if m.group(3):
                    axioms.update(a.strip() for a in m.group(3).split(",") if a.strip())

            bad_axioms = sorted(axioms - ALLOWED_AXIOMS)
            has_sorry_ax = "sorryAx" in out

            if expected_cert is not None:
                ok = (
                    proc.returncode == 0
                    and lex_clean
                    and checked == expected_cert
                    and not bad_axioms
                    and not has_sorry_ax
                )
                total_certified += checked
                if is_relativistic:
                    rel_certified += checked
            else:
                ok = proc.returncode == 0 and lex_clean and not bad_axioms and not has_sorry_ax

            all_ok = all_ok and ok
            entry = {
                "module": rel,
                "exit_code": proc.returncode,
                "certified_theorems": checked,
                "expected_certified": expected_cert,
                "axioms": sorted(axioms),
                "unexpected_axioms": bad_axioms,
                "sorryAx": has_sorry_ax,
                "forbidden_tokens": sum(forb_hits.values()),
                "custom_axioms": custom_axioms,
                "pass": ok,
            }
            if proc.returncode != 0:
                entry["compiler_tail"] = out[-1000:]
            modules_report.append(entry)

    # Cross-check master index JSON consistency
    idx_path = ROOT / "evidencia" / "indice-maestro-lean.json"
    idx_data = json.loads(idx_path.read_text(encoding="utf-8"))
    counts = idx_data.get("counts", {})
    index_ok = (
        idx_data.get("all_verified_pass") is True
        and counts.get("vida_base_verified_theorems") == 531
        and counts.get("physical_reversible_optical_relativistic_theorems") == 211
        and counts.get("grand_total_verified_theorems") == 742
        and counts.get("total_sorry_or_custom_axioms") == 0
    )
    all_ok = all_ok and index_ok and rel_certified == 123 and total_certified == 158

    return all_ok, {
        "lean_bin": str(lean_bin),
        "lean_version": lean_version,
        "relativistic_certified_theorems": rel_certified,
        "standalone_certified_theorems": total_certified,
        "ecosystem_grand_total_recorded": counts.get("grand_total_verified_theorems"),
        "master_index_consistent": index_ok,
        "modules": modules_report,
    }


def verify_raytracer_zamo(cxx_bin: Path | None, require_cxx: bool) -> tuple[bool, dict]:
    cpp_src = ROOT / "raytracer3d" / "raytracer3d_v2_traversal.cpp"
    if not cpp_src.is_file():
        return False, {"error": f"Missing {cpp_src}"}
    if cxx_bin is None:
        return (not require_cxx), {
            "status": "SKIP" if not require_cxx else "FAIL",
            "reason": "No C++17 compiler (clang++/g++) found on PATH.",
        }

    with tempfile.TemporaryDirectory(prefix="vida_rt3d_verify_") as td:
        tdp = Path(td)
        if os.name == "nt":
            lib_path = tdp / "raytracer3d_v2_traversal.dll"
            cmd = [str(cxx_bin), "-O3", "-std=c++17", "-shared", "-static", str(cpp_src), "-o", str(lib_path)]
        else:
            ext = ".dylib" if platform.system() == "Darwin" else ".so"
            lib_path = tdp / f"raytracer3d_v2_traversal{ext}"
            cmd = [str(cxx_bin), "-O3", "-std=c++17", "-shared", "-fPIC", "-pthread", str(cpp_src), "-o", str(lib_path)]

        proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8")
        if proc.returncode != 0:
            return False, {
                "status": "FAIL",
                "cxx": str(cxx_bin),
                "exit_code": proc.returncode,
                "stderr": (proc.stderr or "")[-1200:],
            }

        lib = ctypes.CDLL(str(lib_path))
        try:
            lib.verify_zamo_throat_3d.argtypes = [ctypes.POINTER(ctypes.c_double)]
            lib.verify_zamo_throat_3d.restype = ctypes.c_int
            zm = (ctypes.c_double * 3)()
            rc = int(lib.verify_zamo_throat_3d(zm))
            h0 = float(zm[0])
            hmax = float(zm[1])
            ell_end = float(zm[2])
        finally:
            if os.name == "nt":
                import _ctypes
                _ctypes.FreeLibrary(lib._handle)

        ok = rc == 0 and h0 < 1e-14 and hmax < 1e-9 and ell_end < 0.0
        return ok, {
            "status": "PASS" if ok else "FAIL",
            "cxx": str(cxx_bin),
            "rc": rc,
            "H_err_at_throat_t0": h0,
            "H_err_max_crossing": hmax,
            "ell_after_crossing": ell_end,
        }


def verify_docs_offline() -> tuple[bool, dict]:
    html_path = ROOT / "docs" / "index.html"
    if not html_path.is_file():
        return False, {"error": "docs/index.html missing"}
    txt = html_path.read_text(encoding="utf-8")
    http_hits = re.findall(r"https?://[^\s\"'<>]+", txt, flags=re.IGNORECASE)
    proto_rel_hits = re.findall(
        r"""(?:src|href)\s*=\s*["']\s*//[^"']+["']|url\(\s*["']?\s*//[^)]+\)""",
        txt,
        flags=re.IGNORECASE,
    )
    has_webgl2 = "webgl2" in txt.lower()
    ok = len(http_hits) == 0 and len(proto_rel_hits) == 0 and has_webgl2
    return ok, {
        "file": "docs/index.html",
        "bytes": html_path.stat().st_size,
        "has_webgl2": has_webgl2,
        "external_http_urls": http_hits,
        "protocol_relative_urls": proto_rel_hits,
        "pass": ok,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify vida-wormhole-3d proofs, seals, ZAMO raytracer, and offline observatory.")
    ap.add_argument("--lean", help="Path to Lean 4.36.0 binary")
    ap.add_argument("--cxx", help="Path to C++17 compiler (clang++ or g++)")
    ap.add_argument("--skip-cxx", action="store_true", help="Skip optional C++17 ZAMO compilation check")
    ap.add_argument("--require-cxx", action="store_true", help="Fail if no C++17 compiler is available")
    ap.add_argument("--json-out", help="Optional path to save full JSON verification report")
    args = ap.parse_args()

    print("=== vida-wormhole-3d :: Standalone Verification Suite ===")

    seals_ok, seals_rep = verify_sha256_seals()
    print(f"[1/4] Protocolo Fe SHA-256 seals ({sum(r['pass'] for r in seals_rep)}/{len(seals_rep)}): {'PASS' if seals_ok else 'FAIL'}")
    for r in seals_rep:
        if not r["pass"]:
            print(f"      FAIL {r['file']}: {r}")

    lean_bin = find_lean(args.lean)
    lean_ok, lean_rep = verify_lean_modules(lean_bin)
    if "error" in lean_rep:
        print(f"[2/4] Lean 4 formal proofs: FAIL ({lean_rep['error']})")
    else:
        print(
            f"[2/4] Lean 4 formal proofs ({lean_rep['lean_version']}): "
            f"{'PASS' if lean_ok else 'FAIL'} "
            f"({lean_rep['relativistic_certified_theorems']} relativistic + "
            f"{lean_rep['standalone_certified_theorems'] - lean_rep['relativistic_certified_theorems']} ReversibleAffineXor = "
            f"{lean_rep['standalone_certified_theorems']} certified in-repo; "
            f"ecosystem index = {lean_rep['ecosystem_grand_total_recorded']})"
        )
        for m in lean_rep["modules"]:
            tag = "PASS" if m["pass"] else "FAIL"
            cert_str = (
                f"{m['certified_theorems']} certified"
                if m["expected_certified"] is not None
                else "dependency ok"
            )
            print(f"      [{tag}] {m['module']}: {cert_str} | axioms={m['axioms']}")

    if args.skip_cxx:
        cxx_ok, cxx_rep = True, {"status": "SKIP", "reason": "Skipped by --skip-cxx"}
    else:
        cxx_bin = find_cxx(args.cxx)
        cxx_ok, cxx_rep = verify_raytracer_zamo(cxx_bin, require_cxx=args.require_cxx)
    if cxx_rep.get("status") == "PASS":
        print(
            f"[3/4] C++17 3D Raytracer ZAMO throat check: PASS "
            f"(|H(0)|={cxx_rep['H_err_at_throat_t0']:.3e}, "
            f"max|H|={cxx_rep['H_err_max_crossing']:.3e}, "
            f"ell_end={cxx_rep['ell_after_crossing']:.4f} M)"
        )
    else:
        print(f"[3/4] C++17 3D Raytracer ZAMO throat check: {cxx_rep.get('status')} ({cxx_rep.get('reason', cxx_rep.get('stderr', ''))})")

    docs_ok, docs_rep = verify_docs_offline()
    print(
        f"[4/4] Offline 3D Observatory (docs/index.html): {'PASS' if docs_ok else 'FAIL'} "
        f"({docs_rep.get('bytes', 0)} bytes, 0 external URLs, WebGL2={docs_rep.get('has_webgl2')})"
    )

    overall = seals_ok and lean_ok and cxx_ok and docs_ok
    print(f"\nOVERALL: {'ALL CHECKS PASSED' if overall else 'VERIFICATION FAILED'}")

    if args.json_out:
        Path(args.json_out).write_text(
            json.dumps(
                {
                    "overall_pass": overall,
                    "seals": seals_rep,
                    "lean": lean_rep,
                    "raytracer_zamo": cxx_rep,
                    "docs_offline": docs_rep,
                },
                indent=2,
                ensure_ascii=False,
            ),
            encoding="utf-8",
        )
    return 0 if overall else 1


if __name__ == "__main__":
    sys.exit(main())
