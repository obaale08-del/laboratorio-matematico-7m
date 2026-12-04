import os
import re
from pathlib import Path

ROOT = Path.cwd()
IGNORE_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache", "node_modules"}

def walk_files():
    files = []
    for base, dirs, filenames in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in IGNORE_DIRS]
        for fn in sorted(filenames):
            p = Path(base) / fn
            files.append(p.relative_to(ROOT))
    return files

def analyze_lean(path: Path):
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()
    sorries = [i + 1 for i, l in enumerate(lines) if re.search(r"\bsorry\b", l)]
    axioms = [i + 1 for i, l in enumerate(lines) if re.search(r"^\s*axiom\b", l)]
    print_axioms = [i + 1 for i, l in enumerate(lines) if "#print axioms" in l]
    theorems = re.findall(r"^\s*(?:theorem|lemma|def|structure|abbrev)\s+([A-Za-z0-9_']+)", text, re.M)
    time_refs = [i + 1 for i, l in enumerate(lines) if re.search(r"\b(time|tiempo|tau|dt|temporal|evol)\b", l, re.I)]
    return {
        "lines": len(lines),
        "bytes": path.stat().st_size,
        "decls": len(theorems),
        "sample_decls": theorems[:6],
        "sorries": sorries,
        "axioms": axioms,
        "print_axioms": print_axioms,
        "time_lines": len(time_refs),
    }

def analyze_py(path: Path):
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()
    time_refs = [i + 1 for i, l in enumerate(lines) if re.search(r"\b(time|tiempo|tau|dt|temporal|evol)\b", l, re.I)]
    return {
        "lines": len(lines),
        "bytes": path.stat().st_size,
        "time_lines": len(time_refs),
    }

def main():
    files = walk_files()
    by_ext = {}
    for f in files:
        ext = f.suffix.lower() or "(sin_ext)"
        by_ext.setdefault(ext, []).append(f)

    print("=" * 64)
    print(f"AUDITORÍA DE ESTRUCTURA: {ROOT}")
    print("=" * 64)
    print(f"Total archivos auditados (excluyendo .git/.lake): {len(files)}")
    for ext in sorted(by_ext):
        print(f"  {ext:12s}: {len(by_ext[ext]):3d} archivos")

    lean_files = sorted(by_ext.get(".lean", []))
    print("\n--- MÓDULOS LEAN (.lean) ---")
    total_sorries = 0
    total_axioms = 0
    for lf in lean_files:
        info = analyze_lean(ROOT / lf)
        total_sorries += len(info["sorries"])
        total_axioms += len(info["axioms"])
        flag = "OK"
        if info["sorries"] or info["axioms"]:
            flag = f"ATENCIÓN (sorry:{info['sorries']}, axiom:{info['axioms']})"
        print(
            f"* {lf} | {info['lines']} líneas | decls:{info['decls']} | "
            f"ref_tiempo:{info['time_lines']} | {flag}"
        )
        if info["sample_decls"]:
            print(f"    símbolos: {', '.join(info['sample_decls'])}")

    py_files = sorted(by_ext.get(".py", []))
    print("\n--- SCRIPTS PYTHON (.py) ---")
    for pf in py_files:
        info = analyze_py(ROOT / pf)
        print(
            f"* {pf} | {info['lines']} líneas | {info['bytes']} B | "
            f"ref_tiempo:{info['time_lines']}"
        )

    docs_files = [f for f in files if "docs" in f.parts or f.suffix.lower() == ".md"]
    print("\n--- DOCUMENTACIÓN / NOTAS (.md / docs) ---")
    for df in docs_files:
        p = ROOT / df
        ln = sum(1 for _ in p.open("r", encoding="utf-8", errors="replace"))
        print(f"* {df} | {ln} líneas | {p.stat().st_size} B")

    print("\n--- DIAGNÓSTICO RÁPIDO ---")
    print(f"  Total 'sorry' detectados : {total_sorries}")
    print(f"  Total 'axiom' custom     : {total_axioms}")
    time_lean = sum(analyze_lean(ROOT / f)["time_lines"] for f in lean_files)
    time_py = sum(analyze_py(ROOT / f)["time_lines"] for f in py_files)
    print(f"  Referencias temporales   : {time_lean} en .lean | {time_py} en .py")
    print("=" * 64)

if __name__ == "__main__":
    main()
