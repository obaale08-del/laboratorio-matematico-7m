import glob
import re
import subprocess
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
FILES = sorted(
    glob.glob(str(REPO / "lean_templates/yang_mills*.lean"))
    + glob.glob(str(REPO / "lean_templates/rigorous_yang_mills.lean"))
)

decl_re = re.compile(r"^\s*(theorem|lemma|axiom|def|structure)\s+([A-Za-z0-9_']+)")
sorry_re = re.compile(r"\bsorry\b")

print("=== AUDITORIA ESTATICA DE MODULOS LEAN ===")
for path_str in FILES:
    p = Path(path_str)
    rel = p.relative_to(REPO)
    lines = p.read_text(encoding="utf-8").splitlines()
    axioms = []
    sorries = []
    theorems = []
    for idx, line in enumerate(lines, 1):
        m = decl_re.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind == "axiom":
                axioms.append((idx, name))
            elif kind in {"theorem", "lemma"}:
                theorems.append((idx, name))
        if sorry_re.search(line):
            sorries.append(idx)
    print(f"- {rel}: teoremas/lemas={len(theorems)} | axiomas={len(axioms)} | sorry={len(sorries)}")
    for ln, nm in axioms:
        print(f"    [AXIOMA] L{ln}: {nm}")
    for ln in sorries:
        print(f"    [SORRY]  L{ln}")
