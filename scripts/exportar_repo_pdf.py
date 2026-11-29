import os
import subprocess
from pathlib import Path

REPO = Path.home() / "repo_petruska_fenix"
OUT_PDF = REPO / "docs" / "exports" / "repositorio_completo.pdf"

EXCLUDE_DIRS = {".git", ".lake", "__pycache__", "node_modules", ".venv", "venv", "exports"}
INCLUDE_EXTS = {
    ".py", ".lean", ".md", ".txt", ".json", ".jsonl",
    ".sh", ".toml", ".yaml", ".yml", ".csv", ".tex"
}
MAX_BYTES_PER_FILE = 120_000
LINES_PER_PAGE = 54
MAX_LINE_LEN = 98


def git_info():
    try:
        branch = subprocess.check_output(
            ["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd=REPO, text=True
        ).strip()
        commit = subprocess.check_output(
            ["git", "rev-parse", "--short", "HEAD"], cwd=REPO, text=True
        ).strip()
        status = subprocess.check_output(
            ["git", "status", "-s"], cwd=REPO, text=True
        ).strip()
        return branch, commit, status
    except Exception as e:
        return "desconocida", "sin-commit", str(e)


def to_latin1(s: str) -> str:
    return s.encode("latin-1", errors="replace").decode("latin-1")


def escape_pdf_str(s: str) -> str:
    s = to_latin1(s)
    return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def collect_files():
    files = []
    for root, dirs, filenames in os.walk(REPO):
        dirs[:] = [d for d in sorted(dirs) if d not in EXCLUDE_DIRS]
        for fn in sorted(filenames):
            p = Path(root) / fn
            if p.resolve() == OUT_PDF.resolve():
                continue
            if p.suffix.lower() in INCLUDE_EXTS or fn in {"lakefile.lean", "README.md"}:
                try:
                    if p.is_file() and p.stat().st_size <= 2_000_000:
                        files.append(p)
                except OSError:
                    pass
    return files


def wrap_lines(lines):
    out = []
    for line in lines:
        line = line.replace("\t", "    ").rstrip("\r\n")
        if not line:
            out.append("")
            continue
        while len(line) > MAX_LINE_LEN:
            out.append(line[:MAX_LINE_LEN])
            line = line[MAX_LINE_LEN:]
        out.append(line)
    return out


def build_pdf_bytes(pages_lines):
    # Objetos PDF:
    # 1: Catalog
    # 2: Pages
    # 3: Font Courier
    # 4..: Page + Content stream pairs
    objects = {}
    page_obj_ids = []
    next_id = 4

    for lines in pages_lines:
        page_id = next_id
        content_id = next_id + 1
        next_id += 2
        page_obj_ids.append(page_id)

        ops = ["BT", "/F1 8 Tf", "36 756 Td", "13 TL"]
        for idx, line in enumerate(lines[:LINES_PER_PAGE]):
            esc = escape_pdf_str(line)
            if idx == 0:
                ops.append(f"({esc}) Tj")
            else:
                ops.append(f"T* ({esc}) Tj")
        ops.append("ET")
        stream_data = ("\n".join(ops) + "\n").encode("latin-1", errors="replace")

        objects[content_id] = (
            f"<< /Length {len(stream_data)} >>\nstream\n".encode("latin-1")
            + stream_data
            + b"endstream"
        )
        objects[page_id] = (
            f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
            f"/Resources << /Font << /F1 3 0 R >> >> /Contents {content_id} 0 R >>"
        ).encode("latin-1")

    kids = " ".join(f"{pid} 0 R" for pid in page_obj_ids)
    objects[2] = f"<< /Type /Pages /Kids [{kids}] /Count {len(page_obj_ids)} >>".encode("latin-1")
    objects[3] = b"<< /Type /Font /Subtype /Type1 /BaseFont /Courier >>"
    objects[1] = b"<< /Type /Catalog /Pages 2 0 R >>"

    max_id = max(objects.keys())
    out = bytearray(b"%PDF-1.4\n")
    offsets = {obj_id: 0 for obj_id in range(1, max_id + 1)}

    for obj_id in range(1, max_id + 1):
        offsets[obj_id] = len(out)
        out.extend(f"{obj_id} 0 obj\n".encode("latin-1"))
        out.extend(objects[obj_id])
        out.extend(b"\nendobj\n")

    xref_pos = len(out)
    out.extend(f"xref\n0 {max_id + 1}\n".encode("latin-1"))
    out.extend(b"0000000000 65535 f \n")
    for obj_id in range(1, max_id + 1):
        out.extend(f"{offsets[obj_id]:010d} 00000 n \n".encode("latin-1"))

    out.extend(
        f"trailer\n<< /Size {max_id + 1} /Root 1 0 R >>\nstartxref\n{xref_pos}\n%%EOF\n".encode("latin-1")
    )
    return bytes(out)


def main():
    OUT_PDF.parent.mkdir(parents=True, exist_ok=True)
    branch, commit, status = git_info()
    files = collect_files()

    header_lines = [
        "EXPORTACION COMPLETA - repo_petruska_fenix",
        f"Rama: {branch} | Commit: {commit} | Archivos incluidos: {len(files)}",
        "=" * 72,
        "Estado git status -s:",
    ]
    header_lines.extend(status.splitlines() if status else ["(limpio)"])
    header_lines.append("=" * 72)
    header_lines.append("Archivos incluidos:")
    for i, fp in enumerate(files, 1):
        header_lines.append(f"  {i:03d}. {fp.relative_to(REPO)}")

    all_wrapped = wrap_lines(header_lines)

    for idx, fpath in enumerate(files, 1):
        rel = fpath.relative_to(REPO)
        all_wrapped.append("")
        all_wrapped.append("=" * 72)
        all_wrapped.append(f"[{idx}/{len(files)}] ARCHIVO: {rel}")
        all_wrapped.append("=" * 72)
        try:
            raw = fpath.read_text(encoding="utf-8", errors="replace")
            if len(raw.encode("utf-8")) > MAX_BYTES_PER_FILE:
                raw = raw[:MAX_BYTES_PER_FILE] + "\n... [TRUNCADO POR TAMANO] ..."
            all_wrapped.extend(wrap_lines(raw.splitlines()))
        except Exception as e:
            all_wrapped.extend(wrap_lines([f"Error leyendo archivo: {e}"]))

    pages = [
        all_wrapped[i : i + LINES_PER_PAGE]
        for i in range(0, max(1, len(all_wrapped)), LINES_PER_PAGE)
    ]
    pdf_bytes = build_pdf_bytes(pages)
    OUT_PDF.write_bytes(pdf_bytes)
    print(f"PDF generado en: {OUT_PDF} ({len(pdf_bytes)} bytes, {len(pages)} paginas)")


if __name__ == "__main__":
    main()
