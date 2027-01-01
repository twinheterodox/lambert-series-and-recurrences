"""Compile the paper and package the standard-library checks."""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

import reportlab
from diagram import draw

ROOT = Path(__file__).resolve().parent.parent
SLUG = "lambert-sum-multiplicities"
SOURCE = ROOT / "paper" / (SLUG + ".tex")
PDF = ROOT / "output" / "pdf" / (SLUG + ".pdf")
ARCHIVE = ROOT / "output" / "pdf" / (SLUG + "-checks.zip")
ENV = {**os.environ, "TZ": "UTC", "SOURCE_DATE_EPOCH": "1798761600", "FORCE_SOURCE_DATE": "1"}


def compile_once():
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        (path / "tmp" / "pdfs").mkdir(parents=True)
        shutil.copyfile(SOURCE, path / SOURCE.name)
        draw(path / "diagram.pdf")
        if (path / "diagram.pdf").read_bytes() != (ROOT / "paper" / "diagram.pdf").read_bytes():
            raise SystemExit("Diagram builds differ")
        for _ in range(3):
            command = [
                "pdflatex",
                "-interaction=nonstopmode",
                "-file-line-error",
                "-halt-on-error",
                "-no-shell-escape",
                "-output-directory=tmp/pdfs",
                SOURCE.name,
            ]
            run = subprocess.run(
                command,
                check=False,
                cwd=path,
                env=ENV,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if run.returncode:
                raise SystemExit(run.stdout[-1500:])
        output = path / "tmp" / "pdfs"
        log = (output / (SLUG + ".log")).read_text(errors="replace")
        issues = [
            s
            for s in log.splitlines()
            if any(
                t in s
                for t in (
                    "Warning:",
                    "Overfull",
                    "Underfull",
                    "Missing character:",
                    "undefined references",
                )
            )
        ]
        if issues:
            raise SystemExit("\n".join(issues))
        pdf = output / PDF.name
        meta = subprocess.check_output(["pdfinfo", str(pdf)], env=ENV, text=True)
        fields = {
            key: val.strip()
            for key, val in (s.split(":", 1) for s in meta.splitlines() if ":" in s)
        }
        if fields.get("Author") != "twinheterodox":
            raise SystemExit("Unexpected PDF author")
        return pdf.read_bytes(), int(fields["Pages"])


def package():
    from io import BytesIO

    files = {name: ROOT.parent / name for name in ("LICENSE",)}
    for name in ("README.md", "verify.py", "expected.txt"):
        files["checks/" + name] = ROOT / "checks" / name
    buf = BytesIO()
    with zipfile.ZipFile(buf, "w") as z:
        for name, path in sorted(files.items()):
            m = zipfile.ZipInfo(name, (2027, 1, 1, 0, 0, 0))
            m.create_system = 3
            m.external_attr = 0o100644 << 16
            z.writestr(m, path.read_bytes())
    return buf.getvalue()


def main():
    if not __debug__:
        raise SystemExit("Use normal Python mode.")
    draw(ROOT / "paper" / "diagram.pdf")
    pdf, pages = compile_once()
    if compile_once() != (pdf, pages):
        raise SystemExit("PDF builds differ")
    archive = package()
    if archive != package():
        raise SystemExit("Archive builds differ")
    with tempfile.TemporaryDirectory() as folder:
        copy = Path(folder) / ARCHIVE.name
        copy.write_bytes(archive)
        with zipfile.ZipFile(copy) as z:
            z.extractall(folder)
        data = subprocess.check_output([sys.executable, "-IB", "checks/verify.py"], cwd=folder)
        if data != (Path(folder) / "checks" / "expected.txt").read_bytes():
            raise SystemExit("Archived calculations differ")
    PDF.parent.mkdir(exist_ok=True, parents=True)
    PDF.write_bytes(pdf)
    ARCHIVE.write_bytes(archive)
    record = {
        "edition_date_utc": "2027-01-01",
        "author": "twinheterodox",
        "pages": pages,
        "compiler": subprocess.check_output(["pdflatex", "--version"], text=True).splitlines()[
            0
        ],
        "reportlab": reportlab.Version,
        "python": sys.version.split()[0],
        "entry_point": str(SOURCE.relative_to(ROOT)),
        "clean_builds_byte_identical": True,
        "archived_checks_replayed": True,
        "clean_archive_reproduced": True,
    }
    paths = (
        SOURCE,
        ROOT / "paper" / "diagram.pdf",
        PDF,
        ARCHIVE,
        ROOT / "tools" / "diagram.py",
        Path(__file__).resolve(),
        ROOT / "checks" / "verify.py",
        ROOT / "checks" / "expected.txt",
        ROOT / "checks" / "README.md",
        ROOT.parent / "LICENSE",
    )
    record["sha256"] = {
        Path(os.path.relpath(p, ROOT)).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in paths
    }
    (ROOT / "paper" / "build-record.json").write_text(json.dumps(record, indent=2) + "\n")
    print(
        "Both clean builds and both packages agree. Archived checks passed.", pages, "pages."
    )


if __name__ == "__main__":
    main()
