"""Build the manuscript in clean directories and check the extracted archive."""

from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SLUG = "mersenne-greedy-survival"
TEX = ROOT / "paper" / (SLUG + ".tex")
OUT = ROOT / "output" / "pdf"
CHECKS = (("check.py", "expected-output.txt"),)
ENV = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1798243200", FORCE_SOURCE_DATE="1")


def compile_paper():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        build = work / "tmp" / "pdfs"
        build.mkdir(parents=True)
        shutil.copyfile(TEX, work / TEX.name)
        cmd = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
               "-halt-on-error", "-output-directory=tmp/pdfs", TEX.name]
        for _ in range(3):
            run = subprocess.run(cmd, cwd=work, env=ENV, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            if run.returncode:
                raise SystemExit(run.stdout)
        log = (build / (SLUG + ".log")).read_text(errors="replace")
        issues = [line for line in log.splitlines()
                  if any(t in line for t in ("Warning", "Overfull", "Underfull"))]
        if issues:
            raise SystemExit("\n".join(issues))
        pdf = build / (SLUG + ".pdf")
        info = subprocess.check_output(["pdfinfo", pdf], text=True,
                                       env=dict(ENV, LC_ALL="C"))
        fields = dict(line.split(":", 1) for line in info.splitlines() if ":" in line)
        if fields["Author"].strip() != "twinheterodox":
            raise SystemExit("Unexpected PDF author.")
        return pdf.read_bytes(), int(fields["Pages"])


def make_archive():
    with tempfile.TemporaryDirectory() as directory:
        archive = Path(directory) / "checks.zip"
        members = {"LICENSE": ROOT.parent / "LICENSE"}
        names = ["README.md", "certificate.txt"] + [name for pair in CHECKS for name in pair]
        for name in names:
            members["checks/" + name] = ROOT / "checks" / name
        with zipfile.ZipFile(archive, "w") as zf:
            for name, path in sorted(members.items()):
                item = zipfile.ZipInfo(name, (2026, 12, 26, 0, 0, 0))
                item.create_system = 3
                item.external_attr = 0o100644 << 16
                zf.writestr(item, path.read_bytes())
        return archive.read_bytes()


def replay(bundle):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        archive = work / "checks.zip"
        archive.write_bytes(bundle)
        with zipfile.ZipFile(archive) as zf:
            zf.extractall(work)
        for script, transcript in CHECKS:
            observed = subprocess.check_output(
                [sys.executable, "-I", "checks/" + script], cwd=work)
            if observed != (work / "checks" / transcript).read_bytes():
                raise SystemExit(f"{script} output differs from {transcript}.")
            print(observed.decode(), end="")


def build():
    pdf, pages = compile_paper()
    if (pdf, pages) != compile_paper():
        raise SystemExit("Clean PDF builds differ.")
    bundle = make_archive()
    if bundle != make_archive():
        raise SystemExit("Check archives differ.")
    replay(bundle)

    OUT.mkdir(exist_ok=True, parents=True)
    pdf_path = OUT / (SLUG + ".pdf")
    archive_path = OUT / (SLUG + "-checks.zip")
    pdf_path.write_bytes(pdf)
    archive_path.write_bytes(bundle)
    record = {
        "edition_date_utc": "2026-12-26",
        "entry_point": TEX.relative_to(ROOT).as_posix(),
        "build": "python3 tools/build_paper.py",
        "compiler": subprocess.check_output(["pdflatex", "--version"],
                                            text=True).splitlines()[0],
        "pages": pages,
        "author": "twinheterodox",
        "clean_builds_byte_identical": True,
        "clean_archive_reproduced": True,
        "archived_checks_replayed": True,
        "programs": [script for script, _ in CHECKS],
        "sha256": {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in (TEX, pdf_path, archive_path)}
    }
    (ROOT / "paper" / "build-record.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"Matching clean builds ({pages} pages), matching archives and all checks passed.")


if __name__ == "__main__":
    build()
