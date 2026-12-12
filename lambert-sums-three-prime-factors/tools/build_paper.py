"""Build the paper twice in clean directories and replay the archived checks."""

from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SLUG = "lambert-sums-three-prime-factors"
OUT = ROOT / "output" / "pdf"
SCRIPTS = ("check_divisors.py", "check_projections.py", "check_mixed_signals.py")
ENV = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1796947200", FORCE_SOURCE_DATE="1")


def compile_paper():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        build = work / "tmp" / "pdfs"
        build.mkdir(parents=True)
        tex = SLUG + ".tex"
        shutil.copyfile(ROOT / "paper" / tex, work / tex)
        cmd = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
               "-halt-on-error", "-output-directory=tmp/pdfs", tex]
        for _ in range(2):
            run = subprocess.run(cmd, cwd=work, env=ENV, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            if run.returncode:
                raise SystemExit(run.stdout)
        issues = [s for s in run.stdout.splitlines()
                  if any(t in s for t in ("Warning:", "Overfull", "Underfull"))]
        if issues:
            raise SystemExit("\n".join(issues))
        return (build / (SLUG + ".pdf")).read_bytes()


def archive_and_check():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        archive = work / "checks.zip"
        members = {"LICENSE": ROOT.parent / "LICENSE"}
        for name in ("README.md", "expected-output.txt", *SCRIPTS):
            members["checks/" + name] = ROOT / "checks" / name
        with zipfile.ZipFile(archive, "w") as zf:
            for name, path in sorted(members.items()):
                item = zipfile.ZipInfo(name, (2026, 12, 11, 0, 0, 0))
                item.create_system = 3
                item.external_attr = 0o100644 << 16
                zf.writestr(item, path.read_bytes())
        with zipfile.ZipFile(archive) as zf:
            zf.extractall(work)
        observed = b"".join(subprocess.check_output(
            [sys.executable, "-I", "checks/" + script], cwd=work) for script in SCRIPTS)
        if observed != (work / "checks" / "expected-output.txt").read_bytes():
            raise SystemExit("The verification output differs from the archive.")
        print(observed.decode(), end="")
        return archive.read_bytes()


if __name__ == "__main__":
    pdf = compile_paper()
    if pdf != compile_paper():
        raise SystemExit("Clean PDF builds differ.")
    bundle = archive_and_check()
    OUT.mkdir(exist_ok=True, parents=True)
    (OUT / (SLUG + ".pdf")).write_bytes(pdf)
    (OUT / (SLUG + "-checks.zip")).write_bytes(bundle)
    print("The PDF builds agree byte for byte. All archived checks passed.")
