"""Audit private lemmas, definitions and structures after lake build."""
import re
import subprocess
import sys

from check import ALLOW, MODULES, ROOT, SRC, require

PRIVATE = re.compile(r"^private (?:lemma|theorem) ([\w.]+)", re.M)
DEFS = re.compile(r"^(?:noncomputable )?(?:def|structure) ([\w.]+)", re.M)


def main():
    imports, names = [], set()
    for mod in MODULES:
        text = (SRC / (mod + ".lean")).read_text(encoding="utf-8")
        private = PRIVATE.findall(text)
        if private or mod == "Main":
            imports.append("import all PrimeBounds." + mod)
        names.update(private)
        names.update(DEFS.findall(text))
    commands = ["#print axioms PrimeBounds." + name for name in sorted(names)]
    source = "\n".join(["module", *imports, "", *commands, ""])
    proc = subprocess.run(["lean", "--stdin"], cwd=ROOT, input=source, text=True,
                          encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout.rstrip())
    require(proc.returncode == 0 and not re.search(r"(?:warning|error):", proc.stdout),
            "Lean reported a diagnostic")
    reports = re.findall(r"'(?:_private\.PrimeBounds\.\w+\.\d+\.)?PrimeBounds\.([\w.]+)' "
                         r"(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                         proc.stdout)
    require({n for n, _ in reports} == names and len(reports) == len(names),
            "Auxiliary declarations and reports differ")
    for n, deps in reports:
        require({s.strip() for s in deps.split(",") if s.strip()} <= ALLOW, f"Unexpected axiom: {n}")
    print(f"PASS: {len(names)} private lemmas, definitions and structures audited.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
