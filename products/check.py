"""Rebuild every module in an empty directory, audit axioms, then run leanchecker."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "PrimeBounds"
VERSION = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
LOCK = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
MODULES = ("Weights Core Local Cubic Product Gap Residual Cases Components Second "
           "Largest Shift Supply Pair Return ThreeGap ThreeMixed Triple Main Solution Audit").split()
TARGETS = set("pair_bound two_product three_product three_product_sharp second_prime_bound "
              "two_largest_bound three_largest_bound three_largest_sharp product_pair product_triple".split())
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|unsafe|partial|"
                       r"implemented_by|sorryAx|ofReduceBool|ofReduceNat|extern)\b")
DECL = re.compile(r"^(?:lemma|theorem)\s+([\w.]+)", re.M)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(env, tool, *args):
    exe = shutil.which(tool, path=env["PATH"])
    require(exe, f"Cannot find {tool} in PATH or OPN_LEAN_BIN")
    result = subprocess.run([exe, *map(str, args)], cwd=ROOT, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8")
    out = result.stdout
    if out.strip():
        print(out.rstrip())
    require(result.returncode == 0 and not re.search(r"(?:warning|error):", out),
            f"Failed {tool} {args[-1]} (exit {result.returncode})")
    return out


def environment(build):
    packages = Path(os.environ.get("OPN_PACKAGES", ROOT / ".lake" / "packages")).resolve()
    paths = [build]
    for pkg in LOCK["packages"]:
        src = packages / pkg["name"]
        lib = src / ".lake" / "build" / "lib" / "lean"
        if pkg["name"] == "mathlib":
            require(lib.is_dir(), "Missing Mathlib. Run lake exe cache get or set OPN_PACKAGES.")
            require(pkg["rev"] in (ROOT / "lakefile.toml").read_text(encoding="utf-8"),
                    "Mathlib revision disagrees with lakefile.toml")
        if lib.is_dir():
            paths.append(lib)
        if (src / ".git").exists() and shutil.which("git"):
            head = subprocess.check_output(["git", "-C", str(src), "rev-parse", "HEAD"],
                                           text=True).strip()
            require(head == pkg["rev"], f"Wrong checkout for {src.name}: {head}")
            status = "HEAD verified"
        else:
            status = "manifest only"
        print("[pin]", src.name, pkg["rev"], status)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    if os.environ.get("OPN_LEAN_BIN"):
        env["PATH"] = os.environ["OPN_LEAN_BIN"] + os.pathsep + env["PATH"]
    return env


def scan():
    files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.lean")
             if p != ROOT / "Challenge.lean" and not any(part.startswith(".") for part in p.relative_to(ROOT).parts)}
    require(files == {f"PrimeBounds/{mod}.lean" for mod in MODULES}, "Module list mismatch")
    declarations = set()
    hashes = {}
    for mod in MODULES:
        path = SRC / (mod + ".lean")
        data = path.read_text(encoding="utf-8")
        hashes[mod] = hashlib.sha256(path.read_bytes()).hexdigest()
        match = FORBIDDEN.search(data.replace("#print axioms ", ""))
        if match:
            raise SystemExit(f"Unexpected token in {mod}: {match[0]}")
        declarations.update(DECL.findall(data))
    checks = re.findall(r"^#print axioms PrimeBounds\.([\w.]+)$", data, re.M)
    require(set(checks) == declarations and len(checks) == len(declarations)
            and TARGETS <= declarations, "Audit.lean and public declarations disagree")
    print(f"[source] {len(MODULES)} modules, {len(declarations)} public lemmas and theorems")
    return declarations, hashes


def audit(out, names):
    reports = re.findall(r"'PrimeBounds\.([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^\]]*)\])", out)
    require(set(n for n, _ in reports) == names and len(reports) == len(names),
            "Missing or duplicate axiom report: " + repr(names - {n for n, _ in reports}))
    for name, deps in reports:
        actual = {s.strip() for s in deps.split(",") if s.strip()}
        require(actual <= ALLOW and (name not in TARGETS or actual == ALLOW),
                f"Unexpected dependencies for {name}: {actual}")
    print(f"[axioms] {len(names)} reports passed. All {len(TARGETS)} targets use exactly "
          "propext, Classical.choice, Quot.sound.")


def verify(build, fresh):
    names, hashes = scan()
    env = environment(build)
    require(f"version {VERSION}," in run(env, "lean", "--version"), f"Expected Lean {VERSION}")
    print("Empty local build directory. SHA-256 of each source file follows.")
    (build / "PrimeBounds").mkdir()
    for mod in MODULES:
        src = SRC / (mod + ".lean")
        obj = build / "PrimeBounds" / (mod + ".olean")
        out = run(env, "lean", "-R", ROOT, "-o", obj, src)
        require(all(Path(str(obj) + suffix).exists() for suffix in ("", ".server", ".private")),
                f"Missing module data for {mod}")
        print("[compiled]", "PrimeBounds." + mod, hashes[mod])
        if mod == "Audit":
            audit(out, names)
    if fresh:
        with ThreadPoolExecutor(max_workers=1) as pool:
            full = pool.submit(fresh_replay, env)
            replay(env)
            full.result()
    else:
        replay(env)
    require(scan()[1] == hashes, "Sources changed during verification")
    print(f"PASS: {len(MODULES)} modules compiled and replayed, {len(names)} axiom reports.")


def replay(env):
    def check_one(mod):
        name = "PrimeBounds." + mod
        report = run(env, "leanchecker", "--verbose", name)
        require(re.findall(r"^replaying (\S+)", report, re.M) == [name],
                f"Expected a replay of {name}")
        return name

    # Use a separate process per module. No in-process sharing of import regions.
    jobs = int(os.environ.get("OPN_JOBS", "2"))
    require(jobs > 0, "OPN_JOBS must be positive")
    print(f"[replay] leanchecker --verbose per module, {jobs} processes at most")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for name in pool.map(check_one, MODULES):
            print("[passed]", name)
    print(f"[replay] PASS for {len(MODULES)} modules")


def fresh_replay(env):
    print("[fresh] Replaying the complete import closure from an empty kernel environment.")
    out = run(env, "leanchecker", "--fresh", "--verbose", "PrimeBounds.Audit")
    require("replaying PrimeBounds.Audit with --fresh" in out, "Missing fresh replay")
    print("[fresh] PASS")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="add a replay of the transitive closure, including Lean and Mathlib")
    args = parser.parse_args()
    (ROOT / ".lake").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        verify(Path(tmp), args.fresh)
