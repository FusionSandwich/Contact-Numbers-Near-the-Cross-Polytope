#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
"""Build the library and check every theorem listed in theorems.txt.

A line `proposition : proof` requires the proof to have exactly that proposition as its type.
For a line `@proof` the statement is printed to STATEMENTS.txt. All listed proofs may use
only the three standard axioms. Run: python3 -B check.py
"""
import hashlib, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|reduceBool|ofReduceBool"
    r"|debug\.skipKernelTC)\b")


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def run(*args, **kw):
    return subprocess.run(args, cwd=ROOT, text=True, capture_output=True, **kw)


def main():
    ok = True
    for path in sorted((ROOT / "ContactProofs").rglob("*.lean")):
        for m in FORBIDDEN.finditer(strip_comments(path.read_text())):
            print(f"FORBIDDEN {m[0]} in {path.relative_to(ROOT)}"); ok = False
    for name in ("Statements.lean",):
        print(name, "sha256", hashlib.sha256((ROOT / "ContactProofs" / name).read_bytes()).hexdigest())
    build = run("lake", "build")
    if build.returncode:
        print(build.stdout[-4000:], build.stderr[-4000:]); return 1
    lines = [line for line in (ROOT / "theorems.txt").read_text().splitlines()
             if line.strip() and not line.startswith("#")]
    pairs = [tuple(t.strip() for t in line.rsplit(" : ", 1)) for line in lines if " : " in line]
    shown = [line.strip().lstrip("@") for line in lines if " : " not in line]
    probe = ["import ContactProofs", "open Classical ContactProofs"]
    for prop, name in pairs:
        probe += [f"example : {prop} := {name}", f"#print axioms {name.lstrip('@')}"]
    probe += [f"#print axioms {name}" for name in shown]
    pairs += [("(statement in STATEMENTS.txt)", name) for name in shown]
    r = run("lake", "env", "lean", "--stdin", input="\n".join(probe) + "\n")
    if r.returncode:
        print(r.stdout, r.stderr); return 1
    s = run("lake", "env", "lean", "--stdin", input="\n".join(
        ["import ContactProofs", "open Classical ContactProofs"] +
        [f"#check @{name}" for name in shown]) + "\n")
    if s.returncode:
        print(s.stdout, s.stderr); return 1
    named = re.findall(r"^\S+ : (PaperA\.\w+)$", s.stdout, re.M)
    named = [prop for prop, _ in pairs if re.fullmatch(r"PaperA\.\w+", prop)] + named
    p = run("lake", "env", "lean", "--stdin", input="\n".join(
        ["import ContactProofs", "open Classical ContactProofs"] +
        [f"#print {prop}" for prop in named]) + "\n")
    if p.returncode:
        print(p.stdout, p.stderr); return 1
    (ROOT / "STATEMENTS.txt").write_text(s.stdout + "\nPropositions with a name\n\n" + p.stdout)
    out = r.stdout.replace("[propext, choice,", "[propext, Classical.choice,")
    found = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out))
    free = set(re.findall(r"'([^']+)' does not depend on any axioms", r.stdout))
    for prop, name in pairs:
        name = name.lstrip("@")
        used = {a.strip() for a in found.get(name, "").split(",") if a.strip()}
        good = (name in found or name in free) and used <= ALLOWED
        print("PASS" if good else "FAIL", prop, name, sorted(used)); ok &= good
    print("ALL PASS" if ok else "FAILED", len(pairs), "theorems")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
