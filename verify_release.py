"""Check this distribution with Python 3.12, without invoking Lean or any search program."""
from pathlib import Path
from hashlib import sha256
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def archive(name):
    with zipfile.ZipFile(ROOT / name) as z:
        data = {k: z.read(k) for k in z.namelist()}
        require(len(data) == len(z.namelist()), "Duplicate member in " + name)
    inventory = json.loads(data.pop("SHA256.json"))
    require(inventory == {k: digest(b) for k, b in data.items()}, name)
    print(name, len(data), "verified files plus inventory")
    return data


def graph_strings(data):
    line = data.decode().split("def terminalBytes", 1)[1].splitlines()[1]
    rows = re.findall(r"#\[([0-9, ]+)\]", line)
    require(len(rows) == 3, "Expected three terminal graphs")
    return [chr(63 + n) + "".join(chr(63 + int(x)) for x in row.split(","))
            for n, row in enumerate(rows, start=21)]


def proof_data():
    data = archive("Proofs-and-checks.zip")
    for prefix, path in (("lean/selected/", "lean/"),
                         ("proofs/standalone_v6_core/", "lean/standalone/")):
        matches = {k: b for k, b in data.items() if k.startswith(prefix)}
        require(matches, prefix)
        for k, b in matches.items():
            require((ROOT / path / k.removeprefix(prefix)).read_bytes() == b, k)
    target = data["proofs/d9-d10/reference/l11"].decode().splitlines()
    require(target == data["regenerated/l11"].decode().splitlines(), "Regenerated graphs")
    js = data["lean/verify_v6_source_data.mjs"].decode().split("const source=", 1)[1]
    require([v["g"] for v in json.JSONDecoder().raw_decode(js)[0]] == target, "JS graphs")
    for k in ("lean/selected/ContactProofs/PaperA/V6TerminalData.lean",
              "proofs/standalone_v6_core/V6CoreTerminalExpanded.lean"):
        require(graph_strings(data[k]) == target, k)
    print("Terminal graph6 strings agree across both lists, JavaScript and both Lean tables")


def recorded_build():
    base = ROOT / "formal"
    modules = {".".join(p.relative_to(base).with_suffix("").parts)
               for p in (base / "ContactProofs").rglob("*.lean")}
    imports = (base / "ContactProofs.lean").read_text(encoding="utf8").splitlines()
    require(len(modules) == 868 and {"import " + m for m in modules} == set(imports),
            "Library import list")
    log = (base / "BUILD-LOG.txt").read_text(encoding="utf8")
    h = digest((base / "ContactProofs/Statements.lean").read_bytes())
    require("Statements.lean sha256 " + h in log, "Statements digest")
    lines = (base / "theorems.txt").read_text(encoding="utf8").splitlines()
    names = [s.rsplit(" : ", 1)[-1].lstrip("@") for s in lines if s and not s.startswith("#")]
    results = re.findall(r"^PASS .*? (\S+) \['Classical.choice', 'Quot.sound', 'propext'\]$", log, re.M)
    require(len(names) == len(set(names)) == 73 and sorted(results) == sorted(names)
            and log.rstrip().endswith("ALL PASS 73 theorems\nexit status 0"), "Build record")
    print("868 module imports and 73 recorded axiom checks matched. No Lean build invoked.")


def main():
    records = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    expected = {"Paper-A.pdf", "Technical-companion.pdf", "Supplement.pdf", "Article-source.zip", "Proofs-and-checks.zip"}
    for row in records:
        value, name = row.split("  ")
        expected.remove(name)
        require(digest((ROOT / name).read_bytes()) == value, name)
    require(not expected, "Incomplete checksums")
    article = archive("Article-source.zip")
    required = {"main.tex", "notes.tex", "main-numbers.tex", "check_numbers.py", "supplement.tex"}
    require(required <= article.keys(), "Missing article or companion source")
    with zipfile.ZipFile(ROOT / "Article-source.zip") as z:
        require(z.read("SHA256.json") == (ROOT / "article/SHA256.json").read_bytes(),
                "Article inventory differs from checkout")
    for k, b in article.items():
        require((ROOT / "article" / k).read_bytes() == b, k)
    proof_data()
    recorded_build()


if __name__ == "__main__":
    main()
