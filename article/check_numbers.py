"""Compare technical companion references against the compiled paper."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parent


def read(name):
    return (ROOT / name).read_text(encoding="utf8")


def expected():
    parts = re.findall(r"\\input\{((?:sections|appendices)/[^}]+)\}", read("notes.tex"))
    tex = "\n".join(read(k + ".tex") for k in parts)
    refs = set(re.findall(r"\\ref\*\{([^}]+)\}", tex))
    if not refs:
        raise ValueError("No external references found")
    pairs = re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}", read("main.aux"), re.M)
    numbers = dict(pairs)
    if len(numbers) != len(pairs) or not refs <= numbers.keys():
        raise ValueError(f"Duplicate labels or missing numbers in main.aux: {refs - numbers.keys()}")
    rows = [r"\newlabel{" + k + "}{{" + numbers[k] + "}{}{}{}{}}" for k in sorted(refs)]
    return "% Numbers imported from the matching main.aux.\n" + "\n".join(rows) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true", help="rewrite main-numbers.tex")
    args = parser.parse_args()
    text = expected()
    if args.refresh:
        (ROOT / "main-numbers.tex").write_text(text, encoding="utf8", newline="\n")
    if text != read("main-numbers.tex"):
        raise SystemExit("Stale companion references. Review main.aux and run with --refresh.")
    print(f"Matched {len(text.splitlines()) - 1} distinct references to the main paper.")
