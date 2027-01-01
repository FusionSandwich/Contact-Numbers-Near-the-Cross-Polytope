Contact numbers near the cross-polytope
Joshua Smandych · 1 January 2027

Use a writable copy of this directory and Tectonic with its TeX bundle.
Compile from this directory in the following order.

    tectonic --untrusted --keep-intermediates main.tex
    python -IBS -X utf8 check_numbers.py
    tectonic --untrusted --keep-intermediates notes.tex
    tectonic --untrusted --keep-intermediates supplement.tex

main.tex is the paper. notes.tex is the technical companion. supplement.tex
is the short verification guide. The companion uses S-prefixed numbers
internally and imports the paper's numbers from main-numbers.tex.
After renumbering, compile main.tex, run check_numbers.py --refresh and
recompile notes.tex. Review the S-prefixed references in the paper too.

Proofs-and-checks.zip is a separate part of the distribution. See Appendix C
of the paper and Section S7 of the companion for the proof index and scripts.
Use a clean extraction of that archive when running the checks.

The repository includes both Lean projects, the distribution checksums,
and the verification instructions.
https://github.com/FusionSandwich/Contact-Numbers-Near-the-Cross-Polytope

See LICENSE, RIGHTS_NOTICE.txt and ATTRIBUTION.md for the terms and credits.
