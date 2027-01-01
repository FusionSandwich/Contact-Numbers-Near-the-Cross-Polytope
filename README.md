# Contact numbers near the cross-polytope

**Exact values, maximal configurations and rigidity**

Joshua Smandych · 1 January 2027 · Preprint

[Paper (57 pages)](Paper-A.pdf) · [Technical companion (13 pages)](Technical-companion.pdf) · [Verification guide (3 pages)](Supplement.pdf) · [LaTeX sources](Article-source.zip) · [Proofs and checks](Proofs-and-checks.zip) · [SHA-256](SHA256SUMS)

How many pairs can touch among $2d+k$ congruent balls with disjoint interiors in dimension $d$? Corollary 1.5 gives the maximum for every positive dimension and $1\leq k\leq 4$. It lists the small dimensions and gives a single formula from dimension eight. The correction to the number of contacts depends on whether $d+1$ is an odd square. In the unrestricted four-addition stability theorem from dimension 29, the exceptional exponent depends on whether $d$ is an odd square.

## Reading the paper

Start with **Corollary 1.5** for the counts and the small-dimensional table. Theorems 1.2, 12.1 and 18.1 describe the classification results. Theorem 23.1 gives the exponent dichotomy for four additions.

| Document | Contents |
|---|---|
| [Main article](Paper-A.pdf) | Exact values, classifications, rigidity and stability. Appendices A–C give the one-addition proof, the classical cases and the proof index. |
| [Technical companion](Technical-companion.pdf) | S1–S3 give explicit recovery estimates. S4–S5 treat sharp rates and examples. S6 gives a second proof for two additions. S7 describes the exact checks. |
| [Electronic supplement](Supplement.pdf) | Dimension-by-dimension budgets, the rank obstruction and reproduction commands for [the proof archive](Proofs-and-checks.zip). |

The companion uses S-prefixed numbers internally. Unprefixed theorem and equation numbers refer to the matching main paper. The earlier single-document edition remains in [the repository history](https://github.com/FusionSandwich/Contact-Numbers-Near-the-Cross-Polytope/tree/e2980db1e7fb5550bb100f63ace54c23b5faf938).

## Reading the proofs

* [Appendix C](article/appendices/v6_source_chain.tex) indexes the dimension-specific proofs in **Proofs-and-checks.zip**. This archive is part of the paper. It includes the companion arguments, exact programs, graph lists and worker records.
* [The Lean library](formal) proves the contact counts by a separate route. Start with [the statement](formal/ContactProofs/PaperA/AllStatement.lean) and [the proof](formal/ContactProofs/PaperA/AllDimensions.lean). The recorded Linux build checked 73 declarations. The library uses its own finite arguments.
* [The smaller Lean project](lean) follows selected parts of the computational proof, including the dimension-nine obstruction and explicit witnesses. Its assembly theorems have additional hypotheses. Build the two projects in separate directories.

## Reproducing the results

From the root of a clean checkout, run `python -IBS -X utf8 verify_release.py` with Python 3.12. This checks the five distribution hashes, both archive inventories, the matching article and selected Lean sources, the three terminal graphs in five representations and the library's recorded theorem list. It does not invoke Lean.

Extract **Proofs-and-checks.zip** to an empty directory. From inside that directory, with Python 3.12 and Node.js 24 available, run

```sh
python -IBS -X utf8 verify.py
python -IBS -X utf8 short.py
```

Keep logs outside the extraction. The first command validates the recorded search, including the worker partitions and the terminal tests. The second also runs the compact finite checks. The archive README gives the separate Linux procedure for a new enumeration from level five, including the nauty and C++ requirements. Both graph-search implementations use nauty.

For typesetting, use a disposable copy of [article](article) or extract **Article-source.zip**. Run the following commands there with Tectonic and its TeX bundle available.

```sh
tectonic --untrusted --keep-intermediates main.tex
python -IBS -X utf8 check_numbers.py
tectonic --untrusted --keep-intermediates notes.tex
tectonic --untrusted --keep-intermediates supplement.tex
```

The proof archive also documents the companion TeX files and the generation of the auxiliary fragments using `main.aux`. The paper and technical companion give the current statements. See [the build instructions](article/README.txt) for updating cross-references after renumbering.

## Verification for this edition

| Material | Check performed |
|---|---|
| Paper, technical companion and guide | Two builds, including a clean extraction, matched on all 73 pages at 72 dpi. All 32 distinct references from the companion to the article matched. The auxiliary fragments also compiled. |
| Computational proofs | The compact suite passed from the distributed archive. It checked the stored breadth-first enumeration, including all 28 worker records. It repeated the terminal and independent tail checks. The complete search from level five was run in the earlier computation. |
| Selected Lean project | The 15 unchanged Lean files were checked for the first edition with Lean 4.36.0 and the pinned dependencies. The 58 printed axiom reports agreed with the archive. The compiler also reported deprecation and style warnings. |
| Separate Lean library | The 868 module imports, source files, comparison file and the original record for 73 declarations were checked. The full library build is an earlier result. See [reproduction instructions](formal/README.md). |

## Rights and attribution

See [the license](LICENSE), [rights notice](RIGHTS_NOTICE.txt) and [attribution](ATTRIBUTION.md). The author's original contributions, including the Lean sources, are offered under MIT + NO CLAUDE (MITNC-1.0) to the extent of the rights held by the author. Third-party material retains its own terms. The paper describes the use of AI in the declarations.
