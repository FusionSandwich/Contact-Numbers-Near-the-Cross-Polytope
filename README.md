# Contact numbers near the cross-polytope

**Exact values, maximal configurations and rigidity**

Joshua Smandych · 1 January 2027 · Preprint

[Paper (72 pages)](Paper-A.pdf) · [Electronic supplement (3 pages)](Supplement.pdf) · [LaTeX sources](Article-source.zip) · [Proofs and checks](Proofs-and-checks.zip) · [SHA-256](SHA256SUMS)

How many pairs can touch among $2d+k$ congruent balls with disjoint interiors in dimension $d$? Corollary 1.5 gives the maximum for every positive dimension and $1\leq k\leq 4$. It lists the small dimensions and gives a single formula from dimension eight. The correction to the number of contacts depends on whether $d+1$ is an odd square. In the unrestricted four-addition stability theorem from dimension 29, the exceptional exponent depends on whether $d$ is an odd square.

## Reading the proofs

* [Appendix E](article/appendices/v6_source_chain.tex) indexes the dimension-specific proofs in **Proofs-and-checks.zip**. This archive is part of the paper. It includes the companion arguments, exact programs, graph lists and worker records.
* [The Lean library](formal) proves the contact counts by a separate route. Start with [the statement](formal/ContactProofs/PaperA/AllStatement.lean) and [the proof](formal/ContactProofs/PaperA/AllDimensions.lean). The recorded Linux build checked 73 declarations. The library uses its own finite arguments.
* [The smaller Lean project](lean) follows selected parts of the computational proof, including the dimension-nine obstruction and explicit witnesses. Its assembly theorems have additional hypotheses. Build the two projects in separate directories.

## Reproducing the results

From the root of a clean checkout, run `python -IBS -X utf8 verify_release.py` with Python 3.12. This checks the four distribution hashes, both archive inventories, the matching article and selected Lean sources, the three terminal graphs in five representations and the library's recorded theorem list. It does not invoke Lean.

Extract **Proofs-and-checks.zip** to an empty directory. From inside that directory, with Python 3.12 and Node.js 24 available, run

```sh
python -IBS -X utf8 verify.py
python -IBS -X utf8 short.py
```

Keep logs outside the extraction. The first command validates the recorded search, including the worker partitions and the terminal tests. The second also runs the compact finite checks. The archive README gives the separate Linux procedure for a new enumeration from level five, including the nauty and C++ requirements. Both graph-search implementations use nauty.

For typesetting, use a disposable copy of [article](article) or extract **Article-source.zip**. Run the following commands there with Tectonic and its TeX bundle available.

```sh
tectonic --untrusted --keep-intermediates main.tex
tectonic --untrusted --keep-intermediates supplement.tex
```

The proof archive also documents the companion TeX files and the generation of the auxiliary fragments using `main.aux`. The integrated paper gives the current theorem statements.

## Verification for this edition

| Material | Check performed |
|---|---|
| Paper and supplement | Compiled twice, including a clean extraction. All pages matched at 72 dpi. The three companion TeX documents and the auxiliary fragments also compiled. |
| Computational proofs | The compact suite passed from the distributed archive. It checked the stored breadth-first enumeration, including all 28 worker records. It repeated the terminal and independent tail checks. The complete search from level five was run in the earlier computation. |
| Selected Lean project | All 15 Lean files were checked again with Lean 4.36.0 and the pinned dependencies. The 58 printed axiom reports agreed with the archive. The compiler also reported deprecation and style warnings. |
| Separate Lean library | The 868 module imports, source files, comparison file and the original record for 73 declarations were checked. The full library build is an earlier result. See [reproduction instructions](formal/README.md). |

## Rights and attribution

See [the license](LICENSE), [rights notice](RIGHTS_NOTICE.txt) and [attribution](ATTRIBUTION.md). The author's original contributions, including the Lean sources, are offered under MIT + NO CLAUDE (MITNC-1.0) to the extent of the rights held by the author. Third-party material retains its own terms. The paper describes the use of AI in the declarations.
