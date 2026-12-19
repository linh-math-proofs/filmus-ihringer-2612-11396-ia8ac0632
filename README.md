# Minimum Support of Low-Degree Boolean Functions on Grassmann Graphs

[![Palomar Verified (PALOMAR-2026-12-19-000220)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/filmus-ihringer-2612-11396-ia8ac0632/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/filmus-ihringer-2612-11396-ia8ac0632/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000220](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25106897](https://doi.org/10.5281/zenodo.25106897)  
**Source Problem:** [arXiv:2612.11396](https://arxiv.org/abs/2612.11396)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/filmus-ihringer-2612-11396-ia8ac0632/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/filmus-ihringer-2612-11396-ia8ac0632/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25106897)

We prove a conjecture of Yuval Filmus and Ferdinand Ihringer (arXiv:2612.11396, Section 7), originating in Remark 4.5 of Kiermaier, Mannaert, and Wassermann (2025), showing that the minimum support size m_q(n, k, d) of a nonempty Boolean function of degree at most d on the Grassmann graph J_q(n, k) equals the Gaussian binomial coefficient [n - d choose k - d]_q for every prime power q >= 2 and all integers n >= 2k >= 0 and 0 <= d <= k. In fact, we establish the sharp l_1/l_infinity bound sum_{Y in Omega_k(V)} f(Y) >= [n - d choose k - d]_q max_X f(X) for every nonnegative real function f of degree at most d, together with a self-contained d-intersecting equality criterion that classifies all minimizing Boolean families via the Complete Intersection Theorem for Vector Spaces of Frankl-Wilson (1986) and Tanaka (2006). The proof constructs the unique Stab_{GL(n, q)}(X)-invariant fractional q-Steiner dual certificate pinned at X, whose tail weights solve a d x d upper-triangular linear system proved strictly positive via a division-free adjacent-row Gaussian absorption identity.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (2,014 lines total), including the 148-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (148 lines, SHA-256 `cf21d8fcaaef67dc…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `GrassmannMinSupport.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `GrassmannMinSupport.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `GrassmannMinSupport.gaussBinom` | Gaussian binomial coefficient [a choose b]_q |
| `GrassmannMinSupport.SubspaceOfDim` | Omega_k(V), the set of k-dimensional subspaces of V = F_q^n |
| `GrassmannMinSupport.pencil` | [A] : Omega_k(V) -> R, indicator of the d-subspace star S_A = {Y in Omega_k(V) : A <= Y} |
| `GrassmannMinSupport.charFun` | 1_S : Omega_k(V) -> {0, 1}, characteristic function of a family S subset Omega_k(V) |
| `GrassmannMinSupport.HasDegreeLe` | f in Im_R(C^n_{kd}) = span_R{[A] : A in Omega_d(V)}, degree at most d |
| `GrassmannMinSupport.minNonemptySupportSize` | m_q(n, k, d), minimum size of a nonempty degree-<= d Boolean family |
| `GrassmannMinSupport.tailCount` | C_{r, s}, subspace-intersection slice count in Lemma 3 |
| `GrassmannMinSupport.tailWeight` | (w_0, ..., w_{d-1}), unique positive solution to sum_{s=r}^{d-1} C_{r, s} w_s = 1 in Lemma 4 |
| `GrassmannMinSupport.tailPart` | g_X : Omega_k(V) -> R_{>= 0}, tail part of the fractional q-Steiner certificate h_X = 1_{X} + g_X |
| `GrassmannMinSupport.dualCert_identity` | Exact dual inner-product identity (1/M) sum_Y f(Y) = f(X) + sum_{dim(X cap Y) < d} w_{dim(X cap Y)} f(Y) |
| `GrassmannMinSupport.nonneg_sum_ge_gaussBinom_mul` | Theorem 1(1), sharp nonnegative real l_1/l_infinity bound |
| `GrassmannMinSupport.conjecture_holds` | Theorem 1(2), exact minimum support m_q(n, k, d) = [n - d choose k - d]_q |
| `GrassmannMinSupport.min_support_d_intersecting` | Theorem 1(3), self-contained d-intersecting equality criterion |
| `GrassmannMinSupport.main_target` | Affirmative resolution of Filmus-Ihringer (Section 7) and Kiermaier-Mannaert-Wassermann (Remark 4.5) |

**Scope:** Proves GrassmannMinSupport.ConjectureStatement (with answer := true): for every finite field K (of prime-power cardinality q = Fintype.card K >= 2) and all natural numbers n, k, d with 2 * k <= n and d <= k, minNonemptySupportSize K n k d = gaussBinom (Fintype.card K) (n - d) (k - d). Also formalizes Theorem 1(1) (nonneg_sum_ge_gaussBinom_mul) and Theorem 1(3) (min_support_d_intersecting). Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** All of Theorem 1—including the Gaussian binomial arithmetic (GaussBasic.lean), the division-free adjacent-row positivity of the upper-triangular system (Lemma 4, TriangularPositivity.lean), the subspace-intersection counts (Lemma 3, SubspaceCounting.lean), the dual certificate identity, the sharp l_1/l_infinity bound, the exact minimum support equality m_q(n, k, d) = [n - d choose k - d]_q, and the d-intersecting equality criterion (Solution.lean)—is fully mechanized in Lean using only standard axioms. Corollary 2 (full classification of minimizing families importing the Complete Intersection Theorem for Vector Spaces of Frankl-Wilson 1986 and Tanaka 2006) and the concluding remark on n < 2k orthogonal-complement duality and (n, k, d) = (6, 3, 2) are prose-only in the Research Note.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-19-000220`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `cf21d8fcaaef67dc…`, `Defs.lean` `384b1b769f5ea896…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/filmus-ihringer-2612-11396-ia8ac0632
cd filmus-ihringer-2612-11396-ia8ac0632
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms GrassmannMinSupport.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`GaussBasic.lean`](GaussBasic.lean), [`SubspaceCounting.lean`](SubspaceCounting.lean), [`TriangularPositivity.lean`](TriangularPositivity.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_filmus_ihringer_2612_11396_ia8ac0632,
  author       = {Linh V. H. Le},
  title        = {Minimum Support of Low-Degree Boolean Functions on Grassmann Graphs},
  year         = {2026},
  doi          = {10.5281/zenodo.25106897},
  url          = {https://doi.org/10.5281/zenodo.25106897}
}
```
