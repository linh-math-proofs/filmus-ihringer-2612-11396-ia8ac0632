# Review guide: Minimum Support of Low-Degree Boolean Functions on Grassmann Graphs

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000220](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25106897](https://doi.org/10.5281/zenodo.25106897)
- **Source problem:** [arXiv:2612.11396](https://arxiv.org/abs/2612.11396)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 148 | `cf21d8fcaaef67dcb20a1475aed95d3371c38d884e57a083409cac3bd7a577a2` |
| [`Defs.lean`](Defs.lean) | 101 | `384b1b769f5ea896abf10bae6ecf638411f9cd5f3dcbe9e16fcecc4d833c30f4` |
| [`comparator.json`](comparator.json) | 15 | `9fe5ad1aa906e563220bcf4150ed43aebd087985f5f23fe0979c046a44dece66` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `GrassmannMinSupport.main_target`
- **Exported answer/definition(s):** `GrassmannMinSupport.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

/-!
# Challenge: Minimum Support Size of Low-Degree Boolean Functions on Grassmann Graphs

## Mathematical Model & Source Reference
This standalone challenge formalizes the open conjecture stated in:
- Yuval Filmus and Ferdinand Ihringer, *The Structure of Low Degree Boolean Functions on
  Grassmann Graphs*, arXiv:2612.11396v1 (2026), Section 6 (Small Families), Equation (6.1):
  > In Remark 4.5 of [KMW], Kiermaier, Mannaert, and Wassermann asked for the minimum size
  > of a nonempty family of degree at most `d`. They denote this number by `m_q(n, k, d)`.
  > Taking `L = 1` in Theorem 1.6 shows that for `q, d` fixed and `n - k, k` sufficiently large,
  > `m_q(n, k, d) = [n - d choose k - d]_q`. We believe that this is true in general.
- Michael Kiermaier, Jonathan Mannaert, and Alfred Wassermann, *The degree of functions in
  the Johnson and `q`-Johnson schemes*, J. Combin. Theory Ser. A 212 (2025) 105979
  (arXiv:2405.07572), Section 4, Remark 4.5.

Over a finite field `K = 𝔽_q` (`q = Fintype.card K`, a prime power `q ≥ 2`), let
`V(n, q) = (Fin n → K)` be the `n`-dimensional vector space over `K`. For `n ≥ 2k` and
`0 ≤ d ≤ k`, the Grassmann graph `J_q(n, k)` has vertex set `Ω_k^n` of `k`-dimensional
subspaces of `V(n, q)`. A function `f : Ω_k^n → ℝ` has degree at most `d` (`f ∈ Im(C^n_{kd})
= V_0^{nk} ⊕ ⋯ ⊕ V_d^{nk}`, Filmus–Ihringer Section 2.2, Eq. (2.6)) iff `f` lies in the
`ℝ`-linear span of the `d`-pencils `[A]` (`A ∈ Ω_d^n`), where `[A](X) = 1` if `A ≤ X` and `0`
otherwise. For a finite family `F ⊆ Ω_k^n`, its characteristic function is Boolean (`{0, 1}`-valued)
and its support size is `|F|`.

## Notation Dictionary
- `gaussBinom q n k` ↔ Gaussian binomial coefficient `[n choose k]_q` (Eq. (2.1))
- `SubspaceOfDim K n k` ↔ `Ω_k^n`, the set of `k`-dimensional subspaces of `V(n, q)`
- `pencil K n k A` ↔ `[A] : Ω_k^n → ℝ`, indicator of `k`-subspaces containing `A` (Eq. (2.6))
- `charFun K n k F` ↔ `χ_F : Ω_k^n → ℝ`, characteristic Boolean function of `F ⊆ Ω_k^n`
- `HasDegreeLe K n k d f` ↔ `f ∈ Im(C^n_{kd}) = V_0^{nk} ⊕ ⋯ ⊕ V_d^{nk}` (Section 2.2)
- `minNonemptySupportSize K n k d` ↔ `m_q(n, k, d)`, minimum size of a nonempty family of
  degree at most `d` (Section 6, Eq. (6.1))
- `ConjectureStatement` ↔ `∀ K n k d, 2 * k ≤ n → d ≤ k → m_q(n, k, d) = [n - d choose k - d]_q`
- `answer` ↔ ground `Bool` (`true` if `ConjectureStatement` holds, `false` if it fails)
-/

namespace GrassmannMinSupport

/-- The Gaussian binomial coefficient `[n choose k]_q`, defined recursively via the
`q`-Pascal identity `[n + 1 choose k + 1]_q = [n choose k]_q + q^(k + 1) * [n choose k + 1]_q`
(Filmus–Ihringer, Section 2.1, Eq. (2.1)). For any prime power `q = |K|` and `0 ≤ k ≤ n`,
this equals `|Ω_k^n|`, the number of `k`-dimensional subspaces of `V(n, q)`. -/
def gaussBinom (q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec
    (fun k => match k with | 0 => 1 | _ + 1 => 0)
    (fun _ ih k => match k with | 0 => 1 | k + 1 => ih k + q ^ (k + 1) * ih (k + 1))

/-- The type `Ω_k^n` of `k`-dimensional subspaces of `V(n, q) = (Fin n → K)`
(Filmus–Ihringer, Section 1.1 & Section 2.2). -/
abbrev SubspaceOfDim (K : Type) [Field K] (n k : ℕ) : Type :=
  { X : Submodule K (Fin n → K) // Module.finrank K X = k }

/-- The indicator function `[A] : Ω_k^n → ℝ` of all `k`-subspaces containing a fixed
subspace `A ≤ V(n, q)` (Filmus–Ihringer, Section 1.2 & Section 2.2, Eq. (2.6);
called a `d`-pencil when `dim(A) = d` in Kiermaier–Mannaert–Wassermann, Section 4). -/
noncomputable def pencil (K : Type) [Field K] (n k : ℕ) (A : Submodule K (Fin n → K)) :
    SubspaceOfDim K n k → ℝ :=
  Set.indicator { X : SubspaceOfDim K n k | A ≤ X.1 } (fun _ => (1 : ℝ))

/-- The characteristic (Boolean `{0, 1}`-valued) function `χ_F : Ω_k^n → ℝ` of a finite
family `F ⊆ Ω_k^n` of `k`-subspaces of `V(n, q)` (Filmus–Ihringer, Section 1.1 & Section 6). -/
noncomputable def charFun (K : Type) [Field K] (n k : ℕ)
    (F : Finset (SubspaceOfDim K n k)) : SubspaceOfDim K n k → ℝ :=
  Set.indicator (F : Set (SubspaceOfDim K n k)) (fun _ => (1 : ℝ))

/-- A function `f : Ω_k^n → ℝ` on the Grassmann graph `J_q(n, k)` has degree at most `d`
(`f ∈ Im(C^n_{kd}) = V_0^{nk} ⊕ ⋯ ⊕ V_d^{nk}` for `n ≥ 2k` and `d ≤ k`) if it lies in the
`ℝ`-linear span of the `d`-pencils `{ [A] | A ∈ Ω_d^n }`
(Filmus–Ihringer, Section 2.2, Eq. (2.6); Kiermaier–Mannaert–Wassermann, Section 4). -/
def HasDegreeLe (K : Type) [Field K] (n k d : ℕ) (f : SubspaceOfDim K n k → ℝ) : Prop :=
  f ∈ Submodule.span ℝ { g : SubspaceOfDim K n k → ℝ | ∃ A : SubspaceOfDim K n d, g = pencil K n k A.1 }

/-- The minimum cardinality `m_q(n, k, d)` of a nonempty family `F ⊆ Ω_k^n` of `k`-subspaces
of `V(n, q)` whose characteristic function has degree at most `d`
(Kiermaier–Mannaert–Wassermann, Remark 4.5; Filmus–Ihringer, Section 6, Eq. (6.1)). -/
noncomputable def minNonemptySupportSize (K : Type) [Field K] (n k d : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ F : Finset (SubspaceOfDim K n k),
    F.Nonempty ∧ HasDegreeLe K n k d (charFun K n k F) ∧ F.card = m }

/-- Filmus–Ihringer (Section 6, Eq. (6.1)) / Kiermaier–Mannaert–Wassermann (Remark 4.5):
for every finite field `K` (of cardinality `q = |K|`) and all `n, k, d : ℕ` with `n ≥ 2k` and
`d ≤ k`, the minimum size `m_q(n, k, d)` of a nonempty family of `k`-subspaces of `V(n, q)`
of degree at most `d` equals the Gaussian binomial coefficient `[n - d choose k - d]_q`. -/
def ConjectureStatement : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k d : ℕ),
    2 * k ≤ n → d ≤ k →
    minNonemptySupportSize K n k d = gaussBinom (Fintype.card K) (n - d) (k - d)

/-- Sanity anchor (paper values): checks exact Gaussian binomial counts referenced in
Filmus–Ihringer Figure 1 (`J_2(4, 2)` has 35 lines, 15 points, 7 lines per point) and
Section 1.1 (`J_3(4, 2)` has 130 lines). -/
theorem sanity_gaussBinom_paper_examples :
    gaussBinom 2 4 2 = 35 ∧ gaussBinom 2 3 1 = 7 ∧ gaussBinom 2 4 1 = 15 ∧ gaussBinom 3 4 2 = 130 := by
  sorry

/-- Sanity anchor (normalization): confirms `gaussBinom` satisfies the paper's `q`-number
product formula `[n choose k]_q * ∏_{i=1}^k [i]_q = ∏_{i=1}^k [n - i + 1]_q` for all
`q, n, k : ℕ` (Filmus–Ihringer, Section 2.1). -/
theorem sanity_gaussBinom_normalization (q n k : ℕ) :
    gaussBinom q n k * (Finset.range k).prod (fun i => (Finset.range (i + 1)).sum (fun j => q ^ j)) =
      (Finset.range k).prod (fun i => (Finset.range (n - i)).sum (fun j => q ^ j)) := by
  sorry

/-- Sanity anchor (positive boundary case): when `d = k` and `k ≤ n`, every nonempty family
has size `≥ 1` and singletons have degree `≤ k`, so `m_q(n, k, k) = [n - k choose 0]_q = 1`. -/
theorem sanity_d_eq_k_boundary (K : Type) [Field K] [Fintype K] (n k : ℕ) (hk : k ≤ n) :
    minNonemptySupportSize K n k k = gaussBinom (Fintype.card K) (n - k) (k - k) := by
  sorry

/-- Sanity anchor (non-vacuity & degree-0 count): in `J_q(2, 1)` over any finite field `K`,
`m_q(2, 1, 0) = [2 choose 1]_q = q + 1`, and there exists a nonempty family of degree `≤ 1`
that does NOT have degree `≤ 0`. -/
theorem sanity_degree_zero_nontrivial (K : Type) [Field K] [Fintype K] :
    minNonemptySupportSize K 2 1 0 = gaussBinom (Fintype.card K) (2 - 0) (1 - 0) ∧
      (∃ F : Finset (SubspaceOfDim K 2 1),
        F.Nonempty ∧ HasDegreeLe K 2 1 1 (charFun K 2 1 F) ∧ ¬ HasDegreeLe K 2 1 0 (charFun K 2 1 F)) := by
  sorry

/-- Sanity anchor (necessity of `n ≥ 2k` & signed linear combinations): in `J_q(3, 2)`
(`n = 3 < 4 = 2k`), a singleton `{H}` lies in the `ℝ`-span of `1`-pencils, so
`m_q(3, 2, 1) = 1 < q + 1 = [3 - 1 choose 2 - 1]_q`. -/
theorem sanity_requires_n_ge_2k (K : Type) [Field K] [Fintype K] :
    minNonemptySupportSize K 3 2 1 < gaussBinom (Fintype.card K) (3 - 1) (2 - 1) := by
  sorry

/-- Truth value of Filmus–Ihringer Equation (6.1) (`true` if `ConjectureStatement` holds,
`false` if there is a counterexample). Must be a ground `Bool` literal in `Solution.lean`. -/
def answer : Bool := sorry

/-- Main challenge target: decide whether `m_q(n, k, d) = [n - d choose k - d]_q` holds
for all finite fields `K` and all `2 * k ≤ n`, `d ≤ k` (Filmus–Ihringer, Section 6, Eq. (6.1)). -/
theorem main_target : if answer then ConjectureStatement else ¬ ConjectureStatement := by
  sorry

end GrassmannMinSupport
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves GrassmannMinSupport.ConjectureStatement (with answer := true): for every finite field K (of prime-power cardinality q = Fintype.card K >= 2) and all natural numbers n, k, d with 2 * k <= n and d <= k, minNonemptySupportSize K n k d = gaussBinom (Fintype.card K) (n - d) (k - d). Also formalizes Theorem 1(1) (nonneg_sum_ge_gaussBinom_mul) and Theorem 1(3) (min_support_d_intersecting). Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** All of Theorem 1—including the Gaussian binomial arithmetic (GaussBasic.lean), the division-free adjacent-row positivity of the upper-triangular system (Lemma 4, TriangularPositivity.lean), the subspace-intersection counts (Lemma 3, SubspaceCounting.lean), the dual certificate identity, the sharp l_1/l_infinity bound, the exact minimum support equality m_q(n, k, d) = [n - d choose k - d]_q, and the d-intersecting equality criterion (Solution.lean)—is fully mechanized in Lean using only standard axioms. Corollary 2 (full classification of minimizing families importing the Complete Intersection Theorem for Vector Spaces of Frankl-Wilson 1986 and Tanaka 2006) and the concluding remark on n < 2k orthogonal-complement duality and (n, k, d) = (6, 3, 2) are prose-only in the Research Note.
- **Statement divergences from source paper:** Three transparent alignment notes between the Lean formalization and the Research Note: (1) All three parts of Theorem 1 are formalized in Lean with exact quantifiers (2 * k <= n and d <= k over any finite field K), while Corollary 2 (complete classification of minimizers via the Complete Intersection Theorem for Vector Spaces of Frankl-Wilson 1986 and Tanaka 2006) and the concluding remark on orthogonal-complement duality (n < 2k) and (n, k, d) = (6, 3, 2) are prose-only in the Research Note. (2) In SubspaceCounting.lean, the subspace-intersection count C_{r, s} (Lemma 3) is proved from scratch by zero-quotient tuple double counting (card_extSubspaces), whereas the Research Note cites Lemma 2.2(i) of Filmus-Ihringer (arXiv:2612.11396) for the extension count. (3) Doc-comments in Defs.lean and Challenge.lean refer to Section 6 / Equation (6.1) / Theorem 1.6 of arXiv:2612.11396v1, whereas the source LaTeX numbers these Section 7 (Small Families) and Theorem 1.8; the formalized mathematical definitions and ConjectureStatement match the source paper verbatim.

## 3. Proof architecture and module map

Defs.lean defines Gaussian binomial coefficients, k-subspaces of F_q^n, d-pencils, degree-<= d functions, minNonemptySupportSize, and ConjectureStatement. GaussBasic.lean proves the Gaussian absorption identity, basis-counting product identity, and diagonal positivity of tailCount (C_{r, s}). TriangularPositivity.lean constructs tailWeight by back-substitution and proves strict positivity via the adjacent-row natural-number identity, step-1 diagonal dominance, and 2 x 2 total positivity. SubspaceCounting.lean establishes |Omega_k(V)|, |S_A|, and the slice count C_{r, s} by zero-quotient tuple double counting, and Solution.lean assembles the pinned dual certificate h_X to prove the exact dual identity, Theorem 1(1)–(3), and main_target.

Total Lean source: **6 modules** (**2,014 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 148 | Challenge: Minimum Support Size of Low-Degree Boolean Functions on Grassmann Graphs — `gaussBinom` (L56), `SubspaceOfDim` (L63), `pencil` (L69), `charFun` (L75), `HasDegreeLe` (L83), `minNonemptySupportSize` (L89), +8 more |
| [`Defs.lean`](Defs.lean) | 101 | Minimum Support Size of Low-Degree Boolean Functions on Grassmann Graphs — `gaussBinom` (L55), `SubspaceOfDim` (L62), `pencil` (L68), `charFun` (L74), `HasDegreeLe` (L82), `minNonemptySupportSize` (L88), +1 more |
| [`GaussBasic.lean`](GaussBasic.lean) | 276 | GaussBasic: Arithmetic of Gaussian Binomial Coefficients — `gaussBinom_zero_right` (L31), `gaussBinom_succ_succ` (L35), `gaussBinom_eq_zero_of_lt` (L40), `gaussBinom_self` (L56), `gaussBinom_pos` (L64), `gaussBinom_absorption` (L178), +3 more |
| [`Solution.lean`](Solution.lean) | 407 | Solution: Minimum Support of Low-Degree Boolean Functions on Grassmann Graphs — `tailPart` (L50), `dualCert_identity` (L190), `nonneg_sum_ge_gaussBinom_mul` (L259), `min_support_d_intersecting` (L295), `conjecture_holds` (L351), `answer` (L400), +1 more |
| [`SubspaceCounting.lean`](SubspaceCounting.lean) | 638 | SubspaceCounting: Zero-Quotient Subspace-Intersection Counting — `card_subspaceOfDim` (L397), `exists_subspaceOfDim` (L415), `card_star` (L424), `card_tail_slice` (L448) |
| [`TriangularPositivity.lean`](TriangularPositivity.lean) | 444 | TriangularPositivity: Division-Free Positivity of the Dual Incidence System — `tailWeightStep` (L237), `tailWeight` (L260), `tailWeight_sum_eq_one` (L432), `tailWeight_pos` (L439) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-19-000220`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000220&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms GrassmannMinSupport.main_target'
```
