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
