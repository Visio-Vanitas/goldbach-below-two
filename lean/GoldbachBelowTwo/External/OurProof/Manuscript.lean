import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-!
# Our-Proof (Li–Shen §2, §3): counting objects and the two propositions

Transcribed from the Our-Proof Lean formalization of Li–Shen, *The global 1+2 Goldbach
conjecture*, §2–§3 (`ChenSections/Manuscript.lean`, Lean 4.35 / Mathlib 56a00585, Overleaf
revision `4bd2d5e9`), reused with the authors' permission. The definitions below are the
Our-Proof definitions verbatim (namespace `ChenSections.Manuscript` renamed to
`GoldbachBelowTwo.OurProof`); `prime_or_distinct_semiprime` is their proof verbatim.

* `LowerProposition`  : Proposition `first-paper` (§2), the first cell `42.83 ≤ log N ≤ 43`;
  proved in Our-Proof as `ChenSections.section_two_under_grh`.
* `UpperProposition`  : Proposition `tail` (§3) with the Our-Proof Lean coefficient `.0059`;
  proved in Our-Proof as `ChenSections.section_three_under_grh`.
* `UpperPropositionSharp` : the same statement with coefficient `.0127` (the retuned AP error
  constant `κ = 3.855` on `log x ≥ 4600`; "Option A" of the reuse plan).

Nothing here is proved about these propositions; they are consumed as premises in
`External/OurProof/Bridges.lean`.
-/

namespace GoldbachBelowTwo.OurProof

open scoped BigOperators Classical
noncomputable section

def countedPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun p => p.Prime ∧ 2 ≤ N - p ∧
    Squarefree (N - p) ∧ (N - p).primeFactorsList.length ≤ 2

def lowerWeight (N : ℕ) : ℝ :=
  ∑ p ∈ (countedPrimes N).filter (fun p => p.Coprime N),
    Real.log (p : ℝ) * (p / (N : ℝ)) * (1 - p / (N : ℝ))

def lowerProduct (N : ℕ) : ℝ :=
  ∏ p ∈ ((Finset.range (⌊Real.exp (65 / 16 : ℝ)⌋₊ + 1)).filter
    (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N)), (1 - 1 / ((p : ℝ) - 1))

abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}

def singularSeries (N : ℕ) : ℝ :=
  2 * Real.exp (-Real.eulerMascheroniConstant) *
    (∏' p : OddPrime, (1 - 1 / (((p.val : ℝ) - 1) ^ 2))) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Proposition `first-paper` (Li–Shen §2), verbatim. -/
def LowerProposition : Prop :=
  ∀ N : ℕ, Even N → 42.83 ≤ Real.log N → Real.log N ≤ 43 →
    0.008 * ((N : ℝ) / 6) * lowerProduct N < lowerWeight N

/-- Proposition `tail` (Li–Shen §3) with the Our-Proof Lean coefficient `.0059`, verbatim. -/
def UpperProposition : Prop :=
  ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
    0.0059 * singularSeries N * N / (Real.log N)^2 < (countedPrimes N).card

/-- Proposition `tail` with coefficient `.0127` (Option A: AP constant `κ = 3.855`). -/
def UpperPropositionSharp : Prop :=
  ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
    0.0127 * singularSeries N * N / (Real.log N)^2 < (countedPrimes N).card

/-- The at-most-two count retains multiplicity and the semiprime factors are distinct
(Our-Proof's proof, verbatim). -/
theorem prime_or_distinct_semiprime {m : ℕ} (hm : 2 ≤ m) (hs : Squarefree m)
    (hΩ : m.primeFactorsList.length ≤ 2) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r := by
  have hprod := Nat.prod_primeFactorsList (n := m) (by omega)
  have hnodup := hs.nodup_primeFactorsList
  have hall : ∀ p ∈ m.primeFactorsList, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  generalize he : m.primeFactorsList = l at hprod hnodup hall hΩ
  cases l with
  | nil => simp at hprod; omega
  | cons q rest =>
    cases rest with
    | nil =>
      have hq := hall q (by simp)
      simp at hprod
      exact Or.inl (hprod ▸ hq)
    | cons r rest =>
      cases rest with
      | nil =>
        right
        refine ⟨q, r, hall q (by simp), hall r (by simp), ?_, ?_⟩
        · simpa using hnodup
        · simpa using hprod.symm
      | cons t tail => simp at hΩ

end

end GoldbachBelowTwo.OurProof
