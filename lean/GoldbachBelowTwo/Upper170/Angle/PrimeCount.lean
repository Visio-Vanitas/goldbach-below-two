import GoldbachBelowTwo.Upper170.Angle.Fiber
import Mathlib.NumberTheory.PrimeCounting

/-!
# The fiber count as a prime-counting difference (proved)

`#angleFiber b N r ≤ π(M_r) - π'(r)` with `M_r = min((N-1)/r, ⌊r^{1/b}⌋)` (truncated
subtraction; `π'(r) = π(r-1)`), hence
`#excludedPairs b N ≤ ∑_{r prime, r² < N} (π(M_r) - π(r-1))`.
-/

open Finset

namespace GoldbachBelowTwo.Upper170

/-- The upper end of the fiber over `r`. -/
noncomputable def angleTop (b : ℝ) (N r : ℕ) : ℕ := min ((N - 1) / r) ⌊(r : ℝ) ^ b⁻¹⌋₊

theorem angleFiber_card_le (b : ℝ) (N r : ℕ) :
    (angleFiber b N r).card ≤ Nat.primeCounting (angleTop b N r) - Nat.primeCounting' r := by
  classical
  rcases (angleFiber b N r).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  have hqm : r ≤ angleTop b N r := by
    simp only [angleFiber, Finset.mem_filter, Finset.mem_Icc] at hq
    exact hq.1.1.trans hq.1.2
  have hdis : Disjoint (angleFiber b N r) (Nat.primesBelow r) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [angleFiber, Finset.mem_filter, Finset.mem_Icc] at hp
    have := Nat.lt_of_mem_primesBelow hp'
    omega
  have hsub : angleFiber b N r ∪ Nat.primesBelow r ⊆ Nat.primesLE (angleTop b N r) := by
    intro p hp
    rw [Finset.mem_union] at hp
    rw [Nat.mem_primesLE]
    rcases hp with hp | hp
    · simp only [angleFiber, Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.1.2, hp.2⟩
    · rw [Nat.mem_primesBelow] at hp
      exact ⟨by unfold angleTop at hqm ⊢; omega, hp.2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Nat.primesBelow_card_eq_primeCounting',
    Nat.primesLE_card_eq_primeCounting] at this
  omega

theorem card_excludedPairs_le_primeCounting {b : ℝ} (hb : 0 < b) (N : ℕ) :
    (excludedPairs b N).card ≤ ∑ r ∈ angleSmall N,
      (Nat.primeCounting (angleTop b N r) - Nat.primeCounting' r) :=
  (card_excludedPairs_le_sum hb N).trans (Finset.sum_le_sum fun r _ => angleFiber_card_le b N r)

end GoldbachBelowTwo.Upper170
