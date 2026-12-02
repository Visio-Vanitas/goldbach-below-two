import Mathlib

/-!
# T10 (remainder sum, Rankin-type bound)

`∑_{t ⊆ P, ∏ t ≤ x} c^{|t|} ≤ x ∏_{p ∈ P} (1 + c/p)`. With `c = 6` this bounds the Selberg
remainder `∑_{d < ξ², d ∣ P(z)} 3^{ω(d)} ρ(d)` (as `3^{ω(d)} ρ(d) ≤ 6^{ω(d)}`, see
`RhoBound.lean`) by `ξ² ∏_{p≤z}(1 + 6/p)`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

theorem sum_powerset_pow_le (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (c x : ℝ) (hc : 0 ≤ c)
    (hx : 0 ≤ x) :
    ∑ t ∈ P.powerset.filter (fun t : Finset ℕ => (∏ p ∈ t, (p : ℝ)) ≤ x), c ^ t.card ≤
      x * ∏ p ∈ P, (1 + c / p) := by
  have hpos : ∀ t ∈ P.powerset, 0 < ∏ p ∈ t, (p : ℝ) := fun t ht =>
    prod_pos fun p hp => by exact_mod_cast hP p (mem_powerset.1 ht hp)
  calc ∑ t ∈ P.powerset.filter (fun t : Finset ℕ => (∏ p ∈ t, (p : ℝ)) ≤ x), c ^ t.card
      ≤ ∑ t ∈ P.powerset.filter (fun t : Finset ℕ => (∏ p ∈ t, (p : ℝ)) ≤ x),
          x * (c ^ t.card / ∏ p ∈ t, (p : ℝ)) := by
        apply sum_le_sum
        intro t ht
        rw [mem_filter] at ht
        have h0 := hpos t ht.1
        rw [mul_div_assoc', le_div_iff₀ h0]
        rw [mul_comm x]; exact mul_le_mul_of_nonneg_left ht.2 (pow_nonneg hc _)
    _ ≤ ∑ t ∈ P.powerset, x * (c ^ t.card / ∏ p ∈ t, (p : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro t ht _
        exact mul_nonneg hx (div_nonneg (pow_nonneg hc _) (hpos t ht).le)
    _ = x * ∏ p ∈ P, (1 + c / p) := by
        rw [← mul_sum]
        congr 1
        have := prod_add (fun p : ℕ => c / (p : ℝ)) (fun _ => (1 : ℝ)) P
        simp only [prod_const_one, mul_one] at this
        rw [show (∏ p ∈ P, (1 + c / (p : ℝ))) = ∏ p ∈ P, (c / (p : ℝ) + 1) from
          prod_congr rfl fun _ _ => add_comm _ _, this]
        refine sum_congr rfl fun t _ => ?_
        rw [prod_div_distrib, prod_const]

end GoldbachBelowTwo.Distribution.WP57.T10
