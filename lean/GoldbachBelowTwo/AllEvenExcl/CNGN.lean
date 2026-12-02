import GoldbachBelowTwo.Analytic.AllEvenLoss

/-!
# `C_N G_N(Q) ≥ C_2 G_*(Q)` (paper §4.2, cancellation over all prime divisors)
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

theorem C2_Gstar_le_CN_GN {N : ℕ} (hN : N ≠ 0) (Q : ℝ) :
    C2 * Gstar Q ≤ CN N * GN N Q := by
  have h := GN_ge hN Q
  have hprod : (∏ ℓ ∈ oddPF N, locRatio ℓ) *
      ∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) : ℝ) = 1 := by
    unfold oddPF
    rw [← prod_mul_distrib]
    refine prod_eq_one (fun ℓ hℓ => ?_)
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (mem_filter.mp hℓ).2
    unfold locRatio
    field_simp [show (ℓ : ℝ) - 2 ≠ 0 by linarith, show (ℓ : ℝ) - 1 ≠ 0 by linarith]
  have hP : 0 ≤ ∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) : ℝ) :=
    prod_nonneg (fun ℓ hℓ => by
      have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (mem_filter.mp hℓ).2
      apply div_nonneg <;> linarith)
  have hC := C2_pos
  unfold CN
  calc C2 * Gstar Q = C2 * (Gstar Q * ((∏ ℓ ∈ oddPF N, locRatio ℓ) *
        ∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) : ℝ))) := by
          rw [hprod, mul_one]
    _ = C2 * (∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) : ℝ)) *
        (Gstar Q * ∏ ℓ ∈ oddPF N, locRatio ℓ) := by ring
    _ ≤ C2 * (∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) : ℝ)) *
        GN N Q := mul_le_mul_of_nonneg_left h (by positivity)

end GoldbachBelowTwo.AllEvenExcl
