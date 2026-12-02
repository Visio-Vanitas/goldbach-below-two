import GoldbachBelowTwo.Distribution.RoughSWProof.Contour.EulerDeletion
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The centre value: `1/3 ≤ ‖L(3/2 + it, χ)‖ ≤ 3`

`norm_LSeries_le_of_norm_le_one`: an `L`-series with coefficients of norm `≤ 1` is bounded by
`1 + 1/(σ - 1)` on `Re s = σ > 1` (via `Contour.zeta_partial_le`).
At `σ = 3/2` this is `3`, applied to `χ` and to `χμ` (`LSeries.mul_mu_eq_one`).
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.BC

open Complex

theorem norm_LSeries_le_of_norm_le_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : ‖LSeries f s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine (tsum_of_norm_bounded hsum.hasSum fun n => ?_).trans (Contour.zeta_partial_le hs)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
  · have hpos : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
    exact div_le_div_of_nonneg_right (hf n) hpos.le

theorem norm_LFunction_centre_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    ‖DirichletCharacter.LFunction χ ⟨3 / 2, t⟩‖ ≤ 3 ∧
      ‖DirichletCharacter.LFunction χ ⟨3 / 2, t⟩‖⁻¹ ≤ 3 := by
  have hs : 1 < (⟨3 / 2, t⟩ : ℂ).re := by norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h3 : (1 : ℝ) + 1 / ((⟨3 / 2, t⟩ : ℂ).re - 1) = 3 := by norm_num
  have hχ : ∀ n, ‖(fun n : ℕ => χ n) n‖ ≤ 1 := fun n => χ.norm_le_one n
  have hχμ : ∀ n, ‖((fun n : ℕ => χ n) * fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) n‖
      ≤ 1 := by
    intro n
    simp only [Pi.mul_apply, norm_mul, Complex.norm_intCast]
    have h1 := χ.norm_le_one n
    have h2 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ n‖ * |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 * 1 := by
          gcongr
      _ = 1 := by ring
  have hA := norm_LSeries_le_of_norm_le_one hχ hs
  have hB := norm_LSeries_le_of_norm_le_one hχμ hs
  rw [h3] at hA hB
  refine ⟨hA, ?_⟩
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hinv : (LSeries (fun n : ℕ => χ n) ⟨3 / 2, t⟩)⁻¹ =
      LSeries ((fun n : ℕ => χ n) * fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
        ⟨3 / 2, t⟩ := inv_eq_of_mul_eq_one_right hmul
  rw [← norm_inv, hinv]
  exact hB

end GoldbachBelowTwo.Distribution.RoughSWProof.BC
