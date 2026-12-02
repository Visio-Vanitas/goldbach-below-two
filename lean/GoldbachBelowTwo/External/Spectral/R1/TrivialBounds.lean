import GoldbachBelowTwo.External.Spectral.R1.Split

/-!
# R1, step 3: trivial bounds used in the zero-frequency and tail estimates

* `norm_ePhase` : `|e(k/c)| = 1`.
* `norm_poissonKl_le` : `|K(h;c)| ≤ c` (the bound `|S| ≤ c` of `kernel.md`, tail step).
* `norm_psiHat_le` : for a `Bump ψ`, `|ψ̂(ξ)| ≤ 2` (support in `[1/2,5/2]`, `0 ≤ ψ ≤ 1`).
-/

open Complex Finset MeasureTheory
open scoped FourierTransform

namespace GoldbachBelowTwo.Spectral.R1

open GoldbachBelowTwo.Spectral

theorem norm_ePhase (c : ℕ) (k : ZMod c) : ‖ePhase c k‖ = 1 := by
  unfold ePhase
  rw [show (2 * (Real.pi : ℂ) * I * (((k.val : ℝ) / c : ℝ) : ℂ)) =
      ((2 * Real.pi * ((k.val : ℝ) / c) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_poissonKl_le (n : ℤ) (z c : ℕ) (h : ℤ) : ‖poissonKl n z c h‖ ≤ c := by
  unfold poissonKl
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ePhase, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_filter_le _ _).trans (card_range c).le

theorem norm_psiHat_le {ψ : ℝ → ℝ} (hψ : Bump ψ) (ξ : ℝ) : ‖psiHat ψ ξ‖ ≤ 2 := by
  unfold psiHat
  refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
  have hle : ∀ t : ℝ, ‖((ψ t : ℝ) : ℂ)‖ ≤ (Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator 1 t := by
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg t)]
    by_cases h0 : ψ t = 0
    · rw [h0]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
    · rw [Set.indicator_of_mem (hψ.supp t h0)]; exact hψ.le_one t
  have hint : Integrable ((Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  calc ∫ t, ‖((ψ t : ℝ) : ℂ)‖ ≤ ∫ t, (Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (1 : ℝ → ℝ) t :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 := by
        rw [integral_indicator measurableSet_Icc]
        simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one]
        rw [measureReal_restrict_apply_univ, Real.volume_real_Icc]; norm_num

end GoldbachBelowTwo.Spectral.R1
