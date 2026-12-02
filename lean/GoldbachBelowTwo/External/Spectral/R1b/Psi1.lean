import GoldbachBelowTwo.External.Spectral.R1.ExplicitBump
import GoldbachBelowTwo.External.Spectral.R1.Split

/-!
# R1b, step 2: a fully explicit majorant `ψ₁` with `∫ ψ₁ = 3/2`

`R1.ψ₀` is a Mathlib `ContDiffBump`, whose profile is `someContDiffBumpBase ℝ`, i.e. chosen by
`Nonempty.some` (`Classical.choice`). Its values on `1/2 < |x - 3/2| < 1` are therefore not
determined, so neither `∫ ψ₀ = 3/2` nor any explicit derivative bound is provable for `ψ₀`.
We replace it by the explicit
```
ψ₁(x) = s(2x - 1) · s(5 - 2x),     s = Real.smoothTransition,
```
which is smooth, `= 1` on `[1,2]`, supported in `[1/2, 5/2]`, `0 ≤ ψ₁ ≤ 1`. Using the symmetry
`s(t) + s(1 - t) = 1` (proved here) we get `ψ₁(x) = s(2x-1) - s(2x-4)`, hence `∫ ψ₁ = 3/2` and
`ψ̂₁(0) = 3/2`.
-/

open MeasureTheory Complex
open scoped ContDiff FourierTransform

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-- Symmetry of Mathlib's smooth transition: `s(t) + s(1 - t) = 1`. -/
theorem smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div]
  exact div_self (Real.smoothTransition.pos_denom x).ne'

/-- The explicit majorant `ψ₁(x) = s(2x-1) s(5-2x)`. -/
noncomputable def ψ₁ (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (5 - 2 * x)

theorem ψ₁_smooth : ContDiff ℝ ∞ ψ₁ :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem ψ₁_continuous : Continuous ψ₁ := ψ₁_smooth.continuous

theorem ψ₁_nonneg (x : ℝ) : 0 ≤ ψ₁ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem ψ₁_le_one (x : ℝ) : ψ₁ x ≤ 1 := by
  have := mul_le_mul (Real.smoothTransition.le_one (2 * x - 1))
    (Real.smoothTransition.le_one (5 - 2 * x)) (Real.smoothTransition.nonneg _) zero_le_one
  simpa [ψ₁] using this

theorem ψ₁_one_on (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2) : ψ₁ x = 1 := by
  unfold ψ₁
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem ψ₁_supp (x : ℝ) (h : ψ₁ x ≠ 0) : 1 / 2 ≤ x ∧ x ≤ 5 / 2 := by
  unfold ψ₁ at h
  constructor
  · by_contra hx
    exact h (by rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · by_contra hx
    exact h (by rw [Real.smoothTransition.zero_of_nonpos (by linarith : 5 - 2 * x ≤ 0), mul_zero])

/-- `ψ₁(x) = s(2x-1) - s(2x-4)`. -/
theorem ψ₁_eq_sub (x : ℝ) :
    ψ₁ x = Real.smoothTransition (2 * x - 1) - Real.smoothTransition (2 * (x - 3 / 2) - 1) := by
  unfold ψ₁
  rcases le_or_gt x (3 / 2) with hx | hx
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 - 2 * x),
      Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (x - 3 / 2) - 1 ≤ 0)]; ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * x - 1)]
    have h := smoothTransition_add_one_sub (5 - 2 * x)
    rw [show 1 - (5 - 2 * x) = 2 * (x - 3 / 2) - 1 by ring] at h
    linarith

/-- **`∫ ψ₁ = 3/2`.** -/
theorem integral_ψ₁ : ∫ x, ψ₁ x = 3 / 2 := by
  set F : ℝ → ℝ := fun x => Real.smoothTransition (2 * x - 1) with hF
  have hFc : Continuous F := Real.smoothTransition.continuous.comp (by fun_prop)
  have hii : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  -- reduce to `[0,3]`
  have h03 : ∫ x, ψ₁ x = ∫ x in (0 : ℝ)..3, ψ₁ x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    by_contra h
    have := ψ₁_supp x h
    exact hx ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [h03]
  have hsub : (fun x => ψ₁ x) = fun x => F x - F (x - 3 / 2) := by
    funext x; rw [ψ₁_eq_sub]
  have hii' : IntervalIntegrable (fun x => F (x - 3 / 2)) volume 0 3 :=
    (hFc.comp (continuous_sub_right (3 / 2 : ℝ))).intervalIntegrable 0 3
  rw [hsub, intervalIntegral.integral_sub (hii 0 3) hii',
    intervalIntegral.integral_comp_sub_right F (3 / 2 : ℝ)]
  norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (3 / 2)) (hii (3 / 2) 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hii (-(3 / 2)) 0) (hii 0 (3 / 2))]
  have h1 : ∫ x in (3 / 2 : ℝ)..3, F x = 3 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp; norm_num
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact Real.smoothTransition.one_of_one_le (by linarith [hx.1])
  have h2 : ∫ x in (-(3 / 2) : ℝ)..0, F x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])
  rw [h1, h2]; ring

/-- **`ψ̂₁(0) = 3/2`.** -/
theorem psiHat_ψ₁_zero : psiHat ψ₁ 0 = (3 / 2 : ℂ) := by
  unfold psiHat
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  rw [integral_complex_ofReal, integral_ψ₁]; push_cast; ring

/-- `ψ₁` is a `Bump` once its Gevrey derivative bound holds. -/
theorem bump_ψ₁ (h : BumpDerivBound ψ₁) : Bump ψ₁ :=
  ⟨ψ₁_smooth, ψ₁_one_on, ψ₁_supp, ψ₁_nonneg, ψ₁_le_one, h⟩

end GoldbachBelowTwo.Spectral.R1b
