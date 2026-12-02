import Mathlib

/-!
# The angle integral of the excluded pairs

`∫_{b/(1+b)}^{1/2} du / (u(1-u)) = log (1/b)` for `0 < b`, since `log (u/(1-u))` is an
antiderivative, equal to `0` at `u = 1/2` and to `log b` at `u = b/(1+b)`.
Specialisation `b = 349999/500000` (`b/(1+b) = 349999/849999 > .41175`): the integral is
`log (500000/349999)`, the factor of `Cert.badPrice` in `SignedSievePremises.excluded_upper`.
-/

open Real intervalIntegral

namespace GoldbachBelowTwo.AngleIntegral

theorem hasDerivAt_logit {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    HasDerivAt (fun u => Real.log u - Real.log (1 - u)) (1 / (u * (1 - u))) u := by
  have hu : u ≠ 0 := h0.ne'
  have hv : 1 - u ≠ 0 := by linarith
  have h₁ := Real.hasDerivAt_log hu
  have h₂ : HasDerivAt (fun u => Real.log (1 - u)) ((1 - u)⁻¹ * (-1)) u := by
    have := ((hasDerivAt_id u).const_sub 1)
    exact (Real.hasDerivAt_log hv).comp u (by simpa using this)
  convert h₁.sub h₂ using 1
  field_simp
  ring

/-- `∫_{a}^{c} du/(u(1-u)) = log(c/(1-c)) - log(a/(1-a))` for `0 < a ≤ c < 1`. -/
theorem integral_inv_mul_one_sub {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < 1) :
    ∫ u in a..c, 1 / (u * (1 - u)) = (Real.log c - Real.log (1 - c)) - (Real.log a - Real.log (1 - a)) := by
  have hmem : ∀ x ∈ Set.uIcc a c, 0 < x ∧ x < 1 := by
    intro x hx
    rw [Set.uIcc_of_le hac] at hx
    exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hc⟩
  apply integral_eq_sub_of_hasDerivAt (f := fun u => Real.log u - Real.log (1 - u))
  · intro x hx
    exact hasDerivAt_logit (hmem x hx).1 (hmem x hx).2
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    · intro x hx
      have := hmem x hx
      have h1 : 0 < 1 - x := by linarith
      exact (mul_pos this.1 h1).ne'

/-- The angle integral: `∫_{b/(1+b)}^{1/2} du/(u(1-u)) = log(1/b)` for `0 < b ≤ 1`. -/
theorem angle_integral {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∫ u in b / (1 + b)..(1 / 2), 1 / (u * (1 - u)) = Real.log (1 / b) := by
  have h1b : 0 < 1 + b := by linarith
  have ha : 0 < b / (1 + b) := div_pos hb h1b
  have hac : b / (1 + b) ≤ 1 / 2 := by
    rw [div_le_iff₀ h1b]; linarith
  rw [integral_inv_mul_one_sub ha hac (by norm_num)]
  have h1 : 1 - b / (1 + b) = 1 / (1 + b) := by field_simp; ring
  rw [h1, Real.log_div hb.ne' h1b.ne', Real.log_div one_ne_zero h1b.ne', Real.log_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, one_div b, Real.log_inv b]
  ring

/-- `b/(1+b)` at `b = 349999/500000`. -/
theorem theta_min : ((349999 / 500000 : ℝ)) / (1 + 349999 / 500000) = 349999 / 849999 := by
  norm_num

/-- `349999/849999 > .41175`: the angle range lies in the top band (label 24). -/
theorem theta_min_gt : (41175 / 100000 : ℝ) < 349999 / 849999 := by norm_num

theorem theta_min_gt_q : (41175 / 100000 : ℚ) < 349999 / 849999 := by norm_num

/-- The specialisation `b = 349999/500000`. -/
theorem angle_integral_170 :
    ∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u)) = Real.log (500000 / 349999) := by
  rw [← theta_min, angle_integral (by norm_num) (by norm_num)]
  norm_num

end GoldbachBelowTwo.AngleIntegral
