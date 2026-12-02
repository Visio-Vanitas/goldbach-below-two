import GoldbachBelowTwo.Upper170.AngleSum.Dus
import GoldbachBelowTwo.Upper170.AngleSum.Tower
import GoldbachBelowTwo.Analytic.AngleIntegral

/-!
# Parameters of the large-`r` split, and the residual prime-sum premise

`θ' = θ(1-κ)` with `θ = 349999/849999`, `κ = 10^{-3000}`, so `θ'(1 + 1/b170) = 1 - κ`.
The analytic input `AngleRecipSum θ' e N` (proved in `Recip.lean` from `DusartBounds`): the Mertens-type bound
`∑_{N^{θ'} < r, r² < N} 1/(r log(N/r)) ≤ (1/log N)(∫_{θ'}^{1/2} du/(u(1-u)) + e)`
(Abel summation against `π` with Dusart's bounds, compared with `integral_radial`).
-/

open Real

namespace GoldbachBelowTwo.Upper170

/-- `κ = 10^{-3000}`. -/
noncomputable irreducible_def angleKappa : ℝ := 1 / 10 ^ 3000

/-- The cut `θ' = θ(1-κ)`. -/
noncomputable def thetaC : ℝ := 349999 / 849999 * (1 - angleKappa)

theorem angleKappa_pos : 0 < angleKappa := by rw [angleKappa_def]; positivity

theorem angleKappa_le : angleKappa ≤ 1 / 1000 := by
  rw [angleKappa_def]
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 3000)).trans_eq'
    (by norm_num)

theorem thetaC_pos : 0 < thetaC := by
  unfold thetaC; have := angleKappa_le; nlinarith

theorem thetaC_lt : thetaC < 349999 / 849999 := by
  unfold thetaC; have := angleKappa_pos; nlinarith

theorem thetaC_exp : thetaC + thetaC * b170⁻¹ = 1 - angleKappa := by
  unfold thetaC b170; ring

/-- The Mertens-type prime sum over the upper range (proved: `angleRecipSum_of_dusart`). -/
def AngleRecipSum (θ' e : ℝ) (N : ℕ) : Prop :=
  ∑ r ∈ (angleSmall N).filter (fun r : ℕ => (N : ℝ) ^ θ' < (r : ℝ)), 1 / ((r : ℝ) * Real.log (N / r))
    ≤ 1 / Real.log N * ((∫ u in θ'..(1 / 2), 1 / (u * (1 - u))) + e)

/-- Moving the cut from `θ` down to `θ'` costs at most `3κ` in the angle integral. -/
theorem integral_thetaC_le :
    (∫ u in thetaC..(1 / 2), 1 / (u * (1 - u)))
      ≤ (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))) + 3 * angleKappa := by
  have hk := angleKappa_pos
  have hk1 := angleKappa_le
  have h0 := thetaC_pos
  have h1 := thetaC_lt
  rw [AngleIntegral.integral_inv_mul_one_sub h0 (by linarith) (by norm_num),
    AngleIntegral.integral_inv_mul_one_sub (by norm_num) (by norm_num) (by norm_num)]
  have hθ1 : 0 < 1 - thetaC := by have := thetaC_lt; linarith
  set θ : ℝ := 349999 / 849999 with hθv
  have e1 : Real.log θ - Real.log thetaC = Real.log (θ / thetaC) :=
    (Real.log_div (by norm_num) h0.ne').symm
  have e2 : Real.log (1 - thetaC) - Real.log (1 - θ) = Real.log ((1 - thetaC) / (1 - θ)) :=
    (Real.log_div hθ1.ne' (by norm_num)).symm
  have l1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < θ) h0)
  have l2 := Real.log_le_sub_one_of_pos (div_pos hθ1
    (by norm_num : (0 : ℝ) < 1 - θ))
  have q1 : θ / thetaC - 1 ≤ 2 * angleKappa := by
    rw [div_sub_one h0.ne', div_le_iff₀ h0]
    unfold thetaC; rw [hθv]; nlinarith
  have q2 : (1 - thetaC) / (1 - θ) - 1 ≤ angleKappa := by
    rw [div_sub_one (by norm_num), div_le_iff₀ (by norm_num)]
    unfold thetaC; rw [hθv]; nlinarith
  linarith

theorem angle_integral_170_bounds :
    0 ≤ (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))) ∧
      (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))) ≤ 1 := by
  rw [AngleIntegral.angle_integral_170]
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 500000 / 349999)
  linarith [show (500000 / 349999 : ℝ) - 1 ≤ 1 by norm_num]

end GoldbachBelowTwo.Upper170
