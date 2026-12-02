import GoldbachBelowTwo.Upper170.Angle.Split

/-!
# Elementary facts on the Dusart profiles (proved)

`dusU x ≤ x` and `dusU x ≤ (1 + 1/l₀ + 2.53816/l₀²) x/log x` once `log x ≥ max 3 l₀`;
`dusL ≥ 0` on `x ≥ 1`; `x/log x` is monotone on `[e, ∞)`; `r ≤ angleTop` for admissible `r`.
-/

open Real

namespace GoldbachBelowTwo.Upper170

theorem dusU_eq (x : ℝ) : dusU x =
    x * ((Real.log x)⁻¹ * (1 + (Real.log x)⁻¹ + 2.53816 * ((Real.log x)⁻¹) ^ 2)) := by
  unfold dusU; ring

theorem dusU_le_mul {x l0 : ℝ} (hx : 0 ≤ x) (hl0 : 0 < l0) (hl : l0 ≤ Real.log x) :
    dusU x ≤ (1 + 1 / l0 + 2.53816 / l0 ^ 2) * (x / Real.log x) := by
  have hL : 0 < Real.log x := lt_of_lt_of_le hl0 hl
  have ht : (Real.log x)⁻¹ ≤ l0⁻¹ := inv_anti₀ hl0 hl
  have ht0 : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.2 hL.le
  have h2 : ((Real.log x)⁻¹) ^ 2 ≤ (l0⁻¹) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  rw [dusU_eq]
  have hxl : 0 ≤ x * (Real.log x)⁻¹ := mul_nonneg hx ht0
  have : (1 + 1 / l0 + 2.53816 / l0 ^ 2) * (x / Real.log x) =
      x * (Real.log x)⁻¹ * (1 + l0⁻¹ + 2.53816 * (l0⁻¹) ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_pow]; ring
  rw [this, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hxl
  nlinarith

theorem dusU_le_self {x : ℝ} (hx : 0 ≤ x) (hl : 3 ≤ Real.log x) : dusU x ≤ x := by
  have hL : 0 < Real.log x := by linarith
  have ht : (Real.log x)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hl
  have ht0 : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.2 hL.le
  rw [dusU_eq]
  have : (Real.log x)⁻¹ * (1 + (Real.log x)⁻¹ + 2.53816 * ((Real.log x)⁻¹) ^ 2) ≤ 1 := by
    have h2 : ((Real.log x)⁻¹) ^ 2 ≤ (3⁻¹ : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have h3 : (Real.log x)⁻¹ * (1 + (Real.log x)⁻¹ + 2.53816 * ((Real.log x)⁻¹) ^ 2) ≤
        3⁻¹ * (1 + 3⁻¹ + 2.53816 * (3⁻¹ : ℝ) ^ 2) := by
      apply mul_le_mul ht _ (by positivity) (by norm_num)
      linarith
    exact h3.trans (by norm_num)
  calc x * _ ≤ x * 1 := mul_le_mul_of_nonneg_left this hx
    _ = x := mul_one x

theorem dusU_nonneg {x : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ Real.log x) : 0 ≤ dusU x := by
  rw [dusU_eq]; have := inv_nonneg.2 hl; positivity

theorem dusL_nonneg {x : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ Real.log x) : 0 ≤ dusL x := by
  unfold dusL
  have := inv_nonneg.2 hl
  simp only [div_eq_mul_inv]
  positivity

theorem div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlx : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  have hly : 1 ≤ Real.log y := hlx.trans (Real.log_le_log hx0 hxy)
  have h := Real.log_div_self_antitoneOn (Set.mem_setOf.2 hx)
    (Set.mem_setOf.2 (hx.trans hxy)) hxy
  have e1 : x / Real.log x = (Real.log x / x)⁻¹ := (inv_div _ _).symm
  have e2 : y / Real.log y = (Real.log y / y)⁻¹ := (inv_div _ _).symm
  rw [e1, e2]
  exact inv_anti₀ (div_pos (by linarith) hy0) h

theorem exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ h h0.le (by norm_num)
    _ < 21 := by norm_num

theorem three_le_log {x : ℝ} (hx : 21 ≤ x) : 3 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [exp_three_lt]

theorem le_angleTop {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {N r : ℕ}
    (hr : r ∈ angleSmall N) (h1 : 1 ≤ r) : r ≤ angleTop b N r := by
  simp only [angleSmall, Finset.mem_filter, Finset.mem_range] at hr
  unfold angleTop
  refine le_min ?_ ?_
  · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  · apply Nat.le_floor
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    have : (r : ℝ) ^ (1 : ℝ) ≤ (r : ℝ) ^ b⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le hr1 (one_le_inv₀ hb |>.2 hb1)
    rwa [Real.rpow_one] at this

end GoldbachBelowTwo.Upper170
