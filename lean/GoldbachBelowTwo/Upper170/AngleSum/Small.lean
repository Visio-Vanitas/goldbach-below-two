import GoldbachBelowTwo.Upper170.Angle.Split
import GoldbachBelowTwo.Upper170.AngleSum.Tower

/-!
# The small-`r` constant (hypothesis `hS` of `angle_of_dusart`, proved)

`angleSmallConst b R₀ ≤ (R₀+1) R₀²` for `1/2 ≤ b`, and `(R₀+1)R₀² ≤ (N/log N) eS` with
`eS = (R₀+1)R₀²/10^14000` for `N ≥ E 7 14000`.
-/

open Real

namespace GoldbachBelowTwo.Upper170

theorem angleSmallConst_le {b : ℝ} (hb : 0 < b) (hb2 : 1 / 2 ≤ b) (R0 : ℕ) :
    angleSmallConst b R0 ≤ ((R0 : ℝ) + 1) * (R0 : ℝ) ^ 2 := by
  unfold angleSmallConst
  have hinv : b⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hb (by norm_num)]; linarith
  have hterm : ∀ r ∈ Finset.range (R0 + 1), (r : ℝ) ^ b⁻¹ ≤ (R0 : ℝ) ^ 2 := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hrR : (r : ℝ) ≤ R0 := by exact_mod_cast Nat.lt_succ_iff.1 hr
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      rw [Nat.cast_zero, Real.zero_rpow (inv_ne_zero hb.ne')]
      positivity
    · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
      calc (r : ℝ) ^ b⁻¹ ≤ (r : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hinv
        _ = (r : ℝ) ^ 2 := by norm_cast
        _ ≤ (R0 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hrR 2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; exact le_refl _

/-- The explicit small-`r` error `eS`. -/
noncomputable def angleES (R0 : ℕ) : ℝ := ((R0 : ℝ) + 1) * (R0 : ℝ) ^ 2 / angleL0

theorem angle_hS {b : ℝ} (hb : 0 < b) (hb2 : 1 / 2 ≤ b) (R0 : ℕ) {N : ℕ}
    (hN : E 7 14000 ≤ N) :
    angleSmallConst b R0 ≤ N / Real.log N * angleES R0 := by
  refine (angleSmallConst_le hb hb2 R0).trans ?_
  have h1 := angleL0_le_log hN
  have h2 := log_le_N_div_log hN
  clear hN
  have h0 : 0 < angleL0 := by have := angleL0_ge; linarith
  have hC : 0 ≤ ((R0 : ℝ) + 1) * (R0 : ℝ) ^ 2 := by positivity
  unfold angleES
  rw [mul_div_assoc', le_div_iff₀ h0]
  calc ((R0 : ℝ) + 1) * (R0 : ℝ) ^ 2 * angleL0
      = angleL0 * (((R0 : ℝ) + 1) * (R0 : ℝ) ^ 2) := by ring
    _ ≤ N / Real.log N * (((R0 : ℝ) + 1) * (R0 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hC

end GoldbachBelowTwo.Upper170
