import GoldbachBelowTwo.Core.Defs
import Mathlib

/-!
# Size of `log N` above the tower `E 7 14000` (proved)

For `N ≥ E 7 14000` we only use `log N ≥ 10^14000` (kept symbolic as `angleL0`),
`N / log N ≥ log N`, and `N^{-κ} log N ≤ 6 / (κ³ (log N)²)`.
-/

open Real

namespace GoldbachBelowTwo.Upper170

/-- The symbolic lower bound `10^14000` for `log N`. -/
irreducible_def angleL0 : ℝ := 10 ^ 14000

theorem angleL0_ge : (10 : ℝ) ^ 6 ≤ angleL0 := by
  rw [angleL0_def]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem E_le_E_succ (j t : ℕ) : E j t ≤ E (j + 1) t := by
  show E j t ≤ 10 ^ E j t
  exact (Nat.lt_pow_self (by norm_num : 1 < 10)).le

theorem E_succ (j t : ℕ) : E (j + 1) t = 10 ^ E j t := rfl

theorem pow_le_E6 (t : ℕ) : 10 ^ t ≤ E 6 t := by
  have h : E 1 t = 10 ^ t := rfl
  rw [← h]
  exact (E_le_E_succ 1 _).trans ((E_le_E_succ 2 _).trans ((E_le_E_succ 3 _).trans
    ((E_le_E_succ 4 _).trans (E_le_E_succ 5 _))))

theorem pow_le_log_of_E (t : ℕ) {N : ℕ} (hN : E 7 t ≤ N) : (10 : ℝ) ^ t ≤ Real.log N := by
  have h1 : ((10 ^ E 6 t : ℕ) : ℝ) ≤ (N : ℝ) := by rw [← E_succ]; exact_mod_cast hN
  have h2 : Real.log ((10 ^ E 6 t : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by positivity) h1
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h2
  have h3 : ((10 ^ t : ℕ) : ℝ) ≤ (E 6 t : ℝ) := by exact_mod_cast pow_le_E6 t
  have hl : (1 : ℝ) ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢; linarith
  rw [Nat.cast_pow, Nat.cast_ofNat] at h3
  have h4 : (0 : ℝ) ≤ (10 : ℝ) ^ t := by positivity
  nlinarith

theorem angleL0_le_log {N : ℕ} (hN : E 7 14000 ≤ N) : angleL0 ≤ Real.log N := by
  rw [angleL0_def]; exact pow_le_log_of_E 14000 hN

theorem N_pos_of_E {N : ℕ} (hN : E 7 14000 ≤ N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · have := angleL0_le_log hN
    rw [h, Nat.cast_zero, Real.log_zero] at this
    have := angleL0_ge; linarith
  · exact h

/-- `exp x ≥ x³/6`. -/
theorem cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have := Real.pow_div_factorial_le_exp (x := x) hx 3
  simpa [Nat.factorial] using this

theorem log_le_N_div_log {N : ℕ} (hN : E 7 14000 ≤ N) :
    Real.log N ≤ N / Real.log N := by
  have hL6 : (10 : ℝ) ^ 6 ≤ Real.log N := angleL0_ge.trans (angleL0_le_log hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast N_pos_of_E hN
  clear hN
  have hLpos : 0 < Real.log N := by linarith
  have he : Real.exp (Real.log N) = N := Real.exp_log hN0
  have h3 := cube_div_six_le_exp hLpos.le
  rw [he] at h3
  rw [le_div_iff₀ hLpos]
  nlinarith

/-- `N^{-κ} log N ≤ 6/(κ³ (log N)²)` in the form `log N ≤ 6 N^κ /(κ³ (log N)²)`... stated as
`(κ log N)³ / 6 ≤ N^κ`. -/
theorem cube_le_rpow {N : ℕ} (hN0 : 0 < N) {κ : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ Real.log N) :
    (κ * Real.log N) ^ 3 / 6 ≤ (N : ℝ) ^ κ := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hN0), mul_comm (Real.log N)]
  exact cube_div_six_le_exp (mul_nonneg hκ hL)

end GoldbachBelowTwo.Upper170
