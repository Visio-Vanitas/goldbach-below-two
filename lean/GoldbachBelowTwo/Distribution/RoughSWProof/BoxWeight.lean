import Mathlib

/-!
# The `m`-fold box-averaged cut-off (Lemma `dist-rough-sw`, WP-2)

Paper (`distribution.tex`, proof of Lemma `dist-rough-sw`): "Average the upper endpoint `Y`
of the character sum at `Y exp(-u_1-⋯-u_24)`, independently for `0 ≤ u_i ≤ h`."

`boxWeight h m t` is that average for the sharp cut-off `1_{t ≥ 0}`:
`W_0 = 1_{[0,∞)}` and `W_{m+1}(t) = h⁻¹ ∫_0^h W_m(t-u) du`, so the smoothed sum is
`∑_n α_n W_m(log Y - log n)`. Its Mellin kernel is `Y^s (1-e^{-hs})^m / (s (hs)^m)`.

Proved: `W_m` is monotone, `0 ≤ W_m ≤ 1`, `W_m(t) = 1` for `t ≥ m h`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof

open MeasureTheory

/-- The `m`-fold box average (width `h`) of the step `1_{t ≥ 0}`. -/
noncomputable def boxWeight (h : ℝ) : ℕ → ℝ → ℝ
  | 0, t => if 0 ≤ t then 1 else 0
  | m + 1, t => h⁻¹ * ∫ u in (0 : ℝ)..h, boxWeight h m (t - u)

theorem boxWeight_props {h : ℝ} (hh : 0 < h) (m : ℕ) :
    Monotone (boxWeight h m) ∧ (∀ t, 0 ≤ boxWeight h m t) ∧ (∀ t, boxWeight h m t ≤ 1) ∧
      (∀ t, (m : ℝ) * h ≤ t → boxWeight h m t = 1) := by
  induction m with
  | zero =>
    refine ⟨fun a b hab => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
    · simp only [boxWeight]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (le_trans h1 hab) h2
      · norm_num
      · exact le_rfl
    · simp only [boxWeight]; split_ifs <;> norm_num
    · simp only [boxWeight]; split_ifs <;> norm_num
    · simp only [boxWeight]; have : (0 : ℝ) ≤ t := by simpa using ht
      simp [this]
  | succ m ih =>
    obtain ⟨hmono, h0, h1, hone⟩ := ih
    have hint : ∀ t, IntervalIntegrable (fun u => boxWeight h m (t - u)) volume 0 h :=
      fun t => Antitone.intervalIntegrable (fun a b hab => hmono (by linarith))
    have hhinv : 0 < h⁻¹ := inv_pos.2 hh
    refine ⟨fun a b hab => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
    · simp only [boxWeight]
      refine mul_le_mul_of_nonneg_left ?_ hhinv.le
      exact intervalIntegral.integral_mono_on hh.le (hint a) (hint b)
        (fun u _ => hmono (by linarith))
    · simp only [boxWeight]
      refine mul_nonneg hhinv.le ?_
      exact intervalIntegral.integral_nonneg hh.le (fun u _ => h0 _)
    · simp only [boxWeight]
      have : ∫ u in (0 : ℝ)..h, boxWeight h m (t - u) ≤ ∫ _u in (0 : ℝ)..h, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hh.le (hint t) intervalIntegrable_const
          (fun u _ => h1 _)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this
      calc h⁻¹ * ∫ u in (0 : ℝ)..h, boxWeight h m (t - u) ≤ h⁻¹ * h :=
            mul_le_mul_of_nonneg_left this hhinv.le
        _ = 1 := inv_mul_cancel₀ hh.ne'
    · simp only [boxWeight]
      have hc : ∫ u in (0 : ℝ)..h, boxWeight h m (t - u) = ∫ _u in (0 : ℝ)..h, (1 : ℝ) := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [Set.uIcc_of_le hh.le] at hu
        apply hone
        push_cast at ht
        linarith [hu.2]
      rw [hc]
      simp [hh.ne']

theorem boxWeight_nonneg {h : ℝ} (hh : 0 < h) (m : ℕ) (t : ℝ) : 0 ≤ boxWeight h m t :=
  (boxWeight_props hh m).2.1 t

theorem boxWeight_le_one {h : ℝ} (hh : 0 < h) (m : ℕ) (t : ℝ) : boxWeight h m t ≤ 1 :=
  (boxWeight_props hh m).2.2.1 t

theorem boxWeight_eq_one {h : ℝ} (hh : 0 < h) (m : ℕ) {t : ℝ} (ht : (m : ℝ) * h ≤ t) :
    boxWeight h m t = 1 :=
  (boxWeight_props hh m).2.2.2 t ht

end GoldbachBelowTwo.Distribution.RoughSWProof
