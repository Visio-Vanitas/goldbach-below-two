import GoldbachBelowTwo.Distribution.TransferEuler.Close.Slack
import GoldbachBelowTwo.Distribution.TransferEuler.Close.Params

/-!
# `EulerMainTermInputs` from `MertensRSPremise` and scalar smallness conditions

Level choice `D = N^ℓ / Q` (`Q = ∏_{p ∈ siftQ} p`), so `s = t - δ` with
`t = ℓ/v`, `δ = log Q / (v log N)`. All Buchstab-function facts are discharged; what remains
are scalar smallness conditions in `η = 1/(2(v log N)²)`, `q = 1/(⌈z⌉-2)`, `h`, `δ`, `ε₁`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Close

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs GoldbachBelowTwo.Sieve

theorem exp_gamma_le_two : Real.exp Real.eulerMascheroniConstant ≤ 2 := by
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hl := Real.log_two_gt_d9
  calc Real.exp Real.eulerMascheroniConstant ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

theorem cBuchstab_le_four : cBuchstab ≤ 4 := by
  unfold cBuchstab; linarith [exp_gamma_le_two]

theorem Flin_le_four {s : ℝ} (hs : 1 ≤ s) : Flin s ≤ 4 := by
  have h1 : Flin 1 = cBuchstab := by rw [Flin_eq_small (by norm_num) (by norm_num)]; simp
  have := (buchstabF_antitoneOn_one cBuchstab_pos) (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hs) hs
  unfold Flin at h1
  unfold Flin; linarith [cBuchstab_le_four]

theorem Flin_nonneg' {s : ℝ} (hs : 0 < s) : 0 ≤ Flin s :=
  (buchstabF_pos cBuchstab_pos hs).le

theorem flin_le_two' (t : ℝ) (ht : 2 ≤ t) : flin t ≤ 2 := by
  have h1 := buchstabf_lt_buchstabF cBuchstab_pos (show (0:ℝ) < t by linarith)
  have h2 := Flin_le_two ht
  unfold Flin at h2; unfold flin; linarith [exp_gamma_le_two]

/-- `f(t) ≤ 2(t-2)` for `t ≥ 2`. -/
theorem flin_le_lin {t : ℝ} (ht : 2 ≤ t) : flin t ≤ 2 * (t - 2) := by
  have h := (flin_lipschitz (le_refl 2) ht).2
  rw [flin_le_two (le_refl 2), show (2:ℝ) - 1 = 1 by norm_num] at h
  have h4 := Flin_le_four (le_refl (1:ℝ))
  set F1 := Flin 1
  have h5 : (t - 2) * F1 ≤ (t - 2) * 4 := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : (t - 2) * F1 / 2 ≤ (t - 2) * 4 / 2 := div_le_div_of_nonneg_right h5 (by norm_num)
  linarith

theorem one_le_siftQ_prod (B N : ℕ) (z : ℝ) (w₀ : ℕ) :
    1 ≤ ∏ p ∈ siftQ B N z w₀, (p : ℝ) := by
  have hpos : 0 < ∏ p ∈ siftQ B N z w₀, p := Finset.prod_pos fun p hp => by
    unfold siftQ at hp
    exact (mem_siftP.mp (mem_filter.mp hp).1).1.pos
  have : (1 : ℝ) ≤ ((∏ p ∈ siftQ B N z w₀, p : ℕ) : ℝ) := by exact_mod_cast hpos
  push_cast at this
  exact this

/-- **`EulerMainTermInputs` from `MertensRSPremise` + scalar smallness.** Level
`D = N^ℓ / Q`; `δ = log Q / (v log N)`, `η = 1/(2 (v log N)²)`, `q = 1/(⌈N^v⌉ - 2)`. -/
theorem eulerMainTermInputs_of_small (hM : MertensRSPremise) {B N : ℕ} {v ℓ ε : ℝ}
    (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0) (hN : 1 < (N : ℝ)) (hv : 0 < v) (hvℓ : 2 * v ≤ ℓ)
    (w₀ : ℕ) (ε₁ h : ℝ)
    (hz : (286 : ℝ) ≤ (N : ℝ) ^ v) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 1000)
    (hw₀ : (286 : ℝ) ≤ w₀) (hK : mertensK w₀ ≤ 1 + ε₁)
    (hδ1 : Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) / (v * Real.log N) ≤ 1)
    (hη : 1 / (2 * (v * Real.log N) ^ 2) ≤ 1 / 2)
    (hq : 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2) ≤ 1 / 2)
    (hh0 : 0 ≤ h) (hηh : 1 / (2 * (v * Real.log N) ^ 2) + h ≤ 1)
    (hH : Real.exp (Real.log ((B * N : ℕ) : ℝ) / (((N : ℝ) ^ v - 2) * (v * Real.log N))) ≤ 1 + h)
    (hsmall : 2 * Real.exp (-Real.eulerMascheroniConstant) / v *
      (4 * (1 / (2 * (v * Real.log N) ^ 2) + 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2)) +
        3 * (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) / (v * Real.log N)) +
          25000 * ε₁)) ≤ ε)
    (hsmall' : 2 * Real.exp (-Real.eulerMascheroniConstant) / v *
      (2 * (1 / (2 * (v * Real.log N) ^ 2) + h) +
        (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) / (v * Real.log N)) +
          25000 * ε₁)) ≤ ε) :
    EulerMainTermInputs B N v ℓ ε := by
  set Q := ∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ) with hQdef
  have hQpos : 0 < Q := siftQ_prod_pos B N _ w₀
  have hQ1 : 1 ≤ Q := one_le_siftQ_prod B N _ w₀
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have hvL : 0 < v * Real.log N := mul_pos hv hL
  have hLz : Real.log ((N : ℝ) ^ v) = v * Real.log N := Real.log_rpow hN0 v
  have hNl : 0 < (N : ℝ) ^ ℓ := Real.rpow_pos_of_pos hN0 ℓ
  have hzpos : 0 < (N : ℝ) ^ v := Real.rpow_pos_of_pos hN0 v
  set D := (N : ℝ) ^ ℓ / Q with hDdef
  have hDpos : 0 < D := div_pos hNl hQpos
  have hlogD : Real.log D = ℓ * Real.log N - Real.log Q := by
    rw [hDdef, Real.log_div hNl.ne' hQpos.ne', Real.log_rpow hN0]
  set δ := Real.log Q / (v * Real.log N) with hδdef
  have hδ0 : 0 ≤ δ := div_nonneg (Real.log_nonneg hQ1) hvL.le
  have hlogQ : Real.log Q = δ * (v * Real.log N) := by
    rw [hδdef]; field_simp
  have hs_eq : Real.log D / Real.log ((N : ℝ) ^ v) = ℓ / v - δ := by
    rw [hlogD, hLz, hlogQ]; field_simp
  have ht2 : 2 ≤ ℓ / v := by rw [le_div_iff₀ hv]; linarith
  have ha : 0 < 2 * Real.exp (-Real.eulerMascheroniConstant) := by positivity
  have hav : 0 < 2 * Real.exp (-Real.eulerMascheroniConstant) / v := div_pos ha hv
  have hη0 : 0 ≤ 1 / (2 * (v * Real.log N) ^ 2) := by positivity
  have hK' : (286 : ℝ) ≤ (⌈(N : ℝ) ^ v⌉₊ : ℝ) := by
    have := Nat.le_ceil ((N : ℝ) ^ v); linarith
  have hq0 : 0 ≤ 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2) := by
    apply div_nonneg <;> linarith
  have hδt : ℓ / v - (ℓ / v - δ) = δ := by ring
  have hs1 : 1 ≤ ℓ / v - δ := by linarith
  have hs0 : 0 < ℓ / v - δ := by linarith
  apply eulerMainTermInputs_of_mertens' hM h2 h0 w₀ D ε₁ hz ?_
    (siftQ_prod_mul_div B N _ w₀ _) hε₁ hε₁' hw₀ hK ?_ ?_ ?_ ?_
  · rw [← Real.log_le_log_iff hzpos hDpos, hlogD, hLz, hlogQ]
    have : δ * (v * Real.log N) ≤ 1 * (v * Real.log N) :=
      mul_le_mul_of_nonneg_right hδ1 hvL.le
    nlinarith
  · rw [hs_eq]; exact hs0
  · rw [hs_eq]; linarith
  · rw [hs_eq, hLz]
    refine hup_abstract (CN_pos _).le hL hv ha hη0 hη hq0 hq
      (Flin_nonneg' (by linarith)) ?_ (div_nonneg (Flin_nonneg' hs0) hs0.le) ?_
      (by rw [hδt]; exact hδ0) hε₁.le (by rw [hδt]; exact hsmall)
    · exact le_trans (Flin_le_two ht2) exp_gamma_le_two
    · exact le_trans (div_le_self (Flin_nonneg' hs0) hs1) (Flin_le_four hs1)
  · rw [hs_eq, hLz]
    by_cases hf : 2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) ≤ ε
    · right
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (CN_pos _).le hL.le) (by linarith)
    · left
      push_neg at hf
      have hlt : 2 * (1 / (2 * (v * Real.log N) ^ 2) + h) + (4 * δ + 25000 * ε₁) <
          flin (ℓ / v) := lt_of_mul_lt_mul_left (lt_of_le_of_lt hsmall' hf) hav.le
      have hfl := flin_le_lin ht2
      have hs2 : 2 ≤ ℓ / v - δ := by nlinarith
      have hG4 : Flin (ℓ / v - δ - 1) / (ℓ / v - δ) ≤ 4 :=
        le_trans (div_le_self (Flin_nonneg' (by linarith)) hs1) (Flin_le_four (by linarith))
      have hG0 : 0 ≤ Flin (ℓ / v - δ - 1) / (ℓ / v - δ) :=
        div_nonneg (Flin_nonneg' (by linarith)) hs0.le
      have hpos : 0 ≤ flin (ℓ / v) - (ℓ / v - (ℓ / v - δ)) * Flin (ℓ / v - δ - 1) /
          (ℓ / v - δ) - 25000 * ε₁ := by
        have e : (ℓ / v - (ℓ / v - δ)) * Flin (ℓ / v - δ - 1) / (ℓ / v - δ) =
            δ * (Flin (ℓ / v - δ - 1) / (ℓ / v - δ)) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hG4 hδ0
        nlinarith
      refine ⟨?_, hs2, hpos, ?_⟩
      · rw [← Real.log_le_log_iff (pow_pos hzpos 2) hDpos, Real.log_pow, hLz, hlogD, hlogQ]
        have e : ℓ * Real.log N = (ℓ / v) * (v * Real.log N) := by field_simp
        rw [e]
        have := mul_le_mul_of_nonneg_right hs2 hvL.le
        push_cast
        nlinarith
      · have hBN : (1 : ℝ) ≤ ((B * N : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        have hH1 : 1 ≤ Real.exp (Real.log ((B * N : ℕ) : ℝ) /
            (((N : ℝ) ^ v - 2) * (v * Real.log N))) :=
          Real.one_le_exp (div_nonneg (Real.log_nonneg hBN)
            (mul_nonneg (by linarith) hvL.le))
        exact hlo_abstract (CN_pos _).le hL hv ha hη0 hh0 hηh hH1 hH
          (flin_le_two' _ ht2) hG0 hG4 (by rw [hδt]; exact hδ0) hε₁.le hpos
          (by rw [hδt]; exact hsmall')

end GoldbachBelowTwo.Distribution.TransferEuler.Close
