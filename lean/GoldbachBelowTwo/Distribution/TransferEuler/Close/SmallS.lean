import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.Assembly

/-!
# Removing the `2 ≤ s` hypothesis from the upper comparison

`eulerMainTermInputs_of_mertens` asks `2 ≤ s = log D / log z`. With the level condition
`Q · D ≤ N^ℓ` (`Q = ∏_{p ∈ siftQ} p > 1` in general) this is impossible when `ℓ = 2v`, so the
lemma cannot close `TransferEulerInputsPremise` on the strip `2 ≤ ℓ/v < 2 + log Q / log z`.
Since `F(s) = c/s` on `(0, 3]`, the Lipschitz bound `F(s) - F(t) ≤ (t-s) F(s)/s` holds for all
`0 < s ≤ t`; hence the upper comparison only needs `0 < s`, and `2 ≤ s` is needed only in the
lower clause `z² ≤ D` (where it is automatic). `eulerMainTermInputs_of_mertens'` is the
resulting assembly.
-/

namespace GoldbachBelowTwo.Distribution.TransferEuler.Close

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs GoldbachBelowTwo.Sieve

theorem Flin_eq_small {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : Flin s = cBuchstab / s :=
  buchstabF_on_zero_three _ hs0 hs3

/-- `F(s) - F(t) ≤ (t - s) F(s) / s` for all `0 < s ≤ t`. -/
theorem Flin_lipschitz_pos {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Flin s - Flin t ≤ (t - s) * Flin s / s := by
  rcases le_or_gt 2 s with h2 | h2
  · exact (Flin_lipschitz h2 hst).2
  have hc := cBuchstab_pos
  have hFs : Flin s = cBuchstab / s := Flin_eq_small hs (by linarith)
  rcases le_or_gt t 2 with ht | ht
  · have hFt : Flin t = cBuchstab / t := Flin_eq_small (by linarith) (by linarith)
    rw [hFs, hFt]
    have ht0 : 0 < t := by linarith
    rw [div_sub_div _ _ hs.ne' ht0.ne', div_le_div_iff₀ (mul_pos hs ht0) hs]
    have : cBuchstab * t - s * cBuchstab = (t - s) * cBuchstab := by ring
    rw [this]
    have h1 : 0 ≤ (t - s) * cBuchstab := mul_nonneg (by linarith) hc.le
    have key : (t - s) * cBuchstab * s ≤ (t - s) * (cBuchstab / s) * (s * t) := by
      rw [show (t - s) * (cBuchstab / s) * (s * t) = (t - s) * cBuchstab * t by
        field_simp]
      exact mul_le_mul_of_nonneg_left hst h1
    linarith
  · -- s < 2 < t : split at 2
    have h22 := (Flin_lipschitz (le_refl 2) ht.le).2
    have hF2 : Flin 2 = cBuchstab / 2 := Flin_eq_small (by norm_num) (by norm_num)
    rw [hF2] at h22
    rw [hFs]
    have hF2le : cBuchstab / 2 ≤ cBuchstab / s := div_le_div_of_nonneg_left hc.le hs h2.le
    -- F(s) - F(2) = c(2-s)/(2s)
    have hA : cBuchstab / s - cBuchstab / 2 = (2 - s) * (cBuchstab / 2) / s := by
      field_simp
    have hB : (t - 2) * (cBuchstab / 2) / 2 ≤ (t - 2) * (cBuchstab / s) / s := by
      apply div_le_div₀ (mul_nonneg (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_left hF2le (by linarith)) hs h2.le
    have hC : (2 - s) * (cBuchstab / 2) / s ≤ (2 - s) * (cBuchstab / s) / s := by
      apply div_le_div_of_nonneg_right _ hs.le
      exact mul_le_mul_of_nonneg_left hF2le (by linarith)
    have hsum : (2 - s) * (cBuchstab / s) / s + (t - 2) * (cBuchstab / s) / s =
        (t - s) * (cBuchstab / s) / s := by ring
    linarith

theorem upper_comparison' (hM : MertensRSPremise) {B N : ℕ} (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0)
    {z : ℝ} (hz : 286 ≤ z) {s t ε₁ X : ℝ} (hs : 0 < s) (hst : s ≤ t) (hε₁ : 0 ≤ ε₁)
    (hslack : CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
        (1 + 1 / (2 * Real.log z ^ 2))) / (1 - 1 / ((⌈z⌉₊ : ℝ) - 2)) *
        (Flin t + (t - s) * Flin s / s + 25000 * ε₁) ≤ X) :
    sieveV gT (siftP B N z) * (Flin s + 25000 * ε₁) ≤ X := by
  have hK' : (286 : ℝ) ≤ (⌈z⌉₊ : ℝ) := by
    have := Nat.le_ceil z; linarith
  have hq : 0 < 1 - 1 / ((⌈z⌉₊ : ℝ) - 2) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hV := sieveV_upper_mertens hM h2 h0 hz
  have hV0 := sieveV_nonneg B N z
  have hVle : sieveV gT (siftP B N z) ≤ CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant)
      / Real.log z * (1 + 1 / (2 * Real.log z ^ 2))) / (1 - 1 / ((⌈z⌉₊ : ℝ) - 2)) := by
    rw [le_div_iff₀ hq]; exact hV
  have hF := Flin_lipschitz_pos hs hst
  have hFs0 : 0 ≤ Flin s + 25000 * ε₁ := by
    have := buchstabF_pos cBuchstab_pos hs
    unfold Flin; linarith
  calc sieveV gT (siftP B N z) * (Flin s + 25000 * ε₁)
      ≤ _ * (Flin s + 25000 * ε₁) := mul_le_mul_of_nonneg_right hVle hFs0
    _ ≤ _ * (Flin t + (t - s) * Flin s / s + 25000 * ε₁) := by
        apply mul_le_mul_of_nonneg_left (by linarith)
        exact le_trans hV0 hVle
    _ ≤ X := hslack

/-- `eulerMainTermInputs_of_mertens` with `2 ≤ s` weakened to `0 < s` (and `2 ≤ s` moved into
the `z² ≤ D` branch of the lower clause). -/
theorem eulerMainTermInputs_of_mertens' (hM : MertensRSPremise) {B N : ℕ} {v ℓ ε : ℝ}
    (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0) (w₀ : ℕ) (D ε₁ : ℝ)
    (hz : (286 : ℝ) ≤ (N : ℝ) ^ v) (hD : (N : ℝ) ^ v ≤ D)
    (hQD : (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) * D ≤ (N : ℝ) ^ ℓ)
    (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 1000) (hw₀ : (286 : ℝ) ≤ w₀)
    (hK : mertensK w₀ ≤ 1 + ε₁)
    (hs : 0 < Real.log D / Real.log ((N : ℝ) ^ v))
    (hst : Real.log D / Real.log ((N : ℝ) ^ v) ≤ ℓ / v)
    (hup : CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) /
        Real.log ((N : ℝ) ^ v) * (1 + 1 / (2 * Real.log ((N : ℝ) ^ v) ^ 2))) /
        (1 - 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2)) *
        (Flin (ℓ / v) + (ℓ / v - Real.log D / Real.log ((N : ℝ) ^ v)) *
          Flin (Real.log D / Real.log ((N : ℝ) ^ v)) / (Real.log D / Real.log ((N : ℝ) ^ v)) +
          25000 * ε₁) ≤
      CN (B * N) / Real.log N *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / v * Flin (ℓ / v) + ε))
    (hlo : (((N : ℝ) ^ v) ^ 2 ≤ D ∧ 2 ≤ Real.log D / Real.log ((N : ℝ) ^ v) ∧
        0 ≤ flin (ℓ / v) - (ℓ / v - Real.log D / Real.log ((N : ℝ) ^ v)) *
          Flin (Real.log D / Real.log ((N : ℝ) ^ v) - 1) /
            (Real.log D / Real.log ((N : ℝ) ^ v)) - 25000 * ε₁ ∧
        CN (B * N) / Real.log N *
            (2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) - ε) ≤
          CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) /
            Real.log ((N : ℝ) ^ v) * (1 - 1 / (2 * Real.log ((N : ℝ) ^ v) ^ 2))) /
            Real.exp (Real.log ((B * N : ℕ) : ℝ) /
              (((N : ℝ) ^ v - 2) * Real.log ((N : ℝ) ^ v))) *
            (flin (ℓ / v) - (ℓ / v - Real.log D / Real.log ((N : ℝ) ^ v)) *
              Flin (Real.log D / Real.log ((N : ℝ) ^ v) - 1) /
                (Real.log D / Real.log ((N : ℝ) ^ v)) - 25000 * ε₁)) ∨
      CN (B * N) / Real.log N *
          (2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) - ε) ≤ 0) :
    EulerMainTermInputs B N v ℓ ε := by
  refine ⟨w₀, D, ε₁, by linarith, by linarith, hD, hQD, hε₁, hε₁', ?_, ?_, ?_⟩
  · refine allLevelsMertensCond_mono (fun p hp => gT_unit
      (mem_siftP.mp (Finset.mem_filter.mp hp).1).1) (allLevelsMertensCond_siftR hM h2 _ hw₀) hK
  · exact upper_comparison' hM h2 h0 hz hs hst hε₁.le hup
  · rcases hlo with ⟨hD2, hs2, hpos, hX⟩ | hX
    · refine Or.inl ⟨hD2, ?_⟩
      exact lower_comparison hM h2 h0 hz hs2 hst (hiFactor_le_exp h0 (by linarith)) hpos hX
    · exact Or.inr hX

end GoldbachBelowTwo.Distribution.TransferEuler.Close
