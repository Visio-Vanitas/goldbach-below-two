import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.MertensV
import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.HiFactor
import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.FlinLipschitz

/-!
# Main-term comparisons (4)/(5) of `EulerMainTermInputs`, up to a numeric slack

Given `MertensRSPremise`, `z ≥ 286`, `2 ≤ s ≤ t` (in use `s = log D / log z`, `t = ℓ / v`),
the conditions (4)/(5) reduce to explicit numeric slack inequalities in which `V(z)` no longer
appears: with `A = 2e^{-γ}/log z`, `η = 1/(2 log² z)`, `q = 1/(⌈z⌉-2)`,
* upper: `C_{BN} A (1+η)/(1-q) · (F(t) + (t-s)F(s)/s + 25000 ε₁) ≤ X ⟹ V (F(s) + 25000 ε₁) ≤ X`;
* lower: `X ≤ C_{BN} A (1-η)/H · (f(t) - (t-s)F(s-1)/s - 25000 ε₁)` (bracket `≥ 0`,
  `hiFactor ≤ H`) `⟹ X ≤ V (f(s) - 25000 ε₁)`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Sieve

theorem upper_comparison (hM : MertensRSPremise) {B N : ℕ} (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0)
    {z : ℝ} (hz : 286 ≤ z) {s t ε₁ X : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) (hε₁ : 0 ≤ ε₁)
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
  have hF := (Flin_lipschitz hs hst).2
  have hFs0 : 0 ≤ Flin s + 25000 * ε₁ := by
    have := buchstabF_pos cBuchstab_pos (show (0:ℝ) < s by linarith)
    unfold Flin; linarith
  calc sieveV gT (siftP B N z) * (Flin s + 25000 * ε₁)
      ≤ _ * (Flin s + 25000 * ε₁) := mul_le_mul_of_nonneg_right hVle hFs0
    _ ≤ _ * (Flin t + (t - s) * Flin s / s + 25000 * ε₁) := by
        apply mul_le_mul_of_nonneg_left (by linarith)
        exact le_trans hV0 hVle
    _ ≤ X := hslack

theorem lower_comparison (hM : MertensRSPremise) {B N : ℕ} (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0)
    {z : ℝ} (hz : 286 ≤ z) {s t ε₁ X H : ℝ} (hs : 2 ≤ s) (hst : s ≤ t)
    (hH : hiFactor B N z ≤ H)
    (hpos : 0 ≤ flin t - (t - s) * Flin (s - 1) / s - 25000 * ε₁)
    (hslack : X ≤ CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
        (1 - 1 / (2 * Real.log z ^ 2))) / H *
        (flin t - (t - s) * Flin (s - 1) / s - 25000 * ε₁)) :
    X ≤ sieveV gT (siftP B N z) * (flin s - 25000 * ε₁) := by
  have hHi1 := one_le_hiFactor B N z
  have hH0 : 0 < H := by linarith
  have hV := sieveV_lower_mertens hM h2 h0 hz
  have hVge : CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
      (1 - 1 / (2 * Real.log z ^ 2))) / H ≤ sieveV gT (siftP B N z) := by
    rw [div_le_iff₀ hH0]
    have hV0 := sieveV_nonneg B N z
    exact le_trans hV (mul_le_mul_of_nonneg_left hH hV0)
  have hf := (flin_lipschitz hs hst).2
  have hfs : flin t - (t - s) * Flin (s - 1) / s - 25000 * ε₁ ≤ flin s - 25000 * ε₁ := by
    linarith
  have hfs0 : 0 ≤ flin s - 25000 * ε₁ := le_trans hpos hfs
  -- the Mertens lower main term may be negative only if `log z` is tiny; handle by cases
  rcases le_or_gt 0 (CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
      (1 - 1 / (2 * Real.log z ^ 2))) / H) with hA | hA
  · calc X ≤ _ := hslack
      _ ≤ _ * (flin s - 25000 * ε₁) := mul_le_mul_of_nonneg_left hfs hA
      _ ≤ _ := mul_le_mul_of_nonneg_right hVge hfs0
  · have hV0 := sieveV_nonneg B N z
    have : X ≤ 0 := le_trans hslack (mul_nonpos_of_nonpos_of_nonneg hA.le hpos)
    exact le_trans this (mul_nonneg hV0 hfs0)

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
