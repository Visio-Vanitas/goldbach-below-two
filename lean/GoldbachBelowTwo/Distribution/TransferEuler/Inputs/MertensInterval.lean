import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.MertensV

/-!
# Interval products `∏_{w ≤ p < z₁, p odd} (1 - 1/(p-1))` from Mertens

Core input for `AllLevelsMertensCond gT (siftR …) (1 + ε₁)`: for `3 ≤ ⌈w⌉`, `w ≤ z₁`,
`(1 - 1/(⌈w⌉-2)) · 2M(z₁) ≤ (∏_{p ∈ S(z₁) \ S(w)} (1 - gT p)) · 2M(w)`, and with
`MertensRSPremise` (for `286 ≤ w`) a bound by `log w / log z₁`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Sieve

theorem oddPrimesBelow_mono {w z₁ : ℝ} (h : w ≤ z₁) : oddPrimesBelow w ⊆ oddPrimesBelow z₁ := by
  intro p hp
  unfold oddPrimesBelow at *
  simp only [mem_filter, mem_range] at *
  exact ⟨lt_of_lt_of_le hp.1 (Nat.ceil_mono h), hp.2⟩

theorem prod_one_sub_gT_odd (z : ℝ) :
    ∏ p ∈ oddPrimesBelow z, (1 - gT p) =
      C2partial ⌈z⌉₊ * ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ)) := by
  rw [C2partial_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => one_sub_gT_eq (mem_filter.mp hp).2.2

theorem oddProd_pos (z : ℝ) : 0 < ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ)) :=
  Finset.prod_pos fun p hp => by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.2
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith

theorem interval_prod_lower {w z₁ : ℝ} (hK : 3 ≤ ⌈w⌉₊) (hwz : w ≤ z₁) :
    (1 - 1 / ((⌈w⌉₊ : ℝ) - 2)) * ∏ p ∈ oddPrimesBelow z₁, (1 - 1 / (p : ℝ)) ≤
      (∏ p ∈ oddPrimesBelow z₁ \ oddPrimesBelow w, (1 - gT p)) *
        ∏ p ∈ oddPrimesBelow w, (1 - 1 / (p : ℝ)) := by
  have hsub := oddPrimesBelow_mono hwz
  have hsplit := Finset.prod_sdiff (f := fun p => 1 - gT p) hsub
  rw [prod_one_sub_gT_odd, prod_one_sub_gT_odd] at hsplit
  set Dp := ∏ p ∈ oddPrimesBelow z₁ \ oddPrimesBelow w, (1 - gT p)
  set Ow := ∏ p ∈ oddPrimesBelow w, (1 - 1 / (p : ℝ))
  set Oz := ∏ p ∈ oddPrimesBelow z₁, (1 - 1 / (p : ℝ))
  set q := 1 - 1 / ((⌈w⌉₊ : ℝ) - 2)
  have hTw := C2partial_pos ⌈w⌉₊
  have h1 : C2partial ⌈w⌉₊ * q ≤ C2partial ⌈z₁⌉₊ :=
    le_trans (partial_mul_le_C2 _ hK) (C2_le_partial _)
  have hOz := oddProd_pos z₁
  -- hsplit : Dp * (Tw * Ow) = Tz * Oz
  have h2 : C2partial ⌈w⌉₊ * (q * Oz) ≤ C2partial ⌈w⌉₊ * (Dp * Ow) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hOz.le]
  exact le_of_mul_le_mul_left h2 hTw

/-- With Mertens: for `286 ≤ w ≤ z₁`,
`(1 - 1/(⌈w⌉-2)) (1 - η(z₁)) log w ≤ (∏_{S(z₁)∖S(w)} (1 - gT p)) (1 + η(w)) log z₁`,
`η(x) = 1/(2 log² x)`. -/
theorem interval_prod_lower_mertens (hM : MertensRSPremise) {w z₁ : ℝ} (hw : 286 ≤ w)
    (hwz : w ≤ z₁) :
    (1 - 1 / ((⌈w⌉₊ : ℝ) - 2)) * (1 - 1 / (2 * Real.log z₁ ^ 2)) * Real.log w ≤
      (∏ p ∈ oddPrimesBelow z₁ \ oddPrimesBelow w, (1 - gT p)) *
        (1 + 1 / (2 * Real.log w ^ 2)) * Real.log z₁ := by
  have hK : 3 ≤ ⌈w⌉₊ := by
    have : (3 : ℝ) < w := by linarith
    exact (Nat.lt_ceil.mpr (by exact_mod_cast this)).le
  have h := interval_prod_lower hK hwz
  rw [oddProd_eq_two_mul (by linarith), oddProd_eq_two_mul (by linarith)] at h
  have hz := (hM z₁ (by linarith)).1
  have hwU := (hM w hw).2
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hK' : (3 : ℝ) ≤ (⌈w⌉₊ : ℝ) := by exact_mod_cast hK
  have hq : 0 ≤ 1 - 1 / ((⌈w⌉₊ : ℝ) - 2) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hD0 : 0 ≤ ∏ p ∈ oddPrimesBelow z₁ \ oddPrimesBelow w, (1 - gT p) :=
    Finset.prod_nonneg fun p hp => by
      have := gT_unit (mem_filter.mp (mem_sdiff.mp hp).1).2.1; linarith
  have hE := Real.exp_pos (-Real.eulerMascheroniConstant)
  set e := Real.exp (-Real.eulerMascheroniConstant)
  set q := 1 - 1 / ((⌈w⌉₊ : ℝ) - 2)
  set Dp := ∏ p ∈ oddPrimesBelow z₁ \ oddPrimesBelow w, (1 - gT p)
  set ηz := 1 / (2 * Real.log z₁ ^ 2)
  set ηw := 1 / (2 * Real.log w ^ 2)
  -- h : q * (2 M z₁) ≤ Dp * (2 M w);  hz : e / Lz * (1 - ηz) ≤ M z₁;  hwU : M w ≤ e / Lw * (1 + ηw)
  have hA : q * (e / Real.log z₁ * (1 - ηz)) ≤ Dp * (e / Real.log w * (1 + ηw)) := by
    have := mul_le_mul_of_nonneg_left hz hq
    have := mul_le_mul_of_nonneg_left hwU hD0
    nlinarith
  have hLL : 0 < Real.log z₁ * Real.log w := mul_pos hlz hlw
  have key : e * (q * (1 - ηz) * Real.log w) ≤ e * (Dp * (1 + ηw) * Real.log z₁) := by
    have := mul_le_mul_of_nonneg_left hA hLL.le
    have e1 : Real.log z₁ * Real.log w * (q * (e / Real.log z₁ * (1 - ηz))) =
        e * (q * (1 - ηz) * Real.log w) := by field_simp
    have e2 : Real.log z₁ * Real.log w * (Dp * (e / Real.log w * (1 + ηw))) =
        e * (Dp * (1 + ηw) * Real.log z₁) := by field_simp
    linarith
  exact le_of_mul_le_mul_left key hE

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
