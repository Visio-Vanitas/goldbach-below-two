import GoldbachBelowTwo.Distribution.TransferEuler.Close.SmallS

/-!
# Abstract scalar form of the upper slack inequality `hup`

With `Lz = v L` (`L = log N`, `Lz = log z`), `a = 2e^{-γ}`, `η = 1/(2Lz²)`, `q = 1/(⌈z⌉-2)`,
`δ = t - s`, the `hup` hypothesis follows from the single small-parameter inequality
`(a/v) · (4(η+q) + 3(4δ + 25000 ε₁)) ≤ ε` given `F(t) ≤ 2`, `F(s)/s ≤ 4`, `η, q ≤ 1/2`.
-/

namespace GoldbachBelowTwo.Distribution.TransferEuler.Close

theorem ratio_le {η q : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    (1 + η) / (1 - q) ≤ 1 + 2 * η + 2 * q := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hη0 (by linarith : (0:ℝ) ≤ 1 - 2 * q),
    mul_nonneg hq0 (by linarith : (0:ℝ) ≤ 1 - 2 * q)]

theorem hup_abstract {C L v a η q Ft Fs s δ ε₁ ε : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (hv : 0 < v)
    (ha : 0 < a) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hFt0 : 0 ≤ Ft) (hFt : Ft ≤ 2) (hFs0 : 0 ≤ Fs / s) (hFs : Fs / s ≤ 4) (hδ : 0 ≤ δ)
    (hε₁ : 0 ≤ ε₁)
    (hsmall : a / v * (4 * (η + q) + 3 * (4 * δ + 25000 * ε₁)) ≤ ε) :
    C * (a / (v * L) * (1 + η)) / (1 - q) * (Ft + δ * Fs / s + 25000 * ε₁) ≤
      C / L * (a / v * Ft + ε) := by
  have hr := ratio_le hη0 hη hq0 hq
  have hq1 : 0 < 1 - q := by linarith
  have hδF : δ * Fs / s = δ * (Fs / s) := by ring
  rw [hδF]
  set Y := Ft + δ * (Fs / s) + 25000 * ε₁ with hY
  have hY0 : 0 ≤ Y := by
    have := mul_nonneg hδ hFs0; rw [hY]; linarith
  have hYle : Y ≤ Ft + (4 * δ + 25000 * ε₁) := by
    have := mul_le_mul_of_nonneg_left hFs hδ; rw [hY]; linarith
  have hav : 0 < a / v := div_pos ha hv
  have hlhs : C * (a / (v * L) * (1 + η)) / (1 - q) * Y = C / L * (a / v * ((1 + η) / (1 - q) * Y)) := by
    field_simp
  rw [hlhs]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hL.le)
  -- (1+η)/(1-q) * Y ≤ Ft + (4(η+q) + 3(4δ+25000ε₁))
  have hR0 : 0 ≤ (1 + η) / (1 - q) := div_nonneg (by linarith) hq1.le
  have h1 : (1 + η) / (1 - q) * Y ≤ (1 + 2 * η + 2 * q) * (Ft + (4 * δ + 25000 * ε₁)) :=
    mul_le_mul hr hYle hY0 (by linarith)
  have hE : 0 ≤ 4 * δ + 25000 * ε₁ := by linarith
  have h2 : (1 + 2 * η + 2 * q) * (Ft + (4 * δ + 25000 * ε₁)) ≤
      Ft + (4 * (η + q) + 3 * (4 * δ + 25000 * ε₁)) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ η + q) hE,
      mul_nonneg (by linarith : (0:ℝ) ≤ η + q) hFt0]
  have h3 := le_trans h1 h2
  calc a / v * ((1 + η) / (1 - q) * Y)
      ≤ a / v * (Ft + (4 * (η + q) + 3 * (4 * δ + 25000 * ε₁))) :=
        mul_le_mul_of_nonneg_left h3 hav.le
    _ = a / v * Ft + a / v * (4 * (η + q) + 3 * (4 * δ + 25000 * ε₁)) := by ring
    _ ≤ a / v * Ft + ε := by linarith

end GoldbachBelowTwo.Distribution.TransferEuler.Close

namespace GoldbachBelowTwo.Distribution.TransferEuler.Close

/-- Abstract scalar form of the lower slack inequality (the `X ≤ …` part of `hlo`), with
`H = exp(log(BN)/((z-2) log z)) ∈ [1, 1+h]`, `δ = t - s`, `G = F(s-1)/s`. -/
theorem hlo_abstract {C L v a η H h ft Fm s δ ε₁ ε : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (hv : 0 < v)
    (ha : 0 < a) (hη0 : 0 ≤ η) (hh0 : 0 ≤ h) (hηh : η + h ≤ 1) (hH1 : 1 ≤ H) (hH : H ≤ 1 + h)
    (hft : ft ≤ 2) (hG0 : 0 ≤ Fm / s) (hG : Fm / s ≤ 4) (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁)
    (hpos : 0 ≤ ft - δ * Fm / s - 25000 * ε₁)
    (hsmall : a / v * (2 * (η + h) + (4 * δ + 25000 * ε₁)) ≤ ε) :
    C / L * (a / v * ft - ε) ≤
      C * (a / (v * L) * (1 - η)) / H * (ft - δ * Fm / s - 25000 * ε₁) := by
  have e : δ * Fm / s = δ * (Fm / s) := by ring
  rw [e] at hpos ⊢
  set G := Fm / s with hGdef
  have hH0 : 0 < H := by linarith
  have hav : 0 < a / v := div_pos ha hv
  set W := ft - δ * G - 25000 * ε₁ with hW
  have hrhs : C * (a / (v * L) * (1 - η)) / H * W = C / L * (a / v * ((1 - η) / H * W)) := by
    field_simp
  rw [hrhs]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hL.le)
  -- (1-η)/H ≥ 1 - η - h
  have hinv : 1 - h ≤ 1 / H := by
    rw [le_div_iff₀ hH0]; nlinarith
  have hr : 1 - η - h ≤ (1 - η) / H := by
    rw [div_eq_mul_one_div]
    have h1η : 0 ≤ 1 - η := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hinv h1η, mul_nonneg hη0 hh0]
  have h1 : (1 - η - h) * W ≤ (1 - η) / H * W := mul_le_mul_of_nonneg_right hr hpos
  have hδG : δ * G ≤ 4 * δ := by have := mul_le_mul_of_nonneg_left hG hδ; linarith
  have h2 : ft - (2 * (η + h) + (4 * δ + 25000 * ε₁)) ≤ (1 - η - h) * W := by
    have hW' : W ≤ ft := by
      rw [hW]
      have : 0 ≤ δ * G + 25000 * ε₁ := by have := mul_nonneg hδ hG0; linarith
      linarith
    have : (η + h) * W ≤ (η + h) * 2 :=
      mul_le_mul_of_nonneg_left (le_trans hW' hft) (by linarith)
    nlinarith
  calc a / v * ft - ε ≤ a / v * ft - a / v * (2 * (η + h) + (4 * δ + 25000 * ε₁)) := by linarith
    _ = a / v * (ft - (2 * (η + h) + (4 * δ + 25000 * ε₁))) := by ring
    _ ≤ a / v * ((1 - η) / H * W) :=
        mul_le_mul_of_nonneg_left (le_trans h2 h1) hav.le

end GoldbachBelowTwo.Distribution.TransferEuler.Close
