import Mathlib

/-!
# R1, step 1: Poisson summation along an arithmetic progression

For `φ : ℝ → ℂ` smooth with compact support, `c, D > 0`, `β ∈ ℝ`:
```
∑_{n ∈ ℤ} φ((β + c n)/D) = ∑_{h ∈ ℤ} (D/c) · φ̂(hD/c) · e(hβ/c),
```
with Mathlib's `𝓕 φ (ξ) = ∫ e(-xξ) φ(x) dx`. This is the Poisson step in `b` of `kernel.md`
(`b ≡ β mod c`, `ψ(b/D)`). Proved from `SchwartzMap.tsum_eq_tsum_fourier`.
-/

open Complex MeasureTheory
open scoped FourierTransform ContDiff Real

namespace GoldbachBelowTwo.Spectral.R1

/-- Fourier transform of an affine reparametrisation: `𝓕 (φ(a·+b)) (w) = |a|⁻¹ e(bw/a) 𝓕φ(w/a)`. -/
theorem fourier_comp_affine (φ : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b w : ℝ) :
    𝓕 (fun t => φ (a * t + b)) w =
      ((|a⁻¹| : ℝ) : ℂ) * Complex.exp (2 * π * I * (b * w / a)) * 𝓕 φ (w / a) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  set F : ℝ → ℂ := fun y => Complex.exp (↑(-2 * π * ((y - b) / a) * w) * I) • φ y with hF
  have h1 : (fun v : ℝ => Complex.exp (↑(-2 * π * v * w) * I) • φ (a * v + b)) =
      fun v => (fun y => F (y + b)) (a * v) := by
    funext v; simp only [hF, add_sub_cancel_right, mul_div_cancel_left₀ v ha]
  rw [h1, Measure.integral_comp_mul_left (fun y => F (y + b)) a,
    integral_add_right_eq_self F b]
  have h2 : F = fun y => Complex.exp (2 * π * I * (b * w / a)) •
      (Complex.exp (↑(-2 * π * y * (w / a)) * I) • φ y) := by
    funext y; simp only [hF, smul_eq_mul]; rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp; ring
  rw [h2, integral_smul, smul_eq_mul, Complex.real_smul]
  ring

/-- **Poisson summation along an arithmetic progression.** -/
theorem poisson_ap (φ : ℝ → ℂ) (hs : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D) (β : ℝ) :
    ∑' n : ℤ, φ ((β + c * n) / D) =
      ∑' h : ℤ, ((D / c : ℝ) : ℂ) * 𝓕 φ (h * D / c) *
        Complex.exp (2 * π * I * (h * β / c)) := by
  set a : ℝ := c / D with ha_def
  have ha : a ≠ 0 := by positivity
  set g : ℝ → ℂ := fun t => φ (a * t + β / D) with hg
  have hgs : ContDiff ℝ ∞ g := hs.comp (by fun_prop)
  have hgc : HasCompactSupport g := by
    have : g = φ ∘ (Homeomorph.trans (Homeomorph.mulLeft₀ a ha) (Homeomorph.addRight (β / D))) := by
      funext t; simp [hg]
    rw [this]; exact hcs.comp_homeomorph _
  have hP := SchwartzMap.tsum_eq_tsum_fourier (hgc.toSchwartzMap hgs) 0
  have hcoe : ((hgc.toSchwartzMap hgs : SchwartzMap ℝ ℂ) : ℝ → ℂ) = g := rfl
  simp only [SchwartzMap.fourier_coe, hcoe, zero_add, fourier_coe_apply, Complex.ofReal_zero,
    mul_zero, zero_div, Complex.exp_zero, mul_one] at hP
  have hl : ∀ n : ℤ, g n = φ ((β + c * n) / D) := by
    intro n; simp only [hg, ha_def]; congr 1; field_simp; ring
  simp only [hl] at hP
  rw [hP]
  congr 1; funext h
  rw [hg, fourier_comp_affine φ ha]
  have habs : |a⁻¹| = D / c := by rw [ha_def, inv_div, abs_of_pos (by positivity)]
  rw [habs]
  have e1 : (h : ℝ) / a = h * D / c := by rw [ha_def]; field_simp
  have e2 : ((β / D : ℝ) : ℂ) * ((h : ℝ) : ℂ) / (a : ℂ) = (h : ℂ) * β / c := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [ha_def]; push_cast; field_simp
  rw [e1, e2]; ring

end GoldbachBelowTwo.Spectral.R1
