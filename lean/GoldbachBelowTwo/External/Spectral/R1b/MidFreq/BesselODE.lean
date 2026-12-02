import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.BesselBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, Bessel bounds part 1: Euler IBP and Bessel differential equations

Proves:
1. `eulerOp s ψ y = (y ∂_y)^2 ψ y + s * y^2 * ψ y`, its `C^∞` regularity, support preservation,
   and the explicit fourth-order bound `‖eulerOp s (eulerOp s φ) y‖ ≤ 10 * (1 + b)^4 * V` for
   `EulerBound φ a b V` and `‖s‖ = 1`.
2. Two-step Euler integration by parts (`eulerOp_ibp_sq`): if `f : ℝ → ℂ` satisfies
   `eulerOp s f y = lam * f y` on `(0, ∞)` with continuous `f, f', (y f')'`, then
   `lam ^ 2 * ∫ y in Ioi 0, f y * φ y / y = ∫ y in Ioi 0, f y * eulerOp s (eulerOp s φ) y / y`.
3. The Bessel differential equation for `Complex.besselJ ν` (`s = 1`, `lam = ν ^ 2`, proved from
   Mathlib's `regularizedHGFun_zero_singleton_eq_mul_add_mul`) and for `besselK (2 * I * r)`
   (`s = -1`, `lam = -4 * r ^ 2`, proved by differentiating under the integral sign and
   integrating by parts twice in `u`).
-/

open Complex MeasureTheory Filter
open scoped ContDiff Topology

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-! ### Euler differential operator `L_s = (y ∂_y)^2 + s * y^2` -/

/-- The second-order Bessel Euler operator `L_s ψ y = (y ∂_y)^2 ψ y + s * y^2 * ψ y`. -/
noncomputable def eulerOp (s : ℂ) (ψ : ℝ → ℂ) (y : ℝ) : ℂ :=
  eulerDeriv 2 ψ y + s * ((y : ℂ) ^ 2) * ψ y

theorem contDiff_eulerOp {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (s : ℂ) :
    ContDiff ℝ ∞ (eulerOp s ψ) :=
  (contDiff_eulerDeriv hψ 2).add
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).mul hψ)

private theorem supp_deriv_complex {ψ : ℝ → ℂ} {a b : ℝ}
    (hsupp : ∀ x, ψ x ≠ 0 → a ≤ x ∧ x ≤ b) :
    ∀ x, deriv ψ x ≠ 0 → a ≤ x ∧ x ≤ b := by
  intro x hx
  by_contra hnot
  have hopen : IsOpen ((Set.Icc a b)ᶜ) := isClosed_Icc.isOpen_compl
  have hev : ψ =ᶠ[nhds x] fun _ => (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    by_contra hne; exact hy (hsupp y hne)
  exact hx (by rw [hev.deriv_eq, deriv_const])

theorem supp_eulerDeriv {ψ : ℝ → ℂ} {a b : ℝ}
    (hsupp : ∀ x, ψ x ≠ 0 → a ≤ x ∧ x ≤ b) :
    ∀ (j : ℕ) (x : ℝ), eulerDeriv j ψ x ≠ 0 → a ≤ x ∧ x ≤ b
  | 0, x, hx => hsupp x hx
  | j + 1, x, hx => by
      change (x : ℂ) * deriv (eulerDeriv j ψ) x ≠ 0 at hx
      exact supp_deriv_complex (supp_eulerDeriv hsupp j) x (right_ne_zero_of_mul hx)

theorem supp_eulerOp {ψ : ℝ → ℂ} {a b : ℝ}
    (hsupp : ∀ x, ψ x ≠ 0 → a ≤ x ∧ x ≤ b) (s : ℂ) :
    ∀ x, eulerOp s ψ x ≠ 0 → a ≤ x ∧ x ≤ b := by
  intro x hx
  by_contra hnot
  have h1 : eulerDeriv 2 ψ x = 0 := by by_contra h; exact hnot (supp_eulerDeriv hsupp 2 x h)
  have h2 : ψ x = 0 := by by_contra h; exact hnot (hsupp x h)
  apply hx; simp [eulerOp, h1, h2]

private theorem eulerDeriv_one_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : ℝ) :
    eulerDeriv 1 (fun x => f x + g x) y = eulerDeriv 1 f y + eulerDeriv 1 g y := by
  simp only [eulerDeriv]
  have hdf : DifferentiableAt ℝ f y := hf.differentiable (by simp) y
  have hdg : DifferentiableAt ℝ g y := hg.differentiable (by simp) y
  rw [deriv_fun_add hdf hdg]; ring

private theorem eulerDeriv_two_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : ℝ) :
    eulerDeriv 2 (fun x => f x + g x) y = eulerDeriv 2 f y + eulerDeriv 2 g y := by
  have h1 : eulerDeriv 1 (fun x => f x + g x) = fun x => eulerDeriv 1 f x + eulerDeriv 1 g x :=
    funext (eulerDeriv_one_add hf hg)
  change (y : ℂ) * deriv (eulerDeriv 1 (fun x => f x + g x)) y =
    (y : ℂ) * deriv (eulerDeriv 1 f) y + (y : ℂ) * deriv (eulerDeriv 1 g) y
  rw [h1]
  have hdf : DifferentiableAt ℝ (eulerDeriv 1 f) y :=
    (contDiff_eulerDeriv hf 1).differentiable (by simp) y
  have hdg : DifferentiableAt ℝ (eulerDeriv 1 g) y :=
    (contDiff_eulerDeriv hg 1).differentiable (by simp) y
  rw [deriv_fun_add hdf hdg]; ring

private theorem eulerDeriv_one_const_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (y : ℝ) :
    eulerDeriv 1 (fun x => c * f x) y = c * eulerDeriv 1 f y := by
  simp only [eulerDeriv]
  rw [deriv_const_mul c (hf.differentiable (by simp) y)]; ring

private theorem eulerDeriv_two_const_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (y : ℝ) :
    eulerDeriv 2 (fun x => c * f x) y = c * eulerDeriv 2 f y := by
  have h1 : eulerDeriv 1 (fun x => c * f x) = fun x => c * eulerDeriv 1 f x :=
    funext (eulerDeriv_one_const_mul hf c)
  change (y : ℂ) * deriv (eulerDeriv 1 (fun x => c * f x)) y = c * ((y : ℂ) * deriv (eulerDeriv 1 f) y)
  rw [h1, deriv_const_mul c ((contDiff_eulerDeriv hf 1).differentiable (by simp) y)]; ring

private theorem eulerDeriv_one_sq_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (y : ℝ) :
    eulerDeriv 1 (fun x => (x : ℂ) ^ 2 * f x) y =
      2 * (y : ℂ) ^ 2 * f y + (y : ℂ) ^ 2 * eulerDeriv 1 f y := by
  simp only [eulerDeriv]
  have hsq : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    convert h1.fun_pow 2 using 1; ring
  have hmul := hsq.fun_mul (hf.differentiable (by simp) y).hasDerivAt
  rw [hmul.deriv]; ring

private theorem eulerDeriv_two_sq_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (y : ℝ) :
    eulerDeriv 2 (fun x => (x : ℂ) ^ 2 * f x) y =
      4 * (y : ℂ) ^ 2 * f y + 4 * (y : ℂ) ^ 2 * eulerDeriv 1 f y + (y : ℂ) ^ 2 * eulerDeriv 2 f y := by
  have h1 : eulerDeriv 1 (fun x => (x : ℂ) ^ 2 * f x) =
      fun x : ℝ => (2 : ℂ) * ((x : ℂ) ^ 2 * f x) + (x : ℂ) ^ 2 * eulerDeriv 1 f x := by
    funext x; rw [eulerDeriv_one_sq_mul hf x]; ring
  change eulerDeriv 1 (eulerDeriv 1 (fun x => (x : ℂ) ^ 2 * f x)) y = _
  rw [h1]
  have hcd1 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) ^ 2 * f x) :=
    (Complex.ofRealCLM.contDiff.pow 2).mul hf
  have hcd2 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) ^ 2 * eulerDeriv 1 f x) :=
    (Complex.ofRealCLM.contDiff.pow 2).mul (contDiff_eulerDeriv hf 1)
  rw [eulerDeriv_one_add (contDiff_const.mul hcd1) hcd2 y,
    eulerDeriv_one_const_mul hcd1 2 y,
    eulerDeriv_one_sq_mul hf y,
    eulerDeriv_one_sq_mul (contDiff_eulerDeriv hf 1) y]
  change 2 * (2 * (y : ℂ) ^ 2 * f y + (y : ℂ) ^ 2 * eulerDeriv 1 f y) +
      (2 * (y : ℂ) ^ 2 * eulerDeriv 1 f y + (y : ℂ) ^ 2 * eulerDeriv 2 f y) = _
  ring

/-- Exact expansion of `L_s (L_s φ)`. -/
theorem eulerOp_sq_formula {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (s : ℂ) (y : ℝ) :
    eulerOp s (eulerOp s φ) y =
      eulerDeriv 4 φ y +
      s * (y : ℂ) ^ 2 * (2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y + 4 * φ y) +
      s ^ 2 * (y : ℂ) ^ 4 * φ y := by
  unfold eulerOp
  have hcd2 : ContDiff ℝ ∞ (eulerDeriv 2 φ) := contDiff_eulerDeriv hφ 2
  have hcd_sq : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) ^ 2 * φ x) :=
    (Complex.ofRealCLM.contDiff.pow 2).mul hφ
  have hrew : (fun x : ℝ => eulerDeriv 2 φ x + s * (x : ℂ) ^ 2 * φ x) =
      fun x : ℝ => eulerDeriv 2 φ x + s * ((x : ℂ) ^ 2 * φ x) := by funext x; ring
  rw [hrew, eulerDeriv_two_add hcd2 (contDiff_const.mul hcd_sq) y,
    eulerDeriv_two_const_mul hcd_sq s y, eulerDeriv_two_sq_mul hφ y]
  have h4 : eulerDeriv 2 (eulerDeriv 2 φ) y = eulerDeriv 4 φ y := rfl
  rw [h4]
  ring

/-- Pointwise bound `‖L_s (L_s φ) y‖ ≤ 10 * (1 + b)^4 * V` for `EulerBound φ a b V` and `‖s‖ = 1`. -/
theorem norm_eulerOp_sq_le {φ : ℝ → ℂ} {a b V : ℝ} (hE : EulerBound φ a b V)
    {s : ℂ} (hs : ‖s‖ = 1) (y : ℝ) :
    ‖eulerOp s (eulerOp s φ) y‖ ≤ 10 * (1 + b) ^ 4 * V := by
  obtain ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩ := hE
  have hb : 0 < b := lt_trans ha hab
  by_cases h0 : eulerOp s (eulerOp s φ) y = 0
  · rw [h0, norm_zero]; positivity
  have hy_mem : a ≤ y ∧ y ≤ b := supp_eulerOp (supp_eulerOp hsupp s) s y h0
  have hy_pos : 0 < y := lt_of_lt_of_le ha hy_mem.1
  rw [eulerOp_sq_formula hKuz.smooth s y]
  have hd0 : ‖φ y‖ ≤ V := hderiv 0 (by omega) y hy_pos
  have hd1 : ‖eulerDeriv 1 φ y‖ ≤ V := hderiv 1 (by omega) y hy_pos
  have hd2 : ‖eulerDeriv 2 φ y‖ ≤ V := hderiv 2 (by omega) y hy_pos
  have hd4 : ‖eulerDeriv 4 φ y‖ ≤ V := hderiv 4 (by omega) y hy_pos
  have hmid : ‖2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y + 4 * φ y‖ ≤ 10 * V := by
    calc ‖2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y + 4 * φ y‖
        ≤ ‖2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y‖ + ‖4 * φ y‖ := norm_add_le _ _
      _ ≤ (‖2 * eulerDeriv 2 φ y‖ + ‖4 * eulerDeriv 1 φ y‖) + ‖4 * φ y‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 2 * ‖eulerDeriv 2 φ y‖ + 4 * ‖eulerDeriv 1 φ y‖ + 4 * ‖φ y‖ := by
          simp only [norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * V + 4 * V + 4 * V := by linarith
      _ = 10 * V := by ring
  have hy_norm : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
  have hy2 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy_pos.le hy_mem.2 2
  have hy4 : y ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hy_pos.le hy_mem.2 4
  have hpoly : 1 + 10 * b ^ 2 + b ^ 4 ≤ 10 * (1 + b) ^ 4 := by
    have h1 : 0 ≤ b := hb.le
    nlinarith only [h1, sq_nonneg b, sq_nonneg (b ^ 2)]
  calc ‖eulerDeriv 4 φ y + s * (y : ℂ) ^ 2 * (2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y + 4 * φ y) +
          s ^ 2 * (y : ℂ) ^ 4 * φ y‖
      ≤ ‖eulerDeriv 4 φ y + s * (y : ℂ) ^ 2 * (2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y + 4 * φ y)‖ +
          ‖s ^ 2 * (y : ℂ) ^ 4 * φ y‖ := norm_add_le _ _
    _ ≤ (‖eulerDeriv 4 φ y‖ + ‖s * (y : ℂ) ^ 2 * (2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y + 4 * φ y)‖) +
          ‖s ^ 2 * (y : ℂ) ^ 4 * φ y‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖eulerDeriv 4 φ y‖ + y ^ 2 * ‖2 * eulerDeriv 2 φ y + 4 * eulerDeriv 1 φ y + 4 * φ y‖ +
          y ^ 4 * ‖φ y‖ := by
        simp only [norm_mul, norm_pow, hs, hy_norm, one_pow, one_mul]
    _ ≤ V + b ^ 2 * (10 * V) + b ^ 4 * V := by
        gcongr
    _ = (1 + 10 * b ^ 2 + b ^ 4) * V := by ring
    _ ≤ 10 * (1 + b) ^ 4 * V := mul_le_mul_of_nonneg_right hpoly hV

/-! ### Euler integration by parts on `(0, ∞)` -/

/-- One step of Euler IBP for compactly supported smooth `ψ` in `[a, b] ⊂ (0, ∞)`. -/
private theorem euler_ibp_one {f f' ψ : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hf : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    (hf'_cont : ContinuousOn f' (Set.Ioi 0))
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : ∀ x, ψ x ≠ 0 → a ≤ x ∧ x ≤ b) :
    ∫ y in Set.Ioi (0 : ℝ), ((y : ℂ) * f' y) * ψ y / (y : ℂ) =
      -(∫ y in Set.Ioi (0 : ℝ), f y * eulerDeriv 1 ψ y / (y : ℂ)) := by
  set a' : ℝ := a / 2
  set b' : ℝ := b + 1
  have ha' : 0 < a' := by simp only [a']; linarith
  have hab' : a' < b' := by simp only [a', b']; linarith
  have hsub_Ioi : Set.Icc a' b' ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha' hy.1
  have hψ_supp' : ∀ y, y ∉ Set.Icc a' b' → ψ y = 0 := fun y hy => by
    by_contra hne; have h := hsupp y hne; exact hy ⟨by simp only [a']; linarith, by simp only [b']; linarith⟩
  have hψ'_supp' : ∀ y, y ∉ Set.Icc a' b' → deriv ψ y = 0 := fun y hy => by
    by_contra hne
    have h := supp_deriv_complex hsupp y hne
    exact hy ⟨by simp only [a']; linarith, by simp only [b']; linarith⟩
  have hLHS : ∫ y in Set.Ioi (0 : ℝ), ((y : ℂ) * f' y) * ψ y / (y : ℂ) =
      ∫ y in a'..b', f' y * ψ y := by
    rw [intervalIntegral.integral_of_le hab'.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    congr 1; funext y
    by_cases hy : y ∈ Set.Icc a' b'
    · have hy0 : 0 < y := hsub_Ioi hy
      have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
      rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hy]
      field_simp
    · rw [Set.indicator_of_notMem hy]
      by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hy0, hψ_supp' y hy]; simp
      · rw [Set.indicator_of_notMem hy0]
  have hRHS : ∫ y in Set.Ioi (0 : ℝ), f y * eulerDeriv 1 ψ y / (y : ℂ) =
      ∫ y in a'..b', f y * deriv ψ y := by
    rw [intervalIntegral.integral_of_le hab'.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    congr 1; funext y
    by_cases hy : y ∈ Set.Icc a' b'
    · have hy0 : 0 < y := hsub_Ioi hy
      have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
      rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hy]
      simp only [eulerDeriv]; field_simp
    · rw [Set.indicator_of_notMem hy]
      by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hy0]
        simp only [eulerDeriv, hψ'_supp' y hy, mul_zero, zero_div]
      · rw [Set.indicator_of_notMem hy0]
  rw [hLHS, hRHS]
  have hf_uIcc : ∀ y ∈ Set.uIcc a' b', HasDerivAt f (f' y) y := fun y hy => by
    rw [Set.uIcc_of_le hab'.le] at hy; exact hf y (hsub_Ioi hy)
  have hψ_uIcc : ∀ y ∈ Set.uIcc a' b', HasDerivAt ψ (deriv ψ y) y := fun y _ =>
    (hψ.differentiable (by simp) y).hasDerivAt
  have hf'_int : IntervalIntegrable f' volume a' b' := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab'.le]
    exact (hf'_cont.mono hsub_Ioi).integrableOn_Icc
  have hψ'_int : IntervalIntegrable (deriv ψ) volume a' b' :=
    ((contDiff_infty_iff_deriv.1 hψ).2.continuous).intervalIntegrable a' b'
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_uIcc hψ_uIcc hf'_int hψ'_int
  have hψa' : ψ a' = 0 := by
    by_contra hne; have h := (hsupp a' hne).1; simp only [a'] at h; linarith
  have hψb' : ψ b' = 0 := by
    by_contra hne; have h := (hsupp b' hne).2; simp only [b'] at h; linarith
  rw [hψa', hψb', mul_zero, mul_zero, sub_self] at hparts
  have hcomm : ∫ y in a'..b', f' y * ψ y = -(∫ y in a'..b', f y * deriv ψ y) := by
    have := eq_neg_of_add_eq_zero_left (show (∫ y in a'..b', f y * deriv ψ y) +
        (∫ y in a'..b', f' y * ψ y) = 0 by
      have : ∫ y in a'..b', f y * deriv ψ y = -∫ y in a'..b', f' y * ψ y := by
        simpa [zero_sub] using hparts
      rw [this, neg_add_cancel])
    simpa [neg_neg] using congrArg Neg.neg this |>.symm
  exact hcomm

/-- Two-step Euler IBP for any `C²` solution of `((y ∂_y)^2 + s y^2) f = lam * f` on `(0, ∞)`. -/
theorem eulerOp_ibp_sq {f f' g' : ℝ → ℂ} {φ : ℝ → ℂ} {a b V : ℝ} {s lam : ℂ}
    (hE : EulerBound φ a b V)
    (hf : ∀ y : ℝ, 0 < y → HasDerivAt f (f' y) y)
    (hf'_cont : ContinuousOn f' (Set.Ioi 0))
    (hg : ∀ y : ℝ, 0 < y → HasDerivAt (fun x : ℝ => (x : ℂ) * f' x) (g' y) y)
    (hg'_cont : ContinuousOn g' (Set.Ioi 0))
    (hode : ∀ y : ℝ, 0 < y → (y : ℂ) * g' y + s * (y : ℂ) ^ 2 * f y = lam * f y) :
    lam ^ 2 * ∫ y in Set.Ioi (0 : ℝ), f y * φ y / (y : ℂ) =
      ∫ y in Set.Ioi (0 : ℝ), f y * eulerOp s (eulerOp s φ) y / (y : ℂ) := by
  obtain ⟨hKuz, ha, hab, _, hsupp, _⟩ := hE
  have hf_cont : ContinuousOn f (Set.Ioi 0) := fun y hy =>
    (hf y hy).continuousAt.continuousWithinAt
  have hone : ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → (∀ x, ψ x ≠ 0 → a ≤ x ∧ x ≤ b) →
      lam * ∫ y in Set.Ioi (0 : ℝ), f y * ψ y / (y : ℂ) =
        ∫ y in Set.Ioi (0 : ℝ), f y * eulerOp s ψ y / (y : ℂ) := by
    intro ψ hψ hψs
    have hstep1 := euler_ibp_one ha hab hg hg'_cont hψ hψs
    have hstep2 := euler_ibp_one ha hab hf hf'_cont (contDiff_eulerDeriv hψ 1) (supp_eulerDeriv hψs 1)
    have htwo : ∫ y in Set.Ioi (0 : ℝ), ((y : ℂ) * g' y) * ψ y / (y : ℂ) =
        ∫ y in Set.Ioi (0 : ℝ), f y * eulerDeriv 2 ψ y / (y : ℂ) := by
      rw [hstep1, hstep2, neg_neg]; rfl
    -- Helper: integrability on `Ioi 0` for continuous-on-`Ioi 0` times compactly supported in `[a, b]`
    have hint_of : ∀ (u v : ℝ → ℂ), ContinuousOn u (Set.Ioi 0) → Continuous v →
        (∀ x, v x ≠ 0 → a ≤ x ∧ x ≤ b) →
        IntegrableOn (fun y : ℝ => u y * v y / (y : ℂ)) (Set.Ioi 0) := by
      intro u v hu hv hvs
      have hcont : ContinuousOn (fun y : ℝ => u y * v y / (y : ℂ)) (Set.Icc a b) := by
        refine ((hu.mono fun y (hy : y ∈ Set.Icc a b) => lt_of_lt_of_le ha hy.1).mul hv.continuousOn).div
          Complex.continuous_ofReal.continuousOn fun y (hy : y ∈ Set.Icc a b) =>
            Complex.ofReal_ne_zero.2 (lt_of_lt_of_le ha hy.1).ne'
      have hint_Icc : IntegrableOn (fun y : ℝ => u y * v y / (y : ℂ)) (Set.Icc a b) :=
        hcont.integrableOn_Icc
      have heq_ind : (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ => u y * v y / (y : ℂ)) =
          (Set.Icc a b).indicator (fun y : ℝ => u y * v y / (y : ℂ)) := by
        funext y
        by_cases hy : y ∈ Set.Icc a b
        · rw [Set.indicator_of_mem (lt_of_lt_of_le ha hy.1), Set.indicator_of_mem hy]
        · have hv0 : v y = 0 := by by_contra hne; exact hy (hvs y hne)
          rw [Set.indicator_of_notMem hy]
          by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hy0, hv0]; simp
          · rw [Set.indicator_of_notMem hy0]
      rw [← integrable_indicator_iff measurableSet_Ioi, heq_ind,
        integrable_indicator_iff measurableSet_Icc]
      exact hint_Icc
    have hint1 : IntegrableOn (fun y : ℝ => ((y : ℂ) * g' y) * ψ y / (y : ℂ)) (Set.Ioi 0) :=
      hint_of (fun y : ℝ => (y : ℂ) * g' y) ψ
        (Complex.continuous_ofReal.continuousOn.mul hg'_cont) hψ.continuous hψs
    have hint2 : IntegrableOn (fun y : ℝ => (s * (y : ℂ) ^ 2 * f y) * ψ y / (y : ℂ)) (Set.Ioi 0) :=
      hint_of (fun y : ℝ => s * (y : ℂ) ^ 2 * f y) ψ
        ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 2)).mul hf_cont)
        hψ.continuous hψs
    have hint3 : IntegrableOn (fun y => f y * eulerDeriv 2 ψ y / (y : ℂ)) (Set.Ioi 0) :=
      hint_of f (eulerDeriv 2 ψ) hf_cont (contDiff_eulerDeriv hψ 2).continuous (supp_eulerDeriv hψs 2)
    have hint4 : IntegrableOn (fun y => f y * (s * (y : ℂ) ^ 2 * ψ y) / (y : ℂ)) (Set.Ioi 0) :=
      hint_of f (fun y => s * (y : ℂ) ^ 2 * ψ y) hf_cont
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul hψ.continuous)
        (fun x hx => hψs x (right_ne_zero_of_mul hx))
    calc lam * ∫ y in Set.Ioi (0 : ℝ), f y * ψ y / (y : ℂ)
        = ∫ y in Set.Ioi (0 : ℝ), lam * (f y * ψ y / (y : ℂ)) := (integral_const_mul _ _).symm
      _ = ∫ y in Set.Ioi (0 : ℝ),
            (((y : ℂ) * g' y) * ψ y / (y : ℂ) + (s * (y : ℂ) ^ 2 * f y) * ψ y / (y : ℂ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
          have h := hode y hy
          calc lam * (f y * ψ y / (y : ℂ))
              = (lam * f y) * ψ y / (y : ℂ) := by ring
            _ = ((y : ℂ) * g' y + s * (y : ℂ) ^ 2 * f y) * ψ y / (y : ℂ) := by rw [← h]
            _ = _ := by ring
      _ = (∫ y in Set.Ioi (0 : ℝ), ((y : ℂ) * g' y) * ψ y / (y : ℂ)) +
          (∫ y in Set.Ioi (0 : ℝ), (s * (y : ℂ) ^ 2 * f y) * ψ y / (y : ℂ)) :=
          integral_add hint1 hint2
      _ = (∫ y in Set.Ioi (0 : ℝ), f y * eulerDeriv 2 ψ y / (y : ℂ)) +
          (∫ y in Set.Ioi (0 : ℝ), f y * (s * (y : ℂ) ^ 2 * ψ y) / (y : ℂ)) := by
          rw [htwo]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
      _ = ∫ y in Set.Ioi (0 : ℝ),
            (f y * eulerDeriv 2 ψ y / (y : ℂ) + f y * (s * (y : ℂ) ^ 2 * ψ y) / (y : ℂ)) :=
          (integral_add hint3 hint4).symm
      _ = ∫ y in Set.Ioi (0 : ℝ), f y * eulerOp s ψ y / (y : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
          simp only [eulerOp]; ring
  calc lam ^ 2 * ∫ y in Set.Ioi (0 : ℝ), f y * φ y / (y : ℂ)
      = lam * (lam * ∫ y in Set.Ioi (0 : ℝ), f y * φ y / (y : ℂ)) := by ring
    _ = lam * ∫ y in Set.Ioi (0 : ℝ), f y * eulerOp s φ y / (y : ℂ) := by
        rw [hone φ hKuz.smooth hsupp]
    _ = ∫ y in Set.Ioi (0 : ℝ), f y * eulerOp s (eulerOp s φ) y / (y : ℂ) :=
        hone (eulerOp s φ) (contDiff_eulerOp hKuz.smooth s) (supp_eulerOp hsupp s)

/-! ### Bessel ODE for `Complex.besselJ ν` -/

/-- Derivative of `F₀₁(u)(z)`: `d/dz F₀₁(u)(z) = F₀₁(u + 1)(z)`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton (u z : ℂ) :
    HasDerivAt (Complex.regularizedHGFun 0 {u}) (Complex.regularizedHGFun 0 {u + 1} z) z := by
  let R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by positivity
  let g : ℕ → ℂ → ℂ := fun n w => w ^ n * Complex.regularizedHGFunCoeff 0 {u} n
  let g' : ℕ → ℂ → ℂ := fun n w =>
    match n with
    | 0 => 0
    | k + 1 => w ^ k * Complex.regularizedHGFunCoeff 0 {u + 1} k
  let bd : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => R ^ k * ‖Complex.regularizedHGFunCoeff 0 {u + 1} k‖
  have hcoeff : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * Complex.regularizedHGFunCoeff 0 {u} (k + 1) =
      Complex.regularizedHGFunCoeff 0 {u + 1} k := by
    intro k
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hadd : u + ((k : ℂ) + 1) = u + 1 + (k : ℂ) := by ring
    rw [hadd]
    field_simp
  have hg_d : ∀ n (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g n) (g' n w) w := by
    intro n w _
    cases n with
    | zero =>
      simpa [g, g'] using hasDerivAt_const w (Complex.regularizedHGFunCoeff 0 {u} 0)
    | succ k =>
      have h1 : HasDerivAt (g (k + 1))
          (((k + 1 : ℕ) : ℂ) * w ^ k * 1 * Complex.regularizedHGFunCoeff 0 {u} (k + 1)) w := by
        simpa [g] using ((hasDerivAt_id w).fun_pow (k + 1)).mul_const (Complex.regularizedHGFunCoeff 0 {u} (k + 1))
      convert h1 using 1
      dsimp only [g']
      rw [← hcoeff k]; ring
  have hbd_sum : Summable bd := by
    have hsum1 : Summable (fun k : ℕ => ‖(R : ℂ) ^ k * Complex.regularizedHGFunCoeff 0 {u + 1} k‖) := by
      have hser := (Complex.regularizedHGFunSeries 0 {u + 1}).summable_norm_apply (x := (R : ℂ)) (by simp)
      refine hser.congr fun k => ?_
      simp [Complex.regularizedHGFunSeries, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR_pos]
    have hsum2 : Summable (fun k : ℕ => R ^ k * ‖Complex.regularizedHGFunCoeff 0 {u + 1} k‖) := by
      refine hsum1.congr fun k => ?_
      simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    exact (summable_nat_add_iff 1).1 hsum2
  have hg'_bd : ∀ n (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → ‖g' n w‖ ≤ bd n := by
    intro n w hw
    cases n with
    | zero => simp [g', bd]
    | succ k =>
      simp only [g', bd, norm_mul, norm_pow]
      have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw).le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hwR k) (norm_nonneg _)
  have hg0 : Summable (fun n => g n 0) :=
    Complex.summable_pow_mul_regularizedHGFunCoeff_zero 0
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.2 (by simp [R])
  have hmain := hasDerivAt_tsum_of_isPreconnected hbd_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg_d hg'_bd
    (Metric.mem_ball_self hR_pos) hg0 hz_mem
  have hfun : (fun w : ℂ => ∑' n, g n w) = Complex.regularizedHGFun 0 {u} := by
    funext w
    simp [g, Complex.regularizedHGFun, FormalMultilinearSeries.sum, Complex.regularizedHGFunSeries]
  have hval : (∑' n, g' n z) = Complex.regularizedHGFun 0 {u + 1} z := by
    have hsum_g' : Summable (fun n => g' n z) :=
      Summable.of_norm_bounded hbd_sum fun n => hg'_bd n z (mem_ball_zero_iff.2 (by simp [R]))
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g', Complex.regularizedHGFun, FormalMultilinearSeries.sum, Complex.regularizedHGFunSeries]
  rwa [hfun, hval] at hmain

/-- Two-step Euler IBP applied to `Complex.besselJ ν`:
`ν ^ 4 * ∫ J_ν(y) φ(y) dy/y = ∫ J_ν(y) (L_1^2 φ)(y) dy/y`. -/
theorem besselJ_euler_ibp_sq (ν : ℂ) {φ : ℝ → ℂ} {a b V : ℝ} (hE : EulerBound φ a b V) :
    ν ^ 4 * ∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ν (y : ℂ) * φ y / (y : ℂ) =
      ∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ν (y : ℂ) * eulerOp 1 (eulerOp 1 φ) y / (y : ℂ) := by
  let F1 : ℂ → ℂ := Complex.regularizedHGFun 0 {ν + 1}
  let F2 : ℂ → ℂ := Complex.regularizedHGFun 0 {ν + 2}
  let F3 : ℂ → ℂ := Complex.regularizedHGFun 0 {ν + 3}
  have hF1_d : ∀ z : ℂ, HasDerivAt F1 (F2 z) z := fun z => by
    have h := hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) z
    simpa [F1, F2, add_assoc, one_add_one_eq_two] using h
  have hF2_d : ∀ z : ℂ, HasDerivAt F2 (F3 z) z := fun z => by
    have h := hasDerivAt_regularizedHGFun_zero_singleton (ν + 2) z
    simpa [F2, F3, add_assoc, show (2 : ℂ) + 1 = 3 by norm_num] using h
  let f : ℝ → ℂ := fun y => Complex.besselJ ν (y : ℂ)
  let f' : ℝ → ℂ := fun y =>
    ν / (y : ℂ) * ((y : ℂ) / 2) ^ ν * F1 (-((y : ℂ) / 2) ^ 2) -
      ((y : ℂ) / 2) * ((y : ℂ) / 2) ^ ν * F2 (-((y : ℂ) / 2) ^ 2)
  let g' : ℝ → ℂ := fun y =>
    (ν ^ 2 / (y : ℂ) - (y : ℂ)) * ((y : ℂ) / 2) ^ ν * F1 (-((y : ℂ) / 2) ^ 2)
  have hcpow_d : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun x : ℝ => ((x : ℂ) / 2) ^ ν) (ν / (y : ℂ) * ((y : ℂ) / 2) ^ ν) y := by
    intro y hy
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) / 2) (1 / 2 : ℂ) y :=
      ((hasDerivAt_id y).ofReal_comp).div_const 2
    have hslit : ((y : ℂ) / 2) ∈ Complex.slitPlane := by
      left; simp [hy]
    have h2 : HasDerivAt (fun z : ℂ => z ^ ν) (ν * ((y : ℂ) / 2) ^ (ν - 1)) ((y : ℂ) / 2) :=
      (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt
    have h3 : HasDerivAt (fun x : ℝ => ((x : ℂ) / 2) ^ ν)
        (ν * ((y : ℂ) / 2) ^ (ν - 1) * (1 / 2 : ℂ)) y := by
      simpa [Function.comp_def] using h2.comp y h1
    convert h3 using 1
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have hne : ((y : ℂ) / 2) ≠ 0 := div_ne_zero hyC (by norm_num)
    have hpow : ((y : ℂ) / 2) ^ ν = ((y : ℂ) / 2) ^ (ν - 1) * ((y : ℂ) / 2) := by
      calc ((y : ℂ) / 2) ^ ν = ((y : ℂ) / 2) ^ ((ν - 1) + 1) := by congr 1; ring
        _ = ((y : ℂ) / 2) ^ (ν - 1) * ((y : ℂ) / 2) ^ (1 : ℂ) := Complex.cpow_add _ _ hne
        _ = ((y : ℂ) / 2) ^ (ν - 1) * ((y : ℂ) / 2) := by rw [Complex.cpow_one]
    rw [hpow]; field_simp [hyC]
  have hz_d : ∀ y : ℝ, HasDerivAt (fun x : ℝ => -((x : ℂ) / 2) ^ 2) (-((y : ℂ) / 2)) y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) / 2) (1 / 2 : ℂ) y :=
      ((hasDerivAt_id y).ofReal_comp).div_const 2
    have h2 := (h1.fun_pow 2).neg
    convert h2 using 1; ring
  have hf_d : ∀ y : ℝ, 0 < y → HasDerivAt f (f' y) y := by
    intro y hy
    have h1 := hcpow_d y hy
    have h2 : HasDerivAt (fun x : ℝ => F1 (-((x : ℂ) / 2) ^ 2))
        (F2 (-((y : ℂ) / 2) ^ 2) * -((y : ℂ) / 2)) y := by
      simpa [Function.comp_def] using (hF1_d (-((y : ℂ) / 2) ^ 2)).comp y (hz_d y)
    have h3 := h1.fun_mul h2
    have hfeq : f = fun x : ℝ => ((x : ℂ) / 2) ^ ν * F1 (-((x : ℂ) / 2) ^ 2) := rfl
    rw [hfeq]
    convert h3 using 1
    dsimp only [f']; ring
  have hg_d : ∀ y : ℝ, 0 < y → HasDerivAt (fun x : ℝ => (x : ℂ) * f' x) (g' y) y := by
    intro y hy
    have hrew : (fun x : ℝ => (x : ℂ) * f' x) =ᶠ[nhds y]
        fun x : ℝ => ν * (((x : ℂ) / 2) ^ ν * F1 (-((x : ℂ) / 2) ^ 2)) -
          (2 * ((x : ℂ) / 2) ^ 2) * (((x : ℂ) / 2) ^ ν * F2 (-((x : ℂ) / 2) ^ 2)) := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hy] with x hx
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Set.mem_Ioi.1 hx).ne'
      dsimp only [f']; field_simp [hxC]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
    have hA : HasDerivAt (fun x : ℝ => ν * (((x : ℂ) / 2) ^ ν * F1 (-((x : ℂ) / 2) ^ 2)))
        (ν * f' y) y := (hf_d y hy).const_mul ν
    have hB1 : HasDerivAt (fun x : ℝ => 2 * ((x : ℂ) / 2) ^ 2) (y : ℂ) y := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) / 2) (1 / 2 : ℂ) y :=
        ((hasDerivAt_id y).ofReal_comp).div_const 2
      convert (h1.fun_pow 2).const_mul (2 : ℂ) using 1; ring
    have hB2_2 : HasDerivAt (fun x : ℝ => F2 (-((x : ℂ) / 2) ^ 2))
        (F3 (-((y : ℂ) / 2) ^ 2) * -((y : ℂ) / 2)) y := by
      simpa [Function.comp_def] using (hF2_d (-((y : ℂ) / 2) ^ 2)).comp y (hz_d y)
    have hB2 := (hcpow_d y hy).fun_mul hB2_2
    have hB := hB1.fun_mul hB2
    have hsub := hA.fun_sub hB
    convert hsub using 1
    have hrel := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) (-((y : ℂ) / 2) ^ 2)
    have hrel' : F1 (-((y : ℂ) / 2) ^ 2) =
        (ν + 1) * F2 (-((y : ℂ) / 2) ^ 2) + (-((y : ℂ) / 2) ^ 2) * F3 (-((y : ℂ) / 2) ^ 2) := by
      rw [show (ν + 1) + 1 = ν + 2 by ring, show (ν + 1) + 2 = ν + 3 by ring] at hrel
      exact hrel
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    dsimp only [g', f']
    rw [hrel']
    field_simp [hyC]; ring
  have hcpow_cont : ContinuousOn (fun y : ℝ => ((y : ℂ) / 2) ^ ν) (Set.Ioi 0) := fun y hy =>
    (hcpow_d y hy).continuousAt.continuousWithinAt
  have hF1_cont : Continuous (fun y : ℝ => F1 (-((y : ℂ) / 2) ^ 2)) :=
    (continuous_iff_continuousAt.2 fun z => (Complex.analyticAt_regularizedHGFun_zero z).continuousAt).comp
      (((Complex.continuous_ofReal.div_const 2).pow 2).neg)
  have hF2_cont : Continuous (fun y : ℝ => F2 (-((y : ℂ) / 2) ^ 2)) :=
    (continuous_iff_continuousAt.2 fun z => (Complex.analyticAt_regularizedHGFun_zero z).continuousAt).comp
      (((Complex.continuous_ofReal.div_const 2).pow 2).neg)
  have hf'_cont : ContinuousOn f' (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun y : ℝ => ν / (y : ℂ)) (Set.Ioi 0) :=
      continuousOn_const.div Complex.continuous_ofReal.continuousOn fun y hy =>
        Complex.ofReal_ne_zero.2 (Set.mem_Ioi.1 hy).ne'
    exact ((h1.mul hcpow_cont).mul hF1_cont.continuousOn).sub
      (((Complex.continuous_ofReal.div_const 2).continuousOn.mul hcpow_cont).mul hF2_cont.continuousOn)
  have hg'_cont : ContinuousOn g' (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun y : ℝ => ν ^ 2 / (y : ℂ) - (y : ℂ)) (Set.Ioi 0) :=
      (continuousOn_const.div Complex.continuous_ofReal.continuousOn fun y hy =>
        Complex.ofReal_ne_zero.2 (Set.mem_Ioi.1 hy).ne').sub Complex.continuous_ofReal.continuousOn
    exact (h1.mul hcpow_cont).mul hF1_cont.continuousOn
  have hode : ∀ y : ℝ, 0 < y → (y : ℂ) * g' y + (1 : ℂ) * (y : ℂ) ^ 2 * f y = ν ^ 2 * f y := by
    intro y hy
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    simp only [g', f, Complex.besselJ, F1]
    field_simp; ring
  have hibp := eulerOp_ibp_sq hE hf_d hf'_cont hg_d hg'_cont hode
  simpa [f, show (ν ^ 2) ^ 2 = ν ^ 4 by ring] using hibp

/-! ### Modified Bessel ODE for `besselK (2 * I * r)` -/

private theorem integrableOn_cosh_pow_exp_neg (k : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ => Real.cosh u ^ k * Real.exp (-y * Real.cosh u)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ => (k.factorial : ℝ) / (y / 2) ^ k *
      Real.exp (-(y / 2) * Real.cosh u)) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ => (k.factorial : ℝ) / (y / 2) ^ k *
        (Real.exp (-(y / 2) * Real.cosh u) * Real.cosh (0 * u))) (Set.Ioi 0) :=
      (integrableOn_besselKReal 0 (y / 2) (by linarith)).const_mul ((k.factorial : ℝ) / (y / 2) ^ k)
    exact h0.congr (Filter.Eventually.of_forall fun u => by simp)
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuous_cosh.pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hc : 0 < Real.cosh u := Real.cosh_pos u
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hc k) (Real.exp_pos _))]
    have hpow := Real.pow_div_factorial_le_exp ((y / 2) * Real.cosh u) (by positivity) k
    have hexp_eq : Real.exp (-y * Real.cosh u) =
        Real.exp (-(y / 2) * Real.cosh u) * Real.exp (-((y / 2) * Real.cosh u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    have hbound : Real.cosh u ^ k * Real.exp (-((y / 2) * Real.cosh u)) ≤
        (k.factorial : ℝ) / (y / 2) ^ k := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      rw [mul_pow, div_le_iff₀ (by positivity)] at hpow
      linarith
    calc Real.cosh u ^ k * (Real.exp (-(y / 2) * Real.cosh u) * Real.exp (-((y / 2) * Real.cosh u)))
        = (Real.cosh u ^ k * Real.exp (-((y / 2) * Real.cosh u))) * Real.exp (-(y / 2) * Real.cosh u) := by ring
      _ ≤ (k.factorial : ℝ) / (y / 2) ^ k * Real.exp (-(y / 2) * Real.cosh u) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Two-step Euler IBP applied to `besselK (2 * I * r)` (`r : ℝ`):
`16 * r ^ 4 * ∫ K_{2ir}(y) φ(y) dy/y = ∫ K_{2ir}(y) (L_{-1}^2 φ)(y) dy/y`. -/
theorem besselK_imag_euler_ibp_sq (r : ℝ) {φ : ℝ → ℂ} {a b V : ℝ} (hE : EulerBound φ a b V) :
    ((16 * r ^ 4 : ℝ) : ℂ) * ∫ y in Set.Ioi (0 : ℝ), besselK (2 * I * (r : ℂ)) y * φ y / (y : ℂ) =
      ∫ y in Set.Ioi (0 : ℝ), besselK (2 * I * (r : ℂ)) y * eulerOp (-1) (eulerOp (-1) φ) y / (y : ℂ) := by
  -- Note `Complex.cosh (2 * I * r * u) = Real.cos (2 * r * u)` (bounded by 1!)
  have hcosh_eq : ∀ u : ℝ, Complex.cosh (2 * I * (r : ℂ) * (u : ℂ)) = (Real.cos (2 * r * u) : ℂ) := by
    intro u
    rw [show 2 * I * (r : ℂ) * (u : ℂ) = ((2 * r * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cosh_mul_I, Complex.ofReal_cos]
  let f : ℝ → ℂ := fun y => besselK (2 * I * (r : ℂ)) y
  let f' : ℝ → ℂ := fun y =>
    ∫ u in Set.Ioi (0 : ℝ), ((-Real.cosh u * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun y =>
    ∫ u in Set.Ioi (0 : ℝ),
      (((-Real.cosh u + y * Real.cosh u ^ 2) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)
  -- Helper: differentiation under the integral sign for `∫_0^∞ p(u) e^{-y cosh u} cos(2 r u) du`
  have hdiff_gen : ∀ (k : ℕ) (y : ℝ), 0 < y →
      HasDerivAt
        (fun x : ℝ => ∫ u in Set.Ioi (0 : ℝ),
          ((Real.cosh u ^ k * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ))
        (∫ u in Set.Ioi (0 : ℝ),
          ((-Real.cosh u ^ (k + 1) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) y := by
    intro k y hy
    let F : ℝ → ℝ → ℂ := fun x u =>
      ((Real.cosh u ^ k * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)
    let F' : ℝ → ℝ → ℂ := fun x u =>
      ((-Real.cosh u ^ (k + 1) * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)
    let bound : ℝ → ℝ := fun u => Real.cosh u ^ (k + 1) * Real.exp (-(y / 2) * Real.cosh u)
    have hmem : Set.Ioo (y / 2) (2 * y) ∈ nhds y := Ioo_mem_nhds (by linarith) (by linarith)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (s := Set.Ioo (y / 2) (2 * y)) (F := F) (F' := F') (bound := bound) (x₀ := y)
      hmem
      (Filter.Eventually.of_forall fun x =>
        (Complex.continuous_ofReal.comp
          (((Real.continuous_cosh.pow k).mul
            (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      ((integrableOn_cosh_pow_exp_neg k hy).mono'
        (Complex.continuous_ofReal.comp
          (((Real.continuous_cosh.pow k).mul
            (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          simp only [F, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |Real.cosh u ^ k| = Real.cosh u ^ k := abs_of_pos (pow_pos (Real.cosh_pos u) k)
          have h2 : |Real.exp (-y * Real.cosh u)| = Real.exp (-y * Real.cosh u) := abs_of_pos (Real.exp_pos _)
          rw [h1, h2]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)))
      (Complex.continuous_ofReal.comp
        ((((Real.continuous_cosh.pow (k + 1)).neg).mul
          (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u x hx => by
        simp only [F', bound, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
        have h1 : |Real.cosh u ^ (k + 1)| = Real.cosh u ^ (k + 1) :=
          abs_of_pos (pow_pos (Real.cosh_pos u) (k + 1))
        have h2 : |Real.exp (-x * Real.cosh u)| = Real.exp (-x * Real.cosh u) := abs_of_pos (Real.exp_pos _)
        rw [h1, h2]
        have hexp : Real.exp (-x * Real.cosh u) ≤ Real.exp (-(y / 2) * Real.cosh u) :=
          Real.exp_le_exp.2 (by nlinarith only [hx.1, Real.cosh_pos u])
        calc Real.cosh u ^ (k + 1) * Real.exp (-x * Real.cosh u) * |Real.cos (2 * r * u)|
            ≤ Real.cosh u ^ (k + 1) * Real.exp (-x * Real.cosh u) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = Real.cosh u ^ (k + 1) * Real.exp (-x * Real.cosh u) := mul_one _
          _ ≤ Real.cosh u ^ (k + 1) * Real.exp (-(y / 2) * Real.cosh u) :=
              mul_le_mul_of_nonneg_left hexp (by positivity))
      (integrableOn_cosh_pow_exp_neg (k + 1) (by linarith))
      (Filter.Eventually.of_forall fun u x _ => by
        have hr : HasDerivAt (fun t : ℝ => Real.cosh u ^ k * Real.exp (-t * Real.cosh u) * Real.cos (2 * r * u))
            (-Real.cosh u ^ (k + 1) * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u)) x := by
          have h1 : HasDerivAt (fun t : ℝ => -t * Real.cosh u) (-Real.cosh u) x := by
            simpa using ((hasDerivAt_id x).neg).mul_const (Real.cosh u)
          have h2 := ((h1.exp).const_mul (Real.cosh u ^ k)).mul_const (Real.cos (2 * r * u))
          convert h2 using 1; rw [pow_succ]; ring
        exact hr.ofReal_comp)
    exact h.2
  have hf_eq : ∀ y : ℝ, f y = ∫ u in Set.Ioi (0 : ℝ),
      ((Real.cosh u ^ 0 * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ) := by
    intro y
    unfold f besselK
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [hcosh_eq u]; simp [Complex.ofReal_mul]
  have hf_d : ∀ y, 0 < y → HasDerivAt f (f' y) y := by
    intro y hy
    rw [show f = fun x => ∫ u in Set.Ioi (0 : ℝ),
        ((Real.cosh u ^ 0 * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ) from funext hf_eq]
    simpa [f', pow_one] using hdiff_gen 0 y hy
  have hg_d : ∀ y : ℝ, 0 < y → HasDerivAt (fun x : ℝ => (x : ℂ) * f' x) (g' y) y := by
    intro y hy
    have hf'_eq : f' = fun x => -(∫ u in Set.Ioi (0 : ℝ),
        ((Real.cosh u ^ 1 * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) := by
      funext x
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [pow_one, ← Complex.ofReal_neg]; congr 1; ring
    have hf'_d : HasDerivAt f'
        (∫ u in Set.Ioi (0 : ℝ),
          ((Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) y := by
      rw [hf'_eq]
      have h := (hdiff_gen 1 y hy).neg
      convert h using 1
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [← Complex.ofReal_neg]; congr 1; ring
    have hmul : HasDerivAt (fun x : ℝ => (x : ℂ) * f' x)
        (f' y + (y : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
          ((Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).fun_mul hf'_d
    convert hmul using 1
    rw [← integral_const_mul]
    have hint1 : IntegrableOn (fun u : ℝ =>
        ((-Real.cosh u * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) (Set.Ioi 0) :=
      (integrableOn_cosh_pow_exp_neg 1 hy).mono'
        (Complex.continuous_ofReal.comp
          (((Real.continuous_cosh.neg).mul
            (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_pos (Real.cosh_pos u), abs_of_pos (Real.exp_pos _), pow_one]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    have hint2 : IntegrableOn (fun u : ℝ =>
        (y : ℂ) * ((Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) (Set.Ioi 0) :=
      ((integrableOn_cosh_pow_exp_neg 2 hy).const_mul y).mono'
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (((Real.continuous_cosh.pow 2).mul
            (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hy, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.cosh_pos u) 2),
            abs_of_pos (Real.exp_pos _)]
          calc y * (Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u) * |Real.cos (2 * r * u)|)
              ≤ y * (Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)) hy.le
            _ = y * (Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u)) := by ring)
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1; ring
  have hf'_cont : ContinuousOn f' (Set.Ioi 0) := by
    intro y hy
    have hmul := (hg_d y hy).continuousAt
    have hdiv := hmul.div (Complex.continuous_ofReal.continuousAt) (Complex.ofReal_ne_zero.2 hy.ne')
    have hev : (fun x : ℝ => (x : ℂ) * f' x / (x : ℂ)) =ᶠ[nhds y] f' := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hx.ne')
    exact (hdiv.congr hev).continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Ioi 0) := by
    -- `g' y = f' y + y * f'' y`, where `f''` is differentiable on `Ioi 0` by `hdiff_gen 2`!
    intro y hy
    have h2 : ContinuousAt (fun x : ℝ => ∫ u in Set.Ioi (0 : ℝ),
        ((Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) y :=
      (hdiff_gen 2 y hy).continuousAt
    have hsum : ContinuousAt (fun x : ℝ => f' x + (x : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) y :=
      (hf'_cont.continuousAt (isOpen_Ioi.mem_nhds hy)).add (Complex.continuous_ofReal.continuousAt.mul h2)
    have hev : (fun x : ℝ => f' x + (x : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) =ᶠ[nhds y] g' := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      have hint1 : IntegrableOn (fun u : ℝ =>
          ((-Real.cosh u * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) (Set.Ioi 0) :=
        (integrableOn_cosh_pow_exp_neg 1 hx).mono'
          (Complex.continuous_ofReal.comp
            (((Real.continuous_cosh.neg).mul
              (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
              abs_of_pos (Real.cosh_pos u), abs_of_pos (Real.exp_pos _), pow_one]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      have hint2 : IntegrableOn (fun u : ℝ =>
          (x : ℂ) * ((Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) (Set.Ioi 0) :=
        ((integrableOn_cosh_pow_exp_neg 2 hx).const_mul x).mono'
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (((Real.continuous_cosh.pow 2).mul
              (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hx, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.cosh_pos u) 2),
              abs_of_pos (Real.exp_pos _)]
            calc x * (Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u) * |Real.cos (2 * r * u)|)
                ≤ x * (Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u) * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)) hx.le
              _ = x * (Real.cosh u ^ 2 * Real.exp (-x * Real.cosh u)) := by ring)
      rw [← integral_const_mul, ← integral_add hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1; ring
    exact (hsum.congr hev).continuousWithinAt
  -- Prove the modified Bessel ODE `y * g' y - y^2 * f y = -4 * r^2 * f y` by 2x IBP in `u`!
  have hode : ∀ y : ℝ, 0 < y → (y : ℂ) * g' y + (-1 : ℂ) * (y : ℂ) ^ 2 * f y =
      ((-4 * r ^ 2 : ℝ) : ℂ) * f y := by
    intro y hy
    -- Work in ℝ and lift via `Complex.ofReal`!
    suffices hreal :
        ∫ u in Set.Ioi (0 : ℝ),
          (y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) =
        (-4 * r ^ 2) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) by
      have hLHS : (y : ℂ) * g' y + (-1 : ℂ) * (y : ℂ) ^ 2 * f y =
          ((∫ u in Set.Ioi (0 : ℝ),
            (y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        dsimp only [g']
        rw [hf_eq y, ← integral_const_mul, ← integral_const_mul]
        have hintA : IntegrableOn (fun u : ℝ =>
            (y : ℂ) * (((-Real.cosh u + y * Real.cosh u ^ 2) * Real.exp (-y * Real.cosh u) *
              Real.cos (2 * r * u) : ℝ) : ℂ)) (Set.Ioi 0) :=
          (((integrableOn_cosh_pow_exp_neg 1 hy).add ((integrableOn_cosh_pow_exp_neg 2 hy).const_mul y)).const_mul y).mono'
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((((Real.continuous_cosh.neg).add (continuous_const.mul (Real.continuous_cosh.pow 2))).mul
                (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
                (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun u => by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hy, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have habs : |-Real.cosh u + y * Real.cosh u ^ 2| ≤ Real.cosh u + y * Real.cosh u ^ 2 := by
                calc |-Real.cosh u + y * Real.cosh u ^ 2|
                    ≤ |-Real.cosh u| + |y * Real.cosh u ^ 2| := abs_add_le _ _
                  _ = Real.cosh u + y * Real.cosh u ^ 2 := by
                      rw [abs_neg, abs_of_pos (Real.cosh_pos u), abs_of_pos (by positivity)]
              have h1 : |-Real.cosh u + y * Real.cosh u ^ 2| * Real.exp (-y * Real.cosh u) * |Real.cos (2 * r * u)| ≤
                  (Real.cosh u + y * Real.cosh u ^ 2) * Real.exp (-y * Real.cosh u) := by
                calc _ ≤ |-Real.cosh u + y * Real.cosh u ^ 2| * Real.exp (-y * Real.cosh u) * 1 :=
                      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
                  _ = |-Real.cosh u + y * Real.cosh u ^ 2| * Real.exp (-y * Real.cosh u) := mul_one _
                  _ ≤ (Real.cosh u + y * Real.cosh u ^ 2) * Real.exp (-y * Real.cosh u) :=
                      mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
              calc y * (|-Real.cosh u + y * Real.cosh u ^ 2| * Real.exp (-y * Real.cosh u) * |Real.cos (2 * r * u)|)
                  ≤ y * ((Real.cosh u + y * Real.cosh u ^ 2) * Real.exp (-y * Real.cosh u)) :=
                    mul_le_mul_of_nonneg_left h1 hy.le
                _ = y * (Real.cosh u ^ 1 * Real.exp (-y * Real.cosh u) +
                      y * (Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u))) := by ring)
        have hintB : IntegrableOn (fun u : ℝ =>
            ((-1 : ℂ) * (y : ℂ) ^ 2) *
              ((Real.cosh u ^ 0 * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ)) (Set.Ioi 0) :=
          ((integrableOn_cosh_pow_exp_neg 0 hy).const_mul (y ^ 2)).mono'
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (((Real.continuous_cosh.pow 0).mul
                (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
                (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun u => by
              rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, norm_pow, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy,
                pow_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left
                (by simpa [pow_zero, one_mul] using mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
                (sq_nonneg y))
        rw [← integral_add hintA hintB]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        have hcs : Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 := by
          have := Real.cosh_sq_sub_sinh_sq u; linarith
        simp only [pow_zero, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        congr 1; rw [← hcs]; ring
      have hRHS : ((-4 * r ^ 2 : ℝ) : ℂ) * f y =
          (((-4 * r ^ 2) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) : ℝ) : ℂ) := by
        rw [hf_eq y]
        conv_rhs => rw [Complex.ofReal_mul, ← integral_complex_ofReal]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp [pow_zero]
      rw [hLHS, hRHS, hreal]
    -- Prove `hreal` by 2x IBP on `[0, R]` and letting `R → ∞`!
    have hibpR : ∀ R : ℝ, 0 ≤ R →
        (∫ u in (0 : ℝ)..R,
          (y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u)) =
        (-y * Real.sinh R * Real.exp (-y * Real.cosh R) * Real.cos (2 * r * R) +
          (2 * r) * Real.exp (-y * Real.cosh R) * Real.sin (2 * r * R)) +
        (-4 * r ^ 2) * ∫ u in (0 : ℝ)..R, Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) := by
      intro R _
      -- Step 1: `u_1(u) = -y * sinh u * exp(-y cosh u)`, `u_1'(u) = (y^2 sinh^2 u - y cosh u) exp(-y cosh u)`, `v_1(u) = cos(2ru)`
      have hu1 : ∀ u ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t => -y * Real.sinh t * Real.exp (-y * Real.cosh t))
            ((y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u)) u := by
        intro u _
        have h1 : HasDerivAt (fun t => -y * Real.sinh t) (-y * Real.cosh u) u :=
          (Real.hasDerivAt_sinh u).const_mul (-y)
        have h2 : HasDerivAt (fun t => Real.exp (-y * Real.cosh t))
            (Real.exp (-y * Real.cosh u) * (-y * Real.sinh u)) u :=
          ((Real.hasDerivAt_cosh u).const_mul (-y)).exp
        convert h1.mul h2 using 1; ring
      have hv1 : ∀ u ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t => Real.cos (2 * r * t)) (-Real.sin (2 * r * u) * (2 * r)) u := by
        intro u _
        have h1 : HasDerivAt (fun t => 2 * r * t) (2 * r) u := by simpa using (hasDerivAt_id u).const_mul (2 * r)
        exact (Real.hasDerivAt_cos (2 * r * u)).comp u h1
      have hp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv1 hu1
        ((by fun_prop : Continuous fun u => -Real.sin (2 * r * u) * (2 * r)).intervalIntegrable 0 R)
        ((by fun_prop : Continuous fun u => (y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u)).intervalIntegrable 0 R)
      -- Step 2: `u_2(u) = exp(-y cosh u)`, `u_2'(u) = -y sinh u exp(-y cosh u)`, `v_2(u) = 2 r sin(2ru)`
      have hu2 : ∀ u ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t => Real.exp (-y * Real.cosh t))
            (-y * Real.sinh u * Real.exp (-y * Real.cosh u)) u := by
        intro u _
        convert ((Real.hasDerivAt_cosh u).const_mul (-y)).exp using 1; ring
      have hv2 : ∀ u ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun t => 2 * r * Real.sin (2 * r * t)) (4 * r ^ 2 * Real.cos (2 * r * u)) u := by
        intro u _
        have h1 : HasDerivAt (fun t => 2 * r * t) (2 * r) u := by simpa using (hasDerivAt_id u).const_mul (2 * r)
        have h2 : HasDerivAt (fun t => 2 * r * Real.sin (2 * r * t)) (2 * r * (Real.cos (2 * r * u) * (2 * r))) u := by
          simpa [Function.comp_def] using ((Real.hasDerivAt_sin (2 * r * u)).comp u h1).const_mul (2 * r)
        convert h2 using 1; ring
      have hp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv2 hu2
        ((by fun_prop : Continuous fun u => 4 * r ^ 2 * Real.cos (2 * r * u)).intervalIntegrable 0 R)
        ((by fun_prop : Continuous fun u => -y * Real.sinh u * Real.exp (-y * Real.cosh u)).intervalIntegrable 0 R)
      -- Combine `hp1` and `hp2`
      have heq1 : (∫ u in (0 : ℝ)..R,
            (y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u)) =
          ∫ u in (0 : ℝ)..R,
            Real.cos (2 * r * u) * ((y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u)) :=
        intervalIntegral.integral_congr fun u _ => by ring
      have heq2 : (∫ u in (0 : ℝ)..R,
            (-Real.sin (2 * r * u) * (2 * r)) * (-y * Real.sinh u * Real.exp (-y * Real.cosh u))) =
          -(∫ u in (0 : ℝ)..R,
            (2 * r * Real.sin (2 * r * u)) * (-y * Real.sinh u * Real.exp (-y * Real.cosh u))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ => by ring
      have heq3 : (∫ u in (0 : ℝ)..R,
            (4 * r ^ 2 * Real.cos (2 * r * u)) * Real.exp (-y * Real.cosh u)) =
          4 * r ^ 2 * ∫ u in (0 : ℝ)..R, Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [heq1, hp1, heq2, hp2, heq3]
      simp only [Real.sinh_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
      ring
    -- Pass `R → ∞`: LHS tends to `∫_{Ioi 0} ...`, boundary term tends to `0`, RHS tends to `-4r² ∫_{Ioi 0} ...`
    have hint_lhs : IntegrableOn (fun u : ℝ =>
        (y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u)) (Set.Ioi 0) := by
      refine (((integrableOn_cosh_pow_exp_neg 2 hy).const_mul (y ^ 2)).add
        ((integrableOn_cosh_pow_exp_neg 1 hy).const_mul y)).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hsh : Real.sinh u ^ 2 ≤ Real.cosh u ^ 2 := by
            have := Real.cosh_sq_sub_sinh_sq u; linarith
          have habs : |y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u| ≤ y ^ 2 * Real.cosh u ^ 2 + y * Real.cosh u := by
            calc |y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u|
                ≤ |y ^ 2 * Real.sinh u ^ 2| + |y * Real.cosh u| := abs_sub _ _
              _ = y ^ 2 * Real.sinh u ^ 2 + y * Real.cosh u := by
                  rw [abs_of_nonneg (by positivity), abs_of_pos (mul_pos hy (Real.cosh_pos u))]
              _ ≤ y ^ 2 * Real.cosh u ^ 2 + y * Real.cosh u := by nlinarith only [hsh, sq_nonneg y]
          calc |y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u| * Real.exp (-y * Real.cosh u) * |Real.cos (2 * r * u)|
              ≤ (y ^ 2 * Real.cosh u ^ 2 + y * Real.cosh u) * Real.exp (-y * Real.cosh u) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le) (Real.abs_cos_le_one _)
                  (abs_nonneg _) (by positivity)
            _ = y ^ 2 * (Real.cosh u ^ 2 * Real.exp (-y * Real.cosh u)) +
                  y * (Real.cosh u ^ 1 * Real.exp (-y * Real.cosh u)) := by ring)
    have hint_rhs : IntegrableOn (fun u : ℝ => Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u)) (Set.Ioi 0) :=
      (integrableOn_cosh_pow_exp_neg 0 hy).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    have htend_lhs := intervalIntegral_tendsto_integral_Ioi 0 hint_lhs tendsto_id
    have htend_rhs := (intervalIntegral_tendsto_integral_Ioi 0 hint_rhs tendsto_id).const_mul (-4 * r ^ 2)
    have htend_bdy : Tendsto (fun R : ℝ =>
        -y * Real.sinh R * Real.exp (-y * Real.cosh R) * Real.cos (2 * r * R) +
        (2 * r) * Real.exp (-y * Real.cosh R) * Real.sin (2 * r * R)) atTop (nhds 0) := by
      have hexp0 : Tendsto (fun R : ℝ => Real.exp (-(y / 2) * Real.cosh R)) atTop (nhds 0) := by
        have hc : Tendsto (fun R : ℝ => -(y / 2) * Real.cosh R) atTop atBot := by
          have h1 : Tendsto Real.cosh atTop atTop := by
            refine tendsto_atTop_mono (fun R => ?_) (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
            rw [Real.cosh_eq]; linarith [Real.exp_pos (-R)]
          exact Tendsto.const_mul_atTop_of_neg (by linarith) h1
        exact Real.tendsto_exp_atBot.comp hc
      have hbd : ∀ᶠ R : ℝ in atTop,
          ‖-y * Real.sinh R * Real.exp (-y * Real.cosh R) * Real.cos (2 * r * R) +
            (2 * r) * Real.exp (-y * Real.cosh R) * Real.sin (2 * r * R)‖ ≤
          (2 + 2 * |r|) * Real.exp (-(y / 2) * Real.cosh R) := by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R _
        rw [Real.norm_eq_abs]
        have h1 : |-y * Real.sinh R * Real.exp (-y * Real.cosh R) * Real.cos (2 * r * R)| ≤
            2 * Real.exp (-(y / 2) * Real.cosh R) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hy, abs_of_pos (Real.exp_pos _)]
          have hsh : |Real.sinh R| ≤ Real.cosh R := by
            rw [abs_le]; have := Real.cosh_sq_sub_sinh_sq R
            constructor <;> nlinarith only [this, Real.cosh_pos R]
          have hye : (y / 2) * Real.cosh R * Real.exp (-((y / 2) * Real.cosh R)) ≤ 1 := by
            have := Real.add_one_le_exp ((y / 2) * Real.cosh R)
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            linarith
          have hexp_sp : Real.exp (-y * Real.cosh R) =
              Real.exp (-((y / 2) * Real.cosh R)) * Real.exp (-(y / 2) * Real.cosh R) := by
            rw [← Real.exp_add]; congr 1; ring
          calc y * |Real.sinh R| * Real.exp (-y * Real.cosh R) * |Real.cos (2 * r * R)|
              ≤ y * Real.cosh R * Real.exp (-y * Real.cosh R) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsh hy.le)
                  (Real.exp_pos _).le) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = 2 * ((y / 2) * Real.cosh R * Real.exp (-((y / 2) * Real.cosh R))) *
                  Real.exp (-(y / 2) * Real.cosh R) := by rw [hexp_sp]; ring
            _ ≤ 2 * 1 * Real.exp (-(y / 2) * Real.cosh R) := by gcongr
            _ = 2 * Real.exp (-(y / 2) * Real.cosh R) := by ring
        have h2 : |(2 * r) * Real.exp (-y * Real.cosh R) * Real.sin (2 * r * R)| ≤
            2 * |r| * Real.exp (-(y / 2) * Real.cosh R) := by
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (-y * Real.cosh R) ≤ Real.exp (-(y / 2) * Real.cosh R) :=
            Real.exp_le_exp.2 (by nlinarith only [hy, Real.cosh_pos R])
          calc 2 * |r| * Real.exp (-y * Real.cosh R) * |Real.sin (2 * r * R)|
              ≤ 2 * |r| * Real.exp (-(y / 2) * Real.cosh R) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = 2 * |r| * Real.exp (-(y / 2) * Real.cosh R) := mul_one _
        calc _ ≤ |-y * Real.sinh R * Real.exp (-y * Real.cosh R) * Real.cos (2 * r * R)| +
              |(2 * r) * Real.exp (-y * Real.cosh R) * Real.sin (2 * r * R)| := abs_add_le _ _
          _ ≤ 2 * Real.exp (-(y / 2) * Real.cosh R) + 2 * |r| * Real.exp (-(y / 2) * Real.cosh R) :=
              add_le_add h1 h2
          _ = (2 + 2 * |r|) * Real.exp (-(y / 2) * Real.cosh R) := by ring
      exact squeeze_zero_norm' hbd (by simpa using hexp0.const_mul (2 + 2 * |r|))
    have htend_sum := htend_bdy.add htend_rhs
    rw [zero_add] at htend_sum
    have htend_lhs' : Tendsto (fun R : ℝ =>
        (-y * Real.sinh R * Real.exp (-y * Real.cosh R) * Real.cos (2 * r * R) +
          (2 * r) * Real.exp (-y * Real.cosh R) * Real.sin (2 * r * R)) +
        (-4 * r ^ 2) * ∫ u in (0 : ℝ)..R, Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u))
        atTop (nhds (∫ u in Set.Ioi (0 : ℝ),
          (y ^ 2 * Real.sinh u ^ 2 - y * Real.cosh u) * Real.exp (-y * Real.cosh u) * Real.cos (2 * r * u))) := by
      refine htend_lhs.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      exact hibpR R hR
    exact tendsto_nhds_unique htend_lhs' htend_sum
  have hibp := eulerOp_ibp_sq hE hf_d hf'_cont hg_d hg'_cont hode
  have h16 : (((-4 * r ^ 2 : ℝ) : ℂ) ^ 2) = ((16 * r ^ 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h16] at hibp
  exact hibp

end GoldbachBelowTwo.Spectral.R1b.MidFreq
