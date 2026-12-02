import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.BesselODE
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, Bessel bounds part 2: `holo_bound` and `minus_reg_bound`

Proves two of the four `BesselTransformBounds` from `BesselODE.lean` with zero premises:
1. `holo_bound_proved`: via Bessel's angle integral `J_n(y) = (1/2π) ∫_0^{2π} e^{i(y sin θ - n θ)} dθ`
   giving `‖J_n(y)‖ ≤ 1`, combined with `besselJ_euler_ibp_sq`.
2. `minus_reg_bound_proved`: via Cauchy's rectangle theorem shifting `K_{2ir}(y)` to the horizontal
   line `Im z = sgn(r) (π/2 - 1/(1+|r|))`, giving `cosh(πr) ‖K_{2ir}(y)‖ ≤ e^2 K_0(y sin(1/(1+|r|)))`,
   combined with `besselKReal_upper` and `besselK_imag_euler_ibp_sq`.
-/

open Complex MeasureTheory Filter
open scoped ContDiff Topology

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-! ### Common integral bound on `[a, b]` -/

/-- General `dy/y` integral bound for continuous kernel `f` and compactly supported `ψ` in `[a, b]`. -/
theorem norm_integral_mul_div_le {f ψ : ℝ → ℂ} {a b K M : ℝ}
    (ha : 0 < a) (hab : a < b) (hK : 0 ≤ K)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hψ_cont : Continuous ψ)
    (hsupp : ∀ x, ψ x ≠ 0 → a ≤ x ∧ x ≤ b)
    (hf_bd : ∀ y ∈ Set.Icc a b, ‖f y‖ ≤ K)
    (hψ_bd : ∀ y ∈ Set.Icc a b, ‖ψ y‖ ≤ M) :
    ‖∫ y in Set.Ioi (0 : ℝ), f y * ψ y / (y : ℂ)‖ ≤ K * M * Real.log (b / a) := by
  have hb : 0 < b := lt_trans ha hab
  have heq : ∫ y in Set.Ioi (0 : ℝ), f y * ψ y / (y : ℂ) =
      ∫ y in Set.Icc a b, f y * ψ y / (y : ℂ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    congr 1; funext y
    by_cases hy : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem (lt_of_lt_of_le ha hy.1), Set.indicator_of_mem hy]
    · have h0 : ψ y = 0 := by by_contra hne; exact hy (hsupp y hne)
      rw [Set.indicator_of_notMem hy]
      by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hy0, h0]; simp
      · rw [Set.indicator_of_notMem hy0]
  rw [heq]
  have hcont : ContinuousOn (fun y : ℝ => f y * ψ y / (y : ℂ)) (Set.Icc a b) :=
    (hf_cont.mul hψ_cont.continuousOn).div Complex.continuous_ofReal.continuousOn fun y hy =>
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le ha hy.1).ne'
  have hint_norm : IntegrableOn (fun y : ℝ => ‖f y * ψ y / (y : ℂ)‖) (Set.Icc a b) :=
    hcont.integrableOn_Icc.norm
  have hint_dom : IntegrableOn (fun y : ℝ => (K * M) * y⁻¹) (Set.Icc a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact (intervalIntegral.intervalIntegrable_inv (fun y hy => by
      rw [Set.uIcc_of_le hab.le] at hy; simp only [id_eq]; linarith [hy.1]) continuousOn_id).const_mul (K * M)
  have hlog : ∫ y in Set.Icc a b, (K * M) * y⁻¹ = K * M * Real.log (b / a) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]
  have hpt : ∀ y ∈ Set.Icc a b, ‖f y * ψ y / (y : ℂ)‖ ≤ (K * M) * y⁻¹ := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hf_bd y hy) (hψ_bd y hy) (norm_nonneg _) hK) (inv_nonneg.2 hy_pos.le)
  calc ‖∫ y in Set.Icc a b, f y * ψ y / (y : ℂ)‖
      ≤ ∫ y in Set.Icc a b, ‖f y * ψ y / (y : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Icc a b, (K * M) * y⁻¹ := setIntegral_mono_on hint_norm hint_dom measurableSet_Icc hpt
    _ = K * M * Real.log (b / a) := hlog

/-! ### Part 1: Bessel's angle integral and `holo_bound_proved` -/

private theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * I * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.2 (fun h => absurd h hk)]
    have hkC : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) I_ne_zero
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * I * (t : ℂ)) / ((k : ℂ) * I))
          (Complex.exp ((k : ℂ) * I * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * I * (t : ℂ)) ((k : ℂ) * I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul ((k : ℂ) * I)
      have h2 := (h1.cexp).div_const ((k : ℂ) * I)
      convert h2 using 1
      field_simp [hkC]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((k : ℂ) * I * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hexp2pi : Complex.exp ((k : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private theorem integral_exp_exp_mul_exp_neg (z : ℂ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (z * Complex.exp (I * (θ : ℂ))) * Complex.exp (-((m : ℂ) * I * (θ : ℂ))) =
      (2 * Real.pi : ℂ) * (z ^ m / (m.factorial : ℂ)) := by
  let g : ℕ → ℝ → ℂ := fun j θ =>
    (z ^ j / (j.factorial : ℂ)) * Complex.exp ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * I * (θ : ℂ))
  have hsum_pt : ∀ θ : ℝ,
      HasSum (fun j => g j θ)
        (Complex.exp (z * Complex.exp (I * (θ : ℂ))) * Complex.exp (-((m : ℂ) * I * (θ : ℂ)))) := by
    intro θ
    have hexp : HasSum (fun j : ℕ => (z * Complex.exp (I * (θ : ℂ))) ^ j / (j.factorial : ℂ))
        (Complex.exp (z * Complex.exp (I * (θ : ℂ)))) := by
      let w : ℂ := z * Complex.exp (I * (θ : ℂ))
      have h0 := (NormedSpace.expSeries_div_summable (𝔸 := ℂ) w).hasSum
      have hval : (∑' n : ℕ, w ^ n / (n.factorial : ℂ)) = Complex.exp w :=
        (congrFun (Complex.exp_eq_exp_ℂ.trans (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ))) w).symm
      rw [hval] at h0
      exact h0
    have hmul := hexp.mul_right (Complex.exp (-((m : ℂ) * I * (θ : ℂ))))
    refine hmul.congr_fun fun j => ?_
    dsimp only [g]
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc z ^ j / (j.factorial : ℂ) * Complex.exp ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * I * (θ : ℂ))
        = z ^ j / (j.factorial : ℂ) * (Complex.exp ((j : ℂ) * (I * (θ : ℂ))) * Complex.exp (-((m : ℂ) * I * (θ : ℂ)))) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = z ^ j * Complex.exp ((j : ℂ) * (I * (θ : ℂ))) / (j.factorial : ℂ) * Complex.exp (-((m : ℂ) * I * (θ : ℂ))) := by
            ring
  have hbd : ∀ j : ℕ, ∀ θ : ℝ, ‖g j θ‖ ≤ ‖z‖ ^ j / (j.factorial : ℝ) := by
    intro j θ
    simp only [g, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have h1 : ‖Complex.exp ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * I * (θ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * I * (θ : ℂ)).re = 0 := by
        rw [show ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * I * (θ : ℂ)) =
          (((((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
        simp
      rw [hre, Real.exp_zero]
    rw [h1, mul_one]
  have hpi2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (z * Complex.exp (I * (θ : ℂ))) * Complex.exp (-((m : ℂ) * I * (θ : ℂ))) =
      ∑' j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), g j θ := by
    rw [intervalIntegral.integral_of_le hpi2]
    simp_rw [intervalIntegral.integral_of_le hpi2]
    have htsum_eq : (fun θ : ℝ =>
        Complex.exp (z * Complex.exp (I * (θ : ℂ))) * Complex.exp (-((m : ℂ) * I * (θ : ℂ)))) =
        fun θ => ∑' j, g j θ := funext fun θ => (hsum_pt θ).tsum_eq.symm
    rw [htsum_eq]
    refine (MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      (fun j => fun _ : ℝ => ‖z‖ ^ j / (j.factorial : ℝ))
      (fun j => (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      (fun j => Filter.Eventually.of_forall fun θ => hbd j θ)
      (Filter.Eventually.of_forall fun _ => Real.summable_pow_div_factorial ‖z‖)
      (integrable_const (∑' n : ℕ, ‖z‖ ^ n / (n.factorial : ℝ)))
      (Filter.Eventually.of_forall fun θ => (hsum_pt θ).summable.hasSum)).tsum_eq.symm
  rw [hswap]
  have hterm : ∀ j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), g j θ =
      if j = m then (2 * Real.pi : ℂ) * (z ^ m / (m.factorial : ℂ)) else 0 := by
    intro j
    simp only [g, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hjm : j = m
    · subst hjm; simp [mul_comm]
    · have hne : ((j : ℤ) - (m : ℤ)) ≠ 0 := sub_ne_zero.2 (Int.ofNat_inj.ne.2 hjm)
      simp [hjm, hne]
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- **Bessel's angle integral** for integer order `n : ℕ` and real `y`:
`J_n(y) = (1 / 2π) ∫_0^{2π} exp(i (y sin θ - n θ)) dθ`. -/
theorem besselJ_nat_angle_integral (n : ℕ) (y : ℝ) :
    Complex.besselJ (n : ℂ) (y : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ)) := by
  let z : ℂ := (y : ℂ) / 2
  have hexp_split : ∀ θ : ℝ,
      Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ)) =
      Complex.exp (z * Complex.exp (I * (θ : ℂ))) *
        Complex.exp (-z * Complex.exp (-(I * (θ : ℂ)))) *
        Complex.exp (-((n : ℂ) * I * (θ : ℂ))) := by
    intro θ
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hsin : (Real.sin θ : ℂ) = (Complex.exp (I * (θ : ℂ)) - Complex.exp (-(I * (θ : ℂ)))) / (2 * I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : (θ : ℂ) * I = I * (θ : ℂ) := mul_comm _ _
      have h2 : -(θ : ℂ) * I = -(I * (θ : ℂ)) := by ring
      rw [h1, h2]
      have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
      field_simp [hI]
      rw [Complex.I_sq]; ring
    rw [hsin]
    simp only [z]
    have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    field_simp [hI]
    ring
  let h : ℕ → ℝ → ℂ := fun m θ =>
    ((-z) ^ m / (m.factorial : ℂ)) *
      (Complex.exp (z * Complex.exp (I * (θ : ℂ))) * Complex.exp (-(((m + n : ℕ) : ℂ) * I * (θ : ℂ))))
  have hsum_pt : ∀ θ : ℝ,
      HasSum (fun m => h m θ)
        (Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ))) := by
    intro θ
    rw [hexp_split θ]
    have hexp : HasSum (fun m : ℕ => (-z * Complex.exp (-(I * (θ : ℂ)))) ^ m / (m.factorial : ℂ))
        (Complex.exp (-z * Complex.exp (-(I * (θ : ℂ))))) := by
      let w : ℂ := -z * Complex.exp (-(I * (θ : ℂ)))
      have h0 := (NormedSpace.expSeries_div_summable (𝔸 := ℂ) w).hasSum
      have hval : (∑' n : ℕ, w ^ n / (n.factorial : ℂ)) = Complex.exp w :=
        (congrFun (Complex.exp_eq_exp_ℂ.trans (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ))) w).symm
      rw [hval] at h0
      exact h0
    have hmul := (hexp.mul_left (Complex.exp (z * Complex.exp (I * (θ : ℂ))))).mul_right
      (Complex.exp (-((n : ℂ) * I * (θ : ℂ))))
    refine hmul.congr_fun fun m => ?_
    symm
    simp only [h, mul_pow, ← Complex.exp_nat_mul]
    calc Complex.exp (z * Complex.exp (I * (θ : ℂ))) *
          ((-z) ^ m * Complex.exp ((m : ℂ) * -(I * (θ : ℂ))) / (m.factorial : ℂ)) *
          Complex.exp (-((n : ℂ) * I * (θ : ℂ)))
        = ((-z) ^ m / (m.factorial : ℂ)) * (Complex.exp (z * Complex.exp (I * (θ : ℂ))) *
            (Complex.exp ((m : ℂ) * -(I * (θ : ℂ))) * Complex.exp (-((n : ℂ) * I * (θ : ℂ))))) := by ring
      _ = ((-z) ^ m / (m.factorial : ℂ)) * (Complex.exp (z * Complex.exp (I * (θ : ℂ))) *
            Complex.exp (-(((m + n : ℕ) : ℂ) * I * (θ : ℂ)))) := by
          rw [← Complex.exp_add]; congr 3; push_cast; ring
  have hbd : ∀ m : ℕ, ∀ θ : ℝ, ‖h m θ‖ ≤ Real.exp ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ)) := by
    intro m θ
    simp only [h, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    have h1 : ‖Complex.exp (z * Complex.exp (I * (θ : ℂ)))‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have hle := Complex.re_le_norm (z * Complex.exp (I * (θ : ℂ)))
      have he1 : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, show (I * (θ : ℂ)).re = 0 by simp, Real.exp_zero]
      rw [norm_mul, he1, mul_one] at hle
      exact hle
    have h2 : ‖Complex.exp (-(((m + n : ℕ) : ℂ) * I * (θ : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(((m + n : ℕ) : ℂ) * I * (θ : ℂ))).re = 0 := by
        rw [show -(((m + n : ℕ) : ℂ) * I * (θ : ℂ)) = ((-(((m + n : ℕ) : ℝ) * θ) : ℝ) : ℂ) * I by push_cast; ring]
        simp
      rw [hre, Real.exp_zero]
    rw [h2, mul_one]
    have hnn : 0 ≤ ‖z‖ ^ m / (m.factorial : ℝ) := by positivity
    calc ‖z‖ ^ m / (m.factorial : ℝ) * ‖Complex.exp (z * Complex.exp (I * (θ : ℂ)))‖
        ≤ ‖z‖ ^ m / (m.factorial : ℝ) * Real.exp ‖z‖ := mul_le_mul_of_nonneg_left h1 hnn
      _ = Real.exp ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ)) := mul_comm _ _
  have hpi2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ)) =
      ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), h m θ := by
    rw [intervalIntegral.integral_of_le hpi2]
    simp_rw [intervalIntegral.integral_of_le hpi2]
    have htsum_eq : (fun θ : ℝ => Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ))) =
        fun θ => ∑' m, h m θ := funext fun θ => (hsum_pt θ).tsum_eq.symm
    rw [htsum_eq]
    refine (MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      (fun m => fun _ : ℝ => Real.exp ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ)))
      (fun m => (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg))).aestronglyMeasurable)
      (fun m => Filter.Eventually.of_forall fun θ => hbd m θ)
      (Filter.Eventually.of_forall fun _ => (Real.summable_pow_div_factorial ‖z‖).mul_left (Real.exp ‖z‖))
      (integrable_const (∑' n : ℕ, Real.exp ‖z‖ * (‖z‖ ^ n / (n.factorial : ℝ))))
      (Filter.Eventually.of_forall fun θ => (hsum_pt θ).summable.hasSum)).tsum_eq.symm
  rw [hswap]
  have heval : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), h m θ =
      (2 * Real.pi : ℂ) * (z ^ n * ((-(z ^ 2)) ^ m * Complex.regularizedHGFunCoeff 0 {(n : ℂ) + 1} m)) := by
    intro m
    simp only [h, intervalIntegral.integral_const_mul, integral_exp_exp_mul_exp_neg]
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton]
    have hgam : Complex.Gamma ((n : ℂ) + 1 + (m : ℂ)) = (((m + n).factorial : ℕ) : ℂ) := by
      rw [show (n : ℂ) + 1 + (m : ℂ) = (((m + n : ℕ) : ℂ) + 1) by push_cast; ring,
        Complex.Gamma_nat_eq_factorial]
    rw [hgam]
    have hpow : (-z) ^ m * z ^ (m + n) = z ^ n * (-(z ^ 2)) ^ m := by
      rw [neg_eq_neg_one_mul z, mul_pow, neg_eq_neg_one_mul (z ^ 2), mul_pow, pow_add, ← pow_mul]
      ring
    simp only [div_eq_mul_inv, one_mul, mul_inv]
    calc (-z) ^ m * (m.factorial : ℂ)⁻¹ * ((2 * Real.pi : ℂ) * (z ^ (m + n) * ((m + n).factorial : ℂ)⁻¹))
        = (2 * Real.pi : ℂ) * (((-z) ^ m * z ^ (m + n)) * (((m + n).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹)) := by ring
      _ = (2 * Real.pi : ℂ) * (z ^ n * ((-(z ^ 2)) ^ m * ((m.factorial : ℂ)⁻¹ * ((m + n).factorial : ℂ)⁻¹))) := by
          rw [hpow]; ring
  simp_rw [heval]
  rw [tsum_mul_left, ← mul_assoc]
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  rw [one_div_mul_cancel hpi_ne, one_mul, tsum_mul_left]
  unfold Complex.besselJ Complex.regularizedHGFun FormalMultilinearSeries.sum
  simp [Complex.regularizedHGFunSeries, z, Complex.cpow_natCast]

/-- Uniform bound `‖J_n(y)‖ ≤ 1` for all `n : ℕ` and `y : ℝ`. -/
theorem norm_besselJ_nat_le_one (n : ℕ) (y : ℝ) : ‖Complex.besselJ (n : ℂ) (y : ℂ)‖ ≤ 1 := by
  rw [besselJ_nat_angle_integral, norm_mul, norm_div, norm_one]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm_2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
  rw [hnorm_2pi]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ))‖ ≤ 2 * Real.pi := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ : ℝ => Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ)))
      fun θ _ => by
        rw [Complex.norm_exp]
        have hre : (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ)).re = 0 := by
          rw [show I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ) =
            ((y * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
          simp
        rw [hre, Real.exp_zero]
    simpa [abs_of_pos h2pi_pos] using h1
  calc 1 / (2 * Real.pi) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (I * (y : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * I * (θ : ℂ))‖
      ≤ 1 / (2 * Real.pi) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := one_div_mul_cancel h2pi_pos.ne'

/-- **Proved `holo_bound`** (first field of `BesselTransformBounds`). -/
theorem holo_bound_proved {φ : ℝ → ℂ} {a b V : ℝ} {k : ℕ}
    (hE : EulerBound φ a b V) (hk0 : 0 < k) (hke : Even k) :
    ‖holoTransform φ k‖ / 2 ≤
      2000 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b| + Real.log (2 + ((k : ℝ) - 1))) *
        min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4) := by
  obtain ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩ := hE
  have hk2 : 2 ≤ k := by
    obtain ⟨m, rfl⟩ := hke
    omega
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hcast_k1 : (((k - 1 : ℕ) : ℂ)) = (k : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hJ_cont : ContinuousOn (fun y : ℝ => Complex.besselJ ((k : ℂ) - 1) (y : ℂ)) (Set.Icc a b) := by
    rw [← hcast_k1]
    exact ((continuous_iff_continuousAt.2 fun z =>
      (Complex.analyticAt_besselJ_int (k - 1 : ℕ) z).continuousAt).comp Complex.continuous_ofReal).continuousOn
  have hJ_bd : ∀ y ∈ Set.Icc a b, ‖Complex.besselJ ((k : ℂ) - 1) (y : ℂ)‖ ≤ 1 := fun y _ => by
    rw [← hcast_k1]; exact norm_besselJ_nat_le_one (k - 1) y
  have hholo_norm : ‖holoTransform φ k‖ / 2 =
      2 * ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) * φ y / (y : ℂ)‖ := by
    unfold holoTransform
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    ring
  rw [hholo_norm]
  -- Bound 1: direct
  have hbd1 : ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) * φ y / (y : ℂ)‖ ≤
      V * Real.log (b / a) := by
    simpa [one_mul] using norm_integral_mul_div_le ha hab zero_le_one hJ_cont
      hKuz.smooth.continuous hsupp hJ_bd fun y hy => hderiv 0 (by omega) y (lt_of_lt_of_le ha hy.1)
  -- Bound 2: via `besselJ_euler_ibp_sq`
  have hbd2 : ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) * φ y / (y : ℂ)‖ ≤
      (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4) * (V * Real.log (b / a)) := by
    have hibp := besselJ_euler_ibp_sq ((k : ℂ) - 1) ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩
    have hnorm_eq : ((k : ℝ) - 1) ^ 4 *
        ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) * φ y / (y : ℂ)‖ =
        ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) *
          eulerOp 1 (eulerOp 1 φ) y / (y : ℂ)‖ := by
      have h1 := congrArg norm hibp
      have hk_norm : ‖((k : ℂ) - 1) ^ 4‖ = ((k : ℝ) - 1) ^ 4 := by
        rw [norm_pow, show (k : ℂ) - 1 = (((k : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk1_pos]
      rw [norm_mul, hk_norm] at h1
      exact h1
    have hibp_bd : ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) *
        eulerOp 1 (eulerOp 1 φ) y / (y : ℂ)‖ ≤ (10 * (1 + b) ^ 4 * V) * Real.log (b / a) := by
      simpa [one_mul] using norm_integral_mul_div_le ha hab zero_le_one hJ_cont
        (contDiff_eulerOp (contDiff_eulerOp hKuz.smooth 1) 1).continuous
        (supp_eulerOp (supp_eulerOp hsupp 1) 1) hJ_bd fun y _ =>
          norm_eulerOp_sq_le ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩ (by norm_num : ‖(1 : ℂ)‖ = 1) y
    rw [← hnorm_eq] at hibp_bd
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hk1_pos 4)]
    linarith
  have hmin : ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) * φ y / (y : ℂ)‖ ≤
      Real.log (b / a) * V * min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4) := by
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
    rw [mul_min_of_nonneg _ _ (mul_nonneg hlog_nn hV)]
    exact le_min (by linarith) (by linarith)
  have hfac_ge : (1 : ℝ) ≤ 1 + max |Real.log a| |Real.log b| + Real.log (2 + ((k : ℝ) - 1)) := by
    have h1 : 0 ≤ max |Real.log a| |Real.log b| := le_trans (abs_nonneg _) (le_max_left _ _)
    have h2 : 0 ≤ Real.log (2 + ((k : ℝ) - 1)) := Real.log_nonneg (by linarith)
    linarith
  have hmin_nn : 0 ≤ min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4) := by
    have : 0 < b := lt_trans ha hab
    exact le_min zero_le_one (by positivity)
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  calc 2 * ‖∫ y in Set.Ioi (0 : ℝ), Complex.besselJ ((k : ℂ) - 1) (y : ℂ) * φ y / (y : ℂ)‖
      ≤ 2 * (Real.log (b / a) * V * min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4)) :=
        mul_le_mul_of_nonneg_left hmin (by norm_num)
    _ ≤ 2000 * (Real.log (b / a) * V * (1 + max |Real.log a| |Real.log b| + Real.log (2 + ((k : ℝ) - 1))) *
          min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4)) := by
        have hbase_nn : 0 ≤ Real.log (b / a) * V * min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4) := by
          positivity
        have h1 : Real.log (b / a) * V * 1 * min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4) ≤
            Real.log (b / a) * V * (1 + max |Real.log a| |Real.log b| + Real.log (2 + ((k : ℝ) - 1))) *
              min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4) := by
          gcongr
        nlinarith only [h1, hbase_nn]
    _ = _ := by ring

/-! ### Part 2: Contour shift for `K_{2ir}(y)` and `minus_reg_bound_proved` -/

private theorem cosh_add_mul_I_re (u t : ℝ) :
    (Complex.cosh ((u : ℂ) + (t : ℂ) * I)).re = Real.cosh u * Real.cos t := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem indicator_Iio_neg {E : Type*} [Zero E] (f : ℝ → E) :
    (fun u : ℝ => ((Set.Iio (0 : ℝ)).indicator f) (-u)) =
      (Set.Ioi (0 : ℝ)).indicator (fun u => f (-u)) := by
  funext u
  by_cases hu : (0 : ℝ) < u
  · rw [Set.indicator_of_mem (show -u ∈ Set.Iio (0 : ℝ) by change -u < 0; linarith),
      Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu)]
  · rw [Set.indicator_of_notMem (show -u ∉ Set.Iio (0 : ℝ) by change ¬(-u < 0); linarith),
      Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]

private theorem integrableOn_Iic_zero_of_neg {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn (fun u : ℝ => f (-u)) (Set.Ioi 0)) :
    IntegrableOn f (Set.Iic 0) := by
  have h1 : IntegrableOn f (Set.Iio 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h2 : Integrable (fun u => ((Set.Iio (0 : ℝ)).indicator f) (-u)) volume := by
      rw [indicator_Iio_neg, integrable_indicator_iff measurableSet_Ioi]
      exact hf
    rw [← integrable_indicator_iff measurableSet_Iio]
    exact (hmp.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).1 h2
  exact h1.congr_set_ae Iio_ae_eq_Iic.symm

private theorem integral_Iic_zero_eq_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ u in Set.Iic (0 : ℝ), f u = ∫ u in Set.Ioi (0 : ℝ), f (-u) := by
  rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_neg_eq_self ((Set.Iio (0 : ℝ)).indicator f),
    indicator_Iio_neg, integral_indicator measurableSet_Ioi]

/-- Full-line integral representation `besselK (2 * I * r) y = (1/2) ∫_ℝ exp(-y cosh u + 2 i r u) du`. -/
private theorem besselK_imag_eq_half_integral (r y : ℝ) (hy : 0 < y) :
    besselK (2 * I * (r : ℂ)) y =
      (1 / 2 : ℂ) * ∫ u : ℝ, Complex.exp (-(y : ℂ) * Complex.cosh (u : ℂ) + 2 * I * (r : ℂ) * (u : ℂ)) := by
  let F : ℝ → ℂ := fun u => Complex.exp (-(y : ℂ) * Complex.cosh (u : ℂ) + 2 * I * (r : ℂ) * (u : ℂ))
  have hnorm_F : ∀ u : ℝ, ‖F u‖ = Real.exp (-y * Real.cosh u) := by
    intro u
    simp only [F, Complex.norm_exp]
    have hre : (-(y : ℂ) * Complex.cosh (u : ℂ) + 2 * I * (r : ℂ) * (u : ℂ)).re = -y * Real.cosh u := by
      rw [← Complex.ofReal_cosh, show 2 * I * (r : ℂ) * (u : ℂ) = ((2 * r * u : ℝ) : ℂ) * I by push_cast; ring]
      simp
    rw [hre]
  have hint_Ioi : IntegrableOn F (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ => Real.exp (-y * Real.cosh u)) (Set.Ioi 0) :=
      (integrableOn_besselKReal 0 y hy).congr (Filter.Eventually.of_forall fun u => by simp)
    refine h0.mono' ?_ (Filter.Eventually.of_forall fun u => by rw [hnorm_F u])
    exact (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_cosh.comp Complex.continuous_ofReal)).add
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hint_neg : IntegrableOn (fun u : ℝ => F (-u)) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ => Real.exp (-y * Real.cosh u)) (Set.Ioi 0) :=
      (integrableOn_besselKReal 0 y hy).congr (Filter.Eventually.of_forall fun u => by simp)
    refine h0.mono' ?_ (Filter.Eventually.of_forall fun u => by rw [hnorm_F (-u), Real.cosh_neg])
    exact (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_cosh.comp (Complex.continuous_ofReal.comp continuous_neg))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg)))).aestronglyMeasurable
  have hint_Iic : IntegrableOn F (Set.Iic 0) := integrableOn_Iic_zero_of_neg hint_neg
  have hsplit : ∫ u : ℝ, F u = (∫ u in Set.Iic (0 : ℝ), F u) + (∫ u in Set.Ioi (0 : ℝ), F u) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_Ioi,
      Set.Iic_union_Ioi, Measure.restrict_univ]
  rw [hsplit, integral_Iic_zero_eq_Ioi_neg, ← integral_add hint_neg hint_Ioi, ← integral_const_mul]
  unfold besselK
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  dsimp only [F]
  rw [Complex.ofReal_neg, Complex.cosh_neg, Complex.exp_add, Complex.exp_add,
    ← Complex.ofReal_cosh, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.cosh]
  have h1 : Complex.exp (2 * I * (r : ℂ) * -(u : ℂ)) = Complex.exp (-(2 * I * (r : ℂ) * (u : ℂ))) := by
    congr 1; ring
  rw [h1]
  ring

/-- Contour-shift bound: `‖cosh(π r)‖ * ‖K_{2ir}(y)‖ ≤ e^2 * K_0(y sin(1/(1+|r|)))`. -/
theorem norm_cosh_mul_besselK_imag_le (r y : ℝ) (hy : 0 < y) :
    ‖Complex.cosh (Real.pi * (r : ℂ))‖ * ‖besselK (2 * I * (r : ℂ)) y‖ ≤
      Real.exp 2 * besselKReal 0 (y * Real.sin (1 / (1 + |r|))) := by
  set δ : ℝ := 1 / (1 + |r|)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    simp only [δ]; exact div_le_one_of_le₀ (by linarith [abs_nonneg r]) (by positivity)
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  set η : ℝ := (if 0 ≤ r then 1 else -1) * (Real.pi / 2 - δ)
  have hcos_η : Real.cos η = Real.sin δ := by
    simp only [η]
    split_ifs
    · simp [Real.cos_pi_div_two_sub]
    · rw [show (-1 : ℝ) * (Real.pi / 2 - δ) = -(Real.pi / 2 - δ) by ring, Real.cos_neg,
        Real.cos_pi_div_two_sub]
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)
  have h2rη : -2 * r * η = -Real.pi * |r| + 2 * |r| * δ := by
    simp only [η]
    split_ifs with hr
    · rw [abs_of_nonneg hr]; ring
    · push Not at hr; rw [abs_of_neg hr]; ring
  have h2rη_le : -2 * r * η ≤ -Real.pi * |r| + 2 := by
    rw [h2rη]
    have h1 : |r| * δ ≤ 1 := by
      simp only [δ, mul_one_div]
      exact (div_le_one (by positivity)).2 (by linarith)
    linarith
  let F : ℂ → ℂ := fun z => Complex.exp (-(y : ℂ) * Complex.cosh z + 2 * I * (r : ℂ) * z)
  have hF_diff : Differentiable ℂ F :=
    Complex.differentiable_exp.comp
      ((differentiable_const _).mul Complex.differentiable_cosh |>.add
        ((differentiable_const _).mul differentiable_id))
  have hF_norm : ∀ u t : ℝ, ‖F ((u : ℂ) + (t : ℂ) * I)‖ =
      Real.exp (-y * Real.cosh u * Real.cos t - 2 * r * t) := by
    intro u t
    simp only [F, Complex.norm_exp]
    congr 1
    have h1 : (-(y : ℂ) * Complex.cosh ((u : ℂ) + (t : ℂ) * I)).re = -y * Real.cosh u * Real.cos t := by
      rw [show -(y : ℂ) = ((-y : ℝ) : ℂ) by simp, Complex.re_ofReal_mul, cosh_add_mul_I_re]; ring
    have h2 : (2 * I * (r : ℂ) * ((u : ℂ) + (t : ℂ) * I)).re = -2 * r * t := by
      rw [show 2 * I * (r : ℂ) * ((u : ℂ) + (t : ℂ) * I) =
        ((-2 * r * t : ℝ) : ℂ) + ((2 * r * u : ℝ) : ℂ) * I by
          push_cast; rw [mul_add]; ring_nf; rw [Complex.I_sq]; ring]
      simp
    rw [Complex.add_re, h1, h2]; ring
  -- Rectangle identity for each `R > 0`, then pass `R → ∞`!
  have hrect : ∀ R : ℝ,
      (∫ u in (-R)..R, F (u : ℂ)) =
      (∫ u in (-R)..R, F ((u : ℂ) + (η : ℂ) * I)) -
      I * (∫ t in (0 : ℝ)..η, F ((R : ℂ) + (t : ℂ) * I)) +
      I * (∫ t in (0 : ℝ)..η, F (((-R : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro R
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-R : ℝ) : ℂ) ((R : ℂ) + (η : ℂ) * I) hF_diff.differentiableOn
    have hre1 : ((-R : ℝ) : ℂ).re = -R := by simp
    have him1 : ((-R : ℝ) : ℂ).im = 0 := by simp
    have hre2 : ((R : ℂ) + (η : ℂ) * I).re = R := by simp
    have him2 : ((R : ℂ) + (η : ℂ) * I).im = η := by simp
    rw [hre1, him1, hre2, him2] at h0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at h0
    have h0' : (∫ x in (-R)..R, F (x : ℂ)) - (∫ x in (-R)..R, F ((x : ℂ) + (η : ℂ) * I)) +
        I * (∫ t in (0 : ℝ)..η, F ((R : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (0 : ℝ)..η, F (((-R : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
      simpa [Complex.ofReal_neg] using h0
    linear_combination h0'
  -- Helper: integrability of `u ↦ exp(-c * cosh u)` on `ℝ` for `c > 0`
  have hint_real_cosh : ∀ c : ℝ, 0 < c → Integrable (fun u : ℝ => Real.exp (-c * Real.cosh u)) := by
    intro c hc
    have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-c * Real.cosh u)) (Set.Ioi 0) :=
      (integrableOn_besselKReal 0 c hc).congr (Filter.Eventually.of_forall fun u => by simp)
    have hIic : IntegrableOn (fun u : ℝ => Real.exp (-c * Real.cosh u)) (Set.Iic 0) :=
      integrableOn_Iic_zero_of_neg (hIoi.congr (Filter.Eventually.of_forall fun u => by simp [Real.cosh_neg]))
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  have hint_F0 : Integrable (fun u : ℝ => F (u : ℂ)) :=
    (hint_real_cosh y hy).mono' (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        have h := hF_norm u 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one, mul_zero, sub_zero] at h
        rw [h])
  have hint_Fη : Integrable (fun u : ℝ => F ((u : ℂ) + (η : ℂ) * I)) :=
    ((hint_real_cosh (y * Real.sin δ) (mul_pos hy hsinδ_pos)).mul_const (Real.exp (-2 * r * η))).mono'
      (hF_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [hF_norm u η, hcos_η, show -y * Real.cosh u * Real.sin δ - 2 * r * η =
          -(y * Real.sin δ) * Real.cosh u + (-2 * r * η) by ring, Real.exp_add])
  -- Vertical edge bound: for `t ∈ uIcc 0 η`, `cos t ≥ sin δ`, so `‖F(±R + tI)‖ ≤ exp(-y sin δ cosh R + 2|r||η|)`
  have hcos_ge : ∀ t ∈ Set.uIcc (0 : ℝ) η, Real.sin δ ≤ Real.cos t := by
    intro t ht
    have habs : |t| ≤ Real.pi / 2 - δ := by
      have hη_abs : |η| = Real.pi / 2 - δ := by
        simp only [η]
        split_ifs
        · rw [one_mul, abs_of_pos (sub_pos.2 hδ_lt_pi2)]
        · rw [show (-1 : ℝ) * (Real.pi / 2 - δ) = -(Real.pi / 2 - δ) by ring, abs_neg,
            abs_of_pos (sub_pos.2 hδ_lt_pi2)]
      rw [← hη_abs]
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact le_trans h2 (le_abs_self η)
      · rw [abs_of_nonpos h2]; linarith [neg_le_abs η]
    rw [← Real.cos_pi_div_two_sub δ, ← Real.cos_abs t]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg t, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ habs
  have htend_vert : ∀ sgnR : ℝ, (sgnR = 1 ∨ sgnR = -1) →
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..η, F (((sgnR * R : ℝ) : ℂ) + (t : ℂ) * I))
        atTop (nhds 0) := by
    intro sgnR hsgnR
    have hexp0 : Tendsto (fun R : ℝ => Real.exp (-(y * Real.sin δ) * Real.cosh R)) atTop (nhds 0) := by
      have hc : Tendsto (fun R : ℝ => -(y * Real.sin δ) * Real.cosh R) atTop atBot := by
        have h1 : Tendsto Real.cosh atTop atTop := by
          refine tendsto_atTop_mono (fun R => ?_) (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-R)]
        exact Tendsto.const_mul_atTop_of_neg (by nlinarith only [hy, hsinδ_pos]) h1
      exact Real.tendsto_exp_atBot.comp hc
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ t in (0 : ℝ)..η, F (((sgnR * R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        (|η| * Real.exp (2 * |r| * |η|)) * Real.exp (-(y * Real.sin δ) * Real.cosh R) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R _
      have hcosh_sgn : Real.cosh (sgnR * R) = Real.cosh R := by
        rcases hsgnR with rfl | rfl <;> simp [Real.cosh_neg]
      have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) η,
          ‖F (((sgnR * R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
            Real.exp (2 * |r| * |η|) * Real.exp (-(y * Real.sin δ) * Real.cosh R) := by
        intro t ht
        rw [hF_norm (sgnR * R) t, hcosh_sgn, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hct : Real.sin δ ≤ Real.cos t := hcos_ge t ht
        have h1 : -y * Real.cosh R * Real.cos t ≤ -(y * Real.sin δ) * Real.cosh R := by
          have : 0 ≤ y * Real.cosh R := mul_nonneg hy.le (Real.cosh_pos R).le
          nlinarith only [hct, this]
        have h2 : -2 * r * t ≤ 2 * |r| * |η| := by
          have ht_le : |t| ≤ |η| := by
            rw [Set.mem_uIcc] at ht
            rcases ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [abs_of_nonneg h1']; exact le_trans h2' (le_abs_self η)
            · rw [abs_of_nonpos h2']; linarith [neg_le_abs η]
          have h3 : -2 * r * t ≤ 2 * |r| * |t| := by
            have := neg_le_abs (2 * r * t)
            rw [abs_mul, abs_mul, abs_two] at this
            linarith
          have h4 : 2 * |r| * |t| ≤ 2 * |r| * |η| :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
          linarith
        linarith
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
        hpt t (Set.uIoc_subset_uIcc ht)
      calc ‖∫ t in (0 : ℝ)..η, F (((sgnR * R : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ (Real.exp (2 * |r| * |η|) * Real.exp (-(y * Real.sin δ) * Real.cosh R)) * |η - 0| := h1
        _ = (|η| * Real.exp (2 * |r| * |η|)) * Real.exp (-(y * Real.sin δ) * Real.cosh R) := by
            rw [sub_zero]; ring
    exact squeeze_zero_norm' hbd (by simpa using hexp0.const_mul (|η| * Real.exp (2 * |r| * |η|)))
  have hshift : ∫ u : ℝ, F (u : ℂ) = ∫ u : ℝ, F ((u : ℂ) + (η : ℂ) * I) := by
    have ht1 : Tendsto (fun R : ℝ => ∫ u in (-R)..R, F (u : ℂ)) atTop (nhds (∫ u : ℝ, F (u : ℂ))) :=
      intervalIntegral_tendsto_integral hint_F0 tendsto_neg_atTop_atBot tendsto_id
    have ht2 : Tendsto (fun R : ℝ => ∫ u in (-R)..R, F ((u : ℂ) + (η : ℂ) * I)) atTop
        (nhds (∫ u : ℝ, F ((u : ℂ) + (η : ℂ) * I))) :=
      intervalIntegral_tendsto_integral hint_Fη tendsto_neg_atTop_atBot tendsto_id
    have hv1 : Tendsto (fun R : ℝ => I * ∫ t in (0 : ℝ)..η, F ((R : ℂ) + (t : ℂ) * I)) atTop (nhds 0) := by
      simpa using (htend_vert 1 (Or.inl rfl)).const_mul I
    have hv2 : Tendsto (fun R : ℝ => I * ∫ t in (0 : ℝ)..η, F (((-R : ℝ) : ℂ) + (t : ℂ) * I)) atTop (nhds 0) := by
      simpa using (htend_vert (-1) (Or.inr rfl)).const_mul I
    have hcomb := (ht2.sub hv1).add hv2
    rw [sub_zero, add_zero] at hcomb
    have ht1' : Tendsto (fun R : ℝ =>
        (∫ u in (-R)..R, F ((u : ℂ) + (η : ℂ) * I)) -
        I * (∫ t in (0 : ℝ)..η, F ((R : ℂ) + (t : ℂ) * I)) +
        I * (∫ t in (0 : ℝ)..η, F (((-R : ℝ) : ℂ) + (t : ℂ) * I)))
        atTop (nhds (∫ u : ℝ, F (u : ℂ))) :=
      ht1.congr fun R => hrect R
    exact tendsto_nhds_unique ht1' hcomb
  -- Bound `‖besselK (2 * I * r) y‖` using the shifted integral!
  have hK0_eq : ∫ u : ℝ, Real.exp (-(y * Real.sin δ) * Real.cosh u) =
      2 * besselKReal 0 (y * Real.sin δ) := by
    have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-(y * Real.sin δ) * Real.cosh u)) (Set.Ioi 0) :=
      (integrableOn_besselKReal 0 (y * Real.sin δ) (mul_pos hy hsinδ_pos)).congr
        (Filter.Eventually.of_forall fun u => by simp)
    have hIic : IntegrableOn (fun u : ℝ => Real.exp (-(y * Real.sin δ) * Real.cosh u)) (Set.Iic 0) :=
      integrableOn_Iic_zero_of_neg (hIoi.congr (Filter.Eventually.of_forall fun u => by simp [Real.cosh_neg]))
    have hsplit_K : ∫ u : ℝ, Real.exp (-(y * Real.sin δ) * Real.cosh u) =
        (∫ u in Set.Iic (0 : ℝ), Real.exp (-(y * Real.sin δ) * Real.cosh u)) +
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(y * Real.sin δ) * Real.cosh u)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi,
        Set.Iic_union_Ioi, Measure.restrict_univ]
    rw [hsplit_K, integral_Iic_zero_eq_Ioi_neg]
    have hneg : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(y * Real.sin δ) * Real.cosh (-u)) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(y * Real.sin δ) * Real.cosh u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Real.cosh_neg]
    rw [hneg]
    have hK0 : besselKReal 0 (y * Real.sin δ) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(y * Real.sin δ) * Real.cosh u) := by
      unfold besselKReal
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp
    rw [hK0]; ring
  have hK_bd : ‖besselK (2 * I * (r : ℂ)) y‖ ≤
      Real.exp (-Real.pi * |r| + 2) * besselKReal 0 (y * Real.sin δ) := by
    rw [besselK_imag_eq_half_integral r y hy]
    change ‖(1 / 2 : ℂ) * ∫ u : ℝ, F (u : ℂ)‖ ≤ _
    rw [hshift, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hint_bd : ‖∫ u : ℝ, F ((u : ℂ) + (η : ℂ) * I)‖ ≤
        Real.exp (-Real.pi * |r| + 2) * (2 * besselKReal 0 (y * Real.sin δ)) := by
      rw [← hK0_eq, ← integral_const_mul]
      calc ‖∫ u : ℝ, F ((u : ℂ) + (η : ℂ) * I)‖
          ≤ ∫ u : ℝ, ‖F ((u : ℂ) + (η : ℂ) * I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, Real.exp (-Real.pi * |r| + 2) * Real.exp (-(y * Real.sin δ) * Real.cosh u) := by
            refine integral_mono hint_Fη.norm ((hint_real_cosh _ (mul_pos hy hsinδ_pos)).const_mul _) fun u => ?_
            rw [hF_norm u η, hcos_η, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
    nlinarith only [hint_bd]
  have hcosh_bd : ‖Complex.cosh (Real.pi * (r : ℂ))‖ ≤ Real.exp (Real.pi * |r|) := by
    rw [show (Real.pi : ℂ) * (r : ℂ) = ((Real.pi * r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _),
      Real.cosh_eq]
    have h1 : Real.exp (Real.pi * r) ≤ Real.exp (Real.pi * |r|) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self r) Real.pi_pos.le)
    have h2 : Real.exp (-(Real.pi * r)) ≤ Real.exp (Real.pi * |r|) :=
      Real.exp_le_exp.2 (by
        have := neg_le_abs r
        nlinarith only [this, Real.pi_pos])
    linarith
  calc ‖Complex.cosh (Real.pi * (r : ℂ))‖ * ‖besselK (2 * I * (r : ℂ)) y‖
      ≤ Real.exp (Real.pi * |r|) * (Real.exp (-Real.pi * |r| + 2) * besselKReal 0 (y * Real.sin δ)) :=
        mul_le_mul hcosh_bd hK_bd (norm_nonneg _) (Real.exp_pos _).le
    _ = (Real.exp (Real.pi * |r|) * Real.exp (-Real.pi * |r| + 2)) * besselKReal 0 (y * Real.sin δ) := by ring
    _ = Real.exp 2 * besselKReal 0 (y * Real.sin δ) := by
        rw [← Real.exp_add, show Real.pi * |r| + (-Real.pi * |r| + 2) = 2 by ring]

/-- **Proved `minus_reg_bound`** (third field of `BesselTransformBounds`). -/
theorem minus_reg_bound_proved {φ : ℝ → ℂ} {a b V r : ℝ} (hE : EulerBound φ a b V) :
    ‖minusTransform φ (r : ℂ)‖ / 4 ≤
      2000 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b| + Real.log (2 + |r|)) *
        (if r = 0 then 1 else min 1 (10 * (1 + b) ^ 4 / |r| ^ 4)) := by
  obtain ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩ := hE
  have hb : 0 < b := lt_trans ha hab
  set E : ℝ := 1 + max |Real.log a| |Real.log b|
  set E' : ℝ := E + Real.log (2 + |r|)
  have hE1 : 1 ≤ E := by
    simp only [E]; linarith [le_trans (abs_nonneg (Real.log a)) (le_max_left |Real.log a| |Real.log b|)]
  have hlog2r : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
  have hE'_ge1 : 1 ≤ E' := by linarith
  -- Pointwise kernel bound for `y ∈ [a, b]`: `‖cosh(πr)‖ * ‖K_{2ir}(y)‖ ≤ 32 * E'`
  have hker_bd : ∀ y ∈ Set.Icc a b,
      ‖Complex.cosh (Real.pi * (r : ℂ))‖ * ‖besselK (2 * I * (r : ℂ)) y‖ ≤ 32 * E' := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    set δ : ℝ := 1 / (1 + |r|)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith [abs_nonneg r]) (by positivity)
    have hsin_ge : δ / 2 ≤ Real.sin δ := by
      have h1 := Real.sin_gt_sub_cube hδ_pos
      have h2 : δ ^ 3 / 6 ≤ δ / 2 := by nlinarith only [hδ_pos, hδ_le1, sq_nonneg δ]
      linarith
    have hsin_pos : 0 < Real.sin δ := by linarith
    have h1 := norm_cosh_mul_besselK_imag_le r y hy_pos
    have h2 := besselKReal_upper (μ := 0) le_rfl (by norm_num) (mul_pos hy_pos hsin_pos)
    simp only [Real.rpow_zero, max_self, mul_one] at h2
    have hlog_le : Real.log (2 / (y * Real.sin δ)) ≤ 3 * E' := by
      have hdiv_le : 2 / (y * Real.sin δ) ≤ 4 * (1 + |r|) / y := by
        rw [div_le_div_iff₀ (mul_pos hy_pos hsin_pos) hy_pos]
        have hmul : 1 ≤ 2 * (1 + |r|) * Real.sin δ := by
          have : 1 = 2 * (1 + |r|) * (δ / 2) := by simp only [δ]; field_simp
          nlinarith only [hsin_ge, this, abs_nonneg r]
        nlinarith only [hmul, hy_pos]
      have hlogy : |Real.log y| ≤ max |Real.log a| |Real.log b| := by
        rw [abs_le]
        have hlo : Real.log a ≤ Real.log y := Real.log_le_log ha hy.1
        have hhi : Real.log y ≤ Real.log b := Real.log_le_log hy_pos hy.2
        constructor
        · linarith [neg_le_abs (Real.log a), le_max_left |Real.log a| |Real.log b|]
        · linarith [le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|]
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      have hlog1r : Real.log (1 + |r|) ≤ Real.log (2 + |r|) :=
        Real.log_le_log (by positivity) (by linarith)
      calc Real.log (2 / (y * Real.sin δ))
          ≤ Real.log (4 * (1 + |r|) / y) := Real.log_le_log (by positivity) hdiv_le
        _ = Real.log 4 + Real.log (1 + |r|) - Real.log y := by
            rw [Real.log_div (by positivity) hy_pos.ne', Real.log_mul (by norm_num) (by positivity)]
        _ ≤ 2 + Real.log (2 + |r|) + max |Real.log a| |Real.log b| := by
            linarith [neg_le_abs (Real.log y), hlogy]
        _ ≤ 3 * E' := by simp only [E', E]; linarith [abs_nonneg (Real.log a), le_max_left |Real.log a| |Real.log b|]
    have hK0_le : 1 + max 0 (Real.log (2 / (y * Real.sin δ))) ≤ 4 * E' := by
      have : max 0 (Real.log (2 / (y * Real.sin δ))) ≤ 3 * E' := max_le (by linarith) hlog_le
      linarith
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith only [h1, Real.exp_pos 1]
    calc ‖Complex.cosh (Real.pi * (r : ℂ))‖ * ‖besselK (2 * I * (r : ℂ)) y‖
        ≤ Real.exp 2 * (1 + max 0 (Real.log (2 / (y * Real.sin δ)))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      _ ≤ 8 * (4 * E') := mul_le_mul he2 hK0_le (by linarith [le_max_left (0 : ℝ) (Real.log (2 / (y * Real.sin δ)))]) (by norm_num)
      _ = 32 * E' := by ring
  -- Continuity of `y ↦ cosh(πr) * K_{2ir}(y)` on `[a, b]` (from `besselK_imag_euler_ibp_sq` / dominated convergence)
  have hK_cont : ContinuousOn (fun y : ℝ => Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) (Set.Icc a b) := by
    refine continuousOn_const.mul (continuousOn_of_forall_continuousAt fun y hy => ?_)
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(y / 2) * Real.cosh u)) (Set.Ioi 0) :=
      (integrableOn_besselKReal 0 (y / 2) (by linarith)).congr (Filter.Eventually.of_forall fun u => by simp)
    have hcont := continuousAt_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun x u => ((Real.exp (-x * Real.cosh u) : ℝ) : ℂ) * Complex.cosh (2 * I * (r : ℂ) * (u : ℂ)))
      (bound := fun u => Real.exp (-(y / 2) * Real.cosh u)) (x₀ := y)
      (Filter.Eventually.of_forall fun x =>
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
          (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      (by
        filter_upwards [Ioi_mem_nhds (by linarith : y / 2 < y)] with x hx
        filter_upwards with u
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hc1 : ‖Complex.cosh (2 * I * (r : ℂ) * (u : ℂ))‖ ≤ 1 := by
          rw [show 2 * I * (r : ℂ) * (u : ℂ) = ((2 * r * u : ℝ) : ℂ) * I by push_cast; ring,
            Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
        calc Real.exp (-x * Real.cosh u) * ‖Complex.cosh (2 * I * (r : ℂ) * (u : ℂ))‖
            ≤ Real.exp (-x * Real.cosh u) * 1 := mul_le_mul_of_nonneg_left hc1 (Real.exp_pos _).le
          _ = Real.exp (-x * Real.cosh u) := mul_one _
          _ ≤ Real.exp (-(y / 2) * Real.cosh u) :=
              Real.exp_le_exp.2 (by nlinarith only [Set.mem_Ioi.1 hx, Real.cosh_pos u]))
      hdom
      (Filter.Eventually.of_forall fun u =>
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_id.neg).mul continuous_const))).mul continuous_const).continuousAt)
    exact hcont
  have hminus_norm : ‖minusTransform φ (r : ℂ)‖ / 4 =
      2 * ‖∫ y in Set.Ioi (0 : ℝ),
        (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) * φ y / (y : ℂ)‖ := by
    unfold minusTransform
    have hpush : Complex.cosh (Real.pi * (r : ℂ)) *
        ∫ y in Set.Ioi (0 : ℝ), besselK (2 * I * (r : ℂ)) y * φ y / (y : ℂ) =
        ∫ y in Set.Ioi (0 : ℝ),
          (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) * φ y / (y : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
    rw [mul_assoc, hpush, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]; ring
  rw [hminus_norm]
  have hE'_nn : 0 ≤ 32 * E' := by linarith
  have hbd1 : ‖∫ y in Set.Ioi (0 : ℝ),
      (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) * φ y / (y : ℂ)‖ ≤
      (32 * E') * V * Real.log (b / a) :=
    norm_integral_mul_div_le ha hab hE'_nn hK_cont hKuz.smooth.continuous hsupp
      (fun y hy => by rw [norm_mul]; exact hker_bd y hy)
      (fun y hy => hderiv 0 (by omega) y (lt_of_lt_of_le ha hy.1))
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  by_cases hr0 : r = 0
  · rw [ite_eq_left_iff.2 (fun h => absurd hr0 h), mul_one]
    have hfac_nn : 0 ≤ Real.log (b / a) * V * E' := by positivity
    have h1 : 2 * ((32 * E') * V * Real.log (b / a)) = 64 * (Real.log (b / a) * V * E') := by ring
    have h2 : 2000 * Real.log (b / a) * V * E' = 2000 * (Real.log (b / a) * V * E') := by ring
    nlinarith only [hbd1, h1, h2, hfac_nn]
  · rw [ite_eq_right_iff.2 (fun h => absurd h hr0)]
    have hr_pos : 0 < |r| := abs_pos.2 hr0
    have hbd2 : ‖∫ y in Set.Ioi (0 : ℝ),
        (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) * φ y / (y : ℂ)‖ ≤
        (10 * (1 + b) ^ 4 / |r| ^ 4) * ((32 * E') * V * Real.log (b / a)) := by
      have hibp := besselK_imag_euler_ibp_sq r ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩
      have hmul_c := congrArg (Complex.cosh (Real.pi * (r : ℂ)) * ·) hibp
      have hpush1 : Complex.cosh (Real.pi * (r : ℂ)) *
          (((16 * r ^ 4 : ℝ) : ℂ) * ∫ y in Set.Ioi (0 : ℝ), besselK (2 * I * (r : ℂ)) y * φ y / (y : ℂ)) =
          ((16 * r ^ 4 : ℝ) : ℂ) * ∫ y in Set.Ioi (0 : ℝ),
            (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) * φ y / (y : ℂ) := by
        rw [← mul_assoc, mul_comm (Complex.cosh _) _, mul_assoc, ← integral_const_mul]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
      have hpush2 : Complex.cosh (Real.pi * (r : ℂ)) *
          ∫ y in Set.Ioi (0 : ℝ), besselK (2 * I * (r : ℂ)) y * eulerOp (-1) (eulerOp (-1) φ) y / (y : ℂ) =
          ∫ y in Set.Ioi (0 : ℝ),
            (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) *
              eulerOp (-1) (eulerOp (-1) φ) y / (y : ℂ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
      rw [hpush1, hpush2] at hmul_c
      have hnorm_eq := congrArg norm hmul_c
      have h16r : ‖((16 * r ^ 4 : ℝ) : ℂ)‖ = 16 * |r| ^ 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : r ^ 4 = |r| ^ 4 := by
          calc r ^ 4 = (r ^ 2) ^ 2 := by ring
            _ = (|r| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |r| ^ 4 := by ring
        rw [this]
      rw [norm_mul, h16r] at hnorm_eq
      have hibp_bd : ‖∫ y in Set.Ioi (0 : ℝ),
          (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) *
            eulerOp (-1) (eulerOp (-1) φ) y / (y : ℂ)‖ ≤
          (32 * E') * (10 * (1 + b) ^ 4 * V) * Real.log (b / a) :=
        norm_integral_mul_div_le ha hab hE'_nn hK_cont
          (contDiff_eulerOp (contDiff_eulerOp hKuz.smooth (-1)) (-1)).continuous
          (supp_eulerOp (supp_eulerOp hsupp (-1)) (-1))
          (fun y hy => by rw [norm_mul]; exact hker_bd y hy)
          (fun y _ => norm_eulerOp_sq_le ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩ (by norm_num : ‖(-1 : ℂ)‖ = 1) y)
      rw [← hnorm_eq] at hibp_bd
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hr_pos 4)]
      have hnn : 0 ≤ |r| ^ 4 * ‖∫ y in Set.Ioi (0 : ℝ),
          (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) * φ y / (y : ℂ)‖ := by
        positivity
      nlinarith only [hibp_bd, hnn]
    have hmin : ‖∫ y in Set.Ioi (0 : ℝ),
        (Complex.cosh (Real.pi * (r : ℂ)) * besselK (2 * I * (r : ℂ)) y) * φ y / (y : ℂ)‖ ≤
        (32 * E') * V * Real.log (b / a) * min 1 (10 * (1 + b) ^ 4 / |r| ^ 4) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min (by linarith) (by linarith)
    have hmin_nn : 0 ≤ min 1 (10 * (1 + b) ^ 4 / |r| ^ 4) := le_min zero_le_one (by positivity)
    have hfac_nn : 0 ≤ Real.log (b / a) * V * E' * min 1 (10 * (1 + b) ^ 4 / |r| ^ 4) := by positivity
    have h1 : 2 * ((32 * E') * V * Real.log (b / a) * min 1 (10 * (1 + b) ^ 4 / |r| ^ 4)) =
        64 * (Real.log (b / a) * V * E' * min 1 (10 * (1 + b) ^ 4 / |r| ^ 4)) := by ring
    have h2 : 2000 * Real.log (b / a) * V * E' * min 1 (10 * (1 + b) ^ 4 / |r| ^ 4) =
        2000 * (Real.log (b / a) * V * E' * min 1 (10 * (1 + b) ^ 4 / |r| ^ 4)) := by ring
    nlinarith only [hmin, h1, h2, hfac_nn]

end GoldbachBelowTwo.Spectral.R1b.MidFreq
