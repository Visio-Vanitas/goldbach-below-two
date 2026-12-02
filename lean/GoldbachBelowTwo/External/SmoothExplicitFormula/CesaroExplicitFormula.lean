import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import GoldbachBelowTwo.External.SmoothExplicitFormula.MellinDirichletIdentity
import GoldbachBelowTwo.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import GoldbachBelowTwo.External.SmoothExplicitFormula.RightHalfPlaneLandau

/-!
# Cesàro Explicit Formula & Sharp Chebyshev `ψ(x)`, `ϑ(x)` Bounds in Lean `v4.36.0` (`1 + 2`)

Proves directly from `CitedPremises.RiemannZetaZerosOnLine` / `CitedPremises.UpstreamGRHPremise`:

1. **Cesàro Kernel & Exact Mellin–Perron Vertical Integral (`σ = 3 / 2`)**:
   - `cesaroKernel u = max(0, 1 - u)` on `[0, ∞)` (`0` on `(-∞, 0)`), with `∫_0^1 cesaroKernel = 1 / 2`;
   - Exact Mellin transform `mellinCesaro s = 1 / (s * (s + 1))` via `hasMellin_cpow_Ioc` (`a = 0, 1`)
     and `mellinInv_mellin_eq` at `σ = 3 / 2` without requiring compact smoothness near `0` or `1`.
2. **Cesàro Integrated Chebyshev Explicit Bounds (`ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n) (x - n)`)**:
   - All-`x > 0` master bound `abs_cesaroPsi1_sub_half_sq_le_of_pos`:
     `|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 364 * x ^ (3 / 2 : ℝ) + 86456 * x ^ (5 / 4 : ℝ)`;
   - Clean power-saving bounds:
     - `abs_cesaroPsi1_sub_half_sq_le_ten_pow_16`: `|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 373 * x ^ (3 / 2 : ℝ)` (`∀ x ≥ 10 ^ 16`);
     - `abs_cesaroPsi1_sub_half_sq_le`: `|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 365 * x ^ (3 / 2 : ℝ)` (`∀ x ≥ 10 ^ 20`);
   - Arithmetic-progression & primitive-character Cesàro explicit formula premises (`X₀ = 10 ^ 20`):
     - `cesaroKernel_principalSmoothPNT : CitedPremises.PrincipalSmoothPNTPremise cesaroKernel (10 ^ 20) 383`
     - `cesaroKernel_primitiveSmoothEF : CitedPremises.PrimitiveSmoothExplicitFormulaPremise cesaroKernel (10 ^ 20) 32 323`
     - `cesaroKernel_smoothExplicitFormula : CitedPremises.SmoothExplicitFormulaLiteraturePremise cesaroKernel (10 ^ 20) 32 708`
3. **Monotone Difference-Quotient Unsmoothing to Sharp `Chebyshev.psi` and `Chebyshev.theta`**:
   - Finite-sum monotonicity inequalities (`h > 0`):
     `cesaroPsi1 x - cesaroPsi1 (x - h) ≤ h * Chebyshev.psi x ≤ cesaroPsi1 (x + h) - cesaroPsi1 x`;
   - Optimizing step `h = 39 * x ^ (3 / 4 : ℝ)` on `x ≥ 10 ^ 20`:
     - `abs_chebyshev_psi_sub_le`: `|Chebyshev.psi x - x| ≤ 39 * x ^ (3 / 4 : ℝ)` (`∀ x ≥ 10 ^ 20`);
     - `abs_chebyshev_theta_sub_le`: `|Chebyshev.theta x - x| ≤ 40 * x ^ (3 / 4 : ℝ)` (`∀ x ≥ 10 ^ 20`).
-/

namespace GoldbachBelowTwo.K2.SmoothExplicitFormula

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open scoped BigOperators LSeries.notation

noncomputable section

/-! ### Part 1: Cesàro Kernel, `cesaroPsi1`, and Exact Mellin Inversion at `σ = 3 / 2` -/

/-- Normalized linear Cesàro kernel `(1 - u)_+` supported on `[0, 1]`. -/
def cesaroKernel (u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ 1 then 1 - u else 0

theorem cesaroKernel_nonneg (u : ℝ) : 0 ≤ cesaroKernel u := by
  unfold cesaroKernel
  split_ifs with h
  · linarith [h.2]
  · exact le_rfl

theorem cesaroKernel_le_one (u : ℝ) : cesaroKernel u ≤ 1 := by
  unfold cesaroKernel
  split_ifs with h
  · linarith [h.1]
  · norm_num

theorem cesaroKernel_of_gt_one {u : ℝ} (hu : 1 < u) : cesaroKernel u = 0 := by
  unfold cesaroKernel
  have hnot : ¬ (0 ≤ u ∧ u ≤ 1) := fun h => not_lt_of_ge h.2 hu
  simp [hnot]

/-- Exact unit-interval mass `∫ u in 0..1, cesaroKernel u = 1 / 2`. -/
theorem integral_cesaroKernel : ∫ u in (0 : ℝ)..1, cesaroKernel u = 1 / 2 := by
  have hcongr : EqOn cesaroKernel (fun u : ℝ => 1 - u) (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    unfold cesaroKernel
    simp [hu.1, hu.2]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Classical Cesàro-integrated Chebyshev function `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n) (x - n)`. -/
def cesaroPsi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), (Λ n) * (x - (n : ℝ))

/-- Exact scaling relation `cesaroPsi1 x = x * smoothedPsiAll cesaroKernel x` for `0 < x`. -/
theorem cesaroPsi1_eq_mul_smoothedPsiAll {x : ℝ} (hx : 0 < x) :
    cesaroPsi1 x = x * smoothedPsiAll cesaroKernel x := by
  unfold cesaroPsi1 smoothedPsiAll
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn_fl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
  have hu0 : 0 ≤ (n : ℝ) / x := div_nonneg hn_pos.le hx.le
  have hu1 : (n : ℝ) / x ≤ 1 :=
    (div_le_one hx).mpr (((by exact_mod_cast hn_fl : (n : ℝ) ≤ (Nat.floor x : ℝ))).trans (Nat.floor_le hx.le))
  have hker : cesaroKernel ((n : ℝ) / x) = 1 - (n : ℝ) / x := by
    unfold cesaroKernel
    simp [hu0, hu1]
  rw [hker]
  field_simp [hx.ne']

/-- Exact Mellin transform `1 / (s * (s + 1))` of the Cesàro kernel on `0 < s.re`. -/
def mellinCesaro (s : ℂ) : ℂ :=
  1 / (s * (s + 1))

private def cesaroIocC (t : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => (u : ℂ) ^ (0 : ℂ)) t -
    (Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => (u : ℂ) ^ (1 : ℂ)) t

private lemma cesaroIocC_eq_of_pos {u : ℝ} (hu : 0 < u) :
    cesaroIocC u = (cesaroKernel u : ℂ) := by
  unfold cesaroIocC cesaroKernel
  rcases le_or_gt u 1 with hu1 | hu1
  · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    simp [Set.indicator_of_mem hmem, hu.le, hu1, cpow_zero, cpow_one]
  · have hnot1 : u ∉ Set.Ioc (0 : ℝ) 1 := fun h => not_lt_of_ge h.2 hu1
    have hnot2 : ¬ (0 ≤ u ∧ u ≤ 1) := fun h => not_lt_of_ge h.2 hu1
    simp [Set.indicator_of_notMem hnot1, hnot2]

private lemma continuousAt_cesaroIocC {u : ℝ} (hu : 0 < u) :
    ContinuousAt cesaroIocC u := by
  let g : ℝ → ℂ := fun t => ((max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)
  have hev : g =ᶠ[𝓝 u] cesaroIocC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    rw [cesaroIocC_eq_of_pos ht]
    dsimp [g]
    unfold cesaroKernel
    rcases le_or_gt t 1 with ht1 | ht1
    · have hcond : 0 ≤ t ∧ t ≤ 1 := ⟨ht.le, ht1⟩
      simp [hcond]
    · have hnot : ¬ (0 ≤ t ∧ t ≤ 1) := fun h => not_lt_of_ge h.2 ht1
      simp [hnot, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev

/-- Exact Mellin transform evaluation `HasMellin cesaroIocC s (1 / (s * (s + 1)))` for `0 < s.re`. -/
theorem hasMellin_cesaroIocC {s : ℂ} (hs : 0 < s.re) :
    HasMellin cesaroIocC s (mellinCesaro s) := by
  have h0 := hasMellin_cpow_Ioc (0 : ℂ) (s := s) (by simp [hs])
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h0.1 h1.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h0.2, h1.2, add_zero]
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold mellinCesaro
  field_simp [hs0, hs1]
  ring

private lemma differentiableAt_mellinCesaro {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ mellinCesaro s := by
  unfold mellinCesaro
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  exact (differentiableAt_const (1 : ℂ)).fun_div
    (differentiableAt_id.fun_mul (differentiableAt_id.add_const 1))
    (mul_ne_zero hs0 hs1)

private lemma norm_mellinCesaro_le_div_sq {σ y : ℝ} (_hσ : 0 < σ) (hy : y ≠ 0) :
    ‖mellinCesaro ((σ : ℂ) + (y : ℂ) * I)‖ ≤ 1 / y ^ 2 := by
  set s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hy_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have h0 : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
  have h1 : |y| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
  have hprod : y ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul, ← sq_abs]
    nlinarith [abs_nonneg y]
  unfold mellinCesaro
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le hy_pos hprod

private lemma norm_mellinCesaro_of_quarter_le_re {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ‖mellinCesaro s‖ ≤ 16 / 5 := by
  have h0 : 1 / 4 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have h1 : 5 / 4 ≤ ‖s + 1‖ := by
    have hre : 5 / 4 ≤ (s + 1).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm (s + 1))
  have hprod : 5 / 16 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul]
    nlinarith
  unfold mellinCesaro
  rw [norm_div, norm_one, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hprod)]
  linarith

private lemma norm_mellinCesaro_crit_le (γ : ℝ) :
    ‖mellinCesaro ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ ≤ 4 / 3 := by
  set s : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
  have h0 : 1 / 2 ≤ ‖s‖ := by
    have hre : (1 / 2 : ℝ) ≤ s.re := by simp [s]
    exact hre.trans (Complex.re_le_norm s)
  have h1 : 3 / 2 ≤ ‖s + 1‖ := by
    have hre : (3 / 2 : ℝ) ≤ (s + 1).re := by simp [s]; norm_num
    exact hre.trans (Complex.re_le_norm (s + 1))
  have hprod : 3 / 4 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul]
    nlinarith
  unfold mellinCesaro
  rw [norm_div, norm_one, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hprod)]
  linarith

private lemma norm_mellinCesaro_crit_ge_one_le {γ : ℝ} (hγ : 1 ≤ |γ|) :
    ‖mellinCesaro ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ ≤ 1 / 2 := by
  set s : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
  have hγ2 : 1 ≤ γ ^ 2 := by
    have h := pow_le_pow_left₀ zero_le_one hγ 2
    rwa [one_pow, sq_abs] at h
  have hsq : (2 : ℝ) ^ 2 ≤ ‖s * (s + 1)‖ ^ 2 := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [s, add_re, one_div, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, one_re, add_im, mul_im, one_im]
    norm_num
    nlinarith
  have hprod : 2 ≤ ‖s * (s + 1)‖ := by
    nlinarith [norm_nonneg (s * (s + 1))]
  unfold mellinCesaro
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le (by norm_num) hprod

private lemma verticalIntegrable_mellin_cesaroIocC :
    Complex.VerticalIntegrable (mellin cesaroIocC) (3 / 2) := by
  unfold Complex.VerticalIntegrable
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_re : ∀ y : ℝ, 0 < (sLine y).re := fun y => by
    simp only [sLine, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    norm_num
  have heq : (fun y : ℝ => mellin cesaroIocC (sLine y)) =
      fun y : ℝ => mellinCesaro (sLine y) := by
    ext y
    exact (hasMellin_cesaroIocC (hs_re y)).2
  rw [heq]
  have hc : Continuous (fun y : ℝ => mellinCesaro (sLine y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (differentiableAt_mellinCesaro (hs_re y)).continuousAt.comp hs_cont.continuousAt
  refine Integrable.mono' integrable_inv_one_add_sq hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hsq : (1 + y ^ 2) ^ 2 ≤ ‖sLine y * (sLine y + 1)‖ ^ 2 := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sLine, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im]
    nlinarith [sq_nonneg y]
  have hle : 1 + y ^ 2 ≤ ‖sLine y * (sLine y + 1)‖ := by
    nlinarith [norm_nonneg (sLine y * (sLine y + 1)), sq_nonneg y]
  unfold mellinCesaro
  rw [norm_div, norm_one, one_div]
  exact inv_anti₀ (by positivity) hle

/-! ### Part 2: Exact Mellin–Dirichlet Vertical Line Identity (`σ = 3 / 2`) for `cesaroKernel` -/

private lemma div_cpow_neg_eq_mul_cesaro {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = ((n : ℂ) ^ s)⁻¹ * (x : ℂ) ^ s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : ((n : ℝ) : ℂ) = (((n : ℝ) / x : ℝ) : ℂ) * (x : ℂ) := by
    push_cast
    field_simp [hx.ne']
  have hmul := Complex.mul_cpow_ofReal_nonneg (div_nonneg hn_pos.le hx.le) hx.le (-s)
  rw [← hprod, Complex.ofReal_natCast] at hmul
  have hxs : (x : ℂ) ^ (-s) * (x : ℂ) ^ s = 1 := by
    rw [cpow_neg, inv_mul_cancel₀]
    rw [Ne, cpow_eq_zero_iff, not_and_or, ofReal_eq_zero]
    exact Or.inl hx.ne'
  calc (((n : ℝ) / x : ℝ) : ℂ) ^ (-s)
      = (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) * ((x : ℂ) ^ (-s) * (x : ℂ) ^ s) := by rw [hxs, mul_one]
    _ = ((((n : ℝ) / x : ℝ) : ℂ) ^ (-s) * (x : ℂ) ^ (-s)) * (x : ℂ) ^ s := by ring
    _ = (n : ℂ) ^ (-s) * (x : ℂ) ^ s := by rw [← hmul]
    _ = ((n : ℂ) ^ s)⁻¹ * (x : ℂ) ^ s := by rw [cpow_neg]

/-- Unified Mellin–Dirichlet vertical integral identity at `σ = 3 / 2` for `cesaroKernel`. -/
theorem sum_Icc_eq_vertical_integral_LSeries_cesaro
    (a : ℕ → ℂ) (hsum : LSeriesSummable a (3 / 2 : ℂ))
    {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (cesaroKernel ((n : ℝ) / x) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_re : ∀ y : ℝ, 0 < (sLine y).re := fun y => by
    simp only [sLine, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    norm_num
  have hm_eq : ∀ y : ℝ, mellin cesaroIocC (sLine y) = mellinCesaro (sLine y) := fun y =>
    (hasMellin_cesaroIocC (hs_re y)).2
  have hvi : Integrable (fun y : ℝ => mellinCesaro (sLine y)) := by
    have h1 : Integrable (fun y : ℝ => mellin cesaroIocC (sLine y)) :=
      verticalIntegrable_mellin_cesaroIocC
    simpa only [hm_eq] using h1
  have hvi_norm : Integrable (fun y : ℝ => ‖mellinCesaro (sLine y)‖) := hvi.norm
  have hterm_id : ∀ n : ℕ, 1 ≤ n →
      a n * (cesaroKernel ((n : ℝ) / x) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, LSeries.term a (sLine y) n * (mellinCesaro (sLine y) * (x : ℂ) ^ (sLine y)) := by
    intro n hn1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hux : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr hn_pos) hx
    have h32_pos : 0 < ((3 / 2 : ℝ) : ℂ).re := by rw [ofReal_re]; norm_num
    have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) cesaroIocC hux
      (hasMellin_cesaroIocC h32_pos).1
      verticalIntegrable_mellin_cesaroIocC
      (continuousAt_cesaroIocC hux)
    rw [← cesaroIocC_eq_of_pos hux, ← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpull : a n * ((1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) • mellin cesaroIocC (sLine y)) =
        (1 / (2 * (Real.pi : ℂ))) *
          (a n * ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) * mellin cesaroIocC (sLine y)) := by
      simp only [smul_eq_mul]; ring
    rw [hpull, ← integral_const_mul]
    refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hm_eq y, div_cpow_neg_eq_mul_cesaro hn_pos hx (sLine y),
      LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)]
    simp only [div_eq_mul_inv]
    ring
  have hfin_eq_tsum :
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (cesaroKernel ((n : ℝ) / x) : ℂ) =
        ∑' n : ℕ, (if n = 0 then 0 else a n * (cesaroKernel ((n : ℝ) / x) : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; lia
      simp only [hn0, ↓reduceIte]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hgt : Nat.floor x < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
        have h1_lt : 1 < (n : ℝ) / x := (one_lt_div hx).mpr (Nat.lt_of_floor_lt hgt)
        rw [cesaroKernel_of_gt_one h1_lt, Complex.ofReal_zero, mul_zero]
  rw [hfin_eq_tsum]
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a (sLine y) n * (mellinCesaro (sLine y) * (x : ℂ) ^ (sLine y))
  have hLHS_terms : ∀ n : ℕ,
      (if n = 0 then 0 else a n * (cesaroKernel ((n : ℝ) / x) : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, LSeries.term_zero]
    · simp only [hn0, ↓reduceIte]
      exact hterm_id n (Nat.one_le_iff_ne_zero.mpr hn0)
  simp_rw [hLHS_terms]
  have hc2 : Continuous (fun y : ℝ => mellinCesaro (sLine y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (differentiableAt_mellinCesaro (hs_re y)).continuousAt.comp hs_cont.continuousAt
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    have hc1 : Continuous (fun y : ℝ => LSeries.term a (sLine y) n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div (hs_cont.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]
        exact Or.inl hn0
    have hc3 : Continuous (fun y : ℝ => (x : ℂ) ^ (sLine y)) :=
      hs_cont.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hF_norm_le : ∀ (n : ℕ) (y : ℝ),
      ‖F n y‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ * (x ^ (3 / 2 : ℝ) * ‖mellinCesaro (sLine y)‖) := by
    intro n y
    simp only [F, norm_mul]
    have ht_norm : ‖LSeries.term a (sLine y) n‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [sLine]
    have hx_norm : ‖(x : ℂ) ^ (sLine y)‖ = x ^ (3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp [sLine]
    rw [ht_norm, hx_norm]
    ring
  have hlint_ne_top : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≠ ⊤ := by
    let Cy : ℝ → ℝ := fun y => x ^ (3 / 2 : ℝ) * ‖mellinCesaro (sLine y)‖
    have hCy_int : Integrable Cy := hvi_norm.const_mul _
    have hCy_nn : ∀ y : ℝ, 0 ≤ Cy y := fun _ => by positivity
    have hI_lt : (∫⁻ y : ℝ, ENNReal.ofReal (Cy y)) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hCy_nn)).mp hCy_int.hasFiniteIntegral
    have hterm_lint : ∀ n : ℕ,
        (∫⁻ y : ℝ, ‖F n y‖ₑ) = ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ *
          ∫⁻ y : ℝ, ENNReal.ofReal (Cy y) := by
      intro n
      have heq : (fun y : ℝ => ‖F n y‖ₑ) =
          fun y : ℝ => ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ENNReal.ofReal (Cy y) := by
        ext y
        rw [← ofReal_norm, hF_norm_le n y, ENNReal.ofReal_mul (norm_nonneg _)]
      rw [heq, lintegral_const_mul'' _ hCy_int.aemeasurable.ennreal_ofReal]
    simp_rw [hterm_lint, ENNReal.tsum_mul_right]
    have htsum_lt : (∑' n : ℕ, ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_lt_top
    exact (ENNReal.mul_lt_top htsum_lt hI_lt).ne
  rw [tsum_mul_left, ← MeasureTheory.integral_tsum hF_meas hlint_ne_top]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hswap : (∑' n : ℕ, F n y) =
      (∑' n : ℕ, LSeries.term a (sLine y) n) * (mellinCesaro (sLine y) * (x : ℂ) ^ (sLine y)) :=
    tsum_mul_right
  rw [hswap]
  have hsLine_eq : sLine y = (3 / 2 : ℂ) + (y : ℂ) * I := by simp [sLine]
  rw [hsLine_eq]
  change LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
      (mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
        (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I)) = _
  ring

/-- Exact vertical Mellin–Perron representation of `(smoothedPsiAll cesaroKernel x : ℂ)` at `σ = 3 / 2`. -/
theorem smoothedPsiAll_cesaro_eq_vertical_integral {x : ℝ} (hx : 0 < x) :
    (smoothedPsiAll cesaroKernel x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  have hLHS : (smoothedPsiAll cesaroKernel x : ℂ) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), (Λ n : ℂ) * (cesaroKernel ((n : ℝ) / x) : ℂ) := by
    unfold smoothedPsiAll
    push_cast
    rfl
  rw [hLHS, sum_Icc_eq_vertical_integral_LSeries_cesaro (fun n => (Λ n : ℂ))
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)) hx]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  change LSeries (↗Λ) ((3 / 2 : ℂ) + (y : ℂ) * I) * _ * _ = _
  rw [hL, neg_div]

/-- Exact vertical Mellin–Perron representation of `smoothedPsiChar cesaroKernel x χ` at `σ = 3 / 2`. -/
theorem smoothedPsiChar_cesaro_eq_vertical_integral {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 0 < x) :
    smoothedPsiChar cesaroKernel x χ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction χ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction χ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  let a : ℕ → ℂ := ↗χ * ↗Λ
  have hLHS : smoothedPsiChar cesaroKernel x χ =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (cesaroKernel ((n : ℝ) / x) : ℂ) := by
    unfold smoothedPsiChar
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [a]
    ring
  rw [hLHS, sum_Icc_eq_vertical_integral_LSeries_cesaro a
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num)) hx]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
  have hre : 1 < s.re := by simp [s]; norm_num
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hre,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre] at hL
  change L (↗χ * ↗Λ) s * _ * _ = _
  rw [hL, neg_div]

/-! ### Part 3: Fractional-Power Log Bounds, `-(7 / 4)` Telescoping & Strip Covering -/

private lemma rpow_le_of_pow_le_cesaro {a b : ℝ} {n : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hn : n ≠ 0)
    (hpow : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hpow (pow_lt_pow_left₀ hlt hb hn)

private lemma log_le_nat_of_pow_exp {C : ℝ} {k : ℕ} (hC : 0 < C)
    (hpow : C ≤ (2718 / 1000 : ℝ) ^ k) : Real.log C ≤ (k : ℝ) := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : C ≤ Real.exp (k : ℝ) := by
    calc C ≤ (2718 / 1000 : ℝ) ^ k := hpow
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  exact (Real.log_le_iff_le_exp hC).mpr hexp

private lemma log_le_four_rpow_quarter_sub_four {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) - 4 := by
  have huq_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
  have hueq : u = (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  have h1 : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by
    conv_lhs => rw [hueq]
    rw [Real.log_pow]
    norm_num
  linarith [Real.log_le_sub_one_of_pos huq_pos]

private lemma tendsto_const_div_nat_zero (A : ℝ) :
    Tendsto (fun M : ℕ => A / (M : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A

private lemma log_1440_sq_le_nine_rpow_quarter {u : ℝ} (hu : 2 ≤ u) :
    Real.log (1440 * (u + 5 / 2) ^ 2) ≤ 9 * u ^ (1 / 4 : ℝ) := by
  have hu_pos : 0 < u := by linarith
  have hlin : u + 5 / 2 ≤ (9 / 4) * u := by linarith
  have hprod : 1440 * (u + 5 / 2) ^ 2 ≤ 7290 * u ^ 2 := by nlinarith
  have hlog1 : Real.log (1440 * (u + 5 / 2) ^ 2) ≤ Real.log (7290 * u ^ 2) :=
    Real.log_le_log (by positivity) hprod
  have hrhs : Real.log (7290 * u ^ 2) = Real.log 7290 + 2 * Real.log u := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [hrhs] at hlog1
  have h7290 : Real.log 7290 ≤ 9 := log_le_nat_of_pow_exp (by norm_num) (by norm_num)
  have hlu := log_le_four_rpow_quarter_sub_four hu_pos
  have huq1 : 1 ≤ u ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ u) (by norm_num)
  linarith

private lemma log_1440_tail_le_ten_rpow_quarter {v : ℝ} (hv : 1 ≤ v) :
    Real.log (1440 * (v + 2) ^ 2) ≤ 10 * v ^ (1 / 4 : ℝ) := by
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hprod : 1440 * (v + 2) ^ 2 ≤ 12960 * v ^ 2 := by nlinarith
  have hlog1 : Real.log (1440 * (v + 2) ^ 2) ≤ Real.log (12960 * v ^ 2) :=
    Real.log_le_log (by positivity) hprod
  have hrhs : Real.log (12960 * v ^ 2) = Real.log 12960 + 2 * Real.log v := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [hrhs] at hlog1
  have h12960 : Real.log 12960 ≤ 10 := log_le_nat_of_pow_exp (by norm_num) (by norm_num)
  have hlv := log_le_four_rpow_quarter_sub_four hv_pos
  have hvq1 : 1 ≤ v ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one hv (by norm_num)
  linarith

private lemma log_680_strip_le_eight_rpow_quarter {u : ℝ} (hu : 2 ≤ u) :
    Real.log (680 * (u + 5 / 2)) ≤ 8 * u ^ (1 / 4 : ℝ) := by
  have hu_pos : 0 < u := by linarith
  have hprod : 680 * (u + 5 / 2) ≤ 1530 * u := by linarith
  have hlog1 : Real.log (680 * (u + 5 / 2)) ≤ Real.log (1530 * u) :=
    Real.log_le_log (by positivity) hprod
  have h1530 : Real.log 1530 ≤ 8 := log_le_nat_of_pow_exp (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) hu_pos.ne'] at hlog1
  have hlu := log_le_four_rpow_quarter_sub_four hu_pos
  have huq1 : 1 ≤ u ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ u) (by norm_num)
  linarith

private lemma log_680_tail_le_eight_rpow_quarter {v : ℝ} (hv : 1 ≤ v) :
    Real.log (680 * (v + 2)) ≤ 8 * v ^ (1 / 4 : ℝ) := by
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hprod : 680 * (v + 2) ≤ 2040 * v := by linarith
  have hlog1 : Real.log (680 * (v + 2)) ≤ Real.log (2040 * v) :=
    Real.log_le_log (by positivity) hprod
  have h2040 : Real.log 2040 ≤ 8 := log_le_nat_of_pow_exp (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) hv_pos.ne'] at hlog1
  have hlv := log_le_four_rpow_quarter_sub_four hv_pos
  have hvq1 : 1 ≤ v ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one hv (by norm_num)
  linarith

private lemma inv_two_pi_le_quarter_cesaro : 1 / (2 * Real.pi) ≤ (1 / 4 : ℝ) :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Real.two_le_pi])

private lemma rpow_neg_seven_quarters_le_sub {a : ℝ} (ha : 1 ≤ a) :
    (a + 1) ^ (-(7 / 4 : ℝ)) ≤
      (4 / 3 : ℝ) * (a ^ (-(3 / 4 : ℝ)) - (a + 1) ^ (-(3 / 4 : ℝ))) := by
  let G : ℝ → ℝ := fun t =>
    -(4 / 3 : ℝ) * t ^ (-(3 / 4 : ℝ)) - (a + 1) ^ (-(7 / 4 : ℝ)) * (t - a)
  have hderiv : ∀ t ∈ Icc a (a + 1),
      HasDerivAt G (t ^ (-(7 / 4 : ℝ)) - (a + 1) ^ (-(7 / 4 : ℝ))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht.1)
    have hd1 : HasDerivAt (fun u : ℝ => -(4 / 3 : ℝ) * u ^ (-(3 / 4 : ℝ)))
        (t ^ (-(7 / 4 : ℝ))) t := by
      refine ((Real.hasDerivAt_rpow_const (p := -(3 / 4 : ℝ)) (Or.inl ht_pos.ne')).const_mul
        (-(4 / 3 : ℝ))).congr_deriv ?_
      rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]
      ring
    have hd2 : HasDerivAt (fun u : ℝ => (a + 1) ^ (-(7 / 4 : ℝ)) * (u - a))
        ((a + 1) ^ (-(7 / 4 : ℝ))) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ((a + 1) ^ (-(7 / 4 : ℝ)))
    exact hd1.fun_sub hd2
  have hmono : MonotoneOn G (Icc a (a + 1)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (a + 1))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht'.1)
    have hle := Real.rpow_le_rpow_of_nonpos ht_pos ht'.2 (by norm_num : -(7 / 4 : ℝ) ≤ 0)
    linarith
  have hGa := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  dsimp [G] at hGa
  linarith

private lemma sum_range_rpow_neg_seven_quarters_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 4 / 3 := by
  have hterm : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) ≤
      (4 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) -
        ((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
    intro k
    have ha : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h := rpow_neg_seven_quarters_le_sub ha
    have heq1 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [heq1]
    exact h
  calc ∑ k ∈ Finset.range K, ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))
      ≤ ∑ k ∈ Finset.range K,
          (4 / 3 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) -
            ((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (4 / 3 : ℝ) * ∑ k ∈ Finset.range K,
          (((k + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) -
            ((k + 1 + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by rw [← Finset.mul_sum]
    _ = (4 / 3 : ℝ) * (((0 + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) -
          ((K + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
        rw [Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) K]
    _ ≤ 4 / 3 := by
        have h1 : (((0 + 1 : ℕ) : ℝ)) ^ (-(3 / 4 : ℝ)) = 1 := by norm_num
        have hnn : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
        rw [h1]
        linarith

private lemma sum_range_inv_sq_from_two_le_cesaro (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  let g : ℕ → ℝ := fun k =>
    if k = 0 then 1 / 4 else 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)
  have hle : ∀ k : ℕ, 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ g k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num [g]
    · dsimp only [g]
      simp only [hk0, ↓reduceIte]
      have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hsub : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
          1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      rw [hsub]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      push_cast; nlinarith
  refine (Finset.sum_le_sum fun k _ => hle k).trans ?_
  rcases eq_or_ne K 0 with rfl | hK0
  · simp; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by lia⟩
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    have hIco : ∑ k ∈ Finset.Ico 1 (m + 1), g k =
        ∑ j ∈ Finset.range m, (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 1 + 2 : ℕ) : ℝ)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]
      have hj1 : 1 + j ≠ 0 := by lia
      simp only [hj1, ↓reduceIte]
      congr 2 <;> lia
    rw [hIco, Finset.sum_range_sub']
    dsimp only [g]
    simp only [↓reduceIte, zero_add]
    have hnn : 0 ≤ 1 / (((m + 2 : ℕ) : ℝ)) := by positivity
    push_cast at hnn ⊢
    linarith

private lemma integral_rpow_neg_seven_quarters_le {T' : ℝ} (hT : 2 ≤ T') :
    ∫ y : ℝ in (1 : ℝ)..T', y ^ (-(7 / 4 : ℝ)) ≤ 4 / 3 := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) T' := Set.notMem_uIcc_of_lt zero_lt_one (by linarith)
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have he : (-(7 / 4 : ℝ)) + 1 = -(3 / 4 : ℝ) := by norm_num
  rw [he, Real.one_rpow]
  have hpos : 0 ≤ T' ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  linarith

private lemma intervalIntegral_even_split_rpow74 {g : ℝ → ℝ} {T' C_mid C_tail : ℝ}
    (hT : 2 ≤ T') (hg_cont : Continuous g) (hC_tail_nn : 0 ≤ C_tail)
    (hmid : ∀ y : ℝ, |y| ≤ 1 → g y ≤ C_mid)
    (htail : ∀ y : ℝ, 1 ≤ |y| → g y ≤ C_tail * |y| ^ (-(7 / 4 : ℝ))) :
    ∫ y : ℝ in -T'..T', g y ≤ 2 * C_mid + (8 / 3) * C_tail := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg_cont.intervalIntegrable a b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint (-T') (-1)) (hint (-1) T')
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 T')
  rw [← hsplit1, ← hsplit2]
  have hb_mid : ∫ y : ℝ in (-1 : ℝ)..1, g y ≤ 2 * C_mid := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hint (-1) 1) intervalIntegrable_const fun y hy => hmid y (abs_le.mpr ⟨hy.1, hy.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have htail_int : IntervalIntegrable (fun y : ℝ => C_tail * y ^ (-(7 / 4 : ℝ))) volume 1 T' := by
    refine ((continuousOn_id.rpow_const fun y hy => Or.inl ?_).const_mul C_tail).intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hy.1)
  have hr := integral_rpow_neg_seven_quarters_le hT
  have hcr : C_tail * ∫ y : ℝ in (1 : ℝ)..T', y ^ (-(7 / 4 : ℝ)) ≤ (4 / 3) * C_tail := by
    have hm1 := mul_le_mul_of_nonneg_left hr hC_tail_nn
    linarith
  have hb_pos : ∫ y : ℝ in (1 : ℝ)..T', g y ≤ (4 / 3) * C_tail := by
    have hm := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ T')
      (hint 1 T') htail_int fun y hy => by
        have habs : |y| = y := abs_of_pos (lt_of_lt_of_le zero_lt_one hy.1)
        simpa [habs] using htail y (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans hcr
  have hb_neg : ∫ y : ℝ in -T'..(-1 : ℝ), g y ≤ (4 / 3) * C_tail := by
    have hcomp : ∫ y : ℝ in -T'..(-1 : ℝ), g y = ∫ y : ℝ in (1 : ℝ)..T', g (-y) := by simp
    rw [hcomp]
    have hm := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ T')
      ((hg_cont.comp continuous_neg).intervalIntegrable 1 T') htail_int fun y hy => by
        have habs : |-y| = y := by rw [abs_neg, abs_of_pos (lt_of_lt_of_le zero_lt_one hy.1)]
        simpa [habs] using htail (-y) (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans hcr
  linarith

private lemma mem_closedBall_strip_of_crit_zero_cesaro {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
  set η : ℝ := (Int.floor ρ.im : ℝ) + 1 / 2
  have hlo : (Int.floor ρ.im : ℝ) ≤ ρ.im := Int.floor_le ρ.im
  have hhi : ρ.im ≤ (Int.floor ρ.im : ℝ) + 1 := (Int.lt_floor_add_one ρ.im).le
  have heq : Complex.normSq (ρ - ((2 : ℂ) + (η : ℂ) * I)) = (ρ.re - 2) ^ 2 + (ρ.im - η) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
    ring
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    Complex.sq_norm, heq, hre]
  have him_sq : (ρ.im - η) ^ 2 ≤ (1 / 2) ^ 2 := by
    dsimp only [η]
    nlinarith
  nlinarith

private lemma floor_im_mem_Icc_cesaro {γ T' : ℝ} {M : ℕ} (hT2 : T' ≤ (M : ℝ) + 1)
    (hlo : -T' < γ) (hhi : γ < T') :
    Int.floor γ ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
  rw [Finset.mem_Icc]
  constructor
  · by_contra hlt
    push Not at hlt
    have hle : Int.floor γ + 1 ≤ -(M : ℤ) - 1 := by lia
    have hreal : (Int.floor γ : ℝ) + 1 ≤ -(M : ℝ) - 1 := by exact_mod_cast hle
    linarith [Int.lt_floor_add_one γ]
  · by_contra hgt
    push Not at hgt
    have hge : (M : ℤ) + 1 ≤ Int.floor γ := by lia
    have hreal : (M : ℝ) + 1 ≤ (Int.floor γ : ℝ) := by exact_mod_cast hge
    linarith [Int.floor_le γ]

private lemma sum_Icc_strips_decomp (g : ℤ → ℝ) {M : ℕ} (hM : 2 ≤ M) :
    ∑ n ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ), g n =
      g (-2) + g (-1) + g 0 + g 1 +
        (∑ k ∈ Finset.range (M - 1), g ((k + 2 : ℕ) : ℤ)) +
        ∑ k ∈ Finset.range (M - 1), g (-((k + 3 : ℕ) : ℤ)) := by
  set K : ℕ := M - 1
  have h1K : 1 ≤ K := by dsimp [K]; lia
  have hMK : (M : ℤ) = (K : ℤ) + 1 := by dsimp [K]; lia
  have hlo_eq : -(M : ℤ) - 1 = -((K : ℤ) + 2) := by lia
  rw [hlo_eq, hMK]
  let idx : ℕ → ℤ := fun m => (m : ℤ) - ((K : ℤ) + 2)
  have hbij : ∑ m ∈ Finset.range ((K + 4) + K), g (idx m) =
      ∑ n ∈ Finset.Icc (-((K : ℤ) + 2)) ((K : ℤ) + 1), g n := by
    refine Finset.sum_bij (fun m _ => idx m) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      have hlt : m < (K + 4) + K := Finset.mem_range.mp hm
      rw [Finset.mem_Icc]
      dsimp only [idx]
      constructor <;> lia
    · intro m₁ _ m₂ _ heq
      dsimp only [idx] at heq
      lia
    · intro n hn
      rw [Finset.mem_Icc] at hn
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ n + ((K : ℤ) + 2) by lia)
      have hmlt : m < (K + 4) + K := by lia
      exact ⟨m, Finset.mem_range.mpr hmlt, by dsimp only [idx]; lia⟩
  rw [← hbij, Finset.sum_range_add, Finset.sum_range_add]
  have hmid : ∑ j ∈ Finset.range 4, g (idx (K + j)) = g (-2) + g (-1) + g 0 + g 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e0 : idx (K + 0) = -2 := by dsimp only [idx]; push_cast; ring
    have e1 : idx (K + 1) = -1 := by dsimp only [idx]; push_cast; ring
    have e2 : idx (K + 2) = 0 := by dsimp only [idx]; push_cast; ring
    have e3 : idx (K + 3) = 1 := by dsimp only [idx]; push_cast; ring
    rw [e0, e1, e2, e3]
  have hpos : ∑ k ∈ Finset.range K, g (idx ((K + 4) + k)) =
      ∑ k ∈ Finset.range K, g ((k + 2 : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; dsimp only [idx]; push_cast; ring
  have hneg : ∑ m ∈ Finset.range K, g (idx m) =
      ∑ k ∈ Finset.range K, g (-((k + 3 : ℕ) : ℤ)) := by
    refine Finset.sum_bij (fun m _ => K - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      have hlt := Finset.mem_range.mp hm
      exact Finset.mem_range.mpr (by lia)
    · intro m₁ hm₁ m₂ hm₂ heq
      have hlt₁ := Finset.mem_range.mp hm₁
      have hlt₂ := Finset.mem_range.mp hm₂
      lia
    · intro k hk
      have hlt := Finset.mem_range.mp hk
      exact ⟨K - 1 - k, Finset.mem_range.mpr (by lia), by lia⟩
    · intro m hm
      have hle := Nat.le_sub_one_of_lt (Finset.mem_range.mp hm)
      congr 1
      dsimp only [idx]
      push_cast
      rw [Nat.cast_sub hle, Nat.cast_sub h1K, Nat.cast_one]
      ring
  rw [hmid, hpos, hneg]
  ring

/-! ### Part 4: Holomorphic Weight `weightCesaro` & Contour Bounds on `[1 / 4, 3 / 2] × [-T', T']` -/

private def weightCesaro (x : ℝ) (s : ℂ) : ℂ :=
  mellinCesaro s * (x : ℂ) ^ s

private lemma differentiableAt_weightCesaro {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (weightCesaro x) s :=
  (differentiableAt_mellinCesaro hs).fun_mul
    (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))

private lemma analyticAt_weightCesaro {x : ℝ} (hx : 0 < x) {p : ℂ} (hp : 0 < p.re) :
    AnalyticAt ℂ (weightCesaro x) p := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (weightCesaro x) {z : ℂ | 0 < z.re} :=
    fun z hz => (differentiableAt_weightCesaro hx hz).differentiableWithinAt
  exact (hd.analyticOnNhd hopen) p hp

private lemma norm_weightCesaro {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖weightCesaro x s‖ = ‖mellinCesaro s‖ * x ^ s.re := by
  rw [weightCesaro, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma weightCesaro_one (x : ℝ) : weightCesaro x 1 = ((x / 2 : ℝ) : ℂ) := by
  unfold weightCesaro mellinCesaro
  rw [cpow_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma integrable_LSeries_weightCesaro (a : ℕ → ℂ) (hsum : LSeriesSummable a (3 / 2 : ℂ))
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ =>
      LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) * weightCesaro x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  let sLine : ℝ → ℂ := fun y => (3 / 2 : ℂ) + (y : ℂ) * I
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) := hsum.norm
  have hterm_norm : ∀ (n : ℕ) (y : ℝ),
      ‖LSeries.term a (sLine y) n‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
    intro n y
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp [sLine]
  have hL_cont : Continuous (fun y : ℝ => LSeries a (sLine y)) := by
    refine continuous_tsum (fun n => ?_) hsum_norm (fun n y => (hterm_norm n y).le)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn0]
      refine continuous_const.div (hs_cont.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
      rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]
      exact Or.inl hn0
  have hw_cont : Continuous (fun y : ℝ => weightCesaro x (sLine y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (differentiableAt_weightCesaro hx (by simp [sLine])).continuousAt.comp hs_cont.continuousAt
  have hvi : Integrable (fun y : ℝ => ‖mellinCesaro (sLine y)‖) := by
    have h1 : Integrable (fun y : ℝ => ‖mellin cesaroIocC (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖) :=
      verticalIntegrable_mellin_cesaroIocC.norm
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    have heq : (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) = sLine y := by push_cast; rfl
    rw [heq, (hasMellin_cesaroIocC (by simp [sLine])).2]
  let C : ℝ := ∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖
  refine Integrable.mono' (hvi.const_mul (C * x ^ (3 / 2 : ℝ)))
    (hL_cont.mul hw_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hL_le : ‖LSeries a (sLine y)‖ ≤ C := by
    have hs_y : Summable (fun n : ℕ => ‖LSeries.term a (sLine y) n‖) := by
      simpa only [hterm_norm] using hsum_norm
    exact (norm_tsum_le_tsum_norm hs_y).trans_eq (by simp_rw [hterm_norm]; rfl)
  rw [norm_mul, norm_weightCesaro hx, show (sLine y).re = 3 / 2 by simp [sLine]]
  calc ‖LSeries a (sLine y)‖ * (‖mellinCesaro (sLine y)‖ * x ^ (3 / 2 : ℝ))
      ≤ C * (‖mellinCesaro (sLine y)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_le (by positivity)
    _ = (C * x ^ (3 / 2 : ℝ)) * ‖mellinCesaro (sLine y)‖ := by ring

private lemma horiz_diff_bound_cesaro (φ : ℂ → ℂ) (C_hor : ℝ) {x T' : ℝ} {M : ℕ}
    (hx : 0 < x) (hM : 2 ≤ M) (hTM1 : (M : ℝ) ≤ T') (hC_nn : 0 ≤ C_hor)
    (hhor : ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖φ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ C_hor * (M : ℝ)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
            (-φ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) * weightCesaro x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
            (-φ ((xr : ℂ) + (T' : ℂ) * I)) * weightCesaro x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((5 / 4 : ℝ) * C_hor * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
  have hT_pos : 0 < T' := lt_of_lt_of_le hM_pos hTM1
  set X_max : ℝ := max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ))
  have hX_nn : 0 ≤ X_max := le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)
  have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
          (-φ ((xr : ℂ) + (yr : ℂ) * I)) * weightCesaro x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        ((5 / 4 : ℝ) * C_hor * X_max) / (M : ℝ) := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT_pos
      · rw [abs_neg, abs_of_pos hT_pos]
    have hyr_ne : yr ≠ 0 := fun h0 => by rw [h0, abs_zero] at hyr_abs; linarith
    have hpt : ∀ xr ∈ Set.uIoc (1 / 4 : ℝ) (3 / 2),
        ‖(-φ ((xr : ℂ) + (yr : ℂ) * I)) * weightCesaro x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (C_hor * X_max) / (M : ℝ) := by
      intro xr hxr
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      have hld := hhor xr yr hxr.1.le hxr.2 hyr
      have hm2 : ‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 1 / (M : ℝ) ^ 2 := by
        refine (norm_mellinCesaro_le_div_sq (by linarith [hxr.1]) hyr_ne).trans ?_
        have hy2 : (M : ℝ) ^ 2 ≤ yr ^ 2 := by
          rw [← sq_abs yr, hyr_abs]
          exact pow_le_pow_left₀ hM_pos.le hTM1 2
        exact one_div_le_one_div_of_le (pow_pos hM_pos 2) hy2
      have hxr_pow : x ^ xr ≤ X_max := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hxr.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hxr.1.le).trans (le_max_left _ _)
      rw [norm_mul, norm_neg, norm_weightCesaro hx, show ((xr : ℂ) + (yr : ℂ) * I).re = xr by simp]
      calc ‖φ ((xr : ℂ) + (yr : ℂ) * I)‖ * (‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr)
          ≤ (C_hor * (M : ℝ)) * ((1 / (M : ℝ) ^ 2) * X_max) :=
            mul_le_mul hld (mul_le_mul hm2 hxr_pow (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (C_hor * X_max) / (M : ℝ) := by field_simp [hM_pos.ne']
    calc ‖∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
            (-φ ((xr : ℂ) + (yr : ℂ) * I)) * weightCesaro x ((xr : ℂ) + (yr : ℂ) * I)‖
        ≤ ((C_hor * X_max) / (M : ℝ)) * |(3 / 2 : ℝ) - 1 / 4| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = ((5 / 4 : ℝ) * C_hor * X_max) / (M : ℝ) := by norm_num; ring
  have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnI]
  have hsub_le := (norm_sub_le _ _).trans
    (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
  exact (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq
    (by field_simp [Real.pi_pos.ne', hM_pos.ne']; ring)

private lemma left_edge_bound_zeta_cesaro_all (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x T' : ℝ} (hx : 0 < x) (hT : 2 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T',
          (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
              riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
            weightCesaro x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      86456 * x ^ (1 / 4 : ℝ) := by
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * weightCesaro x s
  let sLine : ℝ → ℂ := fun y => (1 / 4 : ℂ) + (y : ℂ) * I
  have hline_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hg_cont : Continuous (fun y : ℝ => ‖FZ ((1 / 4 : ℂ) + (y : ℂ) * I)‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun y => ?_)
    have hs_ne1 : sLine y ≠ 1 := fun h1 => by have hre := congrArg Complex.re h1; simp [sLine] at hre
    have hs_ne0 := (norm_logDeriv_zeta_quarter_le_of_grh hRH y).1
    have hanz : AnalyticAt ℂ riemannZeta (sLine y) := analyticOn_riemannZeta (sLine y) hs_ne1
    exact ContinuousAt.comp (g := FZ) (f := sLine)
      (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hs_ne0).fun_neg).fun_mul
        (differentiableAt_weightCesaro hx (by simp [sLine]))).continuousAt
      hline_cont.continuousAt
  have hmid_pt : ∀ y : ℝ, |y| ≤ 1 →
      ‖FZ ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 122055 * x ^ (1 / 4 : ℝ) := by
    intro y hy
    set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
    have hld := (norm_logDeriv_zeta_quarter_le_of_grh hRH y).2
    have h12960 : Real.log (1440 * (|y| + 2) ^ 2) ≤ 10 := by
      have hle : 1440 * (|y| + 2) ^ 2 ≤ 12960 := by nlinarith [abs_nonneg y]
      exact (Real.log_le_log (by positivity) hle).trans
        (log_le_nat_of_pow_exp (by norm_num) (by norm_num))
    have hm : ‖mellinCesaro s‖ ≤ 16 / 5 := norm_mellinCesaro_of_quarter_le_re (by simp [s])
    dsimp [FZ]
    rw [norm_mul, norm_neg, norm_weightCesaro hx, show s.re = 1 / 4 by simp [s], ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
    have hld' : ‖deriv riemannZeta s / riemannZeta s‖ ≤ 38142 := by linarith
    have hp := mul_le_mul hld' hm (norm_nonneg _) (by norm_num)
    linarith
  have htail_pt : ∀ y : ℝ, 1 ≤ |y| →
      ‖FZ ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        (38142 * x ^ (1 / 4 : ℝ)) * |y| ^ (-(7 / 4 : ℝ)) := by
    intro y hy
    have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
    set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
    have hs_eq : s = ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I := by simp [s]
    have hld := (norm_logDeriv_zeta_quarter_le_of_grh hRH y).2
    have hlog := log_1440_tail_le_ten_rpow_quarter hy
    have hyq1 : 1 ≤ |y| ^ (1 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow zero_le_one hy (by norm_num)
    have hld' : ‖deriv riemannZeta s / riemannZeta s‖ ≤ 38142 * |y| ^ (1 / 4 : ℝ) := by linarith
    have hm2 : ‖mellinCesaro s‖ ≤ |y| ^ (-2 : ℝ) := by
      have h := norm_mellinCesaro_le_div_sq (σ := 1 / 4) (y := y) (by norm_num) hy_ne
      rw [← hs_eq, ← sq_abs] at h
      rwa [Real.rpow_neg hy_pos.le, Real.rpow_two, ← one_div]
    have hexp : |y| ^ (1 / 4 : ℝ) * |y| ^ (-2 : ℝ) = |y| ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hy_pos]; congr 1; norm_num
    dsimp [FZ]
    rw [norm_mul, norm_neg, norm_weightCesaro hx, show s.re = 1 / 4 by simp [s]]
    calc ‖deriv riemannZeta s / riemannZeta s‖ * (‖mellinCesaro s‖ * x ^ (1 / 4 : ℝ))
        = (‖deriv riemannZeta s / riemannZeta s‖ * ‖mellinCesaro s‖) * x ^ (1 / 4 : ℝ) := by ring
      _ ≤ ((38142 * |y| ^ (1 / 4 : ℝ)) * |y| ^ (-2 : ℝ)) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hld' hm2 (norm_nonneg _) (by positivity))
            (Real.rpow_nonneg hx.le _)
      _ = (38142 * x ^ (1 / 4 : ℝ)) * (|y| ^ (1 / 4 : ℝ) * |y| ^ (-2 : ℝ)) := by ring
      _ = (38142 * x ^ (1 / 4 : ℝ)) * |y| ^ (-(7 / 4 : ℝ)) := by rw [hexp]
  have hint_bd := intervalIntegral_even_split_rpow74 hT hg_cont (by positivity) hmid_pt htail_pt
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun y : ℝ => FZ ((1 / 4 : ℂ) + (y : ℂ) * I)) (by linarith : -T' ≤ T')
  have hpref : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 / 4 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_two_pi_le_quarter_cesaro
  change ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [norm_mul]
  have hm := mul_le_mul hpref (hn.trans hint_bd) (norm_nonneg _) (by norm_num)
  have hx4_nn : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx.le _
  linarith

private lemma left_edge_bound_LFunction_cesaro {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ_ne1 : ψ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2)
    {x T' : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) (hT : 2 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T',
          (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
            weightCesaro x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      (Real.log (f : ℝ) + 1) * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * weightCesaro x s
  let sLine : ℝ → ℂ := fun y => (1 / 4 : ℂ) + (y : ℂ) * I
  have hline_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hg_cont : Continuous (fun y : ℝ => ‖FL ((1 / 4 : ℂ) + (y : ℂ) * I)‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun y => ?_)
    have hs_ne0 := (norm_logDeriv_LFunction_quarter_le_of_grh ψ hψ_ne1 hLine y).1
    have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) (sLine y) :=
      (DirichletCharacter.differentiable_LFunction hψ_ne1).differentiableOn.analyticOnNhd
        isOpen_univ (sLine y) (Set.mem_univ _)
    exact ContinuousAt.comp (g := FL) (f := sLine)
      (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hs_ne0).fun_neg).fun_mul
        (differentiableAt_weightCesaro hx_pos (by simp [sLine]))).continuousAt
      hline_cont.continuousAt
  have hmid_pt : ∀ y : ℝ, |y| ≤ 1 →
      ‖FL ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        (12205 * Real.log (f : ℝ) + 97640) * x ^ (1 / 4 : ℝ) := by
    intro y hy
    set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
    have hld := (norm_logDeriv_LFunction_quarter_le_of_grh ψ hψ_ne1 hLine y).2
    have h2040 : Real.log (680 * (|y| + 2)) ≤ 8 := by
      have hle : 680 * (|y| + 2) ≤ 2040 := by linarith [abs_nonneg y]
      exact (Real.log_le_log (by positivity) hle).trans
        (log_le_nat_of_pow_exp (by norm_num) (by norm_num))
    have hm : ‖mellinCesaro s‖ ≤ 16 / 5 := norm_mellinCesaro_of_quarter_le_re (by simp [s])
    dsimp [FL]
    rw [norm_mul, norm_neg, norm_weightCesaro hx_pos, show s.re = 1 / 4 by simp [s], ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
    have hld' : ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
        3814 * (Real.log (f : ℝ) + 8) := by linarith
    have hp := mul_le_mul hld' hm (norm_nonneg _) (by positivity)
    linarith
  have htail_pt : ∀ y : ℝ, 1 ≤ |y| →
      ‖FL ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        ((3814 * Real.log (f : ℝ) + 30512) * x ^ (1 / 4 : ℝ)) * |y| ^ (-(7 / 4 : ℝ)) := by
    intro y hy
    have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
    have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
    set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
    have hs_eq : s = ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I := by simp [s]
    have hld := (norm_logDeriv_LFunction_quarter_le_of_grh ψ hψ_ne1 hLine y).2
    have hlog := log_680_tail_le_eight_rpow_quarter hy
    have hld' : ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
        3814 * Real.log (f : ℝ) + 30512 * |y| ^ (1 / 4 : ℝ) := by linarith
    have hm2 : ‖mellinCesaro s‖ ≤ |y| ^ (-2 : ℝ) := by
      have h := norm_mellinCesaro_le_div_sq (σ := 1 / 4) (y := y) (by norm_num) hy_ne
      rw [← hs_eq, ← sq_abs] at h
      rwa [Real.rpow_neg hy_pos.le, Real.rpow_two, ← one_div]
    have hexp1 : |y| ^ (-2 : ℝ) ≤ |y| ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    have hexp2 : |y| ^ (1 / 4 : ℝ) * |y| ^ (-2 : ℝ) = |y| ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hy_pos]; congr 1; norm_num
    have hprod : ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ *
        ‖mellinCesaro s‖ ≤
        (3814 * Real.log (f : ℝ) + 30512) * |y| ^ (-(7 / 4 : ℝ)) := by
      have p0 := mul_le_mul hld' hm2 (norm_nonneg _) (by positivity)
      have p1 : (3814 * Real.log (f : ℝ)) * |y| ^ (-2 : ℝ) ≤
          (3814 * Real.log (f : ℝ)) * |y| ^ (-(7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp1 (by positivity)
      have p2 : (30512 * |y| ^ (1 / 4 : ℝ)) * |y| ^ (-2 : ℝ) =
          30512 * |y| ^ (-(7 / 4 : ℝ)) := by rw [mul_assoc, hexp2]
      linarith
    dsimp [FL]
    rw [norm_mul, norm_neg, norm_weightCesaro hx_pos, show s.re = 1 / 4 by simp [s]]
    calc ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ *
          (‖mellinCesaro s‖ * x ^ (1 / 4 : ℝ))
        = (‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ *
            ‖mellinCesaro s‖) * x ^ (1 / 4 : ℝ) := by ring
      _ ≤ ((3814 * Real.log (f : ℝ) + 30512) * |y| ^ (-(7 / 4 : ℝ))) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hx_pos.le _)
      _ = ((3814 * Real.log (f : ℝ) + 30512) * x ^ (1 / 4 : ℝ)) * |y| ^ (-(7 / 4 : ℝ)) := by ring
  have hint_bd := intervalIntegral_even_split_rpow74 hT hg_cont (by positivity) hmid_pt htail_pt
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun y : ℝ => FL ((1 / 4 : ℂ) + (y : ℂ) * I)) (by linarith : -T' ≤ T')
  have hpref : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 / 4 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_two_pi_le_quarter_cesaro
  have hq : x ^ (1 / 4 : ℝ) ≤ (1 / (10 : ℝ) ^ (5 : ℕ)) * Real.sqrt x := by
    refine rpow_le_of_pow_le_cesaro (n := 4) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
    have hl : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (5 : ℕ)) * Real.sqrt x) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (2 : ℕ) := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hl, hr]; nlinarith
  have hqf : Real.log (f : ℝ) * x ^ (1 / 4 : ℝ) ≤
      (1 / (10 : ℝ) ^ (5 : ℕ)) * (Real.log (f : ℝ) * Real.sqrt x) := by
    have hm := mul_le_mul_of_nonneg_left hq hlogf_nn
    linarith
  change ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [norm_mul]
  have hm := mul_le_mul hpref (hn.trans hint_bd) (norm_nonneg _) (by norm_num)
  have hm' : ‖(1 / (2 * (Real.pi : ℂ)))‖ * ‖∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ((1 / 4) * (2 * 12205 + (8 / 3) * 3814)) * (Real.log (f : ℝ) * x ^ (1 / 4 : ℝ)) +
        ((1 / 4) * (2 * 97640 + (8 / 3) * 30512)) * x ^ (1 / 4 : ℝ) :=
    hm.trans_eq (by ring)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hprod_nn : 0 ≤ Real.log (f : ℝ) * Real.sqrt x := mul_nonneg hlogf_nn hsqrt_nn
  linarith

/-! ### Part 5: Critical-Line Zero-Strip Sums for `riemannZeta` and Primitive `L(s, ψ)` -/

private lemma cesaro_zero_sum_bound_zeta {M : ℕ} {T' : ℝ} (hM : 2 ≤ M) (hTM2 : T' ≤ (M : ℝ) + 1)
    (Z_strip : ℤ → Finset ℂ)
    (hZ_cnt : ∀ n : ℤ,
      ∑ ρ ∈ Z_strip n, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        6 * Real.log (1440 * (|(n : ℝ) + 1 / 2| + 2) ^ 2))
    (S_zeros : Finset ℂ)
    (hS_info : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ∈ Z_strip (Int.floor ρ.im)) :
    ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖mellinCesaro ρ‖ ≤ 364 := by
  classical
  let ord : ℂ → ℝ := fun p => (analyticOrderNatAt riemannZeta p : ℝ)
  let f_zero : ℂ → ℝ := fun p => ord p * ‖mellinCesaro p‖
  let g_strip : ℤ → ℝ := fun n => ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), f_zero p
  have hpart : ∑ p ∈ S_zeros, f_zero p =
      ∑ n ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ), g_strip n := by
    dsimp [g_strip]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hp => ⟨Int.floor p.im,
        floor_im_mem_Icc_cesaro hTM2 (hS_info p hp).2.1 (hS_info p hp).2.2.1, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    · intro n₁ _ n₂ _ hne s hs₁ hs₂ p hp
      exact (hne ((Finset.mem_filter.mp (hs₁ hp)).2.symm.trans (Finset.mem_filter.mp (hs₂ hp)).2)).elim
  have hsub_Z : ∀ n : ℤ, S_zeros.filter (fun p => Int.floor p.im = n) ⊆ Z_strip n := by
    intro n p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hfl⟩
    rw [← hfl]
    exact (hS_info p hpS).2.2.2
  have hmid_cnt : ∀ n : ℤ, |(n : ℝ) + 1 / 2| ≤ 3 / 2 → ∑ p ∈ Z_strip n, ord p ≤ 60 := by
    intro n hn_abs
    have hle : 1440 * (|(n : ℝ) + 1 / 2| + 2) ^ 2 ≤ 17640 := by
      nlinarith [abs_nonneg ((n : ℝ) + 1 / 2)]
    have hlog : Real.log (1440 * (|(n : ℝ) + 1 / 2| + 2) ^ 2) ≤ 10 :=
      (Real.log_le_log (by positivity) hle).trans
        (log_le_nat_of_pow_exp (by norm_num) (by norm_num))
    linarith [hZ_cnt n]
  have hg_inner : ∀ n : ℤ, (n = -1 ∨ n = 0) → g_strip n ≤ 80 := by
    intro n hn
    have hn_abs : |(n : ℝ) + 1 / 2| ≤ 3 / 2 := by
      rcases hn with rfl | rfl <;> norm_num
    calc g_strip n
        ≤ ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), (4 / 3) * ord p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS := (Finset.mem_filter.mp hp).1
          have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
            have h := Complex.re_add_im p; rw [(hS_info p hpS).1] at h; simpa using h.symm
          have hm := norm_mellinCesaro_crit_le p.im
          rw [← hpeq] at hm
          dsimp [f_zero]
          nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta p)]
      _ ≤ (4 / 3) * ∑ p ∈ Z_strip n, ord p := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Z n) fun _ _ _ => Nat.cast_nonneg _)
            (by norm_num)
      _ ≤ (4 / 3) * 60 := mul_le_mul_of_nonneg_left (hmid_cnt n hn_abs) (by norm_num)
      _ = 80 := by norm_num
  have hg_outer_mid : ∀ n : ℤ, (n = -2 ∨ n = 1) → g_strip n ≤ 30 := by
    intro n hn
    have hn_abs : |(n : ℝ) + 1 / 2| ≤ 3 / 2 := by
      rcases hn with rfl | rfl <;> norm_num
    calc g_strip n
        ≤ ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), (1 / 2) * ord p := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hpS, hfl⟩
          have him1 : 1 ≤ |p.im| := by
            rcases hn with rfl | rfl
            · have hlt := Int.lt_floor_add_one p.im
              rw [hfl] at hlt
              simp only [Int.cast_neg, Int.cast_ofNat] at hlt
              exact le_trans (by linarith : (1 : ℝ) ≤ -p.im) (neg_le_abs p.im)
            · have hle := Int.floor_le p.im
              rw [hfl, Int.cast_one] at hle
              exact hle.trans (le_abs_self p.im)
          have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
            have h := Complex.re_add_im p; rw [(hS_info p hpS).1] at h; simpa using h.symm
          have hm := norm_mellinCesaro_crit_ge_one_le him1
          rw [← hpeq] at hm
          dsimp [f_zero]
          nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta p)]
      _ ≤ (1 / 2) * ∑ p ∈ Z_strip n, ord p := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Z n) fun _ _ _ => Nat.cast_nonneg _)
            (by norm_num)
      _ ≤ (1 / 2) * 60 := mul_le_mul_of_nonneg_left (hmid_cnt n hn_abs) (by norm_num)
      _ = 30 := by norm_num
  have hg_tail : ∀ (n : ℤ) (k : ℕ),
      (n = ((k + 2 : ℕ) : ℤ) ∨ n = -((k + 3 : ℕ) : ℤ)) →
      g_strip n ≤ 54 * ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := by
    intro n k hnk
    set mR : ℝ := ((k + 2 : ℕ) : ℝ)
    have hm2 : 2 ≤ mR := by dsimp [mR]; exact_mod_cast Nat.le_add_left 2 k
    have hm_pos : 0 < mR := by linarith
    have htc_abs : |(n : ℝ) + 1 / 2| = mR + 1 / 2 := by
      rcases hnk with rfl | rfl
      · have heq : (((k + 2 : ℕ) : ℤ) : ℝ) + 1 / 2 = mR + 1 / 2 := by dsimp [mR]; push_cast; ring
        rw [heq, abs_of_pos (by linarith)]
      · push_cast
        have heq : -((k : ℝ) + 3) + 1 / 2 = -(mR + 1 / 2) := by dsimp [mR]; push_cast; ring
        rw [heq, abs_neg, abs_of_pos (by linarith)]
    have hpt_m : ∀ p ∈ S_zeros.filter (fun p => Int.floor p.im = n),
        ‖mellinCesaro p‖ ≤ mR ^ (-2 : ℝ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hfl⟩
      have him_ge : mR ≤ |p.im| := by
        rcases hnk with rfl | rfl
        · have hle := Int.floor_le p.im
          rw [hfl] at hle
          exact (show mR ≤ (((k + 2 : ℕ) : ℤ) : ℝ) by dsimp [mR]; push_cast; rfl).trans
            (hle.trans (le_abs_self p.im))
        · have hlt := Int.lt_floor_add_one p.im
          rw [hfl] at hlt
          push_cast at hlt
          have hneg : mR ≤ -p.im := by dsimp [mR]; push_cast; linarith
          exact hneg.trans (neg_le_abs p.im)
      have him_ne : p.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos him_ge)
      have hpeq : p = ((1 / 2 : ℝ) : ℂ) + (p.im : ℂ) * I := by
        have h := Complex.re_add_im p; rw [(hS_info p hpS).1] at h; simpa using h.symm
      have hm := norm_mellinCesaro_le_div_sq (σ := 1 / 2) (y := p.im) (by norm_num) him_ne
      rw [← hpeq, ← sq_abs] at hm
      have hsq : mR ^ 2 ≤ |p.im| ^ 2 := pow_le_pow_left₀ hm_pos.le him_ge 2
      exact (hm.trans (one_div_le_one_div_of_le (pow_pos hm_pos 2) hsq)).trans_eq
        (by rw [Real.rpow_neg hm_pos.le, Real.rpow_two, one_div])
    have hcnt_le : ∑ p ∈ Z_strip n, ord p ≤ 54 * mR ^ (1 / 4 : ℝ) := by
      have h1 := hZ_cnt n
      rw [htc_abs, show mR + 1 / 2 + 2 = mR + 5 / 2 by ring] at h1
      linarith [log_1440_sq_le_nine_rpow_quarter hm2]
    calc g_strip n
        ≤ ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), ord p * mR ^ (-2 : ℝ) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpt_m p hp) (Nat.cast_nonneg _)
      _ ≤ (∑ p ∈ Z_strip n, ord p) * mR ^ (-2 : ℝ) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Z n) fun _ _ _ => Nat.cast_nonneg _)
            (Real.rpow_nonneg hm_pos.le _)
      _ ≤ (54 * mR ^ (1 / 4 : ℝ)) * mR ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcnt_le (Real.rpow_nonneg hm_pos.le _)
      _ = 54 * (mR ^ (1 / 4 : ℝ) * mR ^ (-2 : ℝ)) := by ring
      _ = 54 * mR ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_add hm_pos]; congr 2; norm_num
  rw [hpart, sum_Icc_strips_decomp g_strip hM]
  have b_m2 := hg_outer_mid (-2) (Or.inl rfl)
  have b_m1 := hg_inner (-1) (Or.inl rfl)
  have b_0 := hg_inner 0 (Or.inr rfl)
  have b_1 := hg_outer_mid 1 (Or.inr rfl)
  have b_pos : ∑ k ∈ Finset.range (M - 1), g_strip ((k + 2 : ℕ) : ℤ) ≤ 72 := by
    calc ∑ k ∈ Finset.range (M - 1), g_strip ((k + 2 : ℕ) : ℤ)
        ≤ ∑ k ∈ Finset.range (M - 1), 54 * ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) :=
          Finset.sum_le_sum fun k _ => hg_tail _ k (Or.inl rfl)
      _ = 54 * ∑ k ∈ Finset.range (M - 1), ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 54 * (4 / 3) :=
          mul_le_mul_of_nonneg_left (sum_range_rpow_neg_seven_quarters_le _) (by norm_num)
      _ = 72 := by norm_num
  have b_neg : ∑ k ∈ Finset.range (M - 1), g_strip (-((k + 3 : ℕ) : ℤ)) ≤ 72 := by
    calc ∑ k ∈ Finset.range (M - 1), g_strip (-((k + 3 : ℕ) : ℤ))
        ≤ ∑ k ∈ Finset.range (M - 1), 54 * ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) :=
          Finset.sum_le_sum fun k _ => hg_tail _ k (Or.inr rfl)
      _ = 54 * ∑ k ∈ Finset.range (M - 1), ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 54 * (4 / 3) :=
          mul_le_mul_of_nonneg_left (sum_range_rpow_neg_seven_quarters_le _) (by norm_num)
      _ = 72 := by norm_num
  linarith

private lemma cesaro_zero_sum_bound_LFunction {f M : ℕ} [NeZero f] {T' : ℝ}
    (ψ : DirichletCharacter ℂ f) (hM : 2 ≤ M) (hTM2 : T' ≤ (M : ℝ) + 1)
    (Z_strip : ℤ → Finset ℂ)
    (hZ_cnt : ∀ n : ℤ,
      ∑ ρ ∈ Z_strip n, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
        6 * (Real.log (f : ℝ) + Real.log (680 * (|(n : ℝ) + 1 / 2| + 2))))
    (S_zeros : Finset ℂ)
    (hS_info : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ∈ Z_strip (Int.floor ρ.im)) :
    ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * ‖mellinCesaro ρ‖ ≤
      31 * Real.log (f : ℝ) + 304 := by
  classical
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  let ord : ℂ → ℝ := fun p => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℝ)
  let f_zero : ℂ → ℝ := fun p => ord p * ‖mellinCesaro p‖
  let g_strip : ℤ → ℝ := fun n => ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), f_zero p
  have hpart : ∑ p ∈ S_zeros, f_zero p =
      ∑ n ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ), g_strip n := by
    dsimp [g_strip]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hp => ⟨Int.floor p.im,
        floor_im_mem_Icc_cesaro hTM2 (hS_info p hp).2.1 (hS_info p hp).2.2.1, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ => hp⟩
    · intro n₁ _ n₂ _ hne s hs₁ hs₂ p hp
      exact (hne ((Finset.mem_filter.mp (hs₁ hp)).2.symm.trans (Finset.mem_filter.mp (hs₂ hp)).2)).elim
  have hsub_Z : ∀ n : ℤ, S_zeros.filter (fun p => Int.floor p.im = n) ⊆ Z_strip n := by
    intro n p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hfl⟩
    rw [← hfl]
    exact (hS_info p hpS).2.2.2
  have hmid_cnt : ∀ n : ℤ, |(n : ℝ) + 1 / 2| ≤ 3 / 2 →
      ∑ p ∈ Z_strip n, ord p ≤ 6 * Real.log (f : ℝ) + 48 := by
    intro n hn_abs
    have hle : 680 * (|(n : ℝ) + 1 / 2| + 2) ≤ 2380 := by linarith
    have hlog : Real.log (680 * (|(n : ℝ) + 1 / 2| + 2)) ≤ 8 :=
      (Real.log_le_log (by positivity) hle).trans
        (log_le_nat_of_pow_exp (by norm_num) (by norm_num))
    linarith [hZ_cnt n]
  have hg_inner : ∀ n : ℤ, (n = -1 ∨ n = 0) → g_strip n ≤ 8 * Real.log (f : ℝ) + 64 := by
    intro n hn
    have hn_abs : |(n : ℝ) + 1 / 2| ≤ 3 / 2 := by
      rcases hn with rfl | rfl <;> norm_num
    calc g_strip n
        ≤ ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), (4 / 3) * ord p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS := (Finset.mem_filter.mp hp).1
          have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
            have h := Complex.re_add_im p; rw [(hS_info p hpS).1] at h; simpa using h.symm
          have hm := norm_mellinCesaro_crit_le p.im
          rw [← hpeq] at hm
          dsimp [f_zero]
          nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt (DirichletCharacter.LFunction ψ) p)]
      _ ≤ (4 / 3) * ∑ p ∈ Z_strip n, ord p := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Z n) fun _ _ _ => Nat.cast_nonneg _)
            (by norm_num)
      _ ≤ (4 / 3) * (6 * Real.log (f : ℝ) + 48) :=
          mul_le_mul_of_nonneg_left (hmid_cnt n hn_abs) (by norm_num)
      _ = 8 * Real.log (f : ℝ) + 64 := by ring
  have hg_outer_mid : ∀ n : ℤ, (n = -2 ∨ n = 1) → g_strip n ≤ 3 * Real.log (f : ℝ) + 24 := by
    intro n hn
    have hn_abs : |(n : ℝ) + 1 / 2| ≤ 3 / 2 := by
      rcases hn with rfl | rfl <;> norm_num
    calc g_strip n
        ≤ ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), (1 / 2) * ord p := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hpS, hfl⟩
          have him1 : 1 ≤ |p.im| := by
            rcases hn with rfl | rfl
            · have hlt := Int.lt_floor_add_one p.im
              rw [hfl] at hlt
              simp only [Int.cast_neg, Int.cast_ofNat] at hlt
              exact le_trans (by linarith : (1 : ℝ) ≤ -p.im) (neg_le_abs p.im)
            · have hle := Int.floor_le p.im
              rw [hfl, Int.cast_one] at hle
              exact hle.trans (le_abs_self p.im)
          have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
            have h := Complex.re_add_im p; rw [(hS_info p hpS).1] at h; simpa using h.symm
          have hm := norm_mellinCesaro_crit_ge_one_le him1
          rw [← hpeq] at hm
          dsimp [f_zero]
          nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt (DirichletCharacter.LFunction ψ) p)]
      _ ≤ (1 / 2) * ∑ p ∈ Z_strip n, ord p := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Z n) fun _ _ _ => Nat.cast_nonneg _)
            (by norm_num)
      _ ≤ (1 / 2) * (6 * Real.log (f : ℝ) + 48) :=
          mul_le_mul_of_nonneg_left (hmid_cnt n hn_abs) (by norm_num)
      _ = 3 * Real.log (f : ℝ) + 24 := by ring
  have hg_tail : ∀ (n : ℤ) (k : ℕ),
      (n = ((k + 2 : ℕ) : ℤ) ∨ n = -((k + 3 : ℕ) : ℤ)) →
      g_strip n ≤ (6 * Real.log (f : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) +
        48 * ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := by
    intro n k hnk
    set mR : ℝ := ((k + 2 : ℕ) : ℝ)
    have hm2 : 2 ≤ mR := by dsimp [mR]; exact_mod_cast Nat.le_add_left 2 k
    have hm_pos : 0 < mR := by linarith
    have htc_abs : |(n : ℝ) + 1 / 2| = mR + 1 / 2 := by
      rcases hnk with rfl | rfl
      · have heq : (((k + 2 : ℕ) : ℤ) : ℝ) + 1 / 2 = mR + 1 / 2 := by dsimp [mR]; push_cast; ring
        rw [heq, abs_of_pos (by linarith)]
      · push_cast
        have heq : -((k : ℝ) + 3) + 1 / 2 = -(mR + 1 / 2) := by dsimp [mR]; push_cast; ring
        rw [heq, abs_neg, abs_of_pos (by linarith)]
    have hpt_m : ∀ p ∈ S_zeros.filter (fun p => Int.floor p.im = n),
        ‖mellinCesaro p‖ ≤ 1 / mR ^ 2 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hfl⟩
      have him_ge : mR ≤ |p.im| := by
        rcases hnk with rfl | rfl
        · have hle := Int.floor_le p.im
          rw [hfl] at hle
          exact (show mR ≤ (((k + 2 : ℕ) : ℤ) : ℝ) by dsimp [mR]; push_cast; rfl).trans
            (hle.trans (le_abs_self p.im))
        · have hlt := Int.lt_floor_add_one p.im
          rw [hfl] at hlt
          push_cast at hlt
          have hneg : mR ≤ -p.im := by dsimp [mR]; push_cast; linarith
          exact hneg.trans (neg_le_abs p.im)
      have him_ne : p.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos him_ge)
      have hpeq : p = ((1 / 2 : ℝ) : ℂ) + (p.im : ℂ) * I := by
        have h := Complex.re_add_im p; rw [(hS_info p hpS).1] at h; simpa using h.symm
      have hm := norm_mellinCesaro_le_div_sq (σ := 1 / 2) (y := p.im) (by norm_num) him_ne
      rw [← hpeq, ← sq_abs] at hm
      exact hm.trans (one_div_le_one_div_of_le (pow_pos hm_pos 2) (pow_le_pow_left₀ hm_pos.le him_ge 2))
    have hcnt_le : ∑ p ∈ Z_strip n, ord p ≤ 6 * Real.log (f : ℝ) + 48 * mR ^ (1 / 4 : ℝ) := by
      have h1 := hZ_cnt n
      rw [htc_abs, show mR + 1 / 2 + 2 = mR + 5 / 2 by ring] at h1
      linarith [log_680_strip_le_eight_rpow_quarter hm2]
    have hrpow_eq : mR ^ (1 / 4 : ℝ) * (1 / mR ^ 2) = mR ^ (-(7 / 4 : ℝ)) := by
      have hinv : 1 / mR ^ 2 = mR ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hm_pos.le, Real.rpow_two, one_div]
      rw [hinv, ← Real.rpow_add hm_pos]; congr 1; norm_num
    calc g_strip n
        ≤ ∑ p ∈ S_zeros.filter (fun p => Int.floor p.im = n), ord p * (1 / mR ^ 2) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpt_m p hp) (Nat.cast_nonneg _)
      _ ≤ (∑ p ∈ Z_strip n, ord p) * (1 / mR ^ 2) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (hsub_Z n) fun _ _ _ => Nat.cast_nonneg _)
            (by positivity)
      _ ≤ (6 * Real.log (f : ℝ) + 48 * mR ^ (1 / 4 : ℝ)) * (1 / mR ^ 2) :=
          mul_le_mul_of_nonneg_right hcnt_le (by positivity)
      _ = (6 * Real.log (f : ℝ)) * (1 / mR ^ 2) + 48 * (mR ^ (1 / 4 : ℝ) * (1 / mR ^ 2)) := by ring
      _ = (6 * Real.log (f : ℝ)) * (1 / mR ^ 2) + 48 * mR ^ (-(7 / 4 : ℝ)) := by rw [hrpow_eq]
  rw [hpart, sum_Icc_strips_decomp g_strip hM]
  have b_m2 := hg_outer_mid (-2) (Or.inl rfl)
  have b_m1 := hg_inner (-1) (Or.inl rfl)
  have b_0 := hg_inner 0 (Or.inr rfl)
  have b_1 := hg_outer_mid 1 (Or.inr rfl)
  have hsum_tail_expr :
      ∑ k ∈ Finset.range (M - 1),
          ((6 * Real.log (f : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) +
            48 * ((k + 2 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))) ≤
        (9 / 2) * Real.log (f : ℝ) + 64 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have s1 := mul_le_mul_of_nonneg_left (sum_range_inv_sq_from_two_le_cesaro (M - 1)) (by positivity : 0 ≤ 6 * Real.log (f : ℝ))
    have s2 := mul_le_mul_of_nonneg_left (sum_range_rpow_neg_seven_quarters_le (M - 1)) (by norm_num : (0 : ℝ) ≤ 48)
    linarith
  have b_pos : ∑ k ∈ Finset.range (M - 1), g_strip ((k + 2 : ℕ) : ℤ) ≤
      (9 / 2) * Real.log (f : ℝ) + 64 :=
    (Finset.sum_le_sum fun k _ => hg_tail _ k (Or.inl rfl)).trans hsum_tail_expr
  have b_neg : ∑ k ∈ Finset.range (M - 1), g_strip (-((k + 3 : ℕ) : ℤ)) ≤
      (9 / 2) * Real.log (f : ℝ) + 64 :=
    (Finset.sum_le_sum fun k _ => hg_tail _ k (Or.inr rfl)).trans hsum_tail_expr
  linarith

/-! ### Part 6: Cesàro Explicit Formula Bounds (`cesaroPsi1` and AP Premises) -/

/-- All-`x > 0` Cesàro explicit bound on `smoothedPsiAll cesaroKernel x` under `RiemannZetaZerosOnLine`. -/
theorem abs_smoothedPsiAll_cesaro_sub_half_le_of_pos
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : 0 < x) :
    |smoothedPsiAll cesaroKernel x - (1 / 2) * x| ≤
      364 * Real.sqrt x + 86456 * x ^ (1 / 4 : ℝ) := by
  classical
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * weightCesaro x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
              riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 :=
    fun M hM => exists_good_shift_height_zeta hRH (by exact_mod_cast hM)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFZ_int : Integrable (fun y : ℝ => FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_weightCesaro (↗Λ)
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    dsimp [FZ]; change LSeries (↗Λ) ((3 / 2 : ℂ) + (y : ℂ) * I) * _ = _
    rw [hL, neg_div]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ in -Tseq M..Tseq M, FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        (((1 / 2) * x : ℝ) : ℂ)‖)
      atTop (𝓝 |smoothedPsiAll cesaroKernel x - (1 / 2) * x|) := by
    have hv := smoothedPsiAll_cesaro_eq_vertical_integral hx
    have heq_int : ∫ y : ℝ, FZ ((3 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp [FZ, weightCesaro]; ring
    have ht := (((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const (((1 / 2) * x : ℝ) : ℂ)).norm
    rw [heq_int, ← hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    exact ht
  set C_hor : ℝ := 3000 * 361
  let errSeq : ℕ → ℝ := fun M =>
    ((5 / 4 : ℝ) * C_hor * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_rhs : Tendsto (fun M : ℕ =>
      (364 * Real.sqrt x + 86456 * x ^ (1 / 4 : ℝ)) + errSeq M) atTop
      (𝓝 (364 * Real.sqrt x + 86456 * x ^ (1 / 4 : ℝ))) := by
    simpa only [errSeq, add_zero] using tendsto_const_nhds.add (tendsto_const_div_nat_zero _)
  refine le_of_tendsto_of_tendsto htend_V1 htend_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with M hM
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
              riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hnot_triv : ∀ z : ℂ, 0 < z.re → ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    intro z hz ⟨n, hn⟩
    have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  let stripSpec := fun n : ℤ => local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hne1 hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hne1, hz⟩
  have hZ_cnt : ∀ n : ℤ,
      ∑ ρ ∈ Z_strip n, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        6 * Real.log (1440 * (|(n : ℝ) + 1 / 2| + 2) ^ 2) :=
    fun n => (Classical.choose_spec (stripSpec n)).2.2.1
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => 1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        ρ ≠ 1 ∧ riemannZeta ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨hre1, _, him1, him2, hne1, hz⟩
    have hhalf : ρ.re = 1 / 2 := hRH ρ hz (hnot_triv ρ (by linarith)) hne1
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc_cesaro hTM2 him1 him2,
      hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit_zero_cesaro hhalf) hne1 hz⟩
  have h1_notMem : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := insert (1 : ℂ) S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 1 then (((1 / 2) * x : ℝ) : ℂ)
    else -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p)
  have hrect_regular : ∀ s ∈ (Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      s ≠ 1 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs1 : s ≠ 1 := fun h1 => hsP (by rw [h1]; exact Finset.mem_insert_self 1 S_zeros)
    refine ⟨hs1, fun h0 => ?_⟩
    have hsZ : s ∉ S_zeros := fun hz => hsP (Finset.mem_insert_of_mem hz)
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hq := (norm_logDeriv_zeta_quarter_le_of_grh hRH s.im).1
      have hs14 : ((1 / 4 : ℂ) + (s.im : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hxeq1]
      rw [hs14] at hq; exact hq h0
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact riemannZeta_ne_zero_of_one_lt_re (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by
            apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by
              apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · exact hsZ ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs1, h0⟩)
  have hFZ_diff : DifferentiableOn ℂ FZ
      ((Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := by
    intro s hs
    rcases hrect_regular s hs with ⟨hs1, hne0⟩
    have hs_re : 0 < s.re := by
      have hmem := hs.1
      rw [mem_reProdIm, Set.mem_Icc] at hmem
      linarith [hmem.1.1]
    have hanz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
    exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_weightCesaro hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FZ s = res p / (s - p) + g s := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpZ
    · obtain ⟨g₁, hg₁, hpole1⟩ := neg_logDeriv_riemannZeta_near_one
      obtain ⟨G, hG, hev⟩ := pos_mul_eq_residue_div_add_analytic hg₁
        (analyticAt_weightCesaro hx (by simp)) hpole1
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ, res]; simp only [↓reduceIte]
      rw [one_mul, weightCesaro_one, show (x / 2 : ℝ) = (1 / 2) * x by ring] at hs
      exact hs
    · rcases (hS_iff p).mp hpZ with ⟨hp_re14, _, _, _, hp_ne1, _⟩
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := by
        intro hev
        have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
          filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
          have h1 := riemannZeta_eq_inv_sub_mul hz1
          rw [hz, eq_comm, mul_eq_zero] at h1
          exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
        have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
          differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
        have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
        rw [riemannZeta₁_one, Pi.zero_apply] at h01
        exact one_ne_zero h01
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p
        (analyticOn_riemannZeta p hp_ne1) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀
        (analyticAt_weightCesaro hx (by linarith)) (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ, res]; simp only [hp_ne1, ↓reduceIte]; exact hs
  have hres_eq := residue_rectangle_simple_poles FZ (1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · simp only [one_re, one_im]; refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
      · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFZ_diff hpoles
  have hshift := contour_vertical_shift_identity (1 / 4) (3 / 2) (-T') T' FZ
    (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      (((1 / 2) * x : ℝ) : ℂ) +
        ∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p) := by
    dsimp [S_poles]
    rw [Finset.sum_insert h1_notMem]
    congr 1
    · simp [res]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hne1 : p ≠ 1 := ((hS_iff p).mp hp).2.2.2.2.1
      simp [res, hne1]
  have hS_info : ∀ p ∈ S_zeros,
      p.re = 1 / 2 ∧ -T' < p.im ∧ p.im < T' ∧ p ∈ Z_strip (Int.floor p.im) := by
    intro p hp
    rcases (hS_iff p).mp hp with ⟨h1, _, him1, him2, hne1, hz⟩
    have hhalf : p.re = 1 / 2 := hRH p hz (hnot_triv p (by linarith)) hne1
    exact ⟨hhalf, him1, him2,
      hZ_strip_mem (Int.floor p.im) p (mem_closedBall_strip_of_crit_zero_cesaro hhalf) hne1 hz⟩
  have hR_bound :
      ‖∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p)‖ ≤
        364 * Real.sqrt x := by
    calc ‖∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p)‖
        ≤ ∑ p ∈ S_zeros, ‖-((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p)‖ :=
          norm_sum_le _ _
      _ = (∑ p ∈ S_zeros, (analyticOrderNatAt riemannZeta p : ℝ) * ‖mellinCesaro p‖) *
            Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_weightCesaro hx,
            (hS_info p hp).1, ← Real.sqrt_eq_rpow]
          ring
      _ ≤ 364 * Real.sqrt x :=
          mul_le_mul_of_nonneg_right (cesaro_zero_sum_bound_zeta hM hTM2 Z_strip hZ_cnt S_zeros hS_info) hsqrt_nn
  have hV0_bound := left_edge_bound_zeta_cesaro_all hRH hx hT'_ge2
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hL_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 19 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h1440 : Real.log 1440 ≤ 10 := log_le_nat_of_pow_exp (by norm_num) (by norm_num)
      have hM3_le : (M : ℝ) + 3 ≤ 16 * (M : ℝ) := by linarith
      have hrp : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            have h16_pow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [h16_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [h2]
        exact (Real.rpow_le_rpow (by positivity) hM3_le (by norm_num)).trans_eq h16
      have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
        simpa using Real.rpow_le_rpow zero_le_one hM1 (by norm_num)
      have hl1 : Real.log (1440 * ((M : ℝ) + 3) ^ 2) =
          Real.log 1440 + 2 * Real.log ((M : ℝ) + 3) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      have hl2 := log_le_four_rpow_quarter_sub_four (show 0 < (M : ℝ) + 3 by positivity)
      linarith
    have hsq_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 ≤ 361 * (M : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) :=
        Real.log_nonneg (by nlinarith)
      have hsq1 : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 ≤
          (19 * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hL_le 2
      have hsq2 : (19 * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 361 * (M : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
        norm_num
      have hhalf_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      linarith
    dsimp [FZ, errSeq, C_hor]
    refine horiz_diff_bound_cesaro (fun s => deriv riemannZeta s / riemannZeta s) (3000 * 361)
      hx hM hTM1 (by norm_num) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans (by linarith)
  have h14_cast : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [h14_cast, h32_cast] at hshift
  have hshift_sub :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
          (((1 / 2) * x : ℝ) : ℂ) =
        (∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p)) +
          (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I)) +
          (I / (2 * (Real.pi : ℂ))) *
            ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
              (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))) := by
    rw [hshift, hres_split]; ring
  rw [hshift_sub]
  have htri1 := norm_add_le
    ((∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p)) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le
    (∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro x p))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FZ] at hV0_bound ⊢
  linarith

/-- **Master All-`x > 0` Cesàro Chebyshev Explicit Bound**:
`|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 364 * x ^ (3 / 2 : ℝ) + 86456 * x ^ (5 / 4 : ℝ)`
for every `x > 0` under `RiemannZetaZerosOnLine`. -/
theorem abs_cesaroPsi1_sub_half_sq_le_of_pos
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : 0 < x) :
    |cesaroPsi1 x - (1 / 2) * x ^ 2| ≤
      364 * x ^ (3 / 2 : ℝ) + 86456 * x ^ (5 / 4 : ℝ) := by
  have h1 := abs_smoothedPsiAll_cesaro_sub_half_le_of_pos hRH hx
  have heq : cesaroPsi1 x - (1 / 2) * x ^ 2 =
      x * (smoothedPsiAll cesaroKernel x - (1 / 2) * x) := by
    rw [cesaroPsi1_eq_mul_smoothedPsiAll hx]
    ring
  have hx32 : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    calc x * Real.sqrt x = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hx 1 (1 / 2)).symm
      _ = x ^ (3 / 2 : ℝ) := by norm_num
  have hx54 : x * x ^ (1 / 4 : ℝ) = x ^ (5 / 4 : ℝ) := by
    calc x * x ^ (1 / 4 : ℝ) = x ^ (1 : ℝ) * x ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + 1 / 4) := (Real.rpow_add hx 1 (1 / 4)).symm
      _ = x ^ (5 / 4 : ℝ) := by norm_num
  rw [heq, abs_mul, abs_of_pos hx]
  calc x * |smoothedPsiAll cesaroKernel x - (1 / 2) * x|
      ≤ x * (364 * Real.sqrt x + 86456 * x ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hx.le
    _ = 364 * (x * Real.sqrt x) + 86456 * (x * x ^ (1 / 4 : ℝ)) := by ring
    _ = 364 * x ^ (3 / 2 : ℝ) + 86456 * x ^ (5 / 4 : ℝ) := by rw [hx32, hx54]

/-- **Cesàro Chebyshev Explicit Bound on `x ≥ 10 ^ 16`**:
`|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 373 * x ^ (3 / 2 : ℝ)` under `RiemannZetaZerosOnLine`. -/
theorem abs_cesaroPsi1_sub_half_sq_le_ten_pow_16
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : (10 : ℝ) ^ (16 : ℕ) ≤ x) :
    |cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 373 * x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hmain := abs_cesaroPsi1_sub_half_sq_le_of_pos hRH hx_pos
  have h54 : x ^ (5 / 4 : ℝ) ≤ (1 / (10 : ℝ) ^ (4 : ℕ)) * x ^ (3 / 2 : ℝ) := by
    refine rpow_le_of_pow_le_cesaro (n := 4) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
    have hl : (x ^ (5 / 4 : ℝ)) ^ (4 : ℕ) = x ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (4 : ℕ)) * x ^ (3 / 2 : ℝ)) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (16 : ℕ)) * x ^ (6 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have hx5_nn : 0 ≤ x ^ (5 : ℕ) := pow_nonneg hx_pos.le 5
    have h1 : 1 ≤ (1 / (10 : ℝ) ^ (16 : ℕ)) * x := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hx
    calc x ^ (5 : ℕ) = 1 * x ^ (5 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / (10 : ℝ) ^ (16 : ℕ)) * x) * x ^ (5 : ℕ) := mul_le_mul_of_nonneg_right h1 hx5_nn
      _ = (1 / (10 : ℝ) ^ (16 : ℕ)) * x ^ (6 : ℕ) := by ring
  linarith [Real.rpow_nonneg hx_pos.le (3 / 2 : ℝ)]

/-- **Cesàro Chebyshev Explicit Bound on `x ≥ 10 ^ 20` (`RiemannZetaZerosOnLine`)**:
`|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 365 * x ^ (3 / 2 : ℝ)`. -/
theorem abs_cesaroPsi1_sub_half_sq_le
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) :
    |cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 365 * x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hmain := abs_cesaroPsi1_sub_half_sq_le_of_pos hRH hx_pos
  have h54 : x ^ (5 / 4 : ℝ) ≤ (1 / (10 : ℝ) ^ (5 : ℕ)) * x ^ (3 / 2 : ℝ) := by
    refine rpow_le_of_pow_le_cesaro (n := 4) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
    have hl : (x ^ (5 / 4 : ℝ)) ^ (4 : ℕ) = x ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (5 : ℕ)) * x ^ (3 / 2 : ℝ)) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (6 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have hx5_nn : 0 ≤ x ^ (5 : ℕ) := pow_nonneg hx_pos.le 5
    have h1 : 1 ≤ (1 / (10 : ℝ) ^ (20 : ℕ)) * x := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hx
    calc x ^ (5 : ℕ) = 1 * x ^ (5 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / (10 : ℝ) ^ (20 : ℕ)) * x) * x ^ (5 : ℕ) := mul_le_mul_of_nonneg_right h1 hx5_nn
      _ = (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (6 : ℕ) := by ring
  linarith [Real.rpow_nonneg hx_pos.le (3 / 2 : ℝ)]

/-- **Cesàro Chebyshev Explicit Bound on `x ≥ 10 ^ 20` (`UpstreamGRHPremise`)**:
`|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 365 * x ^ (3 / 2 : ℝ)`. -/
theorem abs_cesaroPsi1_sub_half_sq_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) :
    |cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ 365 * x ^ (3 / 2 : ℝ) :=
  abs_cesaroPsi1_sub_half_sq_le (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hx

/-- **Cesàro Principal Smooth Prime Number Theorem (`κ_zeta = 383`, `X₀ = 10 ^ 20`)**. -/
theorem cesaroKernel_principalSmoothPNT :
    CitedPremises.PrincipalSmoothPNTPremise cesaroKernel ((10 : ℝ) ^ (20 : ℕ)) 383 := by
  intro hRH x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 := abs_smoothedPsiAll_cesaro_sub_half_le_of_pos hRH hx_pos
  have hq : x ^ (1 / 4 : ℝ) ≤ (1 / (10 : ℝ) ^ (5 : ℕ)) * Real.sqrt x := by
    refine rpow_le_of_pow_le_cesaro (n := 4) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
    have hl : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (5 : ℕ)) * Real.sqrt x) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (2 : ℕ) := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hl, hr]; nlinarith
  have hdiff := abs_smoothedThetaAll_sub_psi_le cesaroKernel_nonneg cesaroKernel_le_one zero_le_one x
  rw [integral_cesaroKernel]
  have htri : |CitedPremises.smoothedThetaAll cesaroKernel x - (1 / 2) * x| ≤
      |CitedPremises.smoothedThetaAll cesaroKernel x - smoothedPsiAll cesaroKernel x| +
        |smoothedPsiAll cesaroKernel x - (1 / 2) * x| := abs_sub_le _ _ _
  linarith [Real.sqrt_nonneg x]

/-- **Cesàro Primitive Smooth Explicit Formula (`κ₁ = 32`, `κ_prim = 323`, `X₀ = 10 ^ 20`)**. -/
theorem cesaroKernel_primitiveSmoothEF :
    CitedPremises.PrimitiveSmoothExplicitFormulaPremise cesaroKernel ((10 : ℝ) ^ (20 : ℕ)) 32 323 := by
  classical
  intro hPrimLine x hx f _ ψ hprim hψ_ne1 _hf_sqrt
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ f)
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * weightCesaro x s
  have hpsi_bound : ‖smoothedPsiChar cesaroKernel x ψ‖ ≤
      (32 * Real.log (f : ℝ) + 305) * Real.sqrt x := by
    have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
        ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
          DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
                DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
              3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
      fun M hM => exists_good_shift_height_LFunction ψ hψ_ne1 hLine (by exact_mod_cast hM)
    let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
    have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
      dsimp [Tseq]; split_ifs with hM
      · exact (Classical.choose_spec (hgood M hM)).1
      · exact le_rfl
    have hTseq_top : Tendsto Tseq atTop atTop :=
      tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
    have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hTseq_top
    have hFL_int : Integrable (fun y : ℝ => FL ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
      have h1 := integrable_LSeries_weightCesaro (↗ψ * ↗Λ)
        (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ (by norm_num)) hx_pos
      refine h1.congr (Eventually.of_forall fun y => ?_)
      set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
      have hre : 1 < s.re := by simp [s]; norm_num
      have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hre
      rw [← DirichletCharacter.LFunction_eq_LSeries ψ hre,
        ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hre] at hL
      dsimp [FL]; rw [hL, neg_div]
    have htend_V1 : Tendsto (fun M : ℕ =>
        ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖)
        atTop (𝓝 ‖smoothedPsiChar cesaroKernel x ψ‖) := by
      have hv := smoothedPsiChar_cesaro_eq_vertical_integral ψ hx_pos
      have heq_int : ∫ y : ℝ, FL ((3 / 2 : ℂ) + (y : ℂ) * I) =
          ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
            mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
            (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp [FL, weightCesaro]; ring
      have ht := ((intervalIntegral_tendsto_integral hFL_int hTseq_bot hTseq_top).const_mul
        (1 / (2 * (Real.pi : ℂ)))).norm
      rwa [heq_int, ← hv] at ht
    set C_hor : ℝ := 3000 * (Real.log (f : ℝ) + 12) ^ 2
    let errSeq : ℕ → ℝ := fun M =>
      ((5 / 4 : ℝ) * C_hor * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
    have htend_rhs : Tendsto (fun M : ℕ =>
        (32 * Real.log (f : ℝ) + 305) * Real.sqrt x + errSeq M) atTop
        (𝓝 ((32 * Real.log (f : ℝ) + 305) * Real.sqrt x)) := by
      simpa only [errSeq, add_zero] using tendsto_const_nhds.add (tendsto_const_div_nat_zero _)
    refine le_of_tendsto_of_tendsto htend_V1 htend_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with M hM
    have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
        ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
          DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
                DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
              3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
    rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
    set T' : ℝ := Tseq M
    have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
    let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ_ne1 ((n : ℝ) + 1 / 2)
    let Z_strip : ℤ → Finset ℂ := fun n =>
      (Classical.choose (stripSpec n)).filter
        (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
    have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
        ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
        DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := by
      intro n ρ hb hz
      refine Finset.mem_filter.mpr ⟨?_, hb⟩
      exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
        ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩
    have hZ_cnt : ∀ n : ℤ,
        ∑ ρ ∈ Z_strip n, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          6 * (Real.log (f : ℝ) + Real.log (680 * (|(n : ℝ) + 1 / 2| + 2))) :=
      fun n => (Classical.choose_spec (stripSpec n)).2.2.1
    let S_zeros : Finset ℂ :=
      ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
        (fun ρ => 1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
          DirichletCharacter.LFunction ψ ρ = 0)
    have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
        (1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
          DirichletCharacter.LFunction ψ ρ = 0) := by
      intro ρ
      simp only [S_zeros, Finset.mem_filter]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with ⟨hre1, _, him1, him2, hz⟩
      have hre_lt1 : ρ.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ_ne1) (not_lt.mp hge1) hz
      have hhalf : ρ.re = 1 / 2 := hLine ρ (by linarith) hre_lt1 hz
      exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc_cesaro hTM2 him1 him2,
        hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit_zero_cesaro hhalf) hz⟩
    let res : ℂ → ℂ := fun p =>
      -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * weightCesaro x p)
    have hrect_ne0 : ∀ s ∈ (Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ),
        DirichletCharacter.LFunction ψ s ≠ 0 := by
      rintro s ⟨hsR, hsS⟩ h0
      rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
      rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
      rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
      · have hq := (norm_logDeriv_LFunction_quarter_le_of_grh ψ hψ_ne1 hLine s.im).1
        have hs14 : ((1 / 4 : ℂ) + (s.im : ℂ) * I) = s := by
          apply Complex.ext <;> simp [← hxeq1]
        rw [hs14] at hq; exact hq h0
      · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
        · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ_ne1) (by linarith) h0
        · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
          · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
            have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by
              apply Complex.ext <;> simp [← hyeq1]
            rw [hs_bot] at hh; exact hh h0
          · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
            · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
              have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by
                apply Complex.ext <;> simp [hyeq2]
              rw [hs_top] at hh; exact hh h0
            · exact hsS ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, h0⟩)
    have hFL_diff : DifferentiableOn ℂ FL
        ((Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ)) := by
      intro s hs
      have hne0 := hrect_ne0 s hs
      have hs_re : 0 < s.re := by
        have hmem := hs.1
        rw [mem_reProdIm, Set.mem_Icc] at hmem
        linarith [hmem.1.1]
      have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) s :=
        (DirichletCharacter.differentiable_LFunction hψ_ne1).differentiableOn.analyticOnNhd
          isOpen_univ s (Set.mem_univ s)
      exact (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hne0).fun_neg).fun_mul
        (differentiableAt_weightCesaro hx_pos hs_re)).differentiableWithinAt
    have hpoles : ∀ p ∈ S_zeros, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        ∀ᶠ s in 𝓝[≠] p, FL s = res p / (s - p) + g s := by
      intro p hp
      have hp_re : 0 < p.re := by linarith [((hS_iff p).mp hp).1]
      have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 0 < z.re} :=
        (DirichletCharacter.differentiable_LFunction hψ_ne1).differentiableOn.analyticOnNhd hU
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := by
        intro hev
        have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_halfSpace_re_gt 0).isPreconnected hp_re hev
          (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
        have hlow := quarter_le_norm_LFunction_two_add_im ψ 0
        simp only [ofReal_zero, zero_mul, add_zero] at hlow
        rw [hzero2, Pi.zero_apply, norm_zero] at hlow; linarith
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p hp_re) hnot_zero
      exact neg_mul_eq_residue_div_add_analytic hg₀ (analyticAt_weightCesaro hx_pos hp_re)
        (hld.mono fun _ hs => hs.2)
    have hres_eq := residue_rectangle_simple_poles FL (1 / 4) (3 / 2) (-T') T' S_zeros res
      (by norm_num) (by linarith)
      (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
      hFL_diff hpoles
    have hshift := contour_vertical_shift_identity (1 / 4) (3 / 2) (-T') T' FL
      (∑ p ∈ S_zeros, res p) hres_eq
    have hS_info : ∀ p ∈ S_zeros,
        p.re = 1 / 2 ∧ -T' < p.im ∧ p.im < T' ∧ p ∈ Z_strip (Int.floor p.im) := by
      intro p hp
      rcases (hS_iff p).mp hp with ⟨h1, _, him1, him2, hz⟩
      have hlt1 : p.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ_ne1) (not_lt.mp hge1) hz
      have hhalf : p.re = 1 / 2 := hLine p (by linarith) hlt1 hz
      exact ⟨hhalf, him1, him2,
        hZ_strip_mem (Int.floor p.im) p (mem_closedBall_strip_of_crit_zero_cesaro hhalf) hz⟩
    have hR_bound : ‖∑ p ∈ S_zeros, res p‖ ≤ (31 * Real.log (f : ℝ) + 304) * Real.sqrt x := by
      calc ‖∑ p ∈ S_zeros, res p‖
          ≤ ∑ p ∈ S_zeros, ‖res p‖ := norm_sum_le _ _
        _ = (∑ p ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℝ) *
              ‖mellinCesaro p‖) * Real.sqrt x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            dsimp [res]
            rw [norm_neg, norm_mul, Complex.norm_natCast, norm_weightCesaro hx_pos,
              (hS_info p hp).1, ← Real.sqrt_eq_rpow]
            ring
        _ ≤ (31 * Real.log (f : ℝ) + 304) * Real.sqrt x :=
            mul_le_mul_of_nonneg_right
              (cesaro_zero_sum_bound_LFunction ψ hM hTM2 Z_strip hZ_cnt S_zeros hS_info) hsqrt_nn
    have hV0_bound := left_edge_bound_LFunction_cesaro ψ hψ_ne1 hLine hx hT'_ge2
    have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
      have hL_le : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤
          (Real.log (f : ℝ) + 12) * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h680 : Real.log 680 ≤ 8 := log_le_nat_of_pow_exp (by norm_num) (by norm_num)
        have hM3_le : (M : ℝ) + 3 ≤ 16 * (M : ℝ) := by linarith
        have hrp : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              have h16_pow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
              rw [h16_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [h2]
          exact (Real.rpow_le_rpow (by positivity) hM3_le (by norm_num)).trans_eq h16
        have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
          simpa using Real.rpow_le_rpow zero_le_one hM1 (by norm_num)
        have hl1 : Real.log (680 * ((M : ℝ) + 3)) =
            Real.log 680 + Real.log ((M : ℝ) + 3) :=
          Real.log_mul (by norm_num) (by positivity)
        have hl2 := log_le_four_rpow_quarter_sub_four (show 0 < (M : ℝ) + 3 by positivity)
        have hlogf_mul : Real.log (f : ℝ) ≤ Real.log (f : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) :=
          le_mul_of_one_le_right hlogf_nn hMq1
        linarith
      have hsq_le : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤
          (Real.log (f : ℝ) + 12) ^ 2 * (M : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) :=
          add_nonneg hlogf_nn (Real.log_nonneg (by linarith))
        have hsq1 := pow_le_pow_left₀ hlog_nn hL_le 2
        have hsq2 : ((Real.log (f : ℝ) + 12) * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
            (Real.log (f : ℝ) + 12) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
          norm_num
        have hhalf_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        have hc_nn : 0 ≤ (Real.log (f : ℝ) + 12) ^ 2 := sq_nonneg _
        calc (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
            ≤ (Real.log (f : ℝ) + 12) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := hsq1.trans_eq hsq2
          _ ≤ (Real.log (f : ℝ) + 12) ^ 2 * (M : ℝ) :=
              mul_le_mul_of_nonneg_left hhalf_le hc_nn
      dsimp [FL, errSeq, C_hor]
      refine horiz_diff_bound_cesaro
        (fun s => deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
        (3000 * (Real.log (f : ℝ) + 12) ^ 2) hx_pos hM hTM1 (by positivity) fun xr yr hx1' hx2' hyr => ?_
      exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans
        (by calc 3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
              ≤ 3000 * ((Real.log (f : ℝ) + 12) ^ 2 * (M : ℝ)) :=
                mul_le_mul_of_nonneg_left hsq_le (by norm_num)
            _ = (3000 * (Real.log (f : ℝ) + 12) ^ 2) * (M : ℝ) := by ring)
    have h14_cast : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
    have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
    rw [h14_cast, h32_cast] at hshift
    rw [hshift]
    have htri1 := norm_add_le
      ((∑ p ∈ S_zeros, res p) +
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I))
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I))))
    have htri2 := norm_add_le (∑ p ∈ S_zeros, res p)
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I))
    dsimp [FL] at hV0_bound ⊢
    linarith
  have hdiff := norm_smoothedThetaChar_sub_psi_le cesaroKernel_nonneg cesaroKernel_le_one zero_le_one x ψ
  have htri := norm_add_le (smoothedPsiChar cesaroKernel x ψ)
    (CitedPremises.smoothedThetaChar cesaroKernel x ψ - smoothedPsiChar cesaroKernel x ψ)
  rw [add_sub_cancel] at htri
  linarith

/-- **Cesàro Smooth Explicit Formula in Arithmetic Progressions (`κ₁ = 32`, `κ₀ = 708`, `X₀ = 10 ^ 20`)**. -/
theorem cesaroKernel_smoothExplicitFormula :
    CitedPremises.SmoothExplicitFormulaLiteraturePremise cesaroKernel ((10 : ℝ) ^ (20 : ℕ)) 32 708 := by
  have h := CitedPremises.smoothExplicitFormula_of_primitiveBounds
    (Φ := cesaroKernel) (X₀ := (10 : ℝ) ^ (20 : ℕ)) (Φ_max := 1) (κ₁ := 32)
    (κ_zeta := 383) (κ_prim := 323)
    (by norm_num) cesaroKernel_nonneg cesaroKernel_le_one zero_le_one
    (by norm_num) (by norm_num) (by norm_num)
    cesaroKernel_principalSmoothPNT cesaroKernel_primitiveSmoothEF
  simpa only [show (383 : ℝ) + 323 + 2 * 1 = 708 by norm_num] using h

/-! ### Part 7: Monotone Difference-Quotient Unsmoothing to `Chebyshev.psi` & `Chebyshev.theta` -/

private lemma chebyshev_psi_eq_sum_Icc (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 (Nat.floor x), Λ n := by
  unfold Chebyshev.psi
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  lia

/-- **Monotone Finite-Sum Difference-Quotient Sandwich for `Chebyshev.psi`**:
for all `0 ≤ h ≤ x`, `cesaroPsi1 x - cesaroPsi1 (x - h) ≤ h * Chebyshev.psi x ≤ cesaroPsi1 (x + h) - cesaroPsi1 x`. -/
theorem cesaroPsi1_diff_bounds {x h : ℝ} (hh : 0 ≤ h) (hhx : h ≤ x) :
    cesaroPsi1 x - cesaroPsi1 (x - h) ≤ h * Chebyshev.psi x ∧
      h * Chebyshev.psi x ≤ cesaroPsi1 (x + h) - cesaroPsi1 x := by
  have hx0 : 0 ≤ x := le_trans hh hhx
  rw [chebyshev_psi_eq_sum_Icc]
  let A := Finset.Icc 1 (Nat.floor x)
  let B := Finset.Icc 1 (Nat.floor (x + h))
  let C := Finset.Icc 1 (Nat.floor (x - h))
  have hAB : A ⊆ B := Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  have hCA : C ⊆ A := Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  constructor
  · have hunion : C ∪ (A \ C) = A := Finset.union_sdiff_of_subset hCA
    have hsplit_x : cesaroPsi1 x =
        (∑ n ∈ C, (Λ n) * (x - (n : ℝ))) + ∑ n ∈ A \ C, (Λ n) * (x - (n : ℝ)) := by
      unfold cesaroPsi1
      change ∑ n ∈ A, (Λ n) * (x - (n : ℝ)) = _
      conv_lhs => rw [← hunion]
      exact Finset.sum_union Finset.disjoint_sdiff
    have hdiff_C : (∑ n ∈ C, (Λ n) * (x - (n : ℝ))) - cesaroPsi1 (x - h) =
        ∑ n ∈ C, (Λ n) * h := by
      unfold cesaroPsi1
      change (∑ n ∈ C, (Λ n) * (x - (n : ℝ))) - (∑ n ∈ C, (Λ n) * ((x - h) - (n : ℝ))) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hsdiff_le : ∑ n ∈ A \ C, (Λ n) * (x - (n : ℝ)) ≤ ∑ n ∈ A \ C, (Λ n) * h := by
      refine Finset.sum_le_sum fun n hn => ?_
      rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnC⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnA).1
      have hgt : Nat.floor (x - h) < n := by
        by_contra hle
        exact hnC (Finset.mem_Icc.mpr ⟨hn1, le_of_not_gt hle⟩)
      have hlt_real : x - h < (n : ℝ) := Nat.lt_of_floor_lt hgt
      exact mul_le_mul_of_nonneg_left (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    have hsum_h : (∑ n ∈ C, (Λ n) * h) + (∑ n ∈ A \ C, (Λ n) * h) = h * ∑ n ∈ A, Λ n := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, hunion, ← Finset.sum_mul, mul_comm]
    linarith
  · have hB_nn : ∀ n ∈ B, 0 ≤ (Λ n) * ((x + h) - (n : ℝ)) := by
      intro n hn
      have hn_le : (n : ℝ) ≤ x + h :=
        (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (Nat.floor (x + h) : ℝ)).trans
          (Nat.floor_le (by linarith))
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
    have hsub_le : ∑ n ∈ A, (Λ n) * ((x + h) - (n : ℝ)) ≤ cesaroPsi1 (x + h) :=
      Finset.sum_le_sum_of_subset_of_nonneg hAB fun n hn _ => hB_nn n hn
    have hdiff_A : (∑ n ∈ A, (Λ n) * ((x + h) - (n : ℝ))) - cesaroPsi1 x = h * ∑ n ∈ A, Λ n := by
      unfold cesaroPsi1
      change (∑ n ∈ A, (Λ n) * ((x + h) - (n : ℝ))) - (∑ n ∈ A, (Λ n) * (x - (n : ℝ))) = _
      have hcongr : ∑ n ∈ A, ((Λ n) * ((x + h) - (n : ℝ)) - (Λ n) * (x - (n : ℝ))) =
          ∑ n ∈ A, (Λ n) * h := Finset.sum_congr rfl fun n _ => by ring
      rw [← Finset.sum_sub_distrib, hcongr, ← Finset.sum_mul, mul_comm]
    linarith

/-- **Sharp Power-Saving Chebyshev `ψ(x)` Bound (`RiemannZetaZerosOnLine`)**:
`|Chebyshev.psi x - x| ≤ 39 * x ^ (3 / 4 : ℝ)` for all `x ≥ 10 ^ 20`. -/
theorem abs_chebyshev_psi_sub_le
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) :
    |Chebyshev.psi x - x| ≤ 39 * x ^ (3 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set r : ℝ := x ^ (3 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx_pos _
  set h : ℝ := 39 * r
  have hh_pos : 0 < h := by positivity
  have hr_le : r ≤ (1 / (10 : ℝ) ^ (5 : ℕ)) * x := by
    refine rpow_le_of_pow_le_cesaro (n := 4) hr_pos.le (by positivity) (by norm_num) ?_
    have hl : r ^ (4 : ℕ) = x ^ (3 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr4 : ((1 / (10 : ℝ) ^ (5 : ℕ)) * x) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (4 : ℕ) := by rw [mul_pow]; norm_num
    rw [hl, hr4]
    have hx3_nn : 0 ≤ x ^ (3 : ℕ) := pow_nonneg hx_pos.le 3
    have h1 : 1 ≤ (1 / (10 : ℝ) ^ (20 : ℕ)) * x := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hx
    calc x ^ (3 : ℕ) = 1 * x ^ (3 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / (10 : ℝ) ^ (20 : ℕ)) * x) * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h1 hx3_nn
      _ = (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (4 : ℕ) := by ring
  have hh_le_x_thousand : h ≤ (1 / 1000) * x := by dsimp [h]; linarith
  have hhx : h ≤ x := by linarith
  have hxm_ge16 : (10 : ℝ) ^ (16 : ℕ) ≤ x - h := by linarith
  have hxp_ge16 : (10 : ℝ) ^ (16 : ℕ) ≤ x + h := by linarith
  have hx_ge16 : (10 : ℝ) ^ (16 : ℕ) ≤ x := by linarith
  rcases cesaroPsi1_diff_bounds hh_pos.le hhx with ⟨hd_lo, hd_hi⟩
  have hb_x := abs_le.mp (abs_cesaroPsi1_sub_half_sq_le_ten_pow_16 hRH hx_ge16)
  have hb_xm := abs_le.mp (abs_cesaroPsi1_sub_half_sq_le_ten_pow_16 hRH hxm_ge16)
  have hb_xp := abs_le.mp (abs_cesaroPsi1_sub_half_sq_le_ten_pow_16 hRH hxp_ge16)
  have hr_sq : r * r = x ^ (3 / 2 : ℝ) := by
    dsimp [r]; rw [← Real.rpow_add hx_pos]; congr 1; norm_num
  have hxm_32 : (x - h) ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hxp_32 : (x + h) ^ (3 / 2 : ℝ) ≤ (1002 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) := by
    have hc : ((1001 / 1000 : ℝ)) ^ (3 / 2 : ℝ) ≤ 1002 / 1000 := by
      refine rpow_le_of_pow_le_cesaro (n := 2) (by positivity) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (x + h) ^ (3 / 2 : ℝ)
        ≤ ((1001 / 1000 : ℝ) * x) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = ((1001 / 1000 : ℝ)) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ (1002 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _)
  have hub_mul : h * (Chebyshev.psi x - x) ≤ h * (39 * r) := by
    have h1 : h * Chebyshev.psi x ≤
        ((1 / 2) * (x + h) ^ 2 + 373 * (x + h) ^ (3 / 2 : ℝ)) -
          ((1 / 2) * x ^ 2 - 373 * x ^ (3 / 2 : ℝ)) := by linarith [hb_xp.2, hb_x.1]
    have h2 : ((1 / 2) * (x + h) ^ 2 + 373 * (x + h) ^ (3 / 2 : ℝ)) -
        ((1 / 2) * x ^ 2 - 373 * x ^ (3 / 2 : ℝ)) ≤
        h * x + (1 / 2) * h ^ 2 + 373 * ((2002 / 1000 : ℝ) * (r * r)) := by
      rw [← hr_sq] at hxp_32 ⊢
      linarith
    dsimp [h] at h1 h2 ⊢
    nlinarith
  have hlb_mul : h * (-39 * r) ≤ h * (Chebyshev.psi x - x) := by
    have h1 : ((1 / 2) * x ^ 2 - 373 * x ^ (3 / 2 : ℝ)) -
        ((1 / 2) * (x - h) ^ 2 + 373 * (x - h) ^ (3 / 2 : ℝ)) ≤
        h * Chebyshev.psi x := by linarith [hb_x.1, hb_xm.2]
    have h2 : h * x - (1 / 2) * h ^ 2 - 746 * (r * r) ≤
        ((1 / 2) * x ^ 2 - 373 * x ^ (3 / 2 : ℝ)) -
          ((1 / 2) * (x - h) ^ 2 + 373 * (x - h) ^ (3 / 2 : ℝ)) := by
      rw [← hr_sq] at hxm_32 ⊢
      linarith
    dsimp [h] at h1 h2 ⊢
    nlinarith
  rw [abs_le]
  exact ⟨by simpa [neg_mul] using le_of_mul_le_mul_left hlb_mul hh_pos,
    le_of_mul_le_mul_left hub_mul hh_pos⟩

/-- **Sharp Power-Saving Chebyshev `ψ(x)` Bound (`UpstreamGRHPremise`)**:
`|Chebyshev.psi x - x| ≤ 39 * x ^ (3 / 4 : ℝ)` for all `x ≥ 10 ^ 20`. -/
theorem abs_chebyshev_psi_sub_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) :
    |Chebyshev.psi x - x| ≤ 39 * x ^ (3 / 4 : ℝ) :=
  abs_chebyshev_psi_sub_le (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hx

/-- **Sharp Power-Saving Chebyshev `ϑ(x)` Bound (`RiemannZetaZerosOnLine`)**:
`|Chebyshev.theta x - x| ≤ 40 * x ^ (3 / 4 : ℝ)` for all `x ≥ 10 ^ 20`. -/
theorem abs_chebyshev_theta_sub_le
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) :
    |Chebyshev.theta x - x| ≤ 40 * x ^ (3 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have htheta_eq : CitedPremises.smoothedThetaAll (fun _ => (1 : ℝ)) x = Chebyshev.theta x := by
    unfold CitedPremises.smoothedThetaAll Chebyshev.theta
    have hfilt : (Finset.range (Nat.floor x + 1)).filter Nat.Prime =
        (Finset.Ioc 0 (Nat.floor x)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun ⟨hlt, hpr⟩ => ⟨⟨hpr.pos, Nat.lt_succ_iff.mp hlt⟩, hpr⟩,
        fun ⟨⟨_, hle⟩, hpr⟩ => ⟨Nat.lt_succ_iff.mpr hle, hpr⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun _ _ => mul_one _
  have hpsi_eq : smoothedPsiAll (fun _ => (1 : ℝ)) x = Chebyshev.psi x := by
    rw [chebyshev_psi_eq_sum_Icc]
    unfold smoothedPsiAll
    exact Finset.sum_congr rfl fun _ _ => mul_one _
  have hdiff := abs_smoothedThetaAll_sub_psi_le (Φ := fun _ => (1 : ℝ)) (Φ_max := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) zero_le_one x
  rw [htheta_eq, hpsi_eq, mul_one] at hdiff
  have hsqrt_le : Real.sqrt x ≤ (1 / (10 : ℝ) ^ (5 : ℕ)) * x ^ (3 / 4 : ℝ) := by
    refine rpow_le_of_pow_le_cesaro (n := 4) (Real.sqrt_nonneg x) (by positivity) (by norm_num) ?_
    have hl : (Real.sqrt x) ^ (4 : ℕ) = x ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (5 : ℕ)) * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have hx2_nn : 0 ≤ x ^ (2 : ℕ) := sq_nonneg x
    have h1 : 1 ≤ (1 / (10 : ℝ) ^ (20 : ℕ)) * x := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hx
    calc x ^ (2 : ℕ) = 1 * x ^ (2 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / (10 : ℝ) ^ (20 : ℕ)) * x) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 hx2_nn
      _ = (1 / (10 : ℝ) ^ (20 : ℕ)) * x ^ (3 : ℕ) := by ring
  have hpsi_bd := abs_chebyshev_psi_sub_le hRH hx
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
  linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]

/-- **Sharp Power-Saving Chebyshev `ϑ(x)` Bound (`UpstreamGRHPremise`)**:
`|Chebyshev.theta x - x| ≤ 40 * x ^ (3 / 4 : ℝ)` for all `x ≥ 10 ^ 20`. -/
theorem abs_chebyshev_theta_sub_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) :
    |Chebyshev.theta x - x| ≤ 40 * x ^ (3 / 4 : ℝ) :=
  abs_chebyshev_theta_sub_le (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hx

end
end GoldbachBelowTwo.K2.SmoothExplicitFormula
