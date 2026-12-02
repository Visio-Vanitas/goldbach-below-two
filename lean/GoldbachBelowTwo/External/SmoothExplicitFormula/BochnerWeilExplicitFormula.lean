import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import GoldbachBelowTwo.External.SmoothExplicitFormula.BochnerKernel
import GoldbachBelowTwo.External.SmoothExplicitFormula.MellinDirichletIdentity
import GoldbachBelowTwo.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import GoldbachBelowTwo.External.SmoothExplicitFormula.RightHalfPlaneLandau

/-!
# Bochner–Weil Smooth Explicit Formula in Lean `v4.36.0` (`1 + 2`)

Eliminates `CitedPremises.SmoothExplicitFormulaLiteraturePremise` with sharp Bochner-positive
constants (`X₀ = 10 ^ 40`, `κ₁ = 3 / 2`, `κ₀ = 95`) for `bochnerKernel` (`δ = 1 / 50`,
`∫_0^1 Φ = 1`, `Φ_max = 47 / 10 ≤ 100 / 17`), proved 100% from `UpstreamGRHPremise` in Lean
`v4.36.0` (zero `sorry`, zero custom `axiom`, zero `native_decide`):

1. **Gauss Digamma Series & Archimedean Gamma Log-Derivative Bounds**:
   - Proves `Complex.digamma z = -γ + ∑' k : ℕ, ((k + 1)⁻¹ - (z + k)⁻¹)` on `{z : ℂ | 0 < z.re}`
     via Weierstrass locally uniform holomorphicity, Bohr–Mollerup convexity on `(1, 2)`, and the
     identity principle;
   - Deduces `‖Complex.digamma z‖ ≤ 5 / 3 + ‖z - 1‖` on `1 / 2 ≤ z.re` and
     `‖logDeriv (gammaFactor ψ) (3/2 ± y*I)‖ ≤ 7 / 4 + |y| / 4`.
2. **Critical-Line Zero-Sum Positivity Bounds (`[-1/2, 3/2]` Completed-`L` / `ξ` Shift)**:
   - Shifts `-(Λ_ψ'/Λ_ψ)(s) * mellinBochnerAux s` across `[-1/2, 3/2] × [-T_M, T_M]`, using
     functional-equation symmetry, `(1/(2π)) ∫ mellinBochnerAux(3/2 + y*I) dy = bochnerAuxKernel 1 ≤ 3/2`,
     and critical-line positivity `‖mellinBochner ρ‖ = (mellinBochnerAux ρ).re ≥ 0` to bound ANY
     finite critical-line zero sum by `(3 / 2) * log f + 69` (and `≤ 85` for `riemannZeta` via
     the pole-free entire function `xi s = s * (s - 1) * completedRiemannZeta₀ s + 1`).
3. **Asymptotic Contour & Composite-Modulus Assembly (`X₀ = 10 ^ 40`)**:
   - `bochnerKernel_primitiveSmoothEF : PrimitiveSmoothExplicitFormulaPremise bochnerKernel (10 ^ 40) (3 / 2) 78`
   - `bochnerKernel_principalSmoothPNT : PrincipalSmoothPNTPremise bochnerKernel (10 ^ 40) 94`
   - `bochnerKernel_smoothExplicitFormula : SmoothExplicitFormulaLiteraturePremise bochnerKernel (10 ^ 40) (3 / 2) 95`
-/

namespace GoldbachBelowTwo.K2.SmoothExplicitFormula

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open scoped BigOperators LSeries.notation

noncomputable section

/-! ### Part 1: Elementary Logarithmic & Telescoping Helpers -/

private lemma log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  linarith [Real.log_two_lt_d9]

private lemma log_four_le_seven_fifths : Real.log 4 ≤ 7 / 5 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  norm_num
  linarith [log_two_le_seven_tenths]

private lemma log_four_ge_69_50 : (69 / 50 : ℝ) ≤ Real.log 4 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  have h2 := Real.log_two_gt_d9
  norm_num at h2 ⊢
  linarith

private lemma log_three_le_11_10 : Real.log 3 ≤ 11 / 10 := by
  have he1 : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (3 : ℝ) ^ (10 : ℕ) ≤ Real.exp 11 := by
    have h1 : (3 : ℝ) ^ (10 : ℕ) ≤ (2718281 / 1000000 : ℝ) ^ (11 : ℕ) := by norm_num
    have h2 : (2718281 / 1000000 : ℝ) ^ (11 : ℕ) ≤ (Real.exp 1) ^ (11 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he1 11
    have h3 : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

private lemma log_pi_div_two_le : Real.log Real.pi / 2 ≤ 3 / 4 := by
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos hpi
  linarith [log_four_le_seven_fifths]

private lemma nonneg_of_hasDerivAt_nonneg (F f : ℝ → ℝ) (h0 : F 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt F (f t) t) (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := by
  have hmono : MonotoneOn F (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => hf t (interior_subset ht))
  simpa [h0] using hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx

private lemma pi_gt_3141_div_1000 : (3141 / 1000 : ℝ) < Real.pi := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => t - Real.sin t) (fun t => 1 - Real.cos t)
      (by simp) (fun t => (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t))
      (fun t _ => sub_nonneg.mpr (Real.cos_le_one t)) hx
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => Real.cos t - (1 - t ^ 2 / 2)) (fun t => t - Real.sin t)
      (by norm_num)
      (fun t => ((Real.hasDerivAt_cos t).fun_sub
        ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
      h1 hx
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => Real.sin t - (t - t ^ 3 / 6))
      (fun t => Real.cos t - (1 - t ^ 2 / 2)) (by norm_num)
      (fun t => ((Real.hasDerivAt_sin t).fun_sub
        ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      h2 hx
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t => Real.sin t - (t - t ^ 3 / 6)) (by norm_num)
      (fun t => ((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      h3 hx
  have h5 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx => by
    have h := nonneg_of_hasDerivAt_nonneg
      (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by norm_num)
      (fun t => ((((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv (by ring))
      h4 hx
    linarith
  have hsin_mono : MonotoneOn Real.sin (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      Real.continuous_sin.continuousOn
      (fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        have hc := h2 t ht'.1
        nlinarith [ht'.1, ht'.2])
  by_contra hle
  push Not at hle
  have hle6 : Real.pi / 6 ≤ 1047 / 2000 := by linarith
  have hmono_val := hsin_mono ⟨by positivity, by linarith [Real.pi_le_four]⟩
    ⟨by norm_num, by norm_num⟩ hle6
  rw [Real.sin_pi_div_six] at hmono_val
  have hub := h5 (1047 / 2000) (by norm_num)
  norm_num at hub
  linarith

private lemma one_div_pi_le : 1 / Real.pi ≤ 1000 / 3141 := by
  have hpi := pi_gt_3141_div_1000
  rw [div_le_iff₀ Real.pi_pos]
  linarith

private lemma one_div_two_pi_le : 1 / (2 * Real.pi) ≤ 1000 / 6282 := by
  have hpi := pi_gt_3141_div_1000
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma log_680_height_le' (t : ℝ) :
    Real.log (680 * (|t| + 2)) ≤ |t| + 11 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (680 : ℝ) ≤ Real.exp 10 := by
    have hpow : (680 : ℝ) ≤ (Real.exp 1) ^ (10 : ℕ) :=
      le_trans (by norm_num : (680 : ℝ) ≤ 2 ^ 10) (pow_le_pow_left₀ (by norm_num) h2 10)
    rwa [← Real.exp_nat_mul, show (10 : ℕ) * (1 : ℝ) = 10 by norm_num] at hpow
  have h680 : Real.log 680 ≤ 10 := (Real.log_le_iff_le_exp (by norm_num)).mpr hp
  rw [Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (|t| + 2) ≤ |t| + 1 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < |t| + 2 by positivity)]
  linarith

private lemma log_1440_height_sq_le' (t : ℝ) :
    Real.log (1440 * (|t| + 2) ^ 2) ≤ 2 * |t| + 13 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (1440 : ℝ) ≤ Real.exp 11 := by
    have hpow : (1440 : ℝ) ≤ (Real.exp 1) ^ (11 : ℕ) :=
      le_trans (by norm_num : (1440 : ℝ) ≤ 2 ^ 11) (pow_le_pow_left₀ (by norm_num) h2 11)
    rwa [← Real.exp_nat_mul, show (11 : ℕ) * (1 : ℝ) = 11 by norm_num] at hpow
  have h1440 : Real.log 1440 ≤ 11 := (Real.log_le_iff_le_exp (by norm_num)).mpr hp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h1 : Real.log (|t| + 2) ≤ |t| + 1 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < |t| + 2 by positivity)]
  norm_num
  linarith

private lemma summable_inv_mul_succ :
    Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun j => ?_) ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
  have h1 : ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact one_div_le_one_div_of_le (by positivity) h1

private lemma tsum_inv_mul_succ_le_one :
    (∑' j : ℕ, (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)))) ≤ 1 := by
  have hterm : ∀ j : ℕ,
      1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) =
        1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) := by
    intro j
    have h1 : (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have h2 : (((j + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [h1, h2]
    push_cast; ring
  refine summable_inv_mul_succ.tsum_le_of_sum_range_le fun N => ?_
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ)) N]
  have hnn : 0 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  norm_num at hnn ⊢
  linarith

/-! ### Part 2: Gauss Digamma Series & Archimedean Gamma Log-Derivative Bounds -/

private def gaussTerm (k : ℕ) (z : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹

private def gaussDigamma (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, gaussTerm k z

private lemma gaussTerm_eq_div {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    gaussTerm k z = (z - 1) / (((k + 1 : ℕ) : ℂ) * (z + (k : ℂ))) := by
  unfold gaussTerm
  have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hzk : z + (k : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [hk1, hzk]
  push_cast; ring

private lemma norm_gaussTerm_le_of_pos_re {z : ℂ} (hz : 0 < z.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖gaussTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := by
  rw [gaussTerm_eq_div hz, norm_div, norm_mul, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
  have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (k : ℝ) ≤ ‖z + (k : ℂ)‖ := by
    calc (k : ℝ) ≤ z.re + (k : ℝ) := by linarith
      _ = (z + (k : ℂ)).re := by simp
      _ ≤ ‖z + (k : ℂ)‖ := Complex.re_le_norm _
  have hprod : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
    calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := sq _
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := mul_le_mul h1 h2 hk_pos.le (by positivity)
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hk_pos 2) hprod

private lemma summable_gaussTerm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => gaussTerm k z) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => ‖z - 1‖ * ((k : ℝ) ^ 2)⁻¹)
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simpa [div_eq_mul_inv] using norm_gaussTerm_le_of_pos_re hz hk

private lemma differentiableOn_gaussDigamma :
    DifferentiableOn ℂ gaussDigamma {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsum_unif : SummableLocallyUniformlyOn gaussTerm {z : ℂ | 0 < z.re} := by
    refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hopen fun K hK hKc => ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let C : ℝ := |R| + 1
    refine ⟨fun k : ℕ => C * ((k : ℝ) ^ 2)⁻¹,
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C, ?_⟩
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk z hzK
    have hz_re : 0 < z.re := hK hzK
    have hz_norm : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hzK
    have hz1 : ‖z - 1‖ ≤ C := by
      have htri := norm_sub_le z (1 : ℂ)
      rw [norm_one] at htri
      dsimp [C]
      linarith [le_abs_self R]
    calc ‖gaussTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := norm_gaussTerm_le_of_pos_re hz_re hk
      _ ≤ C / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hz1 (sq_nonneg _)
      _ = C * ((k : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hd_tsum : DifferentiableOn ℂ (fun z => ∑' k : ℕ, gaussTerm k z) {z : ℂ | 0 < z.re} := by
    refine hsum_unif.differentiableOn hopen fun k z hz => ?_
    have hz' : 0 < z.re := hz
    have hzk : z + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold gaussTerm
    exact (differentiableAt_const _).sub ((differentiableAt_id.add_const _).inv hzk)
  exact (differentiableOn_const _).add hd_tsum

private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma differentiableOn_digamma_rightHalf :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    fun z hz => (Complex.differentiableAt_Gamma z (not_neg_nat_of_re_pos hz)).differentiableWithinAt
  have hanG : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hdG.analyticOnNhd hopen
  intro z hz
  rw [Complex.digamma_def]
  have ha := hanG z hz
  have hd : DifferentiableAt ℂ (fun w => deriv Complex.Gamma w / Complex.Gamma w) z :=
    ha.deriv.differentiableAt.fun_div ha.differentiableAt
      (Complex.Gamma_ne_zero (not_neg_nat_of_re_pos hz))
  exact hd.differentiableWithinAt

private lemma digamma_ofReal_eq_deriv_log_Gamma {t : ℝ} (ht : 0 < t) :
    Complex.digamma (t : ℂ) = ((deriv (Real.log ∘ Real.Gamma) t : ℝ) : ℂ) := by
  have ht_re : 0 < (t : ℂ).re := by simp [ht]
  have hdC : DifferentiableAt ℂ Complex.Gamma (t : ℂ) :=
    Complex.differentiableAt_Gamma (t : ℂ) (not_neg_nat_of_re_pos ht_re)
  have hdR : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcompC : HasDerivAt (fun x : ℝ => Complex.Gamma (x : ℂ)) (deriv Complex.Gamma (t : ℂ)) t :=
    hdC.hasDerivAt.comp_ofReal
  have hcompR : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) ((deriv Real.Gamma t : ℝ) : ℂ) t :=
    hdR.hasDerivAt.ofReal_comp
  have hfun : (fun x : ℝ => Complex.Gamma (x : ℂ)) = fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  have hder_eq : deriv Complex.Gamma (t : ℂ) = ((deriv Real.Gamma t : ℝ) : ℂ) :=
    hcompC.unique (hfun ▸ hcompR)
  have hlog_der : deriv (Real.log ∘ Real.Gamma) t = deriv Real.Gamma t / Real.Gamma t := by
    rw [Function.comp_def, deriv.log hdR (Real.Gamma_pos_of_pos ht).ne']
  rw [Complex.digamma_def, logDeriv_apply, hder_eq, Complex.Gamma_ofReal, hlog_der,
    Complex.ofReal_div]

private lemma digamma_eq_gaussDigamma_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2) :
    Complex.digamma (x : ℂ) = gaussDigamma (x : ℂ) := by
  rcases hx with ⟨hx1, hx2⟩
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  have hx_re : 0 < (x : ℂ).re := by simp [hx_pos]
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec : ∀ t : ℝ, 0 < t → f (t + 1) = f t + Real.log t := fun t ht => by
    simp only [f, Function.comp_apply, Real.Gamma_add_one ht.ne',
      Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
  have hder : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t := fun t ht =>
    (Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])).log
      (Real.Gamma_pos_of_pos ht).ne'
  have hder_rec : ∀ t : ℝ, 0 < t → deriv f (t + 1) = deriv f t + 1 / t := fun t ht => by
    rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
      ← deriv_add (hder t ht) (Real.differentiableAt_log ht.ne')]
    apply EventuallyEq.deriv_eq
    filter_upwards [eventually_gt_nhds ht] with u hu using h_rec u hu
  have hmono : ∀ a b : ℝ, 0 < a → a < b → deriv f a ≤ deriv f b := by
    intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    exact (hc.deriv_le_slope ha hb hab (hder a ha)).trans
      (hc.slope_le_deriv ha hb hab (hder b hb))
  have hpartial : ∀ n : ℕ,
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ)) -
          Complex.digamma (x : ℂ) =
        ((deriv f ((n : ℝ) + 1) - deriv f (x + (n : ℝ)) : ℝ) : ℂ) := by
    intro n
    have h1 := Complex.digamma_apply_add_nat (not_neg_nat_of_re_pos hx_re) n
    have h2 := Complex.digamma_nat_add_one n
    have hharm : ((harmonic n : ℚ) : ℂ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
      unfold harmonic
      push_cast; rfl
    rw [hharm] at h2
    have hsum_split : ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ) =
        (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹) -
          ∑ k ∈ Finset.range n, ((x : ℂ) + (k : ℂ))⁻¹ := by
      unfold gaussTerm
      exact Finset.sum_sub_distrib _ _
    have hn1_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hxn_eq : ((x : ℂ) + (n : ℂ)) = ((x + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hd_n1 := digamma_ofReal_eq_deriv_log_Gamma (show 0 < (n : ℝ) + 1 by positivity)
    have hd_xn := digamma_ofReal_eq_deriv_log_Gamma (show 0 < x + (n : ℝ) by positivity)
    rw [← hn1_eq] at hd_n1
    rw [← hxn_eq] at hd_xn
    rw [hsum_split, Complex.ofReal_sub, ← hd_n1, ← hd_xn]
    linear_combination h1 - h2
  have htend_diff : Tendsto (fun n : ℕ =>
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ)) -
        Complex.digamma (x : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [hpartial n, Complex.norm_real, Real.norm_eq_abs]
    have hlo : deriv f ((n : ℝ) + 1) ≤ deriv f (x + (n : ℝ)) :=
      hmono ((n : ℝ) + 1) (x + (n : ℝ)) (by positivity) (by linarith)
    have hhi : deriv f (x + (n : ℝ)) ≤ deriv f (((n : ℝ) + 1) + 1) :=
      hmono (x + (n : ℝ)) (((n : ℝ) + 1) + 1) (by positivity) (by linarith)
    rw [hder_rec ((n : ℝ) + 1) (by positivity)] at hhi
    rw [abs_le]; constructor <;> linarith
  have htend_lhs : Tendsto (fun n : ℕ =>
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTerm k (x : ℂ)) -
        Complex.digamma (x : ℂ)) atTop (𝓝 (gaussDigamma (x : ℂ) - Complex.digamma (x : ℂ))) :=
    ((tendsto_const_nhds.add (summable_gaussTerm hx_re).hasSum.tendsto_sum_nat).sub
      tendsto_const_nhds)
  have hsub0 := tendsto_nhds_unique htend_lhs htend_diff
  exact (sub_eq_zero.mp hsub0).symm

/-- **Gauss's Series Formula for `Complex.digamma`** on the open right half-plane `0 < Re(z)`. -/
theorem digamma_eq_gaussDigamma {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = gaussDigamma z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have han1 : AnalyticOnNhd ℂ Complex.digamma U :=
    differentiableOn_digamma_rightHalf.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ gaussDigamma U :=
    differentiableOn_gaussDigamma.analyticOnNhd hopen
  have hz0 : (3 / 2 : ℂ) ∈ U := by change (0 : ℝ) < (3 / 2 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (3 / 2 : ℂ), Complex.digamma w = gaussDigamma w := by
    let seq : ℕ → ℂ := fun m => ((3 / 2 + 1 / ((m + 3 : ℕ) : ℝ) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (3 / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have hr : Tendsto (fun m : ℕ => (3 / 2 : ℝ) + 1 / ((m + 3 : ℕ) : ℝ)) atTop (𝓝 (3 / 2 : ℝ)) := by
          have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
          simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_ofNat] using
            tendsto_const_nhds.add hinv
        have hc : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
        simpa [seq, Function.comp_def, hc] using (Complex.continuous_ofReal.tendsto (3 / 2 : ℝ)).comp hr
      · intro heq
        have h := congrArg Complex.re heq
        dsimp only [seq] at h
        rw [Complex.ofReal_re] at h
        have h32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
        rw [h32] at h
        have hpos : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
        linarith
    intro hnot
    obtain ⟨m, hm⟩ := (hseq_tend.eventually hnot).exists
    apply hm
    refine digamma_eq_gaussDigamma_of_mem_Ioo ⟨?_, ?_⟩
    · have : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
      linarith
    · have : 1 / ((m + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by lia : 3 ≤ m + 3))
      linarith
  exact han1.eqOn_of_preconnected_of_frequently_eq han2
    (convex_halfSpace_re_gt 0).isPreconnected hz0 hfreq hz

/-- Explicit Gauss-series bound `‖Complex.digamma z‖ ≤ 5 / 3 + ‖z - 1‖` on `1 / 2 ≤ z.re`. -/
theorem norm_digamma_le_of_half_le_re {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 5 / 3 + ‖z - 1‖ := by
  have hz_pos : 0 < z.re := by linarith
  rw [digamma_eq_gaussDigamma hz_pos]
  unfold gaussDigamma
  have hγ : ‖-(Real.eulerMascheroniConstant : ℂ)‖ ≤ 2 / 3 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]
    exact Real.eulerMascheroniConstant_lt_two_thirds.le
  have hsum_norm : Summable (fun k : ℕ => ‖gaussTerm k z‖) := (summable_gaussTerm hz_pos).norm
  have hk0 : ‖gaussTerm 0 z‖ ≤ 1 := by
    rw [gaussTerm_eq_div hz_pos 0]
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, add_zero, one_mul, norm_div]
    have hz_ne0 : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hz_pos)
    rw [div_le_one hz_ne0, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    nlinarith
  have hsucc : ∀ j : ℕ, ‖gaussTerm (j + 1) z‖ ≤
      ‖z - 1‖ * (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
    intro j
    rw [gaussTerm_eq_div hz_pos (j + 1), norm_div, norm_mul, Complex.norm_natCast]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ‖z + ((j + 1 : ℕ) : ℂ)‖ := by
      calc ((j + 1 : ℕ) : ℝ) ≤ z.re + ((j + 1 : ℕ) : ℝ) := by linarith
        _ = (z + ((j + 1 : ℕ) : ℂ)).re := by simp
        _ ≤ ‖z + ((j + 1 : ℕ) : ℂ)‖ := Complex.re_le_norm _
    have hden : (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≤
        ((j + 1 + 1 : ℕ) : ℝ) * ‖z + ((j + 1 : ℕ) : ℂ)‖ := by
      have heq : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [heq, mul_comm (((j + 1 : ℕ) : ℝ))]
      exact mul_le_mul_of_nonneg_left hj1 (by positivity)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
  have htail : (∑' j : ℕ, ‖gaussTerm (j + 1) z‖) ≤ ‖z - 1‖ := by
    calc ∑' j : ℕ, ‖gaussTerm (j + 1) z‖
        ≤ ∑' j : ℕ, ‖z - 1‖ * (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) :=
          Summable.tsum_le_tsum hsucc ((summable_nat_add_iff 1).mpr hsum_norm)
            (summable_inv_mul_succ.mul_left _)
      _ = ‖z - 1‖ * ∑' j : ℕ, (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := tsum_mul_left
      _ ≤ ‖z - 1‖ * 1 := mul_le_mul_of_nonneg_left tsum_inv_mul_succ_le_one (norm_nonneg _)
      _ = ‖z - 1‖ := mul_one _
  have htsum_split : (∑' k : ℕ, ‖gaussTerm k z‖) =
      ‖gaussTerm 0 z‖ + ∑' j : ℕ, ‖gaussTerm (j + 1) z‖ :=
    hsum_norm.tsum_eq_zero_add
  have htri := norm_add_le (-(Real.eulerMascheroniConstant : ℂ)) (∑' k : ℕ, gaussTerm k z)
  have hle_tsum := norm_tsum_le_tsum_norm hsum_norm
  linarith

/-- Explicit Gauss-series bound `‖Complex.digamma z‖ ≤ 6 + 2 * ‖z - 1‖` on `1 / 4 ≤ z.re`. -/
theorem norm_digamma_le_of_quarter_le_re {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 6 + 2 * ‖z - 1‖ := by
  have hz_pos : 0 < z.re := by linarith
  rw [digamma_eq_gaussDigamma hz_pos]
  unfold gaussDigamma
  have hγ : ‖-(Real.eulerMascheroniConstant : ℂ)‖ ≤ 2 / 3 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]
    exact Real.eulerMascheroniConstant_lt_two_thirds.le
  have hsum_norm : Summable (fun k : ℕ => ‖gaussTerm k z‖) := (summable_gaussTerm hz_pos).norm
  have hk0 : ‖gaussTerm 0 z‖ ≤ 5 := by
    unfold gaussTerm
    simp only [Nat.zero_add, Nat.cast_one, inv_one, Nat.cast_zero, add_zero]
    have hz_ge : 1 / 4 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    have hinv : ‖z⁻¹‖ ≤ 4 := by
      rw [norm_inv]
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hz_ge
    have htri := norm_sub_le (1 : ℂ) z⁻¹
    rw [norm_one] at htri
    linarith
  have hsucc : ∀ j : ℕ, ‖gaussTerm (j + 1) z‖ ≤
      (2 * ‖z - 1‖) * (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
    intro j
    rw [gaussTerm_eq_div hz_pos (j + 1), norm_div, norm_mul, Complex.norm_natCast]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * ‖z + ((j + 1 : ℕ) : ℂ)‖ := by
      have hre : ((j + 1 : ℕ) : ℝ) ≤ 2 * (z.re + ((j + 1 : ℕ) : ℝ)) := by
        have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        linarith
      calc ((j + 1 : ℕ) : ℝ) ≤ 2 * (z.re + ((j + 1 : ℕ) : ℝ)) := hre
        _ = 2 * (z + ((j + 1 : ℕ) : ℂ)).re := by simp
        _ ≤ 2 * ‖z + ((j + 1 : ℕ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two
    have hpos1 : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by positivity
    have hpos2 : (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) * ‖z + ((j + 1 : ℕ) : ℂ)‖ := by
      have hzne : (0 : ℝ) < ‖z + ((j + 1 : ℕ) : ℂ)‖ := by linarith [show (0 : ℝ) < (j + 1 : ℕ) by positivity]
      positivity
    rw [mul_one_div, div_le_div_iff₀ hpos2 hpos1]
    have heq : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]
    calc ‖z - 1‖ * (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))
        ≤ ‖z - 1‖ * ((2 * ‖z + ((j + 1 : ℕ) : ℂ)‖) * ((j + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj1 (by positivity)) (norm_nonneg _)
      _ = (2 * ‖z - 1‖) * (((j + 2 : ℕ) : ℝ) * ‖z + ((j + 1 : ℕ) : ℂ)‖) := by ring
  have htail : (∑' j : ℕ, ‖gaussTerm (j + 1) z‖) ≤ 2 * ‖z - 1‖ := by
    calc ∑' j : ℕ, ‖gaussTerm (j + 1) z‖
        ≤ ∑' j : ℕ, (2 * ‖z - 1‖) * (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) :=
          Summable.tsum_le_tsum hsucc ((summable_nat_add_iff 1).mpr hsum_norm)
            (summable_inv_mul_succ.mul_left _)
      _ = (2 * ‖z - 1‖) * ∑' j : ℕ, (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := tsum_mul_left
      _ ≤ (2 * ‖z - 1‖) * 1 := mul_le_mul_of_nonneg_left tsum_inv_mul_succ_le_one (by positivity)
      _ = 2 * ‖z - 1‖ := mul_one _
  have htsum_split : (∑' k : ℕ, ‖gaussTerm k z‖) =
      ‖gaussTerm 0 z‖ + ∑' j : ℕ, ‖gaussTerm (j + 1) z‖ :=
    hsum_norm.tsum_eq_zero_add
  have htri := norm_add_le (-(Real.eulerMascheroniConstant : ℂ)) (∑' k : ℕ, gaussTerm k z)
  have hle_tsum := norm_tsum_le_tsum_norm hsum_norm
  linarith

/-- Exact logarithmic derivative of `Gammaℝ` on `0 < s.re`. -/
theorem logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℝ s / Gammaℝ s =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := not_neg_nat_of_re_pos hs2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_pow : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * (-(Real.log Real.pi : ℂ) / 2)) s := by
    have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) s := by
      simpa [neg_div] using ((hasDerivAt_id s).neg).div_const (2 : ℂ)
    refine (hlin.const_cpow (Or.inl hpi_ne)).congr_deriv ?_
    rw [Complex.ofReal_log Real.pi_pos.le]
    ring
  have hp_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hpi_ne h.1
  have hg_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hm
  have hd_g : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hm).comp s (differentiableAt_id.div_const 2)
  change logDeriv Gammaℝ s = _
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def,
    logDeriv_fun_mul s hp_ne hg_ne hd_pow.differentiableAt hd_g]
  have hlg1 : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hd_pow.deriv, mul_div_cancel_left₀ _ hp_ne]
  have hlg2 : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    have hlin2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
      simpa [one_div] using (hasDerivAt_id s).div_const (2 : ℂ)
    exact hlin2.logDeriv_Gamma hm
  rw [hlg1, hlg2]

private lemma norm_logDeriv_Gammaℝ_line_le {σ : ℝ} (hσ1 : 3 / 2 ≤ σ) (hσ2 : σ ≤ 5 / 2) (y : ℝ) :
    ‖deriv Gammaℝ ((σ : ℂ) + (y : ℂ) * I) / Gammaℝ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      7 / 4 + |y| / 4 := by
  set s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hs : 0 < s.re := by simp [s]; linarith
  rw [logDeriv_Gammaℝ_eq hs]
  have hs2_re : 1 / 2 ≤ (s / 2).re := by simp [s, div_ofNat_re]; linarith
  have hdig := norm_digamma_le_of_half_le_re hs2_re
  have hnorm_z1 : ‖s / 2 - 1‖ ≤ 1 / 4 + |y| / 2 := by
    have hsplit : s / 2 - 1 = ((σ / 2 - 1 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
      dsimp [s]; push_cast; ring
    rw [hsplit]
    have htri := norm_add_le (((σ / 2 - 1 : ℝ) : ℂ)) (((y / 2 : ℝ) : ℂ) * I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_I, mul_one] at htri
    have habs1 : |σ / 2 - 1| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have habs2 : |y / 2| = |y| / 2 := by rw [abs_div, abs_two]
    linarith
  have hp1 : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 3 / 4 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    exact log_pi_div_two_le
  have hp2 : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤ (1 / 2) * (5 / 3 + (1 / 4 + |y| / 2)) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (hdig.trans (by linarith)) (by norm_num)
  have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (s / 2))
  linarith

theorem norm_logDeriv_Gammaℝ_three_halves_le (y : ℝ) :
    ‖deriv Gammaℝ ((3 / 2 : ℂ) + (y : ℂ) * I) / Gammaℝ ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
      7 / 4 + |y| / 4 := by
  simpa using norm_logDeriv_Gammaℝ_line_le (σ := 3 / 2) le_rfl (by norm_num) y

theorem norm_logDeriv_gammaFactor_three_halves_le {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) :
    ‖deriv (DirichletCharacter.gammaFactor χ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor χ ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
      7 / 4 + |y| / 4 := by
  rcases χ.even_or_odd with hχ | hχ
  · have hfun : DirichletCharacter.gammaFactor χ = Gammaℝ := funext hχ.gammaFactor_def
    rw [hfun]; exact norm_logDeriv_Gammaℝ_three_halves_le y
  · have hd : deriv (DirichletCharacter.gammaFactor χ) ((3 / 2 : ℂ) + (y : ℂ) * I) =
        deriv Gammaℝ (((3 / 2 : ℂ) + (y : ℂ) * I) + 1) := by
      rw [show DirichletCharacter.gammaFactor χ = fun s => Gammaℝ (s + 1) from funext hχ.gammaFactor_def,
        deriv_comp_add_const]
    have hv : DirichletCharacter.gammaFactor χ ((3 / 2 : ℂ) + (y : ℂ) * I) =
        Gammaℝ (((3 / 2 : ℂ) + (y : ℂ) * I) + 1) := hχ.gammaFactor_def _
    have h52 : ((3 / 2 : ℂ) + (y : ℂ) * I) + 1 = ((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
      push_cast; ring
    rw [hd, hv, h52]
    exact norm_logDeriv_Gammaℝ_line_le (σ := 5 / 2) (by norm_num) le_rfl y

private lemma norm_logDeriv_Gammaℝ_half_strip_le {x y : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 5 / 2) :
    ‖deriv Gammaℝ ((x : ℂ) + (y : ℂ) * I) / Gammaℝ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      5 + |y| := by
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs : 0 < s.re := by simp [s]; linarith
  rw [logDeriv_Gammaℝ_eq hs]
  have hs2_re : 1 / 4 ≤ (s / 2).re := by simp [s, div_ofNat_re]; linarith
  have hdig := norm_digamma_le_of_quarter_le_re hs2_re
  have hnorm_z1 : ‖s / 2 - 1‖ ≤ 3 / 4 + |y| / 2 := by
    have hsplit : s / 2 - 1 = ((x / 2 - 1 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
      dsimp [s]; push_cast; ring
    rw [hsplit]
    have htri := norm_add_le (((x / 2 - 1 : ℝ) : ℂ)) (((y / 2 : ℝ) : ℂ) * I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_I, mul_one] at htri
    have habs1 : |x / 2 - 1| ≤ 3 / 4 := by rw [abs_le]; constructor <;> linarith
    have habs2 : |y / 2| = |y| / 2 := by rw [abs_div, abs_two]
    linarith
  have hp1 : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 3 / 4 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    exact log_pi_div_two_le
  have hp2 : ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ ≤ (1 / 2) * (6 + 2 * (3 / 4 + |y| / 2)) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (hdig.trans (by linarith)) (by norm_num)
  have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (s / 2))
  linarith [abs_nonneg y]

private lemma norm_logDeriv_gammaFactor_half_strip_le {N : ℕ} (χ : DirichletCharacter ℂ N)
    {x y : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) :
    ‖deriv (DirichletCharacter.gammaFactor χ) ((x : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      5 + |y| := by
  rcases χ.even_or_odd with hχ | hχ
  · have hfun : DirichletCharacter.gammaFactor χ = Gammaℝ := funext hχ.gammaFactor_def
    rw [hfun]; exact norm_logDeriv_Gammaℝ_half_strip_le hx1 (by linarith)
  · have hd : deriv (DirichletCharacter.gammaFactor χ) ((x : ℂ) + (y : ℂ) * I) =
        deriv Gammaℝ (((x : ℂ) + (y : ℂ) * I) + 1) := by
      rw [show DirichletCharacter.gammaFactor χ = fun s => Gammaℝ (s + 1) from funext hχ.gammaFactor_def,
        deriv_comp_add_const]
    have hv : DirichletCharacter.gammaFactor χ ((x : ℂ) + (y : ℂ) * I) =
        Gammaℝ (((x : ℂ) + (y : ℂ) * I) + 1) := hχ.gammaFactor_def _
    have hshift : ((x : ℂ) + (y : ℂ) * I) + 1 = ((x + 1 : ℝ) : ℂ) + (y : ℂ) * I := by
      push_cast; ring
    rw [hd, hv, hshift]
    exact norm_logDeriv_Gammaℝ_half_strip_le (by linarith) (by linarith)

/-! ### Part 3: Right-Edge `-(ζ'/ζ)(3/2) ≤ 4` & Weighted `mellinBochnerAux` Integrals -/

private lemma tsum_vonMangoldt_div_three_halves_le :
    (∑' n : ℕ, Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 4 := by
  have hsum_L := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
  have hterm_eq : (fun n : ℕ => ‖LSeries.term (↗Λ) (3 / 2 : ℂ) n‖) =
      fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      norm_num
  have hsum : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := hterm_eq ▸ hsum_L
  let g : ℝ → ℝ := fun t => Real.log t * t ^ (-(3 / 2 : ℝ))
  let G : ℝ → ℝ := fun t => -2 * (Real.log t + 2) * t ^ (-(1 / 2 : ℝ))
  have hG_deriv : ∀ t : ℝ, 0 < t → HasDerivAt G (g t) t := by
    intro t ht
    dsimp [G, g]
    have hd1 : HasDerivAt (fun u : ℝ => -2 * (Real.log u + 2)) (-2 * t⁻¹) t :=
      ((Real.hasDerivAt_log ht.ne').add_const 2).const_mul (-2)
    have hd2 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t :=
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).congr_deriv
        (by rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num])
    refine (hd1.fun_mul hd2).congr_deriv ?_
    have hrp : t⁻¹ * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
      congr 1; norm_num
    calc (-2 * t⁻¹) * t ^ (-(1 / 2 : ℝ)) + (-2 * (Real.log t + 2)) * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        = -2 * (t⁻¹ * t ^ (-(1 / 2 : ℝ))) + (Real.log t + 2) * t ^ (-(3 / 2 : ℝ)) := by ring
      _ = Real.log t * t ^ (-(3 / 2 : ℝ)) := by rw [hrp]; ring
  have hc_g_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((Real.continuousAt_log ht_pos.ne').mul
      (Real.continuousAt_rpow_const t _ (Or.inl ht_pos.ne'))).continuousWithinAt
  have hg_anti : AntitoneOn g (Ici (4 : ℝ)) := by
    have hd_g : ∀ t ∈ interior (Ici (4 : ℝ)),
        HasDerivWithinAt g ((1 - (3 / 2 : ℝ) * Real.log t) * t ^ (-(5 / 2 : ℝ))) (interior (Ici 4)) t := by
      intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 4) ht
      have hd1 := Real.hasDerivAt_log ht_pos.ne'
      have hd2 : HasDerivAt (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (-(3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) t :=
        (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl ht_pos.ne')).congr_deriv
          (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num])
      refine ((hd1.fun_mul hd2).congr_deriv ?_).hasDerivWithinAt
      have hrp : t⁻¹ * t ^ (-(3 / 2 : ℝ)) = t ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; norm_num
      rw [hrp]; ring
    have hc_g : ContinuousOn g (Ici (4 : ℝ)) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) ht
      exact ((Real.continuousAt_log ht_pos.ne').mul
        (Real.continuousAt_rpow_const t _ (Or.inl ht_pos.ne'))).continuousWithinAt
    have hder_np : ∀ t ∈ interior (Ici (4 : ℝ)),
        (1 - (3 / 2 : ℝ) * Real.log t) * t ^ (-(5 / 2 : ℝ)) ≤ 0 := by
      intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 4) ht
      have hlog_ge : (69 / 50 : ℝ) ≤ Real.log t :=
        log_four_ge_69_50.trans (Real.log_le_log (by norm_num) ht.le)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 4) hc_g hd_g hder_np
  have hrange_le : ∀ N : ℕ, 5 ≤ N →
      ∑ n ∈ Finset.range N, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    intro N hN5
    rw [← Finset.sum_range_add_sum_Ico _ hN5]
    have hhead : ∑ n ∈ Finset.range 5, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 3 / 5 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
        zero_div, zero_add]
      have h2_val : Λ 2 = Real.log 2 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
      have h3_val : Λ 3 = Real.log 3 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
      have h4_val : Λ 4 = Real.log 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero, h2_val]
      have h2_pow : (14 / 5 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : (14 / 5 : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
          norm_num
        nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
      have h3_pow : (5 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : (5 : ℝ) ^ (2 : ℕ) ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (3 / 2 : ℝ)]
      have h4_pow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul zero_le_two]
        norm_num
      push_cast
      rw [h2_val, h3_val, h4_val, h4_pow]
      have b2 : Real.log 2 / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (7 / 10) / (14 / 5) :=
        div_le_div₀ (by norm_num) log_two_le_seven_tenths (by norm_num) h2_pow
      have b3 : Real.log 3 / (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (11 / 10) / 5 :=
        div_le_div₀ (by norm_num) log_three_le_11_10 (by norm_num) h3_pow
      have b4 : Real.log 2 / 8 ≤ (7 / 10) / 8 :=
        div_le_div_of_nonneg_right log_two_le_seven_tenths (by norm_num)
      linarith
    have htail : ∑ n ∈ Finset.Ico 5 N, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 17 / 5 := by
      have hstep : ∀ n ∈ Finset.Ico 5 N,
          Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t := by
        intro n hn
        have hn5 : 5 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 0 < n)
        have h1 : Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ g (n : ℝ) := by
          dsimp [g]
          rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
        have hcont_g : IntervalIntegrable g volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
          hc_g_int _ _ (by exact_mod_cast (show 0 < n - 1 by lia)) (by exact_mod_cast Nat.sub_le n 1)
        have hm := intervalIntegral.integral_mono_on (by exact_mod_cast Nat.sub_le n 1)
          intervalIntegrable_const hcont_g fun t ht => by
            have h4_t : (4 : ℝ) ≤ t := le_trans (by exact_mod_cast (show 4 ≤ n - 1 by lia)) ht.1
            have h4_n : (4 : ℝ) ≤ (n : ℝ) := le_trans h4_t ht.2
            exact hg_anti h4_t h4_n ht.2
        have hlen1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_one]; ring
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm
        exact h1.trans hm
      have hsum_int : ∑ n ∈ Finset.Ico 5 N, (∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t) =
          ∫ t in (4 : ℝ)..((N - 1 : ℕ) : ℝ), g t := by
        clear hstep
        obtain ⟨K, rfl⟩ : ∃ K, N = 5 + K := ⟨N - 5, by lia⟩
        induction K with
        | zero => simp
        | succ k ih =>
          rw [show 5 + (k + 1) = (5 + k) + 1 by ring, Finset.sum_Ico_succ_top (by lia),
            ih (by lia)]
          have hi1 : IntervalIntegrable g volume 4 ((5 + k - 1 : ℕ) : ℝ) :=
            hc_g_int _ _ (by norm_num) (by exact_mod_cast (show 4 ≤ 5 + k - 1 by lia))
          have hi2 : IntervalIntegrable g volume ((5 + k - 1 : ℕ) : ℝ) ((5 + k : ℕ) : ℝ) :=
            hc_g_int _ _ (by exact_mod_cast (show 0 < 5 + k - 1 by lia)) (by exact_mod_cast Nat.sub_le _ _)
          have hsub1 : (5 + k + 1 - 1 : ℕ) = 5 + k := by lia
          rw [hsub1, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hftc : ∫ t in (4 : ℝ)..((N - 1 : ℕ) : ℝ), g t = G ((N - 1 : ℕ) : ℝ) - G 4 := by
        have hd : ∀ t ∈ Set.uIcc (4 : ℝ) ((N - 1 : ℕ) : ℝ), HasDerivAt G (g t) t := by
          intro t ht
          rw [Set.uIcc_of_le (by exact_mod_cast (show 4 ≤ N - 1 by lia))] at ht
          exact hG_deriv t (lt_of_lt_of_le (by norm_num) ht.1)
        have hi : IntervalIntegrable g volume 4 ((N - 1 : ℕ) : ℝ) :=
          hc_g_int _ _ (by norm_num) (by exact_mod_cast (show 4 ≤ N - 1 by lia))
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
      have hGN_neg : G ((N - 1 : ℕ) : ℝ) ≤ 0 := by
        dsimp [G]
        have hge4 : (4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ N - 1 by lia)
        have hlog_nn : 0 ≤ Real.log ((N - 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
        have hrp_nn : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
        nlinarith
      have hG4 : -G 4 ≤ 17 / 5 := by
        dsimp [G]
        have hr4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ),
            ← Real.rpow_mul zero_le_two]
          norm_num
        rw [hr4]
        linarith [log_four_le_seven_fifths]
      calc ∑ n ∈ Finset.Ico 5 N, Λ n / (n : ℝ) ^ (3 / 2 : ℝ)
          ≤ ∑ n ∈ Finset.Ico 5 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t :=
            Finset.sum_le_sum hstep
        _ = G ((N - 1 : ℕ) : ℝ) - G 4 := by rw [hsum_int, hftc]
        _ ≤ 17 / 5 := by linarith
    linarith
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  have hsub : Finset.range N ⊆ Finset.range (max N 5) := Finset.range_mono (le_max_left N 5)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)).trans
    (hrange_le (max N 5) (le_max_right N 5))

private lemma norm_logDeriv_LFunction_three_halves_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) :
    ‖deriv (DirichletCharacter.LFunction χ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction χ ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4 := by
  set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
  have hre : 1 < s.re := by simp [s]; norm_num
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hre,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hre] at hL
  have heq : deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      -LSeries (↗χ * ↗Λ) s := by rw [hL, neg_div, neg_neg]
  rw [heq, norm_neg]
  have hsum := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre).norm
  have hsum_v := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
  have hle_term : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤ Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        show s.re = 3 / 2 by simp [s]]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)
  have hsum_rhs : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    refine hsum_v.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      norm_num
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((Summable.tsum_le_tsum hle_term hsum hsum_rhs).trans tsum_vonMangoldt_div_three_halves_le)

private lemma norm_logDeriv_zeta_three_halves_le (y : ℝ) :
    ‖deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) / riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4 := by
  set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
  have hre : 1 < s.re := by simp [s]; norm_num
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have heq : deriv riemannZeta s / riemannZeta s = -LSeries (↗Λ) s := by rw [hL, neg_div, neg_neg]
  rw [heq, norm_neg]
  have hsum := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).norm
  have hterm : (fun n : ℕ => ‖LSeries.term (↗Λ) s n‖) =
      fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        show s.re = 3 / 2 by simp [s]]
  exact (norm_tsum_le_tsum_norm hsum).trans (hterm ▸ tsum_vonMangoldt_div_three_halves_le)

private lemma intervalIntegral_even_split_at {g : ℝ → ℝ} {T' a C_mid C_tail p : ℝ}
    (ha : 0 < a) (hT : a ≤ T') (hp : p < -1) (hg_cont : Continuous g) (hC_tail_nn : 0 ≤ C_tail)
    (hmid : ∀ y : ℝ, |y| ≤ a → g y ≤ C_mid)
    (htail : ∀ y : ℝ, a ≤ |y| → g y ≤ C_tail * |y| ^ p) :
    ∫ y : ℝ in -T'..T', g y ≤ 2 * a * C_mid + 2 * C_tail * (a ^ (p + 1) / (-p - 1)) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v => hg_cont.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-T') (-a)) (hint (-a) T'),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-a) a) (hint a T')]
  have hb_mid : ∫ y : ℝ in -a..a, g y ≤ 2 * a * C_mid := by
    have hm := intervalIntegral.integral_mono_on (by linarith)
      (hint (-a) a) intervalIntegrable_const fun y hy => hmid y (abs_le.mpr hy)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have htail_int : IntervalIntegrable (fun y : ℝ => C_tail * y ^ p) volume a T' := by
    refine ((continuousOn_id.rpow_const fun y hy => Or.inl ?_).const_mul C_tail).intervalIntegrable
    rw [Set.uIcc_of_le hT] at hy
    exact (lt_of_lt_of_le ha hy.1).ne'
  have hrpow_bd : C_tail * (∫ y : ℝ in a..T', y ^ p) ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc a T' := Set.notMem_uIcc_of_lt ha (lt_of_lt_of_le ha hT)
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    refine mul_le_mul_of_nonneg_left ?_ hC_tail_nn
    have hp1 : p + 1 < 0 := by linarith
    have hneg_den : 0 < -p - 1 := by linarith
    have hT_nn : 0 ≤ T' ^ (p + 1) := Real.rpow_nonneg (lt_of_lt_of_le ha hT).le _
    have heq_div : (T' ^ (p + 1) - a ^ (p + 1)) / (p + 1) =
        (a ^ (p + 1) - T' ^ (p + 1)) / (-p - 1) := by
      have hne1 : p + 1 ≠ 0 := hp1.ne
      have hne2 : -p - 1 ≠ 0 := hneg_den.ne'
      field_simp [hne1, hne2]; ring
    rw [heq_div]
    exact div_le_div_of_nonneg_right (by linarith) hneg_den.le
  have hb_pos : ∫ y : ℝ in a..T', g y ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    have hm := intervalIntegral.integral_mono_on hT (hint a T') htail_int fun y hy => by
      have habs : |y| = y := abs_of_pos (lt_of_lt_of_le ha hy.1)
      simpa [habs] using htail y (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans hrpow_bd
  have hb_neg : ∫ y : ℝ in -T'..-a, g y ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    have hcomp : ∫ y : ℝ in -T'..-a, g y = ∫ y : ℝ in a..T', g (-y) := by simp
    rw [hcomp]
    have hm := intervalIntegral.integral_mono_on hT
      ((hg_cont.comp continuous_neg).intervalIntegrable a T') htail_int fun y hy => by
        have habs : |-y| = y := by rw [abs_neg, abs_of_pos (lt_of_lt_of_le ha hy.1)]
        simpa [habs] using htail (-y) (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans hrpow_bd
  linarith

private lemma integral_norm_mellinBochnerAux_bounds {T' : ℝ} (hT : 4 ≤ T') :
    (∫ y : ℝ in -T'..T', ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) ≤ 29 ∧
      (∫ y : ℝ in -T'..T', |y| * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) ≤ 759 / 4 ∧
      (∫ y : ℝ in -T'..T',
        (‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) *
          ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) ≤ 142 / 3 := by
  have hc_M : Continuous (fun y : ℝ => ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) :=
    (differentiable_mellinBochnerAux.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm
  refine ⟨?_, ?_, ?_⟩
  · have hb := intervalIntegral_even_split_at (a := 2) (T' := T') (C_mid := 4) (C_tail := 13)
      (p := -2) zero_lt_two (by linarith) (by norm_num) hc_M (by norm_num)
      (fun y _ => (norm_mellinBochnerAux_three_halves_bounds y).1)
      (fun y hy => by
        have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_two hy
        have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
        have hrp : 13 / y ^ 2 = 13 * |y| ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hy_pos.le, Real.rpow_two, sq_abs]; ring
        rw [← hrp]
        exact (norm_mellinBochnerAux_three_halves_bounds y).2.1 hy_ne)
    have hr2 : (2 : ℝ) ^ ((-2 : ℝ) + 1) = 1 / 2 := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [hr2] at hb
    linarith
  · let g2 : ℝ → ℝ := fun y => |y| * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖
    have hc_g2 : Continuous g2 := continuous_abs.mul hc_M
    have hint : ∀ u v : ℝ, IntervalIntegrable g2 volume u v := fun u v => hc_g2.intervalIntegrable u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-T') (-4)) (hint (-4) T'),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-4) 4) (hint 4 T')]
    have hmid : ∫ y : ℝ in (-4 : ℝ)..4, g2 y ≤ 64 := by
      have hc_abs4 : Continuous (fun y : ℝ => |y| * (4 : ℝ)) := continuous_abs.mul continuous_const
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ 4)
        (hint (-4) 4) (hc_abs4.intervalIntegrable (-4) 4) fun y _ =>
          mul_le_mul_of_nonneg_left (norm_mellinBochnerAux_three_halves_bounds y).1 (abs_nonneg y)
      have hsplit_abs := intervalIntegral.integral_add_adjacent_intervals
        (hc_abs4.intervalIntegrable (μ := volume) (-4) 0) (hc_abs4.intervalIntegrable (μ := volume) 0 4)
      have hp_int : ∫ y : ℝ in (0 : ℝ)..4, |y| * (4 : ℝ) = 32 := by
        have hcongr : ∫ y : ℝ in (0 : ℝ)..4, |y| * (4 : ℝ) = ∫ y : ℝ in (0 : ℝ)..4, 4 * y := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le (by norm_num)] at hy
          rw [abs_of_nonneg hy.1]; ring
        have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 4, HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * y) y := by
          intro y _
          exact ((hasDerivAt_pow 2 y).const_mul 2).congr_deriv (by ring)
        rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul continuous_id).intervalIntegrable 0 4)]
        norm_num
      have hn_int : ∫ y : ℝ in (-4 : ℝ)..0, |y| * (4 : ℝ) = 32 := by
        have h1 := intervalIntegral.integral_comp_neg (fun y : ℝ => |y| * (4 : ℝ)) (a := (-4 : ℝ)) (b := 0)
        simp only [abs_neg, neg_zero, neg_neg] at h1
        exact h1.trans hp_int
      linarith
    have htail_int : IntervalIntegrable (fun y : ℝ => 2012 * y ^ (-3 : ℝ)) volume 4 T' := by
      refine ((continuousOn_id.rpow_const fun y hy => Or.inl ?_).const_mul 2012).intervalIntegrable
      rw [Set.uIcc_of_le hT] at hy
      exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hy.1).ne'
    have hrpow4 : 2012 * (∫ y : ℝ in (4 : ℝ)..T', y ^ (-3 : ℝ)) ≤ 503 / 8 := by
      have h0 : (0 : ℝ) ∉ Set.uIcc (4 : ℝ) T' := Set.notMem_uIcc_of_lt (by norm_num) (by linarith)
      rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
      have hT_nn : 0 ≤ T' ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hr4 : (4 : ℝ) ^ ((-3 : ℝ) + 1) = 1 / 16 := by
        rw [show (-3 : ℝ) + 1 = -(2 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
      rw [hr4, show (-3 : ℝ) + 1 = -2 by norm_num]
      linarith
    have htail_pt : ∀ y : ℝ, 4 ≤ |y| → g2 y ≤ 2012 * |y| ^ (-3 : ℝ) := by
      intro y hy
      have hy_pos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
      have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
      dsimp [g2]
      calc |y| * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖
          ≤ |y| * (2012 / y ^ 4) :=
            mul_le_mul_of_nonneg_left ((norm_mellinBochnerAux_three_halves_bounds y).2.2 hy_ne) hy_pos.le
        _ = 2012 * |y| ^ (-3 : ℝ) := by
            have hy4 : y ^ 4 = |y| ^ 4 := by
              calc y ^ 4 = (y ^ 2) ^ 2 := by ring
                _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
                _ = |y| ^ 4 := by ring
            rw [hy4, Real.rpow_neg hy_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp [hy_pos.ne']
    have hb_pos : ∫ y : ℝ in (4 : ℝ)..T', g2 y ≤ 503 / 8 := by
      have hm := intervalIntegral.integral_mono_on hT (hint 4 T') htail_int fun y hy => by
        have habs : |y| = y := abs_of_pos (lt_of_lt_of_le (by norm_num) hy.1)
        simpa [habs] using htail_pt y (by rw [habs]; exact hy.1)
      rw [intervalIntegral.integral_const_mul] at hm
      exact hm.trans hrpow4
    have hb_neg : ∫ y : ℝ in -T'..(-4 : ℝ), g2 y ≤ 503 / 8 := by
      have hcomp : ∫ y : ℝ in -T'..(-4 : ℝ), g2 y = ∫ y : ℝ in (4 : ℝ)..T', g2 (-y) := by simp
      rw [hcomp]
      have hm := intervalIntegral.integral_mono_on hT
        ((hc_g2.comp continuous_neg).intervalIntegrable 4 T') htail_int fun y hy => by
          have habs : |-y| = y := by rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by norm_num) hy.1)]
          simpa [habs] using htail_pt (-y) (by rw [habs]; exact hy.1)
      rw [intervalIntegral.integral_const_mul] at hm
      exact hm.trans hrpow4
    linarith
  · let g3 : ℝ → ℝ := fun y =>
      (‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) *
        ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖
    have hc1 : Continuous (fun y : ℝ => ‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
      refine (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun y h0 => ?_).norm
      have hre := congrArg Complex.re h0; simp at hre
    have hc2 : Continuous (fun y : ℝ => ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) := by
      refine (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun y h0 => ?_).norm
      have hre := congrArg Complex.re h0; simp at hre
    have hc_g3 : Continuous g3 := (hc1.add hc2).mul hc_M
    have hb := intervalIntegral_even_split_at (a := 1) (T' := T') (C_mid := 32 / 3) (C_tail := 26)
      (p := -3) zero_lt_one (by linarith) (by norm_num) hc_g3 (by norm_num)
      (fun y _ => by
        dsimp [g3]
        have hn1 : ‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 2 / 3 := by
          rw [norm_div, norm_one]
          have hge : (3 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * I‖ := by
            calc (3 / 2 : ℝ) = ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp
              _ ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * I‖ := Complex.re_le_norm _
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2) hge
        have hn2 : ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 2 := by
          rw [norm_div, norm_one]
          have hge : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * I‖ := by
            calc (1 / 2 : ℝ) = ((1 / 2 : ℂ) + (y : ℂ) * I).re := by simp
              _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * I‖ := Complex.re_le_norm _
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hge
        have hm := mul_le_mul (add_le_add hn1 hn2) (norm_mellinBochnerAux_three_halves_bounds y).1
          (norm_nonneg _) (by norm_num)
        linarith)
      (fun y hy => by
        dsimp [g3]
        have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
        have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
        have hn1 : ‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 1 / |y| := by
          rw [norm_div, norm_one]
          refine one_div_le_one_div_of_le hy_pos ?_
          simpa using Complex.abs_im_le_norm ((3 / 2 : ℂ) + (y : ℂ) * I)
        have hn2 : ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 1 / |y| := by
          rw [norm_div, norm_one]
          refine one_div_le_one_div_of_le hy_pos ?_
          simpa using Complex.abs_im_le_norm ((1 / 2 : ℂ) + (y : ℂ) * I)
        have hm := mul_le_mul (add_le_add hn1 hn2)
          ((norm_mellinBochnerAux_three_halves_bounds y).2.1 hy_ne) (norm_nonneg _) (by positivity)
        have halg : (1 / |y| + 1 / |y|) * (13 / y ^ 2) = 26 * |y| ^ (-3 : ℝ) := by
          rw [ ← sq_abs, Real.rpow_neg hy_pos.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hy_pos.ne']; ring
        exact hm.trans_eq halg)
    rw [Real.one_rpow] at hb
    linarith

private lemma tendsto_left_edge_mellinBochnerAux (Tseq : ℕ → ℝ) (hTseq : ∀ M : ℕ, (M : ℝ) ≤ Tseq M) :
    Tendsto (fun M : ℕ =>
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -Tseq M..Tseq M, mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (bochnerAuxKernel 1 : ℂ)) := by
  have hT_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq tendsto_natCast_atTop_atTop
  have hT_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hT_top
  have htend_right : Tendsto (fun M : ℕ =>
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -Tseq M..Tseq M, mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (bochnerAuxKernel 1 : ℂ)) := by
    have ht := (intervalIntegral_tendsto_integral integrable_mellinBochnerAux_three_halves
      hT_bot hT_top).const_mul (1 / (2 * (Real.pi : ℂ)))
    rwa [integral_mellinBochnerAux_three_halves] at ht
  suffices hdiff_zero : Tendsto (fun M : ℕ =>
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -Tseq M..Tseq M, mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -Tseq M..Tseq M, mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 0) by
    simpa using htend_right.add hdiff_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdecay : Tendsto (fun M : ℕ => (4024 / Real.pi) * ((M : ℝ) ^ 4)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 4).const_mul (4024 / Real.pi)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
  set T' : ℝ := Tseq M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  have hT'_pos : 0 < T' := lt_of_lt_of_le hM_pos (hTseq M)
  have hres := residue_rectangle_simple_poles mellinBochnerAux (-1 / 2) (3 / 2) (-T') T'
    ∅ (fun _ => 0) (by norm_num) (by linarith) (fun _ hp => absurd hp (Finset.notMem_empty _))
    (differentiable_mellinBochnerAux.differentiableOn)
    (fun _ hp => absurd hp (Finset.notMem_empty _))
  simp only [Finset.sum_empty, mul_zero] at hres
  have hshift := contour_vertical_shift_identity (-1 / 2) (3 / 2) (-T') T' mellinBochnerAux 0
    (by simpa using hres)
  have hc_m12 : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  have hc_32 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hc_m12, hc_32, zero_add] at hshift
  have hdiff_eq :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)) =
      -(I / (2 * (Real.pi : ℂ))) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), mellinBochnerAux ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), mellinBochnerAux ((x : ℂ) + (T' : ℂ) * I))) := by
    linear_combination -hshift
  rw [hdiff_eq, norm_mul, norm_neg]
  have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnI]
  have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), mellinBochnerAux ((x : ℂ) + (yr : ℂ) * I)‖ ≤
        4024 / (M : ℝ) ^ 4 := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT'_pos
      · rw [abs_neg, abs_of_pos hT'_pos]
    have hyr_ne : yr ≠ 0 := fun h0 => by rw [h0, abs_zero] at hyr_abs; linarith
    have hpt : ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2),
        ‖mellinBochnerAux ((x : ℂ) + (yr : ℂ) * I)‖ ≤ 2012 / (M : ℝ) ^ 4 := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have him : ((x : ℂ) + (yr : ℂ) * I).im = yr := by simp
      have hb := norm_mellinBochnerAux_le_div_pow_four (s := (x : ℂ) + (yr : ℂ) * I)
        (by simp; linarith [hx.1]) (by simp; exact hx.2) (by rw [him]; exact hyr_ne)
      rw [him] at hb
      have hy4 : (M : ℝ) ^ 4 ≤ yr ^ 4 := by
        have h1 : |yr| ^ 4 = yr ^ 4 := by
          calc |yr| ^ 4 = (|yr| ^ 2) ^ 2 := by ring
            _ = (yr ^ 2) ^ 2 := by rw [sq_abs]
            _ = yr ^ 4 := by ring
        rw [← h1, hyr_abs]
        exact pow_le_pow_left₀ hM_pos.le (hTseq M) 4
      exact hb.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hM_pos 4) hy4)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs : |(3 / 2 : ℝ) - (-1 / 2)| = 2 := by norm_num
    rw [habs] at h1
    exact h1.trans_eq (by ring)
  have hsub_le := (norm_sub_le _ _).trans
    (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
  calc (1 / (2 * Real.pi)) *
        ‖(∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), mellinBochnerAux ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), mellinBochnerAux ((x : ℂ) + (T' : ℂ) * I))‖
      ≤ (1 / (2 * Real.pi)) * (4024 / (M : ℝ) ^ 4 + 4024 / (M : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = (4024 / Real.pi) * ((M : ℝ) ^ 4)⁻¹ := by
        field_simp [Real.pi_pos.ne']; ring

/-! ### Part 4: Critical-Line Zero-Sum Positivity Bounds (`[-1/2, 3/2]` Shift) -/

private lemma mem_closedBall_strip_of_crit_zero' {ρ : ℂ} (hre : ρ.re = 1 / 2) :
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
  have him_sq : (ρ.im - η) ^ 2 ≤ (1 / 2) ^ 2 := by dsimp [η]; nlinarith
  nlinarith

private lemma floor_im_mem_Icc' {γ T' : ℝ} {M : ℕ} (hT2 : T' ≤ (M : ℝ) + 1)
    (hlo : -T' < γ) (hhi : γ < T') :
    Int.floor γ ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
  rw [Finset.mem_Icc]
  constructor
  · by_contra hlt; push Not at hlt
    have hle : Int.floor γ + 1 ≤ -(M : ℤ) - 1 := by lia
    have hreal : (Int.floor γ : ℝ) + 1 ≤ -(M : ℝ) - 1 := by exact_mod_cast hle
    linarith [Int.lt_floor_add_one γ]
  · by_contra hgt; push Not at hgt
    have hge : (M : ℤ) + 1 ≤ Int.floor γ := by lia
    have hreal : (M : ℝ) + 1 ≤ (Int.floor γ : ℝ) := by exact_mod_cast hge
    linarith [Int.floor_le γ]

private lemma tendsto_quadratic_div_pow_four_zero (A B : ℝ) :
    Tendsto (fun M : ℕ => (A + B * (M : ℝ)) ^ 2 / (M : ℝ) ^ 4) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfun : (fun M : ℕ =>
      A ^ 2 * ((M : ℝ)⁻¹) ^ 4 + 2 * A * B * ((M : ℝ)⁻¹) ^ 3 + B ^ 2 * ((M : ℝ)⁻¹) ^ 2)
      =ᶠ[atTop] (fun M : ℕ => (A + B * (M : ℝ)) ^ 2 / (M : ℝ) ^ 4) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    field_simp [hM_ne]; ring
  have ht : Tendsto (fun M : ℕ =>
      A ^ 2 * ((M : ℝ)⁻¹) ^ 4 + 2 * A * B * ((M : ℝ)⁻¹) ^ 3 + B ^ 2 * ((M : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    have p1 : Tendsto (fun M : ℕ => A ^ 2 * ((M : ℝ)⁻¹) ^ 4) atTop (𝓝 0) := by
      simpa using (h1.pow 4).const_mul (A ^ 2)
    have p2 : Tendsto (fun M : ℕ => 2 * A * B * ((M : ℝ)⁻¹) ^ 3) atTop (𝓝 0) := by
      simpa using (h1.pow 3).const_mul (2 * A * B)
    have p3 : Tendsto (fun M : ℕ => B ^ 2 * ((M : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (h1.pow 2).const_mul (B ^ 2)
    simpa using (p1.add p2).add p3
  exact ht.congr' hfun

private lemma level_ne_one_of_ne_one {f : ℕ} (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) :
    f ≠ 1 := by
  rintro rfl
  exact hψ (Subsingleton.elim ψ 1)

private lemma gammaFactor_ne_zero_of_re_pos {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor ψ s ≠ 0 := by
  rcases ψ.even_or_odd with hψ | hψ
  · rw [hψ.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [hψ.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma eventually_abs_im_lt_natCast (S : Finset ℂ) :
    ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ S, |ρ.im| < (M : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a.im|, ih] with M ha hs ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρs
    · exact ha
    · exact hs ρ hρs

private lemma differentiableOn_Gammaℝ_rightHalf :
    DifferentiableOn ℂ Gammaℝ {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    ((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) (not_neg_nat_of_re_pos hs2)).comp s
      (differentiableAt_id.div_const 2)
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  exact (hd1.mul hd2).differentiableWithinAt

private lemma differentiableOn_gammaFactor_rightHalf {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {s : ℂ | 0 < s.re} := by
  have hd_GR := differentiableOn_Gammaℝ_rightHalf
  rcases ψ.even_or_odd with hψ | hψ
  · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext hψ.gammaFactor_def]
    exact hd_GR
  · rw [show DirichletCharacter.gammaFactor ψ = fun s => Gammaℝ (s + 1) from funext hψ.gammaFactor_def]
    intro s hs
    have hs1 : s + 1 ∈ {w : ℂ | 0 < w.re} := by
      have hs' : 0 < s.re := hs
      change 0 < (s + 1).re; simp; linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    exact ((hd_GR.differentiableAt (hopen.mem_nhds hs1)).comp s
      (differentiableAt_id.add_const 1)).differentiableWithinAt

private lemma rootNumber_ne_zero_of_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) :
    DirichletCharacter.rootNumber ψ ≠ 0 := by
  have hf1 : f ≠ 1 := level_ne_one_of_ne_one ψ hψ
  have hL2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
  have hcomp2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 2 (Or.inr hf1)] at hL2
    exact fun h0 => hL2 (by rw [h0, zero_div])
  have hfe := hprim.completedLFunction_one_sub (-1 : ℂ)
  rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe
  intro hr0
  rw [hr0, mul_zero, zero_mul] at hfe
  exact hcomp2 hfe

private lemma completedLFunction_eq_zero_iff_crit {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (s : ℂ) :
    DirichletCharacter.completedLFunction ψ s = 0 ↔
      (s.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ s = 0) := by
  have hf1 : f ≠ 1 := level_ne_one_of_ne_one ψ hψ
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf1_inv : f ≠ 1 := hf1
  constructor
  · intro hc0
    rcases lt_or_ge 0 s.re with hs_pos | hs_np
    · have hLz : DirichletCharacter.LFunction ψ s = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1), hc0, zero_div]
      have hs_lt1 : s.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hLz
      exact ⟨hPrimLine f ψ hprim s hs_pos hs_lt1 hLz, hLz⟩
    · exfalso
      have h1s_ge1 : 1 ≤ (1 - s).re := by simp; linarith
      have h1s_pos : 0 < (1 - s).re := by linarith
      have hLinv_ne0 : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) h1s_ge1
      have hcomp_inv_ne0 : DirichletCharacter.completedLFunction ψ⁻¹ (1 - s) ≠ 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (Or.inr hf1_inv)] at hLinv_ne0
        exact fun h0 => hLinv_ne0 (by rw [h0, zero_div])
      have hfe := hprim.completedLFunction_one_sub (1 - s)
      rw [show 1 - (1 - s) = s by ring, hc0] at hfe
      have hpow_ne0 : (f : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; exact fun h => Nat.cast_ne_zero.mpr (NeZero.ne f) h.1
      exact (mul_ne_zero (mul_ne_zero hpow_ne0 (rootNumber_ne_zero_of_primitive ψ hprim hψ))
        hcomp_inv_ne0) hfe.symm
  · rintro ⟨hhalf, hLz⟩
    have hs_pos : 0 < s.re := by linarith
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1),
      div_eq_zero_iff] at hLz
    exact hLz.resolve_right (gammaFactor_ne_zero_of_re_pos ψ hs_pos)

private lemma completedLFunction_logDeriv_eq_right {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := level_ne_one_of_ne_one ψ hψ
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    have hg_ne := gammaFactor_ne_zero_of_re_pos ψ hw
    exact ((eq_div_iff hg_ne).mp h1).symm
  have hd_L : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
    DirichletCharacter.differentiable_LFunction hψ s
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s :=
    (differentiableOn_gammaFactor_rightHalf ψ).differentiableAt (hopen.mem_nhds hs)
  have hg_ne := gammaFactor_ne_zero_of_re_pos ψ hs
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne hg_ne hd_L hd_g, logDeriv_apply, logDeriv_apply]

private lemma completedLFunction_neg_logDeriv_eq_one_sub {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {w : ℂ} (hw : DirichletCharacter.completedLFunction ψ w ≠ 0) :
    -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hfe_fun : (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) =
      fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ u := by
    ext u
    simpa [mul_assoc] using hprim.completedLFunction_one_sub u
  have hlhs_ld : logDeriv (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) z =
      -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) := by
    have hcomp := logDeriv_comp (f := DirichletCharacter.completedLFunction ψ)
      (g := fun u : ℂ => 1 - u) (x := z)
      (DirichletCharacter.differentiable_completedLFunction hψ (1 - z))
      ((differentiableAt_const 1).sub differentiableAt_id)
    have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
      (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
    change logDeriv (DirichletCharacter.completedLFunction ψ ∘ fun u : ℂ => 1 - u) z = _
    rw [hcomp, hd_sub, h1z, logDeriv_apply]
    ring
  have hrhs_ne : (((f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ z) ≠ 0 := by
    have hval := congrFun hfe_fun z
    rwa [← h1z, hval] at hw
  have hp1_ne : (f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, zero_mul])
  have hp2_ne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, mul_zero])
  have hd_pow : HasDerivAt (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2))
      ((f : ℂ) ^ (z - 1 / 2) * (Real.log (f : ℝ) : ℂ)) z := by
    refine (((hasDerivAt_id z).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hf_ne)).congr_deriv ?_
    dsimp only [id]
    have hcast : ((f : ℝ) : ℂ) = (f : ℂ) := by norm_cast
    rw [← hcast, ← Complex.ofReal_log (Nat.cast_nonneg f)]
    ring
  have hpow_ne : (f : ℂ) ^ (z - 1 / 2) ≠ 0 := fun h0 => hp1_ne (by rw [h0, zero_mul])
  have hr_ne := rootNumber_ne_zero_of_primitive ψ hprim hψ
  have hrhs_ld : logDeriv (fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ u) z =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) z /
          DirichletCharacter.completedLFunction ψ⁻¹ z := by
    rw [logDeriv_fun_mul z hp1_ne hp2_ne (hd_pow.differentiableAt.mul_const _)
        (DirichletCharacter.differentiable_completedLFunction hψinv z),
      logDeriv_mul_const z _ hr_ne, logDeriv_apply, hd_pow.deriv,
      mul_div_cancel_left₀ _ hpow_ne, logDeriv_apply]
  rw [← hlhs_ld, hfe_fun, hrhs_ld]

private lemma closedBall_cover_of_crit_zero' {y₀ y : ℝ} {w : ℂ}
    (h1 : y₀ ≤ y) (h2 : y ≤ y₀ + 1) (hw_re : w.re = 1 / 2)
    (h5 : w ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16)) :
    w ∈ closedBall ((2 : ℂ) + (y₀ : ℂ) * I) (29 / 16) ∨
      w ∈ closedBall ((2 : ℂ) + ((y₀ + 1 : ℝ) : ℂ) * I) (29 / 16) := by
  have hnorm_iff : ∀ η : ℝ,
      w ∈ closedBall ((2 : ℂ) + (η : ℂ) * I) (29 / 16) ↔
        (w.re - 2) ^ 2 + (w.im - η) ^ 2 ≤ (29 / 16) ^ 2 := by
    intro η
    have heq : Complex.normSq (w - ((2 : ℂ) + (η : ℂ) * I)) = (w.re - 2) ^ 2 + (w.im - η) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
      ring
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      Complex.sq_norm, heq]
  rw [hnorm_iff, hw_re] at h5
  rw [hnorm_iff, hnorm_iff, hw_re]
  by_cases hv : w.im ≤ y₀ + 1 / 2
  · left
    by_cases hv' : y₀ ≤ w.im
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hv)]
    · push Not at hv'
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ y + y₀ - 2 * w.im by linarith)]
  · right
    push Not at hv
    by_cases hv' : w.im ≤ y₀ + 1
    · nlinarith [mul_nonneg (show 0 ≤ w.im - y₀ - 1 / 2 by linarith) (sub_nonneg.mpr hv')]
    · push Not at hv'
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2 * w.im - y - y₀ - 1 by linarith)]

private lemma exists_good_shift_height_LFunction_pair {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) {T : ℝ} (hT : 2 ≤ T) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ (χ : DirichletCharacter ℂ f), (χ = ψ ∨ χ = ψ⁻¹) →
        ∀ (x y : ℝ), 1 / 4 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
          DirichletCharacter.LFunction χ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
            ‖deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + (y : ℂ) * I) /
                DirichletCharacter.LFunction χ ((x : ℂ) + (y : ℂ) * I)‖ ≤
              5000 * (Real.log (f : ℝ) + Real.log (680 * (T + 3))) ^ 2 := by
  classical
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  obtain ⟨Z_p0, hZp0, hmp0, _, hcp0, _⟩ := local_expansion_LFunction_at_height ψ hψ T
  obtain ⟨Z_p1, hZp1, hmp1, _, hcp1, _⟩ := local_expansion_LFunction_at_height ψ hψ (T + 1)
  obtain ⟨Z_n0, hZn0, hmn0, _, hcn0, _⟩ := local_expansion_LFunction_at_height ψ hψ (-T)
  obtain ⟨Z_n1, hZn1, hmn1, _, hcn1, _⟩ := local_expansion_LFunction_at_height ψ hψ (-(T + 1))
  obtain ⟨W_p0, hWp0, hmw0, _, hcw0, _⟩ := local_expansion_LFunction_at_height ψ⁻¹ hψinv T
  obtain ⟨W_p1, hWp1, hmw1, _, hcw1, _⟩ := local_expansion_LFunction_at_height ψ⁻¹ hψinv (T + 1)
  obtain ⟨W_n0, hWn0, hmwn0, _, hcwn0, _⟩ := local_expansion_LFunction_at_height ψ⁻¹ hψinv (-T)
  obtain ⟨W_n1, hWn1, hmwn1, _, hcwn1, _⟩ := local_expansion_LFunction_at_height ψ⁻¹ hψinv (-(T + 1))
  let L_max : ℝ := Real.log (f : ℝ) + Real.log (680 * (T + 3))
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hL_ge6 : 6 ≤ L_max := by
    have hlq : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
    have h680 : Real.exp 6 ≤ 680 * (T + 3) := by
      have he1 := Real.exp_one_lt_d9
      have he6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [he6]
      have hp : (Real.exp 1) ^ (6 : ℕ) ≤ (2.72 : ℝ) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
      norm_num at hp; linarith
    have hl2 : 6 ≤ Real.log (680 * (T + 3)) := (Real.le_log_iff_exp_le (by positivity)).mpr h680
    dsimp [L_max]; linarith
  have hcard_le : ∀ (χ : DirichletCharacter ℂ f) (Z : Finset ℂ) (η : ℝ), |η| ≤ T + 1 →
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) →
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        16 * (Real.log (f : ℝ) + Real.log (680 * (|η| + 2))) →
      (Z.card : ℝ) ≤ 16 * L_max := by
    intro χ Z η hη hm hc
    have h1 : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast hm ρ hρ
    have hlog_mono : Real.log (680 * (|η| + 2)) ≤ Real.log (680 * (T + 3)) :=
      Real.log_le_log (by positivity) (by linarith)
    dsimp [L_max]; linarith
  obtain ⟨S_sym, hS_card, hS_mem⟩ : ∃ S_sym : Finset ℝ,
      (S_sym.card : ℝ) + 1 ≤ 129 * L_max ∧
      ∀ ρ : ℂ, (ρ ∈ Z_p0 ∨ ρ ∈ Z_p1 ∨ ρ ∈ Z_n0 ∨ ρ ∈ Z_n1 ∨
        ρ ∈ W_p0 ∨ ρ ∈ W_p1 ∨ ρ ∈ W_n0 ∨ ρ ∈ W_n1) → |ρ.im| ∈ S_sym := by
    let Z_ψ : Finset ℂ := (Z_p0 ∪ Z_p1) ∪ (Z_n0 ∪ Z_n1)
    let Z_inv : Finset ℂ := (W_p0 ∪ W_p1) ∪ (W_n0 ∪ W_n1)
    let Z_all : Finset ℂ := Z_ψ ∪ Z_inv
    refine ⟨Z_all.image (fun ρ => |ρ.im|), ?_, fun ρ hρ => Finset.mem_image_of_mem _ ?_⟩
    · have hc_img : (Z_all.image (fun ρ => |ρ.im|)).card ≤ Z_all.card := Finset.card_image_le
      have hc_u : Z_all.card ≤
          Z_p0.card + Z_p1.card + Z_n0.card + Z_n1.card +
            W_p0.card + W_p1.card + W_n0.card + W_n1.card := by
        have u0 := Finset.card_union_le Z_ψ Z_inv
        have u1 := Finset.card_union_le (Z_p0 ∪ Z_p1) (Z_n0 ∪ Z_n1)
        have u2 := Finset.card_union_le Z_p0 Z_p1
        have u3 := Finset.card_union_le Z_n0 Z_n1
        have w1 := Finset.card_union_le (W_p0 ∪ W_p1) (W_n0 ∪ W_n1)
        have w2 := Finset.card_union_le W_p0 W_p1
        have w3 := Finset.card_union_le W_n0 W_n1
        dsimp [Z_all, Z_ψ, Z_inv] at u0 u1 w1 ⊢; lia
      have h1 : ((Z_all.image (fun ρ => |ρ.im|)).card : ℝ) ≤
          (Z_p0.card : ℝ) + (Z_p1.card : ℝ) + (Z_n0.card : ℝ) + (Z_n1.card : ℝ) +
            (W_p0.card : ℝ) + (W_p1.card : ℝ) + (W_n0.card : ℝ) + (W_n1.card : ℝ) := by
        exact_mod_cast hc_img.trans hc_u
      have b0 := hcard_le ψ Z_p0 T (by rw [abs_of_nonneg (by linarith)]; linarith) hmp0 hcp0
      have b1 := hcard_le ψ Z_p1 (T + 1) (by rw [abs_of_nonneg (by linarith)]) hmp1 hcp1
      have bn0 := hcard_le ψ Z_n0 (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) hmn0 hcn0
      have bn1 := hcard_le ψ Z_n1 (-(T + 1)) (by rw [abs_neg, abs_of_nonneg (by linarith)]) hmn1 hcn1
      have c0 := hcard_le ψ⁻¹ W_p0 T (by rw [abs_of_nonneg (by linarith)]; linarith) hmw0 hcw0
      have c1 := hcard_le ψ⁻¹ W_p1 (T + 1) (by rw [abs_of_nonneg (by linarith)]) hmw1 hcw1
      have cn0 := hcard_le ψ⁻¹ W_n0 (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) hmwn0 hcwn0
      have cn1 := hcard_le ψ⁻¹ W_n1 (-(T + 1)) (by rw [abs_neg, abs_of_nonneg (by linarith)]) hmwn1 hcwn1
      linarith
    · dsimp [Z_all, Z_ψ, Z_inv]
      simp only [Finset.mem_union]
      tauto
  obtain ⟨T', hT1, hT2, hfar⟩ := exists_far_from_finset S_sym T
  refine ⟨T', hT1, hT2, fun χ hχ_choice x y hx1 hx2 hy => ?_⟩
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_nonneg (by linarith)
    · rw [abs_neg, abs_of_nonneg (by linarith)]
  have hχ_prim : χ.IsPrimitive := by
    rcases hχ_choice with rfl | rfl
    · exact hprim
    · exact hprim.inv
  have hχ_ne1 : χ ≠ 1 := by
    rcases hχ_choice with rfl | rfl
    · exact hψ
    · exact hψinv
  have hcrit_of_ball : ∀ (η : ℝ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (η : ℂ) * I) (29 / 16) →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2 := by
    intro η ρ hb hz
    have hre_pos : 0 < ρ.re := by
      have h1 := (Complex.abs_re_le_norm (ρ - ((2 : ℂ) + (η : ℂ) * I))).trans
        (by simpa [mem_closedBall, dist_eq_norm] using hb)
      rw [sub_re, abs_le] at h1; simp at h1; linarith
    have hre_lt1 : ρ.re < 1 := by
      by_contra hge1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (not_lt.mp hge1) hz
    exact hPrimLine f χ hχ_prim ρ hre_pos hre_lt1 hz
  have hmem_Ssym : ∀ ρ : ℂ, ρ ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) →
      DirichletCharacter.LFunction χ ρ = 0 → |ρ.im| ∈ S_sym := by
    intro ρ hb hz
    have hhalf := hcrit_of_ball y ρ hb hz
    apply hS_mem ρ
    rcases hχ_choice with rfl | rfl
    · rcases hy with rfl | rfl
      · rcases closedBall_cover_of_crit_zero' hT1 hT2 hhalf hb with hcov | hcov
        · exact Or.inl ((hZp0 ρ).mpr ⟨hcov, hz⟩)
        · exact Or.inr (Or.inl ((hZp1 ρ).mpr ⟨hcov, hz⟩))
      · have hcov_neg := closedBall_cover_of_crit_zero' (y₀ := -(T + 1)) (y := -T')
          (by linarith) (by linarith) hhalf hb
        have hshift_eq : ((-(T + 1) + 1 : ℝ) : ℂ) = ((-T : ℝ) : ℂ) := by push_cast; ring
        rcases hcov_neg with hcov | hcov
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((hZn1 ρ).mpr ⟨hcov, hz⟩))))
        · rw [hshift_eq] at hcov
          exact Or.inr (Or.inr (Or.inl ((hZn0 ρ).mpr ⟨hcov, hz⟩)))
    · rcases hy with rfl | rfl
      · rcases closedBall_cover_of_crit_zero' hT1 hT2 hhalf hb with hcov | hcov
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hWp0 ρ).mpr ⟨hcov, hz⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hWp1 ρ).mpr ⟨hcov, hz⟩))))))
      · have hcov_neg := closedBall_cover_of_crit_zero' (y₀ := -(T + 1)) (y := -T')
          (by linarith) (by linarith) hhalf hb
        have hshift_eq : ((-(T + 1) + 1 : ℝ) : ℂ) = ((-T : ℝ) : ℂ) := by push_cast; ring
        rcases hcov_neg with hcov | hcov
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hWn1 ρ).mpr ⟨hcov, hz⟩)))))))
        · rw [hshift_eq] at hcov
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hWn0 ρ).mpr ⟨hcov, hz⟩)))))))
  have hgap : ∀ ρ : ℂ, |ρ.im| ∈ S_sym → 1 / (258 * L_max) ≤ |ρ.im - y| := by
    intro ρ hmem_S
    have hf := hfar |ρ.im| hmem_S
    have hpos_S : 0 < 2 * ((S_sym.card : ℝ) + 1) := by
      have : (0 : ℝ) ≤ S_sym.card := Nat.cast_nonneg _; linarith
    have hden_le : 1 / (258 * L_max) ≤ 1 / (2 * ((S_sym.card : ℝ) + 1)) :=
      one_div_le_one_div_of_le hpos_S (by linarith)
    have hgap0 : 1 / (258 * L_max) ≤ |(|ρ.im| - T')| := hden_le.trans hf
    have hsmall : 1 / (258 * L_max) ≤ 2 :=
      ((div_le_one (by linarith)).mpr (by linarith)).trans (by norm_num)
    rcases hy with hy_eq | hy_eq <;> rw [hy_eq]
    · rcases le_or_gt 0 ρ.im with him | him
      · rwa [abs_of_nonneg him] at hgap0
      · have : 2 ≤ |ρ.im - T'| := by rw [abs_of_neg (by linarith)]; linarith
        exact hsmall.trans this
    · rcases le_or_gt ρ.im 0 with him | him
      · rw [abs_of_nonpos him] at hgap0
        have heq : |ρ.im - -T'| = |-ρ.im - T'| := by rw [← abs_neg]; congr 1; ring
        rwa [heq]
      · have : 2 ≤ |ρ.im - -T'| := by rw [abs_of_pos (by linarith)]; linarith
        exact hsmall.trans this
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_mem : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (7 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : s - ((2 : ℂ) + (y : ℂ) * I) = ((x - 2 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs_ne0 : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro h0
    have hs_29 : s ∈ closedBall ((2 : ℂ) + (y : ℂ) * I) (29 / 16) :=
      closedBall_subset_closedBall (by norm_num) hs_mem
    have hg := hgap s (hmem_Ssym s hs_29 h0)
    have him_s : s.im = y := by simp [s]
    rw [him_s, sub_self, abs_zero] at hg
    have hpos : 0 < 1 / (258 * L_max) := by positivity
    linarith
  refine ⟨hs_ne0, ?_⟩
  obtain ⟨Z₁, hZ₁, _, _, hc1, hder⟩ := local_expansion_LFunction_at_height χ hχ_ne1 y
  have hmain := hder s hs_mem hs_ne0
  have hLy_le : Real.log (f : ℝ) + Real.log (680 * (|y| + 2)) ≤ L_max := by
    dsimp [L_max]
    have hmono : Real.log (680 * (|y| + 2)) ≤ Real.log (680 * (T + 3)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hsum_le : ‖∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
      4128 * L_max ^ 2 := by
    calc ‖∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ Z₁, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z₁, (258 * L_max) *
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rcases (hZ₁ ρ).mp hρ with ⟨hρ_ball, hρ_zero⟩
          have hdist : 1 / (258 * L_max) ≤ ‖s - ρ‖ := by
            have h1 := Complex.abs_im_le_norm (s - ρ)
            have him_s : s.im = y := by simp [s]
            rw [sub_im, him_s, abs_sub_comm] at h1
            exact (hgap ρ (hmem_Ssym ρ hρ_ball hρ_zero)).trans h1
          have hpos_d : 0 < 1 / (258 * L_max) := by positivity
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ (lt_of_lt_of_le hpos_d hdist)]
          have hmul := mul_le_mul_of_nonneg_left hdist
            (show 0 ≤ (258 * L_max) * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              by positivity)
          have hcancel : ((258 * L_max) *
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) *
                (1 / (258 * L_max)) =
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
            field_simp [(show (0 : ℝ) < L_max by linarith).ne']
          linarith
      _ = (258 * L_max) *
            ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ (258 * L_max) * (16 * L_max) :=
          mul_le_mul_of_nonneg_left (hc1.trans (by linarith)) (by positivity)
      _ = 4128 * L_max ^ 2 := by ring
  have hmain_sq : 3750 * (Real.log (f : ℝ) + Real.log (680 * (|y| + 2))) ≤ 625 * L_max ^ 2 := by
    calc 3750 * (Real.log (f : ℝ) + Real.log (680 * (|y| + 2)))
        ≤ 3750 * L_max := mul_le_mul_of_nonneg_left hLy_le (by norm_num)
      _ = (625 * 6) * L_max := by ring
      _ ≤ (625 * L_max) * L_max :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_ge6 (by norm_num)) (by linarith)
      _ = 625 * L_max ^ 2 := by ring
  have htri := norm_add_le
    (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
      ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
  rw [sub_add_cancel] at htri
  linarith [sq_nonneg L_max]

private lemma exists_good_shift_height_completedLFunction {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            5010 * (Real.log (f : ℝ) + 14 + (M : ℝ)) ^ 2 := by
  obtain ⟨T', hT1, hT2, hpair⟩ := exists_good_shift_height_LFunction_pair ψ hprim hψ hPrimLine
    (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by lia : 2 ≤ M))
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  set B : ℝ := Real.log (f : ℝ) + 14 + (M : ℝ)
  have hB_ge18 : 18 ≤ B := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    dsimp [B]; linarith
  have hLmax_le : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤ B := by
    have h1 := log_680_height_le' ((M : ℝ) + 1)
    rw [abs_of_pos (by positivity)] at h1
    have h2 : (M : ℝ) + 1 + 2 = (M : ℝ) + 3 := by ring
    rw [h2] at h1
    dsimp [B]; linarith
  have hLmax_nn : 0 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) :=
    add_nonneg hlogf_nn (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M]))
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
    · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_ne0 : DirichletCharacter.completedLFunction ψ s ≠ 0 := by
    intro hc0
    rcases (completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine s).mp hc0 with ⟨hhalf, hLz⟩
    exact (hpair ψ (Or.inl rfl) x y (by simp [s] at hhalf; linarith) hx2 hy).1 hLz
  refine ⟨hs_ne0, ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) x with hxhalf | hxhalf
  · obtain ⟨hL_ne, hL_bd⟩ := hpair ψ (Or.inl rfl) x y (by linarith) hx2 hy
    rw [completedLFunction_logDeriv_eq_right ψ hψ (by dsimp [s]; simp; linarith) hL_ne]
    have hg_bd := norm_logDeriv_gammaFactor_half_strip_le ψ hxhalf hx2 (y := y)
    have hL_B : ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
        5000 * B ^ 2 :=
      hL_bd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLmax_nn hLmax_le 2) (by norm_num))
    have hg_B : ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
        6 + (M : ℝ) := by linarith [hg_bd, hy_abs, hT2]
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
      (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s)
    have hlin_sq : 6 + (M : ℝ) ≤ B ^ 2 := by
      have hMB : (M : ℝ) + 6 ≤ B := by dsimp [B]; linarith
      nlinarith
    nlinarith
  · have h1x_lo : 1 / 2 ≤ 1 - x := by linarith
    have h1x_hi : 1 - x ≤ 3 / 2 := by linarith
    have hny : -y = T' ∨ -y = -T' := by
      rcases hy with rfl | rfl
      · exact Or.inr rfl
      · rw [neg_neg]; exact Or.inl rfl
    have h1s_eq : 1 - s = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
      dsimp [s]; push_cast; ring
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub ψ hprim hψ hs_ne0
    have heq_neg : deriv (DirichletCharacter.completedLFunction ψ) s /
        DirichletCharacter.completedLFunction ψ s =
        -((Real.log (f : ℝ) : ℂ) +
          deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - s) /
            DirichletCharacter.completedLFunction ψ⁻¹ (1 - s)) := by
      linear_combination -hfe
    rw [heq_neg, norm_neg, h1s_eq]
    obtain ⟨hLinv_ne, hLinv_bd⟩ := hpair ψ⁻¹ (Or.inr rfl) (1 - x) (-y) (by linarith) h1x_hi hny
    rw [completedLFunction_logDeriv_eq_right ψ⁻¹ (inv_ne_one.mpr hψ)
      (by simp; linarith) hLinv_ne]
    have hg_bd := norm_logDeriv_gammaFactor_half_strip_le ψ⁻¹ h1x_lo h1x_hi (y := -y)
    have hLinv_B : ‖deriv (DirichletCharacter.LFunction ψ⁻¹)
          (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖ ≤
        5000 * B ^ 2 :=
      hLinv_bd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLmax_nn hLmax_le 2) (by norm_num))
    have hg_B : ‖deriv (DirichletCharacter.gammaFactor ψ⁻¹)
          (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖ ≤
        6 + (M : ℝ) := by rw [abs_neg] at hg_bd; linarith [hg_bd, hy_abs, hT2]
    have htri1 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) /
          DirichletCharacter.LFunction ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) /
          DirichletCharacter.gammaFactor ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))
    have htri2 := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn] at htri1
    have hlin_sq : Real.log (f : ℝ) + 6 + (M : ℝ) ≤ B ^ 2 := by
      have hleB : Real.log (f : ℝ) + 6 + (M : ℝ) ≤ B := by dsimp [B]; linarith
      nlinarith
    nlinarith

/-- **Bochner–Weil Critical-Line Zero-Sum Bound for Primitive Characters**:
for any primitive `ψ ≠ 1` modulo `f` under `PrimitiveDirichletLZerosOnLine`, ANY finite set `S`
of critical-line zeros of `LFunction ψ` satisfies
`∑ ρ ∈ S, m_ρ * ‖mellinBochner ρ‖ ≤ (3 / 2) * log f + 69`. -/
theorem bochner_zero_sum_bound_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * ‖mellinBochner ρ‖ ≤
      (3 / 2) * Real.log (f : ℝ) + 69 := by
  classical
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  have hgood : ∀ M : ℕ, 4 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            5010 * (Real.log (f : ℝ) + 14 + (M : ℝ)) ^ 2 :=
    fun M hM => exists_good_shift_height_completedLFunction ψ hprim hψ hPrimLine hM
  let Tseq : ℕ → ℝ := fun M => if hM : 4 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  let F_aux : ℂ → ℂ := fun w =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)) * mellinBochnerAux w
  let B : ℕ → ℝ := fun M => Real.log (f : ℝ) + 14 + (M : ℝ)
  let seqR : ℕ → ℝ := fun M =>
    Real.log (f : ℝ) *
      ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -Tseq M..Tseq M, mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ +
    69 +
    ((2 * 5010 * 2012) / Real.pi) * (B M ^ 2 / (M : ℝ) ^ 4)
  have htend_seqR : Tendsto seqR atTop
      (𝓝 (Real.log (f : ℝ) * ‖(bochnerAuxKernel 1 : ℂ)‖ + 69)) := by
    have ht1 := ((tendsto_left_edge_mellinBochnerAux Tseq hTseq_ge).norm).const_mul (Real.log (f : ℝ))
    have ht2 : Tendsto (fun M : ℕ => ((2 * 5010 * 2012) / Real.pi) * (B M ^ 2 / (M : ℝ) ^ 4))
        atTop (𝓝 0) := by
      have heq : (fun M : ℕ => ((2 * 5010 * 2012) / Real.pi) * (B M ^ 2 / (M : ℝ) ^ 4)) =
          fun M : ℕ => ((2 * 5010 * 2012) / Real.pi) *
            (((Real.log (f : ℝ) + 14) + 1 * (M : ℝ)) ^ 2 / (M : ℝ) ^ 4) := by
        ext M; dsimp [B]; ring
      rw [heq]
      simpa using (tendsto_quadratic_div_pow_four_zero (Real.log (f : ℝ) + 14) 1).const_mul
        ((2 * 5010 * 2012) / Real.pi)
    simpa [seqR, add_zero] using (ht1.add tendsto_const_nhds).add ht2
  have hlim_le : Real.log (f : ℝ) * ‖(bochnerAuxKernel 1 : ℂ)‖ + 69 ≤
      (3 / 2) * Real.log (f : ℝ) + 69 := by
    have hb1_nn : 0 ≤ bochnerAuxKernel 1 := by
      unfold bochnerAuxKernel
      rw [ite_eq_left_iff.mpr (fun hn => (hn zero_lt_one).elim)]
      exact div_nonneg (mul_nonneg (by positivity) (bochnerAuto_nonneg _)) bochnerNorm_pos.le
    rw [Complex.norm_real, Real.norm_of_nonneg hb1_nn]
    nlinarith [bochnerAuxKernel_one_le]
  refine (ge_of_tendsto htend_seqR ?_).trans hlim_le
  have hS_in : ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ S, |ρ.im| < (M : ℝ) :=
    eventually_abs_im_lt_natCast S
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hS_in] with M hM hS_M
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = Tseq M ∨ y = -Tseq M) →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((x : ℂ) + (y : ℂ) * I)‖ ≤
            5010 * B M ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge4 : 4 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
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
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => -1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc' hTM2 him1 him2,
      hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit_zero' hhalf) hLz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hLz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    have hc0 := (completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine ρ).mpr ⟨hhalf, hLz⟩
    exact (hS_iff ρ).mpr ⟨by linarith, by linarith, him.1, him.2, hc0⟩
  let m : ℂ → ℕ := analyticOrderNatAt (DirichletCharacter.LFunction ψ)
  let res : ℂ → ℂ := fun p => -((m p : ℂ) * mellinBochnerAux p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ),
      DirichletCharacter.completedLFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ hc0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases (completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine s).mp hc0 with ⟨hhalf, _⟩
    have hxlt1 : -1 / 2 < s.re := by linarith
    have hxlt2 : s.re < 3 / 2 := by linarith
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hh := (hTM_hor s.re (-T') hx1 hx2 (Or.inr rfl)).1
      have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hyeq1]
      rw [hs_bot] at hh; exact hh hc0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hh := (hTM_hor s.re T' hx1 hx2 (Or.inl rfl)).1
        have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by
          apply Complex.ext <;> simp [hyeq2]
        rw [hs_top] at hh; exact hh hc0
      · exact hsS ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hc0⟩)
  have hF_diff : DifferentiableOn ℂ F_aux
      ((Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ)) := by
    intro s hs
    have hne0 := hrect_ne0 s hs
    have hanC : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) s :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanC.deriv.differentiableAt.fun_div hanC.differentiableAt hne0).fun_neg).fun_mul
      (differentiable_mellinBochnerAux s)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_zeros, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, F_aux s = res p / (s - p) + g s := by
    intro p hp
    rcases (completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine p).mp ((hS_iff p).mp hp).2.2.2.2
      with ⟨hhalf, hLp0⟩
    have hp_re : 0 < p.re := by linarith
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hopen
    have hanG : AnalyticOnNhd ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} :=
      (differentiableOn_gammaFactor_rightHalf ψ).analyticOnNhd hopen
    have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := by
      intro hev
      have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_re_gt 0).isPreconnected hp_re hev
        (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
      have hlow := quarter_le_norm_LFunction_two_add_im ψ 0
      simp only [ofReal_zero, zero_mul, add_zero] at hlow
      rw [hzero2, Pi.zero_apply, norm_zero] at hlow; linarith
    obtain ⟨g₀, hg₀, hldL⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p hp_re) hnot_zero
    have hg_an : AnalyticAt ℂ
        (fun z => deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) p :=
      (hanG p hp_re).deriv.div (hanG p hp_re) (gammaFactor_ne_zero_of_re_pos ψ hp_re)
    have hldC : ∀ᶠ s in 𝓝[≠] p,
        deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
          (m p : ℂ) / (s - p) + (g₀ s +
            deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) := by
      filter_upwards [hldL, nhdsWithin_le_nhds (hopen.mem_nhds hp_re)] with s hs hs_pos
      rw [completedLFunction_logDeriv_eq_right ψ hψ hs_pos hs.1, hs.2, add_assoc]
    have han_aux : AnalyticAt ℂ mellinBochnerAux p :=
      differentiable_mellinBochnerAux.differentiableOn.analyticOnNhd isOpen_univ p (Set.mem_univ p)
    exact neg_mul_eq_residue_div_add_analytic (hg₀.add hg_an) han_aux hldC
  have hres_eq := residue_rectangle_simple_poles F_aux (-1 / 2) (3 / 2) (-T') T' S_zeros res
    (by norm_num) (by linarith)
    (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hF_diff hpoles
  have hshift := contour_vertical_shift_identity (-1 / 2) (3 / 2) (-T') T' F_aux
    (∑ p ∈ S_zeros, res p) hres_eq
  have hc_m12 : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  have hc_32 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hc_m12, hc_32] at hshift
  have hsum_pos : ∑ p ∈ S, (m p : ℝ) * ‖mellinBochner p‖ ≤
      ‖∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p‖ := by
    have hcrit_S : ∑ p ∈ S, (m p : ℝ) * ‖mellinBochner p‖ =
        ∑ p ∈ S, (m p : ℝ) * (mellinBochnerAux p).re := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
        have h := Complex.re_add_im p; rw [(hS p hp).1] at h; simpa using h.symm
      conv_lhs => rw [hpeq, norm_mellinBochner_crit_eq]
      conv_rhs => rw [hpeq]
    have hterm_nn : ∀ p ∈ S_zeros, 0 ≤ (m p : ℝ) * (mellinBochnerAux p).re := by
      intro p hp
      rcases (completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine p).mp
        ((hS_iff p).mp hp).2.2.2.2 with ⟨hhalf, _⟩
      have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
        have h := Complex.re_add_im p; rw [hhalf] at h; simpa using h.symm
      rw [hpeq]
      exact mul_nonneg (Nat.cast_nonneg _) (mellinBochnerAux_crit_re_nonneg p.im)
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p hp _ => hterm_nn p hp
    have hre_sum : ∑ p ∈ S_zeros, (m p : ℝ) * (mellinBochnerAux p).re =
        (∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcast : ((m p : ℂ) * mellinBochnerAux p).re = (m p : ℝ) * (mellinBochnerAux p).re := by
        rw [← Complex.ofReal_natCast, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact hcast.symm
    rw [hcrit_S]
    exact (hmono.trans_eq hre_sum).trans (Complex.re_le_norm _)
  have hres_neg : ∑ p ∈ S_zeros, res p = -∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p := by
    dsimp [res]; rw [Finset.sum_neg_distrib]
  have hsum_id : ∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p =
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_aux ((-1 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_aux ((3 / 2 : ℂ) + (y : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + (T' : ℂ) * I))) := by
    rw [hres_neg] at hshift; linear_combination hshift
  -- Split `F_aux (-1/2 + y*I)` using the functional equation:
  let g_inv : ℝ → ℂ := fun y =>
    (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((3 / 2 : ℂ) - (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ ((3 / 2 : ℂ) - (y : ℂ) * I)) *
      mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)
  have hleft_split : ∫ y : ℝ in -T'..T', F_aux ((-1 / 2 : ℂ) + (y : ℂ) * I) =
      (Real.log (f : ℝ) : ℂ) * (∫ y : ℝ in -T'..T', mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
        ∫ y : ℝ in -T'..T', g_inv y := by
    have hcongr : ∀ y : ℝ, F_aux ((-1 / 2 : ℂ) + (y : ℂ) * I) =
        (Real.log (f : ℝ) : ℂ) * mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I) + g_inv y := by
      intro y
      set w : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
      have hw_ne : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
        intro hc0
        have hh := ((completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine w).mp hc0).1
        simp [w] at hh; norm_num at hh
      have h1w : 1 - w = (3 / 2 : ℂ) - (y : ℂ) * I := by dsimp [w]; ring
      dsimp [F_aux, g_inv]
      rw [completedLFunction_neg_logDeriv_eq_one_sub ψ hprim hψ hw_ne, h1w, add_mul]
    have hc_m : Continuous (fun y : ℝ => mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)) :=
      differentiable_mellinBochnerAux.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hc_F : Continuous (fun y : ℝ => F_aux ((-1 / 2 : ℂ) + (y : ℂ) * I)) := by
      refine Continuous.mul ?_ hc_m
      refine (continuous_iff_continuousAt.mpr fun y => ?_).neg
      set w : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
      have hw_ne : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
        intro hc0
        have hh := ((completedLFunction_eq_zero_iff_crit ψ hprim hψ hPrimLine w).mp hc0).1
        simp [w] at hh; norm_num at hh
      have hanC : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) w :=
        (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
          isOpen_univ w (Set.mem_univ w)
      exact ContinuousAt.comp (g := fun z =>
        deriv (DirichletCharacter.completedLFunction ψ) z / DirichletCharacter.completedLFunction ψ z)
        (f := fun y : ℝ => (-1 / 2 : ℂ) + (y : ℂ) * I)
        (hanC.deriv.differentiableAt.fun_div hanC.differentiableAt hw_ne).continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hc_g : Continuous g_inv := by
      have heq : g_inv = fun y : ℝ => F_aux ((-1 / 2 : ℂ) + (y : ℂ) * I) -
          (Real.log (f : ℝ) : ℂ) * mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I) := by
        ext y; rw [hcongr y]; ring
      rw [heq]; exact hc_F.sub (continuous_const.mul hc_m)
    have hi_m : IntervalIntegrable
        (fun y : ℝ => (Real.log (f : ℝ) : ℂ) * mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I))
        volume (-T') T' :=
      (continuous_const.mul hc_m).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun y _ => hcongr y,
      intervalIntegral.integral_add hi_m (hc_g.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  -- Bound both `g_inv` and `F_aux (3/2 + y*I)` by `(4 + 7/4 + |y|/4) * ‖mellinBochnerAux (3/2 + y*I)‖`:
  have hvert_69 :
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', g_inv y) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_aux ((3 / 2 : ℂ) + (y : ℂ) * I))‖ ≤
        69 := by
    rcases integral_norm_mellinBochnerAux_bounds hT'_ge4 with ⟨hI1, hI2, _⟩
    have hc_M : Continuous (fun y : ℝ => ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) :=
      (differentiable_mellinBochnerAux.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm
    have hc_env : Continuous (fun y : ℝ =>
        (23 / 4 + |y| / 4) * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) :=
      (continuous_const.add (continuous_abs.div_const 4)).mul hc_M
    have henv_int : ∫ y : ℝ in -T'..T',
        (23 / 4 + |y| / 4) * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
        (23 / 4) * 29 + (1 / 4) * (759 / 4) := by
      have hi1 : IntervalIntegrable
          (fun y : ℝ => (23 / 4) * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume (-T') T' :=
        (hc_M.const_mul _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun y : ℝ => (1 / 4) * (|y| * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖)) volume (-T') T' :=
        ((continuous_abs.mul hc_M).const_mul _).intervalIntegrable _ _
      have hlin : (fun y : ℝ => (23 / 4 + |y| / 4) * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) =
          fun y : ℝ => (23 / 4) * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖ +
            (1 / 4) * (|y| * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
        ext y; ring
      rw [hlin, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hb_right : ‖∫ y : ℝ in -T'..T', F_aux ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
        (23 / 4) * 29 + (1 / 4) * (759 / 4) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        (hc_env.intervalIntegrable _ _)).trans henv_int
      refine Eventually.of_forall fun y _ => ?_
      set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
      have hs_re : s.re = 3 / 2 := by simp [s]
      have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by linarith)
      dsimp [F_aux]
      rw [norm_mul, norm_neg, completedLFunction_logDeriv_eq_right ψ hψ (by linarith) hL_ne]
      have htri := (norm_add_le _ _).trans (add_le_add
        (norm_logDeriv_LFunction_three_halves_le ψ y)
        (norm_logDeriv_gammaFactor_three_halves_le ψ y))
      exact mul_le_mul_of_nonneg_right (htri.trans_eq (by ring)) (norm_nonneg _)
    have hb_left : ‖∫ y : ℝ in -T'..T', g_inv y‖ ≤
        (23 / 4) * 29 + (1 / 4) * (759 / 4) := by
      have hcomp : ∫ y : ℝ in -T'..T', g_inv y = ∫ y : ℝ in -T'..T', g_inv (-y) := by
        simp
      rw [hcomp]
      refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        (hc_env.intervalIntegrable _ _)).trans henv_int
      refine Eventually.of_forall fun y _ => ?_
      set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
      have hs_re : s.re = 3 / 2 := by simp [s]
      have hs_eq : (3 / 2 : ℂ) - ((-y : ℝ) : ℂ) * I = s := by dsimp [s]; push_cast; ring
      have hm_eq : mellinBochnerAux ((-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * I) = mellinBochnerAux s := by
        have h1 := mellinBochnerAux_one_sub ((-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * I)
        have h2 : 1 - ((-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * I) = s := by dsimp [s]; push_cast; ring
        rw [h2] at h1; exact h1.symm
      have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
      have hLinv_ne : DirichletCharacter.LFunction ψ⁻¹ s ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by linarith)
      dsimp [g_inv]
      rw [hs_eq, hm_eq, norm_mul,
        completedLFunction_logDeriv_eq_right ψ⁻¹ hψinv (by linarith) hLinv_ne]
      have htri := (norm_add_le _ _).trans (add_le_add
        (norm_logDeriv_LFunction_three_halves_le ψ⁻¹ y)
        (norm_logDeriv_gammaFactor_three_halves_le ψ⁻¹ y))
      exact mul_le_mul_of_nonneg_right (htri.trans_eq (by ring)) (norm_nonneg _)
    have hpref : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1000 / 6282 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact one_div_two_pi_le
    have htri := (norm_sub_le _ _).trans (add_le_add
      ((norm_mul _ _).le.trans (mul_le_mul hpref hb_left (norm_nonneg _) (by norm_num)))
      ((norm_mul _ _).le.trans (mul_le_mul hpref hb_right (norm_nonneg _) (by norm_num))))
    linarith
  have hhor_bd :
      ‖(I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + (T' : ℂ) * I)))‖ ≤
        ((2 * 5010 * 2012) / Real.pi) * (B M ^ 2 / (M : ℝ) ^ 4) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
    have hT'_pos : 0 < T' := lt_of_lt_of_le hM_pos hTM1
    have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
        ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + (yr : ℂ) * I)‖ ≤
          (2 * 5010 * 2012) * (B M ^ 2 / (M : ℝ) ^ 4) := by
      intro yr hyr
      have hyr_abs : |yr| = T' := by
        rcases hyr with rfl | rfl
        · exact abs_of_pos hT'_pos
        · rw [abs_neg, abs_of_pos hT'_pos]
      have hyr_ne : yr ≠ 0 := fun h0 => by rw [h0, abs_zero] at hyr_abs; linarith
      have hpt : ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2),
          ‖F_aux ((x : ℂ) + (yr : ℂ) * I)‖ ≤ (5010 * 2012) * (B M ^ 2 / (M : ℝ) ^ 4) := by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have hld := (hTM_hor x yr hx.1.le hx.2 hyr).2
        have him : ((x : ℂ) + (yr : ℂ) * I).im = yr := by simp
        have hm4 := norm_mellinBochnerAux_le_div_pow_four (s := (x : ℂ) + (yr : ℂ) * I)
          (by simp; linarith [hx.1]) (by simp; exact hx.2) (by rw [him]; exact hyr_ne)
        rw [him] at hm4
        have hy4 : (M : ℝ) ^ 4 ≤ yr ^ 4 := by
          have h1 : |yr| ^ 4 = yr ^ 4 := by
            calc |yr| ^ 4 = (|yr| ^ 2) ^ 2 := by ring
              _ = (yr ^ 2) ^ 2 := by rw [sq_abs]
              _ = yr ^ 4 := by ring
          rw [← h1, hyr_abs]
          exact pow_le_pow_left₀ hM_pos.le hTM1 4
        have hm4' : ‖mellinBochnerAux ((x : ℂ) + (yr : ℂ) * I)‖ ≤ 2012 / (M : ℝ) ^ 4 :=
          hm4.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hM_pos 4) hy4)
        dsimp [F_aux]
        rw [norm_mul, norm_neg]
        calc ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (yr : ℂ) * I) /
                DirichletCharacter.completedLFunction ψ ((x : ℂ) + (yr : ℂ) * I)‖ *
              ‖mellinBochnerAux ((x : ℂ) + (yr : ℂ) * I)‖
            ≤ (5010 * B M ^ 2) * (2012 / (M : ℝ) ^ 4) :=
              mul_le_mul hld hm4' (norm_nonneg _) (by positivity)
          _ = (5010 * 2012) * (B M ^ 2 / (M : ℝ) ^ 4) := by ring
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have habs : |(3 / 2 : ℝ) - (-1 / 2)| = 2 := by norm_num
      rw [habs] at h1
      linarith
    have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnI]
    have hsub := (norm_sub_le _ _).trans
      (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
    calc (1 / (2 * Real.pi)) *
          ‖(∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + (T' : ℂ) * I))‖
        ≤ (1 / (2 * Real.pi)) * ((2 * 5010 * 2012) * (B M ^ 2 / (M : ℝ) ^ 4) +
            (2 * 5010 * 2012) * (B M ^ 2 / (M : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = ((2 * 5010 * 2012) / Real.pi) * (B M ^ 2 / (M : ℝ) ^ 4) := by
          field_simp [Real.pi_pos.ne']; ring
  have hrearr : ∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p =
      (Real.log (f : ℝ) : ℂ) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ y : ℝ in -T'..T', mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
        ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', g_inv y) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_aux ((3 / 2 : ℂ) + (y : ℂ) * I))) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + (T' : ℂ) * I))) := by
    rw [hsum_id, hleft_split]; ring
  have hlog_norm : ‖(Real.log (f : ℝ) : ℂ) *
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T', mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I))‖ =
      Real.log (f : ℝ) *
        ‖(1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ in -T'..T', mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
  have htri1 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) *
        ((1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ in -T'..T', mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
      ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', g_inv y) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_aux ((3 / 2 : ℂ) + (y : ℂ) * I))))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_aux ((x : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) *
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T', mellinBochnerAux ((-1 / 2 : ℂ) + (y : ℂ) * I)))
    ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', g_inv y) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_aux ((3 / 2 : ℂ) + (y : ℂ) * I)))
  rw [hrearr] at hsum_pos
  rw [hlog_norm] at htri2
  dsimp [seqR]
  linarith

/-! ### Part 4b: Entire `xi` Function & Critical-Line Zero-Sum Bound for `riemannZeta` -/

/-- Entire pole-free completed zeta function `xi(s) = s(s - 1) Λ₀(s) + 1` (`= s(s - 1) Γ_ℝ(s) ζ(s)`). -/
private def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_zero : xi 0 = 1 := by unfold xi; simp
private lemma xi_one : xi 1 = 1 := by unfold xi; simp

private lemma xi_eq_mul_riemannZeta {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = riemannZeta s * (s * (s - 1) * Gammaℝ s) := by
  have hs_ne0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs0
  have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hg_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have hdef := riemannZeta_def_of_ne_zero hs_ne0
  have hmul : riemannZeta s * Gammaℝ s = completedRiemannZeta s := by
    rw [hdef, div_mul_cancel₀ _ hg_ne]
  calc xi s = s * (s - 1) * completedRiemannZeta s := by
        unfold xi
        rw [completedRiemannZeta_eq s]
        field_simp [hs_ne0, h1s_ne0]; ring
    _ = s * (s - 1) * (riemannZeta s * Gammaℝ s) := by rw [hmul]
    _ = riemannZeta s * (s * (s - 1) * Gammaℝ s) := by ring

private lemma xi_eq_zero_iff_crit (hRH : CitedPremises.RiemannZetaZerosOnLine) (s : ℂ) :
    xi s = 0 ↔ (s.re = 1 / 2 ∧ s ≠ 1 ∧ riemannZeta s = 0) := by
  have hnot_triv : ∀ z : ℂ, 0 < z.re → ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    intro z hz ⟨n, hn⟩
    have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · intro hxi0
    rcases lt_or_ge 0 s.re with hs_pos | hs_np
    · have hs1 : s ≠ 1 := fun h1 => by rw [h1, xi_one] at hxi0; exact one_ne_zero hxi0
      have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs_pos
      have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hg_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs_pos
      rw [xi_eq_mul_riemannZeta hs_pos hs1, mul_eq_zero] at hxi0
      have hz : riemannZeta s = 0 :=
        hxi0.resolve_right (mul_ne_zero (mul_ne_zero hs0 hs1_sub) hg_ne)
      exact ⟨hRH s hz (hnot_triv s hs_pos) hs1, hs1, hz⟩
    · exfalso
      have hs0 : s ≠ 0 := fun h0 => by rw [h0, xi_zero] at hxi0; exact one_ne_zero hxi0
      have h1s_ge1 : 1 ≤ (1 - s).re := by simp; linarith
      have h1s_pos : 0 < (1 - s).re := by linarith
      have h1s_ne1 : 1 - s ≠ 1 := fun h => hs0 (sub_eq_self.mp h)
      have h1s_ne0 : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos h1s_pos
      have hxi1 := (xi_one_sub s).trans hxi0
      rw [xi_eq_mul_riemannZeta h1s_pos h1s_ne1, mul_eq_zero] at hxi1
      have hz1 : riemannZeta (1 - s) = 0 :=
        hxi1.resolve_right (mul_ne_zero (mul_ne_zero h1s_ne0 (sub_ne_zero.mpr h1s_ne1))
          (Gammaℝ_ne_zero_of_re_pos h1s_pos))
      have hhalf1 := hRH (1 - s) hz1 (hnot_triv (1 - s) h1s_pos) h1s_ne1
      linarith
  · rintro ⟨hhalf, hs1, hz⟩
    rw [xi_eq_mul_riemannZeta (by linarith) hs1, hz, zero_mul]

private lemma xi_logDeriv_eq_right {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1)
    (hz_ne : riemannZeta s ≠ 0) :
    deriv xi s / xi s =
      deriv riemannZeta s / riemannZeta s + 1 / s + 1 / (s - 1) +
        deriv Gammaℝ s / Gammaℝ s := by
  have hs_ne0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs0
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hg_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : xi =ᶠ[𝓝 s] fun w => riemannZeta w * (w * (w - 1) * Gammaℝ w) := by
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with w hw
    exact xi_eq_mul_riemannZeta hw.1 hw.2
  have hd_GR : DifferentiableAt ℂ Gammaℝ s := by
    have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
    exact (((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)).mul
      ((Complex.differentiableAt_Gamma (s / 2) (not_neg_nat_of_re_pos hs2)).comp s
        (differentiableAt_id.div_const 2))
  have hd_z : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hd_p : DifferentiableAt ℂ (fun w : ℂ => w * (w - 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.sub_const 1)
  change logDeriv xi s = _
  have hld : logDeriv xi s = logDeriv (fun w => riemannZeta w * ((w * (w - 1)) * Gammaℝ w)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hp_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs_ne0 hs_sub_ne
  have hpG_ne : (s * (s - 1)) * Gammaℝ s ≠ 0 := mul_ne_zero hp_ne hg_ne
  have step1 : logDeriv (fun w => riemannZeta w * ((w * (w - 1)) * Gammaℝ w)) s =
      logDeriv riemannZeta s + logDeriv (fun w => (w * (w - 1)) * Gammaℝ w) s :=
    logDeriv_fun_mul s hz_ne hpG_ne hd_z (hd_p.fun_mul hd_GR)
  have step2 : logDeriv (fun w => (w * (w - 1)) * Gammaℝ w) s =
      logDeriv (fun w => w * (w - 1)) s + logDeriv Gammaℝ s :=
    logDeriv_fun_mul s hp_ne hg_ne hd_p hd_GR
  have step3 : logDeriv (fun w => w * (w - 1)) s =
      logDeriv (fun w : ℂ => w) s + logDeriv (fun w : ℂ => w - 1) s :=
    logDeriv_fun_mul s hs_ne0 hs_sub_ne differentiableAt_id (differentiableAt_id.sub_const 1)
  have h1 : logDeriv (fun w : ℂ => w) s = 1 / s := by simp [logDeriv_apply]
  have h2 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    have hd : HasDerivAt (fun w : ℂ => w - 1) 1 s :=
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s 1)).congr_deriv (sub_zero 1)
    rw [logDeriv_apply, hd.deriv]
  rw [hld, step1, step2, step3, h1, h2, logDeriv_apply, logDeriv_apply]
  ring

private lemma xi_neg_logDeriv_eq_one_sub {w : ℂ} :
    -(deriv xi w / xi w) = deriv xi (1 - w) / xi (1 - w) := by
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hcomp := logDeriv_comp (f := xi) (g := fun u : ℂ => 1 - u) (x := z)
    (differentiable_xi (1 - z)) ((differentiableAt_const 1).sub differentiableAt_id)
  have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
    (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
  have hfun : (xi ∘ fun u : ℂ => 1 - u) = xi := funext xi_one_sub
  rw [hfun, hd_sub, h1z, logDeriv_apply, logDeriv_apply] at hcomp
  linear_combination -hcomp

private lemma exists_good_shift_height_xi (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (19 + 2 * (M : ℝ)) ^ 2 := by
  obtain ⟨T', hT1, hT2, hgood⟩ := exists_good_shift_height_zeta hRH
    (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by lia : 2 ≤ M))
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  set B : ℝ := 19 + 2 * (M : ℝ)
  have hB_ge27 : 27 ≤ B := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    dsimp [B]; linarith
  have hLmax_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ B := by
    have h1 := log_1440_height_sq_le' ((M : ℝ) + 1)
    rw [abs_of_pos (by positivity)] at h1
    have h2 : (M : ℝ) + 1 + 2 = (M : ℝ) + 3 := by ring
    rw [h2] at h1; dsimp [B]; linarith
  have hLmax_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) :=
    Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
    · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
  have hT'_ge4 : 4 ≤ T' := le_trans (by exact_mod_cast hM) hT1
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_ne0 : xi s ≠ 0 := by
    intro hxi0
    rcases (xi_eq_zero_iff_crit hRH s).mp hxi0 with ⟨hhalf, _, hz⟩
    exact (hgood x y (by simp [s] at hhalf; linarith) hx2 hy).1 hz
  refine ⟨hs_ne0, ?_⟩
  have hhalf_case : ∀ (u v : ℝ), 1 / 2 ≤ u → u ≤ 3 / 2 → (v = T' ∨ v = -T') →
      ‖deriv xi ((u : ℂ) + (v : ℂ) * I) / xi ((u : ℂ) + (v : ℂ) * I)‖ ≤ 3010 * B ^ 2 := by
    intro u v hu1 hu2 hv
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hv_abs : |v| = T' := by
      rcases hv with rfl | rfl
      · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
      · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
    have hw_ne1 : w ≠ 1 := fun h1 => by
      have him := congrArg Complex.im h1; simp [w] at him; rw [him, abs_zero] at hv_abs; linarith
    obtain ⟨hz_ne, hz_bd⟩ := hgood u v (by linarith) hu2 hv
    rw [xi_logDeriv_eq_right (by simp [w]; linarith) hw_ne1 hz_ne]
    have hz_B : ‖deriv riemannZeta w / riemannZeta w‖ ≤ 3000 * B ^ 2 :=
      hz_bd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLmax_nn hLmax_le 2) (by norm_num))
    have hp1 : ‖(1 : ℂ) / w‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ ‖w‖ := by
        have him := Complex.abs_im_le_norm w; simp [w] at him; linarith [hv_abs]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one h1)).mpr h1
    have hp2 : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ ‖w - 1‖ := by
        have him := Complex.abs_im_le_norm (w - 1); simp [w] at him; linarith [hv_abs]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one h1)).mpr h1
    have hg_bd := norm_logDeriv_Gammaℝ_half_strip_le hu1 (by linarith) (y := v)
    have hg_B : ‖deriv Gammaℝ w / Gammaℝ w‖ ≤ 6 + (M : ℝ) := by linarith [hg_bd, hv_abs, hT2]
    have htri1 := norm_add_le
      (deriv riemannZeta w / riemannZeta w + 1 / w + 1 / (w - 1))
      (deriv Gammaℝ w / Gammaℝ w)
    have htri2 := norm_add_le (deriv riemannZeta w / riemannZeta w + 1 / w) (1 / (w - 1))
    have htri3 := norm_add_le (deriv riemannZeta w / riemannZeta w) (1 / w)
    have hlin_sq : 8 + (M : ℝ) ≤ B ^ 2 := by
      have hMB : 8 + (M : ℝ) ≤ B := by dsimp [B]; linarith
      nlinarith
    nlinarith
  rcases le_or_gt (1 / 2 : ℝ) x with hxhalf | hxhalf
  · exact hhalf_case x y hxhalf hx2 hy
  · have hny : -y = T' ∨ -y = -T' := by
      rcases hy with rfl | rfl
      · exact Or.inr rfl
      · rw [neg_neg]; exact Or.inl rfl
    have h1s_eq : 1 - s = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by dsimp [s]; push_cast; ring
    have hfe := xi_neg_logDeriv_eq_one_sub (w := s)
    have heq : deriv xi s / xi s = -(deriv xi (1 - s) / xi (1 - s)) := by linear_combination -hfe
    rw [heq, norm_neg, h1s_eq]
    exact hhalf_case (1 - x) (-y) (by linarith) (by linarith) hny

private lemma analyticAt_xi_extra {p : ℂ} (hp_re : 0 < p.re) (hp_ne1 : p ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) / z + (1 : ℂ) / (z - 1) + deriv Gammaℝ z / Gammaℝ z) p := by
  have hp_ne0 : p ≠ 0 := Complex.ne_zero_of_re_pos hp_re
  have hanG : AnalyticAt ℂ Gammaℝ p :=
    (differentiableOn_Gammaℝ_rightHalf.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)) p hp_re
  have ha1 : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) / z) p :=
    analyticAt_const.fun_div analyticAt_id hp_ne0
  have ha2 : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) / (z - 1)) p :=
    analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hp_ne1)
  have ha3 : AnalyticAt ℂ (fun z : ℂ => deriv Gammaℝ z / Gammaℝ z) p :=
    hanG.deriv.fun_div hanG (Gammaℝ_ne_zero_of_re_pos hp_re)
  exact (ha1.fun_add ha2).fun_add ha3

private def F_xi_integrand (w : ℂ) : ℂ :=
  (-(deriv xi w / xi w)) * mellinBochnerAux w

private lemma vert_diff_F_xi_le_85 {T' : ℝ} (hT'_ge4 : 4 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_xi_integrand ((-1 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I))‖ ≤
      85 := by
  have hleft_eq_neg_right :
      ∫ y : ℝ in -T'..T', F_xi_integrand ((-1 / 2 : ℂ) + (y : ℂ) * I) =
        -∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I) := by
    have hcomp : ∫ y : ℝ in -T'..T', F_xi_integrand ((-1 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ in -T'..T', F_xi_integrand ((-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      have h1 := intervalIntegral.integral_comp_neg
        (fun y : ℝ => F_xi_integrand ((-1 / 2 : ℂ) + (y : ℂ) * I)) (a := -T') (b := T')
      rw [neg_neg] at h1
      exact h1.symm
    rw [hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    set w : ℂ := (-1 / 2 : ℂ) + ((-y : ℝ) : ℂ) * I
    have h1w : 1 - w = (3 / 2 : ℂ) + (y : ℂ) * I := by dsimp [w]; push_cast; ring
    dsimp [F_xi_integrand]
    rw [xi_neg_logDeriv_eq_one_sub (w := w), ← mellinBochnerAux_one_sub w, h1w]
    ring
  rcases integral_norm_mellinBochnerAux_bounds hT'_ge4 with ⟨hI1, hI2, hI3⟩
  have hc_M : Continuous (fun y : ℝ => ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) :=
    (differentiable_mellinBochnerAux.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm
  have hc_rat : Continuous (fun y : ℝ =>
      ‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    have c1 : Continuous (fun y : ℝ => ‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
      refine (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun y h0 => ?_).norm
      have hre := congrArg Complex.re h0; simp at hre
    have c2 : Continuous (fun y : ℝ => ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) := by
      refine (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun y h0 => ?_).norm
      have hre := congrArg Complex.re h0; simp at hre
    exact c1.add c2
  let env : ℝ → ℝ := fun y =>
    (23 / 4) * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖ +
      (1 / 4) * (|y| * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) +
      (‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) *
        ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖
  have hc_env : Continuous env :=
    ((hc_M.const_mul _).add ((continuous_abs.mul hc_M).const_mul _)).add (hc_rat.mul hc_M)
  have henv_int : ∫ y : ℝ in -T'..T', env y ≤ (23 / 4) * 29 + (1 / 4) * (759 / 4) + 142 / 3 := by
    have hi1 : IntervalIntegrable
        (fun y : ℝ => (23 / 4) * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume (-T') T' :=
      (hc_M.const_mul _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun y : ℝ => (1 / 4) * (|y| * ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖)) volume (-T') T' :=
      ((continuous_abs.mul hc_M).const_mul _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun y : ℝ =>
        (‖(1 : ℂ) / ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) *
          ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖) volume (-T') T' :=
      (hc_rat.mul hc_M).intervalIntegrable _ _
    dsimp [env]
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hb_right : ‖∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
      (23 / 4) * 29 + (1 / 4) * (759 / 4) + 142 / 3 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      (hc_env.intervalIntegrable _ _)).trans henv_int
    refine Eventually.of_forall fun y _ => ?_
    set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
    have hs_re : s.re = 3 / 2 := by simp [s]
    have hs_ne1 : s ≠ 1 := fun h1 => by have hre := congrArg Complex.re h1; rw [hs_re] at hre; norm_num at hre
    have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hs_sub1 : s - 1 = (1 / 2 : ℂ) + (y : ℂ) * I := by dsimp [s]; ring
    dsimp [F_xi_integrand, env]
    rw [norm_mul, norm_neg, xi_logDeriv_eq_right (by linarith) hs_ne1 hz_ne, hs_sub1]
    have htri1 := norm_add_le
      (deriv riemannZeta s / riemannZeta s + 1 / s + 1 / ((1 / 2 : ℂ) + (y : ℂ) * I))
      (deriv Gammaℝ s / Gammaℝ s)
    have htri2 := norm_add_le (deriv riemannZeta s / riemannZeta s + 1 / s)
      (1 / ((1 / 2 : ℂ) + (y : ℂ) * I))
    have htri3 := norm_add_le (deriv riemannZeta s / riemannZeta s) (1 / s)
    have hz4 := norm_logDeriv_zeta_three_halves_le y
    have hg4 := norm_logDeriv_Gammaℝ_three_halves_le y
    have hsum_ld : ‖deriv riemannZeta s / riemannZeta s + 1 / s +
        1 / ((1 / 2 : ℂ) + (y : ℂ) * I) + deriv Gammaℝ s / Gammaℝ s‖ ≤
        23 / 4 + |y| / 4 + (‖(1 : ℂ) / s‖ + ‖(1 : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * I)‖) := by
      linarith
    exact (mul_le_mul_of_nonneg_right hsum_ld (norm_nonneg _)).trans_eq (by ring)
  rw [hleft_eq_neg_right]
  have h2 : (1 / (2 * (Real.pi : ℂ))) * (-∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I)) =
      -(1 / (Real.pi : ℂ)) * ∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    set J : ℂ := ∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I)
    field_simp [hpi_ne]; ring
  rw [h2, norm_mul, norm_neg]
  have hpref : ‖(1 / (Real.pi : ℂ))‖ ≤ 1000 / 3141 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact one_div_pi_le
  have hm := mul_le_mul hpref hb_right (norm_nonneg _) (by norm_num)
  linarith

private lemma horiz_diff_F_xi_le {M : ℕ} {T' Bval : ℝ} (hM : 4 ≤ M) (hTM1 : (M : ℝ) ≤ T')
    (hTM_hor : ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
      xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
        ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3010 * Bval ^ 2) :
    ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((2 * 3010 * 2012) / Real.pi) * (Bval ^ 2 / (M : ℝ) ^ 4) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  have hT'_pos : 0 < T' := lt_of_lt_of_le hM_pos hTM1
  have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + (yr : ℂ) * I)‖ ≤
        (2 * 3010 * 2012) * (Bval ^ 2 / (M : ℝ) ^ 4) := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT'_pos
      · rw [abs_neg, abs_of_pos hT'_pos]
    have hyr_ne : yr ≠ 0 := fun h0 => by rw [h0, abs_zero] at hyr_abs; linarith
    have hpt : ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2),
        ‖F_xi_integrand ((x : ℂ) + (yr : ℂ) * I)‖ ≤ (3010 * 2012) * (Bval ^ 2 / (M : ℝ) ^ 4) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hld := (hTM_hor x yr hx.1.le hx.2 hyr).2
      have him : ((x : ℂ) + (yr : ℂ) * I).im = yr := by simp
      have hm4 := norm_mellinBochnerAux_le_div_pow_four (s := (x : ℂ) + (yr : ℂ) * I)
        (by simp; linarith [hx.1]) (by simp; exact hx.2) (by rw [him]; exact hyr_ne)
      rw [him] at hm4
      have hy4 : (M : ℝ) ^ 4 ≤ yr ^ 4 := by
        have h1 : |yr| ^ 4 = yr ^ 4 := by
          calc |yr| ^ 4 = (|yr| ^ 2) ^ 2 := by ring
            _ = (yr ^ 2) ^ 2 := by rw [sq_abs]
            _ = yr ^ 4 := by ring
        rw [← h1, hyr_abs]
        exact pow_le_pow_left₀ hM_pos.le hTM1 4
      have hm4' : ‖mellinBochnerAux ((x : ℂ) + (yr : ℂ) * I)‖ ≤ 2012 / (M : ℝ) ^ 4 :=
        hm4.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hM_pos 4) hy4)
      dsimp [F_xi_integrand]
      rw [norm_mul, norm_neg]
      calc ‖deriv xi ((x : ℂ) + (yr : ℂ) * I) / xi ((x : ℂ) + (yr : ℂ) * I)‖ *
            ‖mellinBochnerAux ((x : ℂ) + (yr : ℂ) * I)‖
          ≤ (3010 * Bval ^ 2) * (2012 / (M : ℝ) ^ 4) :=
            mul_le_mul hld hm4' (norm_nonneg _) (by positivity)
        _ = (3010 * 2012) * (Bval ^ 2 / (M : ℝ) ^ 4) := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs : |(3 / 2 : ℝ) - (-1 / 2)| = 2 := by norm_num
    rw [habs] at h1
    exact h1.trans_eq (by ring)
  have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnI]
  have hsub := (norm_sub_le _ _).trans
    (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
  calc (1 / (2 * Real.pi)) *
        ‖(∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + (T' : ℂ) * I))‖
      ≤ (1 / (2 * Real.pi)) * ((2 * 3010 * 2012) * (Bval ^ 2 / (M : ℝ) ^ 4) +
          (2 * 3010 * 2012) * (Bval ^ 2 / (M : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = ((2 * 3010 * 2012) / Real.pi) * (Bval ^ 2 / (M : ℝ) ^ 4) := by
        field_simp [Real.pi_pos.ne']; ring

/-- **Bochner–Weil Critical-Line Zero-Sum Bound for `riemannZeta`**:
under `RiemannZetaZerosOnLine`, ANY finite set `S` of critical-line zeros of `riemannZeta` satisfies
`∑ ρ ∈ S, m_ρ * ‖mellinBochner ρ‖ ≤ 85`. -/
theorem bochner_zero_sum_bound_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖mellinBochner ρ‖ ≤ 85 := by
  classical
  have hgood : ∀ M : ℕ, 4 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = T' ∨ y = -T') →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * (19 + 2 * (M : ℝ)) ^ 2 :=
    fun M hM => exists_good_shift_height_xi hRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 4 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  let B : ℕ → ℝ := fun M => 19 + 2 * (M : ℝ)
  let seqR : ℕ → ℝ := fun M => 85 + ((2 * 3010 * 2012) / Real.pi) * (B M ^ 2 / (M : ℝ) ^ 4)
  have htend_seqR : Tendsto seqR atTop (𝓝 85) := by
    simpa [seqR, B, add_zero] using tendsto_const_nhds.add
      ((tendsto_quadratic_div_pow_four_zero 19 2).const_mul ((2 * 3010 * 2012) / Real.pi))
  refine ge_of_tendsto htend_seqR ?_
  have hS_in : ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ S, |ρ.im| < (M : ℝ) :=
    eventually_abs_im_lt_natCast S
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hS_in] with M hM hS_M
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), -1 / 2 ≤ x → x ≤ 3 / 2 → (y = Tseq M ∨ y = -Tseq M) →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            3010 * B M ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge4 : 4 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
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
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => -1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ xi ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 2 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ xi ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hxi0⟩
    rcases (xi_eq_zero_iff_crit hRH ρ).mp hxi0 with ⟨hhalf, hne1, hz⟩
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc' hTM2 him1 him2,
      hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit_zero' hhalf) hne1 hz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hne1, hz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    have hxi0 := (xi_eq_zero_iff_crit hRH ρ).mpr ⟨hhalf, hne1, hz⟩
    exact (hS_iff ρ).mpr ⟨by linarith, by linarith, him.1, him.2, hxi0⟩
  let m : ℂ → ℕ := analyticOrderNatAt riemannZeta
  let res : ℂ → ℂ := fun p => -((m p : ℂ) * mellinBochnerAux p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ),
      xi s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ hxi0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases (xi_eq_zero_iff_crit hRH s).mp hxi0 with ⟨hhalf, _, _⟩
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hh := (hTM_hor s.re (-T') hx1 hx2 (Or.inr rfl)).1
      have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hyeq1]
      rw [hs_bot] at hh; exact hh hxi0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hh := (hTM_hor s.re T' hx1 hx2 (Or.inl rfl)).1
        have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by
          apply Complex.ext <;> simp [hyeq2]
        rw [hs_top] at hh; exact hh hxi0
      · exact hsS ((hS_iff s).mpr ⟨by linarith, by linarith, hylt1, hylt2, hxi0⟩)
  have hF_diff : DifferentiableOn ℂ F_xi_integrand
      ((Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ)) := by
    intro s hs
    have hne0 := hrect_ne0 s hs
    have hanX : AnalyticAt ℂ xi s :=
      differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)
    exact (((hanX.deriv.differentiableAt.fun_div hanX.differentiableAt hne0).fun_neg).fun_mul
      (differentiable_mellinBochnerAux s)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_zeros, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, F_xi_integrand s = res p / (s - p) + g s := by
    intro p hp
    rcases (xi_eq_zero_iff_crit hRH p).mp ((hS_iff p).mp hp).2.2.2.2 with ⟨hhalf, hp_ne1, _⟩
    have hp_re : 0 < p.re := by linarith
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
    obtain ⟨g₀, hg₀, hldZ⟩ := logDeriv_eq_order_div_add_analytic _ p
      (analyticOn_riemannZeta p hp_ne1) hnot_zero
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    have han_extra := analyticAt_xi_extra hp_re hp_ne1
    have hldX : ∀ᶠ s in 𝓝[≠] p,
        deriv xi s / xi s = (m p : ℂ) / (s - p) +
          (g₀ s + ((1 : ℂ) / s + (1 : ℂ) / (s - 1) + deriv Gammaℝ s / Gammaℝ s)) := by
      filter_upwards [hldZ, nhdsWithin_le_nhds (hopen.mem_nhds ⟨hp_re, hp_ne1⟩)] with s hs hs_mem
      rw [xi_logDeriv_eq_right hs_mem.1 hs_mem.2 hs.1, hs.2]
      ring
    have han_aux : AnalyticAt ℂ mellinBochnerAux p :=
      differentiable_mellinBochnerAux.differentiableOn.analyticOnNhd isOpen_univ p (Set.mem_univ p)
    exact neg_mul_eq_residue_div_add_analytic (hg₀.fun_add han_extra) han_aux hldX
  have hres_eq := residue_rectangle_simple_poles F_xi_integrand (-1 / 2) (3 / 2) (-T') T' S_zeros res
    (by norm_num) (by linarith)
    (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hF_diff hpoles
  have hshift := contour_vertical_shift_identity (-1 / 2) (3 / 2) (-T') T' F_xi_integrand
    (∑ p ∈ S_zeros, res p) hres_eq
  have hc_m12 : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  have hc_32 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hc_m12, hc_32] at hshift
  have hsum_pos : ∑ p ∈ S, (m p : ℝ) * ‖mellinBochner p‖ ≤
      ‖∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p‖ := by
    have hcrit_S : ∑ p ∈ S, (m p : ℝ) * ‖mellinBochner p‖ =
        ∑ p ∈ S, (m p : ℝ) * (mellinBochnerAux p).re := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
        have h := Complex.re_add_im p; rw [(hS p hp).1] at h; simpa using h.symm
      conv_lhs => rw [hpeq, norm_mellinBochner_crit_eq]
      conv_rhs => rw [hpeq]
    have hterm_nn : ∀ p ∈ S_zeros, 0 ≤ (m p : ℝ) * (mellinBochnerAux p).re := by
      intro p hp
      rcases (xi_eq_zero_iff_crit hRH p).mp ((hS_iff p).mp hp).2.2.2.2 with ⟨hhalf, _, _⟩
      have hpeq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
        have h := Complex.re_add_im p; rw [hhalf] at h; simpa using h.symm
      rw [hpeq]
      exact mul_nonneg (Nat.cast_nonneg _) (mellinBochnerAux_crit_re_nonneg p.im)
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p hp _ => hterm_nn p hp
    have hre_sum : ∑ p ∈ S_zeros, (m p : ℝ) * (mellinBochnerAux p).re =
        (∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Complex.ofReal_natCast, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [hcrit_S]
    exact (hmono.trans_eq hre_sum).trans (Complex.re_le_norm _)
  have hres_neg : ∑ p ∈ S_zeros, res p = -∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p := by
    dsimp [res]; rw [Finset.sum_neg_distrib]
  have hsum_id : ∑ p ∈ S_zeros, (m p : ℂ) * mellinBochnerAux p =
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_xi_integrand ((-1 / 2 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + (T' : ℂ) * I))) := by
    rw [hres_neg] at hshift; linear_combination hshift
  have hvert_85 := vert_diff_F_xi_le_85 hT'_ge4
  have hhor_bd := horiz_diff_F_xi_le hM hTM1 hTM_hor
  rw [hsum_id] at hsum_pos
  have htri := norm_add_le
    ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_xi_integrand ((-1 / 2 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_xi_integrand ((3 / 2 : ℂ) + (y : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-1 / 2 : ℝ)..(3 / 2), F_xi_integrand ((x : ℂ) + (T' : ℂ) * I))))
  dsimp [seqR]
  linarith

/-! ### Part 5: Asymptotic Contour & Composite-Modulus Assembly (`X₀ = 10 ^ 40`) -/

private lemma rpow_le_of_pow_le {a b : ℝ} {n : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hn : n ≠ 0)
    (hpow : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hpow (pow_lt_pow_left₀ hlt hb hn)

private lemma rpow_third_le_large_x {x : ℝ} (hx : (10 : ℝ) ^ (40 : ℕ) ≤ x) :
    x ^ (1 / 3 : ℝ) ≤ (1 / 1000) * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine rpow_le_of_pow_le (n := 6) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
  have hl : (x ^ (1 / 3 : ℝ)) ^ (6 : ℕ) = x ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hr : ((1 / 1000 : ℝ) * Real.sqrt x) ^ (6 : ℕ) = (1 / (10 : ℝ) ^ (18 : ℕ)) * x ^ (3 : ℕ) := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [hl, hr]
  have hx18 : (10 : ℝ) ^ (18 : ℕ) ≤ x := le_trans (by norm_num) hx
  have hx2_nn : 0 ≤ x ^ (2 : ℕ) := sq_nonneg x
  nlinarith

private lemma rpow_quarter_bounds_large_x {x : ℝ} {f : ℕ} [NeZero f]
    (hx : (10 : ℝ) ^ (40 : ℕ) ≤ x) (hf : (f : ℝ) ≤ Real.sqrt x) :
    x ^ (1 / 4 : ℝ) ≤ (1 / (10 : ℝ) ^ (10 : ℕ)) * Real.sqrt x ∧
      x ^ (1 / 4 : ℝ) * Real.log (f : ℝ) ≤ (2 / (10 : ℝ) ^ (8 : ℕ)) * Real.sqrt x ∧
      Real.log (f : ℝ) ≤ (20 / (10 : ℝ) ^ (19 : ℕ)) * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (NeZero.pos f)
  have hq : x ^ (1 / 4 : ℝ) ≤ (1 / (10 : ℝ) ^ (10 : ℕ)) * Real.sqrt x := by
    refine rpow_le_of_pow_le (n := 4) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
    have hl : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (10 : ℕ)) * Real.sqrt x) ^ (4 : ℕ) =
        (1 / (10 : ℝ) ^ (40 : ℕ)) * x ^ (2 : ℕ) := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hl, hr]
    nlinarith
  have hlogf : Real.log (f : ℝ) ≤ 20 * x ^ (1 / 40 : ℝ) := by
    have h1 : Real.log (f : ℝ) ≤ Real.log (Real.sqrt x) := Real.log_le_log hf_pos hf
    have hsqrt_eq : Real.sqrt x = (x ^ (1 / 40 : ℝ)) ^ (20 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hsqrt_eq, Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 40 : ℝ))
    norm_num at h1; linarith
  have hx11_40 : x ^ (11 / 40 : ℝ) ≤ (1 / (10 : ℝ) ^ (9 : ℕ)) * Real.sqrt x := by
    refine rpow_le_of_pow_le (n := 40) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
    have hl : (x ^ (11 / 40 : ℝ)) ^ (40 : ℕ) = x ^ (11 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      rw [show (11 / 40 : ℝ) * ((40 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hr : ((1 / (10 : ℝ) ^ (9 : ℕ)) * Real.sqrt x) ^ (40 : ℕ) =
        (1 / ((10 : ℝ) ^ (9 : ℕ)) ^ (40 : ℕ)) * (x ^ (11 : ℕ) * x ^ (9 : ℕ)) := by
      rw [mul_pow, one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
      rw [show (1 / 2 : ℝ) * ((40 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hl, hr]
    have hpow_eq : ((10 : ℝ) ^ (9 : ℕ)) ^ (40 : ℕ) = ((10 : ℝ) ^ (40 : ℕ)) ^ (9 : ℕ) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hx9 : ((10 : ℝ) ^ (9 : ℕ)) ^ (40 : ℕ) ≤ x ^ (9 : ℕ) :=
      hpow_eq.trans_le (pow_le_pow_left₀ (by positivity) hx 9)
    have h1 : 1 ≤ (1 / ((10 : ℝ) ^ (9 : ℕ)) ^ (40 : ℕ)) * x ^ (9 : ℕ) := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]
      exact hx9
    calc x ^ (11 : ℕ) = 1 * x ^ (11 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / ((10 : ℝ) ^ (9 : ℕ)) ^ (40 : ℕ)) * x ^ (9 : ℕ)) * x ^ (11 : ℕ) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hx_pos.le 11)
      _ = (1 / ((10 : ℝ) ^ (9 : ℕ)) ^ (40 : ℕ)) * (x ^ (11 : ℕ) * x ^ (9 : ℕ)) := by ring
  have hx1_40 : x ^ (1 / 40 : ℝ) ≤ (1 / (10 : ℝ) ^ (19 : ℕ)) * Real.sqrt x := by
    refine rpow_le_of_pow_le (n := 40) (Real.rpow_nonneg hx_pos.le _) (by positivity) (by norm_num) ?_
    have hl : (x ^ (1 / 40 : ℝ)) ^ (40 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / (10 : ℝ) ^ (19 : ℕ)) * Real.sqrt x) ^ (40 : ℕ) =
        (1 / ((10 : ℝ) ^ (19 : ℕ)) ^ (40 : ℕ)) * (x * x ^ (19 : ℕ)) := by
      rw [mul_pow, one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]
      rw [show (1 / 2 : ℝ) * ((40 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hl, hr]
    have hpow_eq : ((10 : ℝ) ^ (19 : ℕ)) ^ (40 : ℕ) = ((10 : ℝ) ^ (40 : ℕ)) ^ (19 : ℕ) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hx19 : ((10 : ℝ) ^ (19 : ℕ)) ^ (40 : ℕ) ≤ x ^ (19 : ℕ) :=
      hpow_eq.trans_le (pow_le_pow_left₀ (by positivity) hx 19)
    have h1 : 1 ≤ (1 / ((10 : ℝ) ^ (19 : ℕ)) ^ (40 : ℕ)) * x ^ (19 : ℕ) := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]
      exact hx19
    calc x = 1 * x := (one_mul _).symm
      _ ≤ ((1 / ((10 : ℝ) ^ (19 : ℕ)) ^ (40 : ℕ)) * x ^ (19 : ℕ)) * x :=
          mul_le_mul_of_nonneg_right h1 hx_pos.le
      _ = (1 / ((10 : ℝ) ^ (19 : ℕ)) ^ (40 : ℕ)) * (x * x ^ (19 : ℕ)) := by ring
  refine ⟨hq, ?_, ?_⟩
  · calc x ^ (1 / 4 : ℝ) * Real.log (f : ℝ)
        ≤ x ^ (1 / 4 : ℝ) * (20 * x ^ (1 / 40 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogf (Real.rpow_nonneg hx_pos.le _)
      _ = 20 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 40 : ℝ)) := by ring
      _ = 20 * x ^ (11 / 40 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; congr 2; norm_num
      _ ≤ 20 * ((1 / (10 : ℝ) ^ (9 : ℕ)) * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hx11_40 (by norm_num)
      _ = (2 / (10 : ℝ) ^ (8 : ℕ)) * Real.sqrt x := by ring
  · linarith

private lemma sum_not_prime_vonMangoldt_le_large_x {x : ℝ} (hx : (10 : ℝ) ^ (40 : ℕ) ≤ x) :
    ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime), Λ n ≤
      (3 / 2) * Real.sqrt x := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 ≤ x := by linarith
  have hset : (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime) =
      (Finset.Ioc 0 (Nat.floor x)).filter (fun n => ¬ n.Prime) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; lia
  rw [hset, ← Chebyshev.psi_sub_theta_eq_sum_not_prime x]
  have hpsi_le : ∀ α : ℝ, 0 < α → α ≤ 1 / 3 → Chebyshev.psi (x ^ α) ≤ 6 * x ^ (1 / 3 : ℝ) := by
    intro α _ hα
    have hrp_nn : 0 ≤ x ^ α := Real.rpow_nonneg hx0 α
    have h1 := Chebyshev.psi_le_const_mul_self hrp_nn
    have hexp : x ^ α ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hα
    calc Chebyshev.psi (x ^ α) ≤ (Real.log 4 + 4) * x ^ α := h1
      _ ≤ 6 * x ^ (1 / 3 : ℝ) :=
        mul_le_mul (by linarith [log_four_le_seven_fifths]) hexp hrp_nn (by norm_num)
  have hmain := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hsub := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x ^ (1 / 2 : ℝ))
  simp only [one_div] at hmain hsub
  rw [← Real.rpow_mul hx0, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0] at hsub
  have ht_sqrt : Chebyshev.theta (x ^ (2⁻¹ : ℝ)) ≤ (7 / 5) * Real.sqrt x := by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)).trans
      (mul_le_mul_of_nonneg_right log_four_le_seven_fifths (Real.sqrt_nonneg x))
  have p3 := hpsi_le (3⁻¹ : ℝ) (by norm_num) (by norm_num)
  have p5 := hpsi_le (5⁻¹ : ℝ) (by norm_num) (by norm_num)
  have p4 := hpsi_le (2⁻¹ * 2⁻¹ : ℝ) (by norm_num) (by norm_num)
  have p6 := hpsi_le (2⁻¹ * 3⁻¹ : ℝ) (by norm_num) (by norm_num)
  have p10 := hpsi_le (2⁻¹ * 5⁻¹ : ℝ) (by norm_num) (by norm_num)
  have hx3 := rpow_third_le_large_x hx
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

private lemma abs_smoothedThetaAll_sub_psi_le_bochner {x : ℝ} (hx : (10 : ℝ) ^ (40 : ℕ) ≤ x) :
    |CitedPremises.smoothedThetaAll bochnerKernel x - smoothedPsiAll bochnerKernel x| ≤
      8 * Real.sqrt x := by
  rw [abs_sub_comm]
  unfold smoothedPsiAll CitedPremises.smoothedThetaAll
  have hfilt : (Finset.range (Nat.floor x + 1)).filter Nat.Prime =
      (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨hlt, hpr⟩ => ⟨⟨hpr.pos, Nat.lt_succ_iff.mp hlt⟩, hpr⟩,
      fun ⟨⟨_, hle⟩, hpr⟩ => ⟨Nat.lt_succ_iff.mpr hle, hpr⟩⟩
  rw [hfilt]
  have hprime_eq :
      ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime,
          Real.log (p : ℝ) * bochnerKernel ((p : ℝ) / x) =
        ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime,
          (Λ p) * bochnerKernel ((p : ℝ) / x) :=
    Finset.sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  rw [hprime_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.Icc 1 (Nat.floor x)) Nat.Prime (fun n => (Λ n) * bochnerKernel ((n : ℝ) / x))
  have hdiff :
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), (Λ n) * bochnerKernel ((n : ℝ) / x)) -
        (∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (Λ p) * bochnerKernel ((p : ℝ) / x)) =
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime),
        (Λ n) * bochnerKernel ((n : ℝ) / x) := by linarith
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (bochnerKernel_nonneg _))]
  have hsum_le :
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime),
          (Λ n) * bochnerKernel ((n : ℝ) / x) ≤
        (47 / 10) * ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime), Λ n := by
    calc ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime),
            (Λ n) * bochnerKernel ((n : ℝ) / x)
        ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime), (Λ n) * (47 / 10) :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (bochnerKernel_le _) ArithmeticFunction.vonMangoldt_nonneg
      _ = (47 / 10) * ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime), Λ n := by
          rw [← Finset.sum_mul, mul_comm]
  have h1 := sum_not_prime_vonMangoldt_le_large_x hx
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

private lemma norm_smoothedThetaChar_sub_psi_le_bochner {x : ℝ} (hx : (10 : ℝ) ^ (40 : ℕ) ≤ x)
    {d : ℕ} (χ : DirichletCharacter ℂ d) :
    ‖CitedPremises.smoothedThetaChar bochnerKernel x χ - smoothedPsiChar bochnerKernel x χ‖ ≤
      8 * Real.sqrt x := by
  rw [norm_sub_rev]
  unfold smoothedPsiChar CitedPremises.smoothedThetaChar
  have hfilt : (Finset.range (Nat.floor x + 1)).filter Nat.Prime =
      (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨hlt, hpr⟩ => ⟨⟨hpr.pos, Nat.lt_succ_iff.mp hlt⟩, hpr⟩,
      fun ⟨⟨_, hle⟩, hpr⟩ => ⟨Nat.lt_succ_iff.mpr hle, hpr⟩⟩
  rw [hfilt]
  have hprime_eq :
      ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime,
          ((Real.log (p : ℝ) * bochnerKernel ((p : ℝ) / x) : ℝ) : ℂ) * χ p =
        ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime,
          (((Λ p) * bochnerKernel ((p : ℝ) / x) : ℝ) : ℂ) * χ p :=
    Finset.sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  rw [hprime_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.Icc 1 (Nat.floor x)) Nat.Prime
    (fun n => (((Λ n) * bochnerKernel ((n : ℝ) / x) : ℝ) : ℂ) * χ n)
  have hdiff :
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), (((Λ n) * bochnerKernel ((n : ℝ) / x) : ℝ) : ℂ) * χ n) -
        (∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime,
          (((Λ p) * bochnerKernel ((p : ℝ) / x) : ℝ) : ℂ) * χ p) =
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime),
        (((Λ n) * bochnerKernel ((n : ℝ) / x) : ℝ) : ℂ) * χ n := by
    linear_combination hsplit.symm
  rw [hdiff]
  have hsum_le :
      ‖∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime),
          (((Λ n) * bochnerKernel ((n : ℝ) / x) : ℝ) : ℂ) * χ n‖ ≤
        (47 / 10) * ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime), Λ n := by
    calc ‖∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime),
            (((Λ n) * bochnerKernel ((n : ℝ) / x) : ℝ) : ℂ) * χ n‖
        ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime),
            ‖(((Λ n) * bochnerKernel ((n : ℝ) / x) : ℝ) : ℂ) * χ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime), (Λ n) * (47 / 10) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hnn : 0 ≤ (Λ n) * bochnerKernel ((n : ℝ) / x) :=
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (bochnerKernel_nonneg _)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          exact (mul_le_of_le_one_right hnn (χ.norm_le_one _)).trans
            (mul_le_mul_of_nonneg_left (bochnerKernel_le _) ArithmeticFunction.vonMangoldt_nonneg)
      _ = (47 / 10) * ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => ¬ n.Prime), Λ n := by
          rw [← Finset.sum_mul, mul_comm]
  have h1 := sum_not_prime_vonMangoldt_le_large_x hx
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

private def weightBochner (x : ℝ) (s : ℂ) : ℂ :=
  mellinBochner s * (x : ℂ) ^ s

private lemma differentiable_weightBochner {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (weightBochner x) := fun s =>
  (differentiable_mellinBochner s).fun_mul
    (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))

private lemma analyticAt_weightBochner {x : ℝ} (hx : 0 < x) (p : ℂ) :
    AnalyticAt ℂ (weightBochner x) p :=
  (differentiable_weightBochner hx).differentiableOn.analyticOnNhd isOpen_univ p (Set.mem_univ p)

private lemma norm_weightBochner {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖weightBochner x s‖ = ‖mellinBochner s‖ * x ^ s.re := by
  rw [weightBochner, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma weightBochner_one (x : ℝ) : weightBochner x 1 = (x : ℂ) := by
  rw [weightBochner, mellinBochner_one, one_mul, cpow_one]

private lemma integrable_LSeries_weightBochner (a : ℕ → ℂ) (hsum : LSeriesSummable a (3 / 2 : ℂ))
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ =>
      LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) * weightBochner x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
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
  have hw_cont : Continuous (fun y : ℝ => weightBochner x (sLine y)) :=
    (differentiable_weightBochner hx).continuous.comp hs_cont
  have hvi : Integrable (fun y : ℝ => ‖mellinBochner (sLine y)‖) := by
    have h1 := (verticalIntegrable_mellin_of_admissible bochnerKernel_admissible
      (show (0 : ℝ) < 3 / 2 by norm_num)).norm
    convert h1 using 1; ext y
    have heq : (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) = sLine y := by push_cast; rfl
    rw [heq]; rfl
  let C : ℝ := ∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖
  refine Integrable.mono' ((hvi.const_mul (C * x ^ (3 / 2 : ℝ))))
    (hL_cont.mul hw_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hL_le : ‖LSeries a (sLine y)‖ ≤ C := by
    have hs_y : Summable (fun n : ℕ => ‖LSeries.term a (sLine y) n‖) := by
      simpa only [hterm_norm] using hsum_norm
    exact (norm_tsum_le_tsum_norm hs_y).trans_eq (by simp_rw [hterm_norm]; rfl)
  rw [norm_mul, norm_weightBochner hx, show (sLine y).re = 3 / 2 by simp [sLine]]
  calc ‖LSeries a (sLine y)‖ * (‖mellinBochner (sLine y)‖ * x ^ (3 / 2 : ℝ))
      ≤ C * (‖mellinBochner (sLine y)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_le (by positivity)
    _ = (C * x ^ (3 / 2 : ℝ)) * ‖mellinBochner (sLine y)‖ := by ring

private lemma left_edge_bound_LFunction_bochner {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ_ne1 : ψ ≠ 1)
    (hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2)
    {x T' : ℝ} (hx : (10 : ℝ) ^ (40 : ℕ) ≤ x) (hf_sqrt : (f : ℝ) ≤ Real.sqrt x) (hT : 2 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T',
          (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
            weightBochner x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      1 * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * weightBochner x s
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
        (differentiable_weightBochner hx_pos (sLine y))).continuousAt hline_cont.continuousAt
  have hint_bd := intervalIntegral_even_split_at (a := 1) (T' := T')
    (C_mid := (331818 * Real.log (f : ℝ) + 3981816) * x ^ (1 / 4 : ℝ))
    (C_tail := (23021304 * Real.log (f : ℝ) + 276255648) * x ^ (1 / 4 : ℝ))
    (p := -2) zero_lt_one (by linarith) (by norm_num) hg_cont (by positivity)
    (fun y hy => by
      set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
      have hld := (norm_logDeriv_LFunction_quarter_le_of_grh ψ hψ_ne1 hLine y).2
      have hlog : Real.log (680 * (|y| + 2)) ≤ 12 := by linarith [log_680_height_le' y]
      have hm87 : ‖mellinBochner s‖ ≤ 87 :=
        (norm_mellinBochner_quarter_strip_bounds (s := s) (by simp [s]) (by simp [s]; norm_num)).1
      dsimp [FL]
      rw [norm_mul, norm_neg, norm_weightBochner hx_pos, show s.re = 1 / 4 by simp [s], ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
      have hld' : ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
          3814 * (Real.log (f : ℝ) + 12) := by linarith
      exact (mul_le_mul hld' hm87 (norm_nonneg _) (by positivity)).trans_eq (by ring))
    (fun y hy => by
      have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
      have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
      set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
      have hld := (norm_logDeriv_LFunction_quarter_le_of_grh ψ hψ_ne1 hLine y).2
      have hlog : Real.log (680 * (|y| + 2)) ≤ 12 * |y| := by linarith [log_680_height_le' y]
      have hm4 : ‖mellinBochner s‖ ≤ 6036 / |y| ^ 4 := by
        have h := (norm_mellinBochner_quarter_strip_bounds (s := s)
          (by simp [s]) (by simp [s]; norm_num)).2 (by simp [s]; exact hy_ne)
        have hy4 : s.im ^ 4 = |y| ^ 4 := by
          have him : s.im = y := by simp [s]
          rw [him]; calc y ^ 4 = (y ^ 2) ^ 2 := by ring
            _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |y| ^ 4 := by ring
        rwa [hy4] at h
      have hm3 : ‖mellinBochner s‖ ≤ 6036 / |y| ^ 3 := by
        refine hm4.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hy_pos 3) ?_)
        nlinarith [pow_pos hy_pos 3]
      have hld' : ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
          3814 * Real.log (f : ℝ) + 45768 * |y| := by linarith
      have hy_ge1_3 : |y| ^ 2 ≤ |y| ^ 3 := by nlinarith [sq_nonneg |y|]
      have hm2 : ‖mellinBochner s‖ ≤ 6036 / |y| ^ 2 :=
        hm3.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hy_pos 2) hy_ge1_3)
      have hprod : ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ *
          ‖mellinBochner s‖ ≤
          (23021304 * Real.log (f : ℝ) + 276255648) * |y| ^ (-2 : ℝ) := by
        have p1 : (3814 * Real.log (f : ℝ)) * ‖mellinBochner s‖ ≤
            (3814 * Real.log (f : ℝ)) * (6036 / |y| ^ 2) :=
          mul_le_mul_of_nonneg_left hm2 (by positivity)
        have p2 : (45768 * |y|) * ‖mellinBochner s‖ ≤ (45768 * |y|) * (6036 / |y| ^ 3) :=
          mul_le_mul_of_nonneg_left hm3 (by positivity)
        have p0 := mul_le_mul_of_nonneg_right hld' (norm_nonneg (mellinBochner s))
        have hrp : 1 / |y| ^ 2 = |y| ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hy_pos.le, Real.rpow_two, one_div]
        have halg : (3814 * Real.log (f : ℝ)) * (6036 / |y| ^ 2) + (45768 * |y|) * (6036 / |y| ^ 3) =
            (23021304 * Real.log (f : ℝ) + 276255648) * |y| ^ (-2 : ℝ) := by
          rw [← hrp]; field_simp [hy_pos.ne']; ring
        linarith
      dsimp [FL]
      rw [norm_mul, norm_neg, norm_weightBochner hx_pos, show s.re = 1 / 4 by simp [s]]
      calc ‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ *
            (‖mellinBochner s‖ * x ^ (1 / 4 : ℝ))
          = (‖deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ *
              ‖mellinBochner s‖) * x ^ (1 / 4 : ℝ) := by ring
        _ ≤ ((23021304 * Real.log (f : ℝ) + 276255648) * |y| ^ (-2 : ℝ)) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = ((23021304 * Real.log (f : ℝ) + 276255648) * x ^ (1 / 4 : ℝ)) * |y| ^ (-2 : ℝ) := by ring)
  rw [Real.one_rpow] at hint_bd
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun y : ℝ => FL ((1 / 4 : ℂ) + (y : ℂ) * I)) (by linarith : -T' ≤ T')
  have hpref : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1000 / 6282 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact one_div_two_pi_le
  rcases rpow_quarter_bounds_large_x hx hf_sqrt with ⟨hq1, hq2, _⟩
  change ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [norm_mul]
  have hm := mul_le_mul hpref (hn.trans hint_bd) (norm_nonneg _) (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

private lemma left_edge_bound_zeta_bochner (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x T' : ℝ} (hx : (10 : ℝ) ^ (40 : ℕ) ≤ x) (hT : 2 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T',
          (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
              riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
            weightBochner x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      1 * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * weightBochner x s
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
        (differentiable_weightBochner hx_pos (sLine y))).continuousAt hline_cont.continuousAt
  have hint_bd := intervalIntegral_even_split_at (a := 1) (T' := T')
    (C_mid := 4977444 * x ^ (1 / 4 : ℝ))
    (C_tail := 345331632 * x ^ (1 / 4 : ℝ))
    (p := -2) zero_lt_one (by linarith) (by norm_num) hg_cont (by positivity)
    (fun y hy => by
      set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
      have hld := (norm_logDeriv_zeta_quarter_le_of_grh hRH y).2
      have hlog : Real.log (1440 * (|y| + 2) ^ 2) ≤ 15 := by linarith [log_1440_height_sq_le' y]
      have hm87 : ‖mellinBochner s‖ ≤ 87 :=
        (norm_mellinBochner_quarter_strip_bounds (s := s) (by simp [s]) (by simp [s]; norm_num)).1
      dsimp [FZ]
      rw [norm_mul, norm_neg, norm_weightBochner hx_pos, show s.re = 1 / 4 by simp [s], ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
      have hld' : ‖deriv riemannZeta s / riemannZeta s‖ ≤ 57212 := by linarith
      exact (mul_le_mul hld' hm87 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    (fun y hy => by
      have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy
      have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
      set s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
      have hld := (norm_logDeriv_zeta_quarter_le_of_grh hRH y).2
      have hlog := log_1440_height_sq_le' y
      have hld' : ‖deriv riemannZeta s / riemannZeta s‖ ≤ 57212 * |y| := by linarith
      have hm4 : ‖mellinBochner s‖ ≤ 6036 / |y| ^ 4 := by
        have h := (norm_mellinBochner_quarter_strip_bounds (s := s)
          (by simp [s]) (by simp [s]; norm_num)).2 (by simp [s]; exact hy_ne)
        have hy4 : s.im ^ 4 = |y| ^ 4 := by
          have him : s.im = y := by simp [s]
          rw [him]; calc y ^ 4 = (y ^ 2) ^ 2 := by ring
            _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |y| ^ 4 := by ring
        rwa [hy4] at h
      have hm3 : ‖mellinBochner s‖ ≤ 6036 / |y| ^ 3 :=
        hm4.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hy_pos 3) (by nlinarith [pow_pos hy_pos 3]))
      have hrp : 1 / |y| ^ 2 = |y| ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hy_pos.le, Real.rpow_two, one_div]
      have hprod : ‖deriv riemannZeta s / riemannZeta s‖ * ‖mellinBochner s‖ ≤
          345331632 * |y| ^ (-2 : ℝ) := by
        calc ‖deriv riemannZeta s / riemannZeta s‖ * ‖mellinBochner s‖
            ≤ (57212 * |y|) * (6036 / |y| ^ 3) := mul_le_mul hld' hm3 (norm_nonneg _) (by positivity)
          _ = 345331632 * (1 / |y| ^ 2) := by field_simp [hy_pos.ne']; ring
          _ = 345331632 * |y| ^ (-2 : ℝ) := by rw [hrp]
      dsimp [FZ]
      rw [norm_mul, norm_neg, norm_weightBochner hx_pos, show s.re = 1 / 4 by simp [s]]
      calc ‖deriv riemannZeta s / riemannZeta s‖ * (‖mellinBochner s‖ * x ^ (1 / 4 : ℝ))
          = (‖deriv riemannZeta s / riemannZeta s‖ * ‖mellinBochner s‖) * x ^ (1 / 4 : ℝ) := by ring
        _ ≤ (345331632 * |y| ^ (-2 : ℝ)) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (345331632 * x ^ (1 / 4 : ℝ)) * |y| ^ (-2 : ℝ) := by ring)
  rw [Real.one_rpow] at hint_bd
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun y : ℝ => FZ ((1 / 4 : ℂ) + (y : ℂ) * I)) (by linarith : -T' ≤ T')
  have hpref : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1000 / 6282 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact one_div_two_pi_le
  have hq1 : x ^ (1 / 4 : ℝ) ≤ (1 / (10 : ℝ) ^ (10 : ℕ)) * Real.sqrt x :=
    (rpow_quarter_bounds_large_x (f := 1) hx (by
      have h1 : (1 : ℝ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      simpa using h1)).1
  change ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [norm_mul]
  have hm := mul_le_mul hpref (hn.trans hint_bd) (norm_nonneg _) (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

private lemma horiz_diff_bound_bochner (φ : ℂ → ℂ) (B_log : ℝ) {x T' : ℝ} {M : ℕ}
    (hx : 1 ≤ x) (hM : 2 ≤ M) (hTM1 : (M : ℝ) ≤ T')
    (hhor : ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖φ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 3000 * B_log ^ 2) :
    ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
            (-φ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) * weightBochner x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
            (-φ ((xr : ℂ) + (T' : ℂ) * I)) * weightBochner x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((5 / 4 : ℝ) * 3000 * 6036 * x ^ (3 / 2 : ℝ) / Real.pi) * (B_log ^ 2 / (M : ℝ) ^ 4) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
  have hT_pos : 0 < T' := lt_of_lt_of_le hM_pos hTM1
  have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
          (-φ ((xr : ℂ) + (yr : ℂ) * I)) * weightBochner x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        ((5 / 4 : ℝ) * 3000 * 6036 * x ^ (3 / 2 : ℝ)) * (B_log ^ 2 / (M : ℝ) ^ 4) := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT_pos
      · rw [abs_neg, abs_of_pos hT_pos]
    have hyr_ne : yr ≠ 0 := fun h0 => by rw [h0, abs_zero] at hyr_abs; linarith
    have hpt : ∀ xr ∈ Set.uIoc (1 / 4 : ℝ) (3 / 2),
        ‖(-φ ((xr : ℂ) + (yr : ℂ) * I)) * weightBochner x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (3000 * 6036 * x ^ (3 / 2 : ℝ)) * (B_log ^ 2 / (M : ℝ) ^ 4) := by
      intro xr hxr
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      have hld := hhor xr yr hxr.1.le hxr.2 hyr
      have hm4 : ‖mellinBochner ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 6036 / (M : ℝ) ^ 4 := by
        have h := (norm_mellinBochner_quarter_strip_bounds (s := (xr : ℂ) + (yr : ℂ) * I)
          (by simp; linarith [hxr.1]) (by simp; exact hxr.2)).2 (by simp; exact hyr_ne)
        have him : ((xr : ℂ) + (yr : ℂ) * I).im = yr := by simp
        rw [him] at h
        have hy4 : (M : ℝ) ^ 4 ≤ yr ^ 4 := by
          have h1 : |yr| ^ 4 = yr ^ 4 := by
            calc |yr| ^ 4 = (|yr| ^ 2) ^ 2 := by ring
              _ = (yr ^ 2) ^ 2 := by rw [sq_abs]
              _ = yr ^ 4 := by ring
          rw [← h1, hyr_abs]
          exact pow_le_pow_left₀ hM_pos.le hTM1 4
        exact h.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hM_pos 4) hy4)
      have hxr_pow : x ^ xr ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hxr.2
      rw [norm_mul, norm_neg, norm_weightBochner hx_pos, show ((xr : ℂ) + (yr : ℂ) * I).re = xr by simp]
      calc ‖φ ((xr : ℂ) + (yr : ℂ) * I)‖ * (‖mellinBochner ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr)
          ≤ (3000 * B_log ^ 2) * ((6036 / (M : ℝ) ^ 4) * x ^ (3 / 2 : ℝ)) :=
            mul_le_mul hld (mul_le_mul hm4 hxr_pow (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (3000 * 6036 * x ^ (3 / 2 : ℝ)) * (B_log ^ 2 / (M : ℝ) ^ 4) := by ring
    calc ‖∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2),
            (-φ ((xr : ℂ) + (yr : ℂ) * I)) * weightBochner x ((xr : ℂ) + (yr : ℂ) * I)‖
        ≤ ((3000 * 6036 * x ^ (3 / 2 : ℝ)) * (B_log ^ 2 / (M : ℝ) ^ 4)) * |(3 / 2 : ℝ) - 1 / 4| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = ((5 / 4 : ℝ) * 3000 * 6036 * x ^ (3 / 2 : ℝ)) * (B_log ^ 2 / (M : ℝ) ^ 4) := by
          norm_num; ring
  have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnI]
  have hsub_le := (norm_sub_le _ _).trans
    (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
  exact (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq
    (by field_simp [Real.pi_pos.ne']; ring)

/-- **Bochner–Weil Primitive Smooth Explicit Formula (`κ₁ = 3 / 2`, `κ_prim = 78`, `X₀ = 10 ^ 40`)**. -/
theorem bochnerKernel_primitiveSmoothEF :
    CitedPremises.PrimitiveSmoothExplicitFormulaPremise bochnerKernel ((10 : ℝ) ^ (40 : ℕ)) (3 / 2) 78 := by
  classical
  intro hPrimLine x hx f _ ψ hprim hψ_ne1 hf_sqrt
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ f)
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * weightBochner x s
  have hpsi_bound : ‖smoothedPsiChar bochnerKernel x ψ‖ ≤
      ((3 / 2) * Real.log (f : ℝ) + 70) * Real.sqrt x := by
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
      have h1 := integrable_LSeries_weightBochner (↗ψ * ↗Λ)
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
        atTop (𝓝 ‖smoothedPsiChar bochnerKernel x ψ‖) := by
      have hv := smoothedPsiChar_eq_vertical_integral bochnerKernel_admissible ψ hx_pos
      have heq_int : ∫ y : ℝ, FL ((3 / 2 : ℂ) + (y : ℂ) * I) =
          ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
            mellin (fun t : ℝ => (bochnerKernel t : ℂ)) ((3 / 2 : ℂ) + (y : ℂ) * I) *
            (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp [FL, weightBochner, mellinBochner]; ring
      have ht := ((intervalIntegral_tendsto_integral hFL_int hTseq_bot hTseq_top).const_mul
        (1 / (2 * (Real.pi : ℂ)))).norm
      rwa [heq_int, ← hv] at ht
    let errSeq : ℕ → ℝ := fun M =>
      ((5 / 4 : ℝ) * 3000 * 6036 * x ^ (3 / 2 : ℝ) / Real.pi) *
        (((Real.log (f : ℝ) + 14) + 1 * (M : ℝ)) ^ 2 / (M : ℝ) ^ 4)
    have htend_rhs : Tendsto (fun M : ℕ =>
        ((3 / 2) * Real.log (f : ℝ) + 70) * Real.sqrt x + errSeq M) atTop
        (𝓝 (((3 / 2) * Real.log (f : ℝ) + 70) * Real.sqrt x)) := by
      simpa [errSeq] using tendsto_const_nhds.add
        ((tendsto_quadratic_div_pow_four_zero (Real.log (f : ℝ) + 14) 1).const_mul
          ((5 / 4 : ℝ) * 3000 * 6036 * x ^ (3 / 2 : ℝ) / Real.pi))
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
      exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc' hTM2 him1 him2,
        hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit_zero' hhalf) hz⟩
    let res : ℂ → ℂ := fun p =>
      -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * weightBochner x p)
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
      have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) s :=
        (DirichletCharacter.differentiable_LFunction hψ_ne1).differentiableOn.analyticOnNhd
          isOpen_univ s (Set.mem_univ s)
      exact (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hne0).fun_neg).fun_mul
        (differentiable_weightBochner hx_pos s)).differentiableWithinAt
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
      exact neg_mul_eq_residue_div_add_analytic hg₀ (analyticAt_weightBochner hx_pos p)
        (hld.mono fun _ hs => hs.2)
    have hres_eq := residue_rectangle_simple_poles FL (1 / 4) (3 / 2) (-T') T' S_zeros res
      (by norm_num) (by linarith)
      (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
      hFL_diff hpoles
    have hshift := contour_vertical_shift_identity (1 / 4) (3 / 2) (-T') T' FL
      (∑ p ∈ S_zeros, res p) hres_eq
    have hS_crit : ∀ p ∈ S_zeros, p.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ p = 0 := by
      intro p hp
      rcases (hS_iff p).mp hp with ⟨h1, _, _, _, hz⟩
      have hlt1 : p.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ_ne1) (not_lt.mp hge1) hz
      exact ⟨hLine p (by linarith) hlt1 hz, hz⟩
    have hR_bound : ‖∑ p ∈ S_zeros, res p‖ ≤
        ((3 / 2) * Real.log (f : ℝ) + 69) * Real.sqrt x := by
      calc ‖∑ p ∈ S_zeros, res p‖
          ≤ ∑ p ∈ S_zeros, ‖res p‖ := norm_sum_le _ _
        _ = (∑ p ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℝ) *
              ‖mellinBochner p‖) * Real.sqrt x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            dsimp [res]
            rw [norm_neg, norm_mul, Complex.norm_natCast, norm_weightBochner hx_pos,
              (hS_crit p hp).1, ← Real.sqrt_eq_rpow]
            ring
        _ ≤ ((3 / 2) * Real.log (f : ℝ) + 69) * Real.sqrt x :=
            mul_le_mul_of_nonneg_right
              (bochner_zero_sum_bound_primitive ψ hprim hψ_ne1 hPrimLine S_zeros hS_crit) hsqrt_nn
    have hV0_bound : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        1 * Real.sqrt x := by
      simpa [FL] using left_edge_bound_LFunction_bochner ψ hψ_ne1 hLine hx hf_sqrt hT'_ge2
    have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
      have hLmax_le : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤
          (Real.log (f : ℝ) + 14) + 1 * (M : ℝ) := by
        have h1 := log_680_height_le' ((M : ℝ) + 1)
        rw [abs_of_pos (by positivity)] at h1
        have h2 : (M : ℝ) + 1 + 2 = (M : ℝ) + 3 := by ring
        rw [h2] at h1; linarith
      dsimp [FL, errSeq]
      refine horiz_diff_bound_bochner
        (fun s => deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
        ((Real.log (f : ℝ) + 14) + 1 * (M : ℝ)) hx1 hM hTM1 fun xr yr hx1' hx2' hyr => ?_
      have hlog_nn : 0 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) :=
        add_nonneg hlogf_nn (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M]))
      exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hLmax_le 2) (by norm_num))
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
    linarith
  have hdiff := norm_smoothedThetaChar_sub_psi_le_bochner hx ψ
  have htri := norm_add_le (smoothedPsiChar bochnerKernel x ψ)
    (CitedPremises.smoothedThetaChar bochnerKernel x ψ - smoothedPsiChar bochnerKernel x ψ)
  rw [add_sub_cancel] at htri
  linarith

/-- **Bochner–Weil Principal Smooth Prime Number Theorem (`κ_zeta = 94`, `X₀ = 10 ^ 40`)**. -/
theorem bochnerKernel_principalSmoothPNT :
    CitedPremises.PrincipalSmoothPNTPremise bochnerKernel ((10 : ℝ) ^ (40 : ℕ)) 94 := by
  classical
  intro hRH x hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * weightBochner x s
  have hpsi_bound : |smoothedPsiAll bochnerKernel x - x| ≤ 86 * Real.sqrt x := by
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
      have h1 := integrable_LSeries_weightBochner (↗Λ)
        (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)) hx_pos
      refine h1.congr (Eventually.of_forall fun y => ?_)
      have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
      have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
      dsimp [FZ]; change LSeries (↗Λ) ((3 / 2 : ℂ) + (y : ℂ) * I) * _ = _
      rw [hL, neg_div]
    have htend_V1 : Tendsto (fun M : ℕ =>
        ‖(1 / (2 * (Real.pi : ℂ))) *
            (∫ y : ℝ in -Tseq M..Tseq M, FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) - (x : ℂ)‖)
        atTop (𝓝 |smoothedPsiAll bochnerKernel x - x|) := by
      have hv := smoothedPsiAll_eq_vertical_integral bochnerKernel_admissible hx_pos
      have heq_int : ∫ y : ℝ, FZ ((3 / 2 : ℂ) + (y : ℂ) * I) =
          ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
              riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
            mellin (fun t : ℝ => (bochnerKernel t : ℂ)) ((3 / 2 : ℂ) + (y : ℂ) * I) *
            (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp [FZ, weightBochner, mellinBochner]; ring
      have ht := (((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
        (1 / (2 * (Real.pi : ℂ)))).sub_const (x : ℂ)).norm
      rw [heq_int, ← hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
      exact ht
    let errSeq : ℕ → ℝ := fun M =>
      ((5 / 4 : ℝ) * 3000 * 6036 * x ^ (3 / 2 : ℝ) / Real.pi) *
        ((19 + 2 * (M : ℝ)) ^ 2 / (M : ℝ) ^ 4)
    have htend_rhs : Tendsto (fun M : ℕ => 86 * Real.sqrt x + errSeq M) atTop
        (𝓝 (86 * Real.sqrt x)) := by
      simpa [errSeq] using tendsto_const_nhds.add
        ((tendsto_quadratic_div_pow_four_zero 19 2).const_mul
          ((5 / 4 : ℝ) * 3000 * 6036 * x ^ (3 / 2 : ℝ) / Real.pi))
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
      exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc' hTM2 him1 him2,
        hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit_zero' hhalf) hne1 hz⟩
    have h1_notMem : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.2.1 rfl
    let S_poles : Finset ℂ := insert (1 : ℂ) S_zeros
    let res : ℂ → ℂ := fun p =>
      if p = 1 then (x : ℂ) else -((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p)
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
      have hanz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
      exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
        (differentiable_weightBochner hx_pos s)).differentiableWithinAt
    have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        ∀ᶠ s in 𝓝[≠] p, FZ s = res p / (s - p) + g s := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · obtain ⟨g₁, hg₁, hpole1⟩ := neg_logDeriv_riemannZeta_near_one
        obtain ⟨G, hG, hev⟩ := pos_mul_eq_residue_div_add_analytic hg₁
          (analyticAt_weightBochner hx_pos 1) hpole1
        refine ⟨G, hG, hev.mono fun s hs => ?_⟩
        dsimp [FZ, res]; simp only [↓reduceIte]
        rw [one_mul, weightBochner_one] at hs; exact hs
      · have hp_ne1 : p ≠ 1 := ((hS_iff p).mp hpZ).2.2.2.2.1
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
          (analyticAt_weightBochner hx_pos p) (hld.mono fun _ hs => hs.2)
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
        (x : ℂ) + ∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p) := by
      dsimp [S_poles]
      rw [Finset.sum_insert h1_notMem]
      congr 1
      · simp [res]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hne1 : p ≠ 1 := ((hS_iff p).mp hp).2.2.2.2.1
        simp [res, hne1]
    have hS_crit : ∀ p ∈ S_zeros, p.re = 1 / 2 ∧ p ≠ 1 ∧ riemannZeta p = 0 := by
      intro p hp
      rcases (hS_iff p).mp hp with ⟨h1, _, _, _, hne1, hz⟩
      exact ⟨hRH p hz (hnot_triv p (by linarith)) hne1, hne1, hz⟩
    have hR_bound :
        ‖∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p)‖ ≤
          85 * Real.sqrt x := by
      calc ‖∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p)‖
          ≤ ∑ p ∈ S_zeros, ‖-((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p)‖ :=
            norm_sum_le _ _
        _ = (∑ p ∈ S_zeros, (analyticOrderNatAt riemannZeta p : ℝ) * ‖mellinBochner p‖) *
              Real.sqrt x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [norm_neg, norm_mul, Complex.norm_natCast, norm_weightBochner hx_pos,
              (hS_crit p hp).1, ← Real.sqrt_eq_rpow]
            ring
        _ ≤ 85 * Real.sqrt x :=
            mul_le_mul_of_nonneg_right (bochner_zero_sum_bound_zeta hRH S_zeros hS_crit) hsqrt_nn
    have hV0_bound : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        1 * Real.sqrt x := by
      simpa [FZ] using left_edge_bound_zeta_bochner hRH hx hT'_ge2
    have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
      have hLmax_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 19 + 2 * (M : ℝ) := by
        have h1 := log_1440_height_sq_le' ((M : ℝ) + 1)
        rw [abs_of_pos (by positivity)] at h1
        have h2 : (M : ℝ) + 1 + 2 = (M : ℝ) + 3 := by ring
        rw [h2] at h1; linarith
      dsimp [FZ, errSeq]
      refine horiz_diff_bound_bochner
        (fun s => deriv riemannZeta s / riemannZeta s)
        (19 + 2 * (M : ℝ)) hx1 hM hTM1 fun xr yr hx1' hx2' hyr => ?_
      have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) :=
        Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
      exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hLmax_le 2) (by norm_num))
    have h14_cast : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
    have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
    rw [h14_cast, h32_cast] at hshift
    have hshift_sub :
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) - (x : ℂ) =
          (∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p)) +
            (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I)) +
            (I / (2 * (Real.pi : ℂ))) *
              ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
                (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))) := by
      rw [hshift, hres_split]; ring
    rw [hshift_sub]
    have htri1 := norm_add_le
      ((∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p)) +
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))))
    have htri2 := norm_add_le
      (∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightBochner x p))
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
    linarith
  rw [integral_bochnerKernel, one_mul]
  have hdiff := abs_smoothedThetaAll_sub_psi_le_bochner hx
  have htri : |CitedPremises.smoothedThetaAll bochnerKernel x - x| ≤
      |CitedPremises.smoothedThetaAll bochnerKernel x - smoothedPsiAll bochnerKernel x| +
        |smoothedPsiAll bochnerKernel x - x| := abs_sub_le _ _ _
  linarith

/-- **Main Theorem (Literature-Premise-Free Bochner–Weil Smoothed Explicit Formula)**:
`bochnerKernel` (`δ = 1 / 50`, `∫_0^1 Φ = 1`, `Φ_max = 47 / 10 ≤ 100 / 17`) unconditionally
satisfies `CitedPremises.SmoothExplicitFormulaLiteraturePremise` with `X₀ = 10 ^ 40`,
`κ₁ = 3 / 2`, and `κ₀ = 95` directly from `CitedPremises.UpstreamGRHPremise`. -/
theorem bochnerKernel_smoothExplicitFormula :
    CitedPremises.SmoothExplicitFormulaLiteraturePremise bochnerKernel ((10 : ℝ) ^ (40 : ℕ)) (3 / 2) 95 := by
  classical
  intro hGRH x hx d a hd hd_sqrt hcop
  have : NeZero d := ⟨by lia⟩
  have hRiemann := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hphi_pos_nat : 0 < Nat.totient d := Nat.totient_pos.mpr hd
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr hphi_pos_nat
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast hphi_pos_nat
  have hlogd_switch : (47 / 10 : ℝ) * Real.log (d : ℝ) ≤ 1 * Real.sqrt x := by
    have hlog := (rpow_quarter_bounds_large_x hx hd_sqrt).2.2
    linarith
  have ha_mul : (a : ZMod d)⁻¹ * (a : ZMod d) = 1 :=
    (ZMod.inv_mul_eq_one_of_isUnit ((ZMod.isUnit_iff_coprime a d).mpr hcop) _).mpr rfl
  have ha_unit : IsUnit ((a : ZMod d)⁻¹) := isUnit_iff_exists_inv.mpr ⟨(a : ZMod d), ha_mul⟩
  let M : ℝ := (∫ u in (0 : ℝ)..1, bochnerKernel u) * x
  have horth := CitedPremises.smoothedThetaAP_eq_sum_characters bochnerKernel x hd hcop
  have hrem_eq :
      ((External.smoothedRemAP bochnerKernel x d a : ℝ) : ℂ) =
        (1 / (Nat.totient d : ℂ)) *
          ((CitedPremises.smoothedThetaChar bochnerKernel x (1 : DirichletCharacter ℂ d) - (M : ℂ)) +
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ) := by
    unfold External.smoothedRemAP
    rw [Complex.ofReal_sub, horth]
    have hsplit_sum :=
      (Finset.add_sum_erase Finset.univ
        (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ)
        (Finset.mem_univ (1 : DirichletCharacter ℂ d))).symm
    rw [hsplit_sum, MulChar.one_apply ha_unit, one_mul]
    simp only [M, Complex.ofReal_div, Complex.ofReal_natCast, one_div]
    ring
  have hprim1_eq :
      CitedPremises.smoothedThetaChar bochnerKernel x (1 : DirichletCharacter ℂ d).primitiveCharacter =
        (CitedPremises.smoothedThetaAll bochnerKernel x : ℂ) := by
    rw [DirichletCharacter.primitiveCharacter_one]
    unfold CitedPremises.smoothedThetaChar CitedPremises.smoothedThetaAll
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcond1 : (1 : DirichletCharacter ℂ d).conductor = 1 := DirichletCharacter.conductor_one
    have hcop1 : Nat.Coprime p (1 : DirichletCharacter ℂ d).conductor := by
      rw [hcond1]; exact Nat.coprime_one_right p
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p _).mpr hcop1), mul_one]
  have h1_bound :
      ‖CitedPremises.smoothedThetaChar bochnerKernel x (1 : DirichletCharacter ℂ d) - (M : ℂ)‖ ≤
        95 * Real.sqrt x := by
    have hsw := CitedPremises.norm_smoothedThetaChar_sub_primitive_le bochnerKernel_nonneg
      bochnerKernel_le (by norm_num) x hd (1 : DirichletCharacter ℂ d)
    rw [hprim1_eq] at hsw
    have hpnt := bochnerKernel_principalSmoothPNT hRiemann x hx
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (CitedPremises.smoothedThetaChar bochnerKernel x (1 : DirichletCharacter ℂ d))
      (CitedPremises.smoothedThetaAll bochnerKernel x : ℂ) (M : ℂ)
    have hM_norm : ‖(CitedPremises.smoothedThetaAll bochnerKernel x : ℂ) - (M : ℂ)‖ ≤
        94 * Real.sqrt x := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hpnt
    linarith
  have hnon1_bound : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
      ‖χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ‖ ≤
        ((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x := by
    intro χ hχ
    have hχ_ne1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 => hχ_ne1 <| by
      rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
    have hcond_le_real : (χ.conductor : ℝ) ≤ (d : ℝ) :=
      by exact_mod_cast Nat.le_of_dvd hd χ.conductor_dvd_level
    have hlog_cond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)) hcond_le_real
    have hprim_bd := bochnerKernel_primitiveSmoothEF hPrimLine x hx χ.conductor χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive hprim_ne1 (hcond_le_real.trans hd_sqrt)
    have hsw := CitedPremises.norm_smoothedThetaChar_sub_primitive_le bochnerKernel_nonneg
      bochnerKernel_le (by norm_num) x hd χ
    have hchi_le : ‖CitedPremises.smoothedThetaChar bochnerKernel x χ‖ ≤
        ‖CitedPremises.smoothedThetaChar bochnerKernel x χ.primitiveCharacter‖ +
          ‖CitedPremises.smoothedThetaChar bochnerKernel x χ -
            CitedPremises.smoothedThetaChar bochnerKernel x χ.primitiveCharacter‖ := by
      simpa [add_sub_cancel] using norm_add_le
        (CitedPremises.smoothedThetaChar bochnerKernel x χ.primitiveCharacter)
        (CitedPremises.smoothedThetaChar bochnerKernel x χ -
          CitedPremises.smoothedThetaChar bochnerKernel x χ.primitiveCharacter)
    have hprim_bd' : ‖CitedPremises.smoothedThetaChar bochnerKernel x χ.primitiveCharacter‖ ≤
        ((3 / 2) * Real.log (d : ℝ) + 78) * Real.sqrt x :=
      hprim_bd.trans (mul_le_mul_of_nonneg_right (by linarith) hsqrt_nn)
    have hχ_norm : ‖CitedPremises.smoothedThetaChar bochnerKernel x χ‖ ≤
        ((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x := by linarith
    calc ‖χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ‖
        = ‖χ (a : ZMod d)⁻¹‖ * ‖CitedPremises.smoothedThetaChar bochnerKernel x χ‖ := norm_mul _ _
      _ ≤ 1 * (((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x) :=
          mul_le_mul (χ.norm_le_one _) hχ_norm (norm_nonneg _) zero_le_one
      _ = ((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x := one_mul _
  have hcard_erase : ((Finset.univ.erase (1 : DirichletCharacter ℂ d)).card : ℝ) =
      (Nat.totient d : ℝ) - 1 := by
    have hcard_phi : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = Nat.totient d := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    have her := Finset.card_erase_of_mem (Finset.mem_univ (1 : DirichletCharacter ℂ d))
    rw [hcard_phi] at her
    rw [her, Nat.cast_sub hphi_pos_nat, Nat.cast_one]
  have hsum_er :
      ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
          χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ‖ ≤
        ((Nat.totient d : ℝ) - 1) * (((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x) := by
    calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
            χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
            ‖χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
            ((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x := Finset.sum_le_sum hnon1_bound
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ d)).card : ℝ) *
            (((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Nat.totient d : ℝ) - 1) * (((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x) := by
          rw [hcard_erase]
  have htot_sum :
      ‖(CitedPremises.smoothedThetaChar bochnerKernel x (1 : DirichletCharacter ℂ d) - (M : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
            χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ‖ ≤
        (Nat.totient d : ℝ) * (((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x) := by
    have htri := norm_add_le
      (CitedPremises.smoothedThetaChar bochnerKernel x (1 : DirichletCharacter ℂ d) - (M : ℂ))
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
        χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ)
    have h1_le : 95 * Real.sqrt x ≤ ((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right (by linarith) hsqrt_nn
    nlinarith
  calc |External.smoothedRemAP bochnerKernel x d a|
      = ‖((External.smoothedRemAP bochnerKernel x d a : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (1 / (Nat.totient d : ℝ)) *
          ‖(CitedPremises.smoothedThetaChar bochnerKernel x (1 : DirichletCharacter ℂ d) - (M : ℂ)) +
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              χ (a : ZMod d)⁻¹ * CitedPremises.smoothedThetaChar bochnerKernel x χ‖ := by
        rw [hrem_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    _ ≤ (1 / (Nat.totient d : ℝ)) *
          ((Nat.totient d : ℝ) * (((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left htot_sum (by positivity)
    _ = ((3 / 2) * Real.log (d : ℝ) + 95) * Real.sqrt x := by
        field_simp [hphi_pos.ne']

end
end GoldbachBelowTwo.K2.SmoothExplicitFormula



