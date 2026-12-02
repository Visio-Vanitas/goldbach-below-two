import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.Final
import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.DirichletIdentityRough
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Piece (d): Contour shift from `Re s = 3/2` to `Re s = σ_w` (`RoughSWShiftPremise`)

Proves `roughSWShiftPremise : RoughSWShiftPremise` completely (standard Lean axioms only):
1. Non-vanishing, differentiability, and uniform strip bounds for `eulerDeleted χ w k` on
   `3/4 ≤ Re s`;
2. Holomorphicity and uniform decay `‖F(s)‖ ≤ C / (1 + (Im s)^2)` of the integrand
   `F(s) = roughDirichletFn g χ w k s * boxKernel h 24 s * N^s` on the closed strip
   `3/4 ≤ Re s ≤ 3/2` (using `LBorelCaratheodoryBound` and `norm_boxKernel_le`);
3. Cauchy's rectangle theorem (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) on
   `[σ_w, 3/2] × [-T, T]` and limit `T → +∞` via `intervalIntegral_tendsto_integral`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open Complex MeasureTheory Set Filter
open scoped Topology
open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Part 1: Deleted Euler factor bounds and differentiability on `Re s ≥ 3/4` -/

private lemma norm_eulerDeleted_factor_bounds {j : ℕ} (χ : DirichletCharacter ℂ j)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    2 / 5 ≤ ‖1 - χ p * (p : ℂ) ^ (-s)‖ ∧ ‖1 - χ p * (p : ℂ) ^ (-s)‖ ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  have hp35 : (p : ℝ) ^ (-s.re) ≤ 3 / 5 := by
    calc (p : ℝ) ^ (-s.re)
        ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 3 / 5 := Contour.two_rpow_neg_three_quarters_le
  have hterm : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ 3 / 5 := by
    rw [norm_mul, hcpow]
    calc ‖χ p‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ ≤ 3 / 5 := hp35
  constructor
  · have hsub := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ) ^ (-s))
    rw [norm_one] at hsub
    linarith
  · have hadd := norm_sub_le (1 : ℂ) (χ p * (p : ℂ) ^ (-s))
    rw [norm_one] at hadd
    linarith

private lemma eulerDeleted_ne_zero_of_re_ge {j : ℕ} (χ : DirichletCharacter ℂ j)
    (w : ℝ) (k : ℕ) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    eulerDeleted χ w k s ≠ 0 := by
  unfold eulerDeleted
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hlow := (norm_eulerDeleted_factor_bounds χ (deletedPrimes_prime w k p hp) hs).1
  intro h0
  rw [h0, norm_zero] at hlow
  norm_num at hlow

private lemma norm_eulerDeleted_strip_le {j : ℕ} (χ : DirichletCharacter ℂ j)
    (w : ℝ) (k : ℕ) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖eulerDeleted χ w k s‖ ≤ (5 / 2 : ℝ) ^ (deletedPrimes w k).card ∧
    ‖(eulerDeleted χ w k s)⁻¹‖ ≤ (5 / 2 : ℝ) ^ (deletedPrimes w k).card := by
  unfold eulerDeleted
  constructor
  · rw [norm_prod]
    calc ∏ p ∈ deletedPrimes w k, ‖1 - χ p * (p : ℂ) ^ (-s)‖
        ≤ ∏ _p ∈ deletedPrimes w k, (5 / 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
          have hhi := (norm_eulerDeleted_factor_bounds χ (deletedPrimes_prime w k p hp) hs).2
          linarith
      _ = (5 / 2 : ℝ) ^ (deletedPrimes w k).card := Finset.prod_const _
  · rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    calc ∏ p ∈ deletedPrimes w k, ‖1 - χ p * (p : ℂ) ^ (-s)‖⁻¹
        ≤ ∏ _p ∈ deletedPrimes w k, (5 / 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (fun p hp => ?_)
          have hlow := (norm_eulerDeleted_factor_bounds χ (deletedPrimes_prime w k p hp) hs).1
          have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 5) hlow
          linarith [show ((2 / 5 : ℝ)⁻¹) = 5 / 2 by norm_num]
      _ = (5 / 2 : ℝ) ^ (deletedPrimes w k).card := Finset.prod_const _

private lemma differentiableAt_eulerDeleted {j : ℕ} (χ : DirichletCharacter ℂ j)
    (w : ℝ) (k : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (eulerDeleted χ w k) s := by
  classical
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      DifferentiableAt ℂ (fun z : ℂ => ∏ p ∈ S, (1 - χ p * (p : ℂ) ^ (-z))) s := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty]
      exact differentiableAt_const (1 : ℂ)
    | insert a S ha ih =>
      intro hpr
      simp only [Finset.prod_insert ha]
      have ha_prime := hpr a (Finset.mem_insert_self a S)
      have hcpow : DifferentiableAt ℂ (fun z : ℂ => (a : ℂ) ^ (-z)) s :=
        (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr ha_prime.ne_zero))
      have hfac : DifferentiableAt ℂ (fun z : ℂ => 1 - χ a * (a : ℂ) ^ (-z)) s :=
        (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (χ a)).mul hcpow)
      exact hfac.mul (ih fun p hp => hpr p (Finset.mem_insert_of_mem hp))
  exact hgen (deletedPrimes w k) (deletedPrimes_prime w k)

/-! ### Part 2: Holomorphicity and uniform decay of the contour integrand on `3/4 ≤ Re s ≤ 3/2` -/

private lemma differentiableAt_roughIntegrand (hBC : Contour.LBorelCaratheodoryBound)
    {j : ℕ} [NeZero j] (χ : DirichletCharacter ℂ j) (hχ : χ ≠ 1) (k : ℕ) (g : ℕ → ℝ)
    {w h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs1 : 3 / 4 ≤ s.re) (hs2 : s.re ≤ 3 / 2) :
    DifferentiableAt ℂ (fun z : ℂ =>
      roughDirichletFn g χ w k z * boxKernel h 24 z * (N : ℂ) ^ z) s := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, zero_re] at hs1; norm_num at hs1
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hL_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
    DirichletCharacter.differentiable_LFunction hχ s
  have hE_diff : DifferentiableAt ℂ (eulerDeleted χ w k) s :=
    differentiableAt_eulerDeleted χ w k s
  have hprod_diff : DifferentiableAt ℂ
      (fun z : ℂ => DirichletCharacter.LFunction χ z * eulerDeleted χ w k z) s :=
    hL_diff.mul hE_diff
  have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 := (hBC j χ hχ s hs1 hs2).1
  have hE_ne : eulerDeleted χ w k s ≠ 0 := eulerDeleted_ne_zero_of_re_ge χ w k hs1
  have hF_diff : DifferentiableAt ℂ (roughDirichletFn g χ w k) s := by
    unfold roughDirichletFn swSign
    split_ifs
    · simpa only [zpow_one] using hprod_diff
    · have hinv : DifferentiableAt ℂ
          (fun z : ℂ => (DirichletCharacter.LFunction χ z * eulerDeleted χ w k z)⁻¹) s :=
        hprod_diff.inv (mul_ne_zero hL_ne hE_ne)
      simpa only [zpow_neg, zpow_one] using hinv
  have hK_diff : DifferentiableAt ℂ (boxKernel h 24) s := by
    unfold boxKernel
    have hnum : DifferentiableAt ℂ (fun z : ℂ => (1 - Complex.exp (-((h : ℂ) * z))) ^ 24) s :=
      ((differentiableAt_const (1 : ℂ)).sub
        ((((differentiableAt_const (h : ℂ)).mul differentiableAt_id).neg).cexp)).pow 24
    have hden : DifferentiableAt ℂ (fun z : ℂ => z * ((h : ℂ) * z) ^ 24) s :=
      differentiableAt_id.mul (((differentiableAt_const (h : ℂ)).mul differentiableAt_id).pow 24)
    have hden_ne : s * ((h : ℂ) * s) ^ 24 ≠ 0 :=
      mul_ne_zero hs0 (pow_ne_zero 24 (mul_ne_zero hh0 hs0))
    exact hnum.div hden hden_ne
  have hN_diff : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  exact (hF_diff.mul hK_diff).mul hN_diff

private lemma norm_roughIntegrand_strip_le (hBC : Contour.LBorelCaratheodoryBound)
    {j : ℕ} [NeZero j] (χ : DirichletCharacter ℂ j) (hχ : χ ≠ 1) (k : ℕ) (g : ℕ → ℝ)
    {w h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 3 / 2 →
      ‖roughDirichletFn g χ w k s * boxKernel h 24 s * (N : ℂ) ^ s‖ ≤
        C * (1 + s.im ^ 2)⁻¹ := by
  let E : ℝ := (5 / 2 : ℝ) ^ (deletedPrimes w k).card
  let C : ℝ :=
    (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * 2 ^ 24 * (4 / 3) ^ 19) *
      (E / h ^ 24) * (N : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨C, by positivity, fun s hs1 hs2 => ?_⟩
  obtain ⟨_, hLu, hLi⟩ := hBC j χ hχ s hs1 hs2
  obtain ⟨hEu, hEi⟩ := norm_eulerDeleted_strip_le χ w k hs1
  have hE0 : 0 ≤ E := by positivity
  let B : ℝ := 3 ^ 7 * (2 * (j : ℝ) * (|s.im| + 4)) ^ 6
  have hF : ‖roughDirichletFn g χ w k s‖ ≤ B * E := by
    unfold roughDirichletFn swSign
    split_ifs
    · rw [zpow_one, norm_mul]
      exact mul_le_mul hLu hEu (norm_nonneg _) (by positivity)
    · rw [zpow_neg, zpow_one, mul_inv, norm_mul, norm_inv]
      exact mul_le_mul hLi hEi (norm_nonneg _) (by positivity)
  have hsn : 3 / 4 ≤ ‖s‖ := hs1.trans (Complex.re_le_norm s)
  have hs0 : s ≠ 0 := by intro h0; rw [h0, norm_zero] at hsn; norm_num at hsn
  have hK := norm_boxKernel_le hh 24 (by linarith) hs0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNs : ‖(N : ℂ) ^ s‖ ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hs2
  have hv : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hv4 : |s.im| + 4 ≤ 19 / 3 * ‖s‖ := by linarith
  have hB' : B ≤ 3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * ‖s‖ ^ 6 := by
    have hinner : 2 * (j : ℝ) * (|s.im| + 4) ≤ 2 * (j : ℝ) * (19 / 3) * ‖s‖ := by
      have hj0 : (0 : ℝ) ≤ 2 * (j : ℝ) := by positivity
      nlinarith only [hv4, hj0]
    calc B = 3 ^ 7 * (2 * (j : ℝ) * (|s.im| + 4)) ^ 6 := rfl
      _ ≤ 3 ^ 7 * (2 * (j : ℝ) * (19 / 3) * ‖s‖) ^ 6 := by gcongr
      _ = 3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * ‖s‖ ^ 6 := by ring
  have h19 := norm_pow_19_ge hs1
  have hspos : 0 < ‖s‖ := by linarith
  have hinv : 1 / ‖s‖ ^ 19 ≤ (4 / 3) ^ 19 * (1 + s.im ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = (4 / 3) ^ 19 * (1 + s.im ^ 2)⁻¹ * ((3 / 4) ^ 19 * (1 + s.im ^ 2)) := by
          have hv2 : (0 : ℝ) < 1 + s.im ^ 2 := by positivity
          field_simp [hv2.ne']
      _ ≤ (4 / 3) ^ 19 * (1 + s.im ^ 2)⁻¹ * ‖s‖ ^ 19 := by gcongr
  have hKF : ‖roughDirichletFn g χ w k s‖ * ‖boxKernel h 24 s‖ ≤
      (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * 2 ^ 24 * (4 / 3) ^ 19) *
        (E / h ^ 24) * (1 + s.im ^ 2)⁻¹ := by
    have h1 : ‖roughDirichletFn g χ w k s‖ * ‖boxKernel h 24 s‖ ≤
        (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * ‖s‖ ^ 6 * E) *
          (2 ^ 24 / (h ^ 24 * ‖s‖ ^ (24 + 1))) :=
      mul_le_mul (hF.trans (mul_le_mul_of_nonneg_right hB' hE0)) hK (norm_nonneg _)
        (by positivity)
    have hsimp : (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * ‖s‖ ^ 6 * E) *
        (2 ^ 24 / (h ^ 24 * ‖s‖ ^ (24 + 1))) =
        (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * 2 ^ 24 * (E / h ^ 24)) * (1 / ‖s‖ ^ 19) := by
      field_simp [hspos.ne', hh.ne']
      ring
    rw [hsimp] at h1
    refine h1.trans ?_
    calc (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * 2 ^ 24 * (E / h ^ 24)) * (1 / ‖s‖ ^ 19)
        ≤ (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * 2 ^ 24 * (E / h ^ 24)) *
            ((4 / 3) ^ 19 * (1 + s.im ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * 2 ^ 24 * (4 / 3) ^ 19) *
            (E / h ^ 24) * (1 + s.im ^ 2)⁻¹ := by ring
  rw [norm_mul, norm_mul]
  calc ‖roughDirichletFn g χ w k s‖ * ‖boxKernel h 24 s‖ * ‖(N : ℂ) ^ s‖
      ≤ ((3 ^ 7 * (2 * (j : ℝ) * (19 / 3)) ^ 6 * 2 ^ 24 * (4 / 3) ^ 19) *
          (E / h ^ 24) * (1 + s.im ^ 2)⁻¹) * (N : ℝ) ^ (3 / 2 : ℝ) :=
        mul_le_mul hKF hNs (norm_nonneg _) (by positivity)
    _ = C * (1 + s.im ^ 2)⁻¹ := by simp only [C]; ring

/-! ### Part 3: Cauchy rectangle contour shift (`T → +∞`) -/

/-- **Piece (d) proved**: contour shift of `lineIntegral (roughDirichletFn g χ w k) h σ N` from
`σ = 3/2` to `σ = sigmaW w` using `LBorelCaratheodoryBound`. -/
theorem roughSWShiftPremise : RoughSWShiftPremise := by
  intro hBC j _ χ hχ k _hk g _hg w h hw hh _hh1 N hN
  let σ₀ : ℝ := sigmaW w
  let σ₁ : ℝ := 3 / 2
  obtain ⟨hσ0_lo, hσ0_hi⟩ := sigmaW_bounds hw
  have hσ_le : σ₀ ≤ σ₁ := by dsimp only [σ₀, σ₁]; linarith
  let F : ℂ → ℂ := fun z => roughDirichletFn g χ w k z * boxKernel h 24 z * (N : ℂ) ^ z
  obtain ⟨C, hC0, hF_bd⟩ := norm_roughIntegrand_strip_le hBC χ hχ k g (w := w) hh hN
  -- Step 1: Vertical integrability on both `Re s = σ₁` and `Re s = σ₀`
  have hvert_int : ∀ σ : ℝ, 3 / 4 ≤ σ → σ ≤ 3 / 2 →
      Integrable (fun v : ℝ => F ((σ : ℂ) + (v : ℂ) * I)) := by
    intro σ hσ1 hσ2
    have hcont : Continuous (fun v : ℝ => F ((σ : ℂ) + (v : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hdiff := differentiableAt_roughIntegrand hBC χ hχ k g (w := w) hh hN
        (s := (σ : ℂ) + (v : ℂ) * I) (by simp [hσ1]) (by simp [hσ2])
      have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) (g := F)
        hdiff.continuousAt hline.continuousAt
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    have hb := hF_bd ((σ : ℂ) + (v : ℂ) * I) (by simp [hσ1]) (by simp [hσ2])
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] using hb
  have hint₁ : Integrable (fun v : ℝ => F ((σ₁ : ℂ) + (v : ℂ) * I)) :=
    hvert_int σ₁ (by dsimp [σ₁]; norm_num) le_rfl
  have hint₀ : Integrable (fun v : ℝ => F ((σ₀ : ℂ) + (v : ℂ) * I)) :=
    hvert_int σ₀ hσ0_lo (by linarith)
  -- Step 2: Cauchy rectangle identity for every `T > 0`
  have hrect : ∀ T : ℝ, 0 < T →
      I * ((∫ v in (-T)..T, F ((σ₁ : ℂ) + (v : ℂ) * I)) -
          (∫ v in (-T)..T, F ((σ₀ : ℂ) + (v : ℂ) * I))) =
        (∫ x in σ₀..σ₁, F ((x : ℂ) + (T : ℂ) * I)) -
          (∫ x in σ₀..σ₁, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    intro T hT
    have hDiff : DifferentiableOn ℂ F
        (Set.uIcc (⟨σ₀, -T⟩ : ℂ).re (⟨σ₁, T⟩ : ℂ).re ×ℂ
          Set.uIcc (⟨σ₀, -T⟩ : ℂ).im (⟨σ₁, T⟩ : ℂ).im) := by
      intro z hz
      rw [Complex.mem_reProdIm] at hz
      have hzre : z.re ∈ Set.Icc σ₀ σ₁ := by
        simpa only [Set.uIcc_of_le hσ_le] using hz.1
      exact (differentiableAt_roughIntegrand hBC χ hχ k g (w := w) hh hN
        (by linarith [hzre.1]) hzre.2).differentiableWithinAt
    have hcauchy :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨σ₀, -T⟩ ⟨σ₁, T⟩ hDiff
    simp only [smul_eq_mul] at hcauchy
    linear_combination hcauchy
  -- Step 3: Left-hand side tends to `I * (∫ F(σ₁+iv) - ∫ F(σ₀+iv))` as `T → +∞`
  have hLHS_tend : Tendsto
      (fun T : ℝ => I * ((∫ v in (-T)..T, F ((σ₁ : ℂ) + (v : ℂ) * I)) -
        (∫ v in (-T)..T, F ((σ₀ : ℂ) + (v : ℂ) * I))))
      atTop
      (𝓝 (I * ((∫ v : ℝ, F ((σ₁ : ℂ) + (v : ℂ) * I)) -
        (∫ v : ℝ, F ((σ₀ : ℂ) + (v : ℂ) * I))))) := by
    have ht1 := MeasureTheory.intervalIntegral_tendsto_integral hint₁
      tendsto_neg_atTop_atBot tendsto_id
    have ht0 := MeasureTheory.intervalIntegral_tendsto_integral hint₀
      tendsto_neg_atTop_atBot tendsto_id
    exact (ht1.sub ht0).const_mul I
  -- Step 4: Right-hand side (horizontal segments) tends to `0` as `T → +∞`
  have hRHS_tend : Tendsto
      (fun T : ℝ => (∫ x in σ₀..σ₁, F ((x : ℂ) + (T : ℂ) * I)) -
        (∫ x in σ₀..σ₁, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hhor_bd : ∀ (T : ℝ),
        ‖∫ x in σ₀..σ₁, F ((x : ℂ) + (T : ℂ) * I)‖ ≤
          (C * (1 + T ^ 2)⁻¹) * |σ₁ - σ₀| := by
      intro T
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
      rw [Set.uIoc_of_le hσ_le] at hx
      have hx1 : 3 / 4 ≤ x := by linarith [hx.1, hσ0_lo]
      have hx2 : x ≤ 3 / 2 := hx.2
      have hb := hF_bd ((x : ℂ) + (T : ℂ) * I) (by simp [hx1]) (by simp [hx2])
      simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add] using hb
    have hupper : Tendsto (fun T : ℝ => 2 * (C * (1 + T ^ 2)⁻¹ * |σ₁ - σ₀|)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
      have hinv : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsq
      simpa using ((hinv.const_mul C).mul_const |σ₁ - σ₀|).const_mul 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) hupper
    have h1 := hhor_bd T
    have h2 : ‖∫ x in σ₀..σ₁, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
        (C * (1 + T ^ 2)⁻¹) * |σ₁ - σ₀| := by
      simpa only [neg_sq] using hhor_bd (-T)
    calc ‖(∫ x in σ₀..σ₁, F ((x : ℂ) + (T : ℂ) * I)) -
            (∫ x in σ₀..σ₁, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I))‖
        ≤ ‖∫ x in σ₀..σ₁, F ((x : ℂ) + (T : ℂ) * I)‖ +
            ‖∫ x in σ₀..σ₁, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ 2 * (C * (1 + T ^ 2)⁻¹ * |σ₁ - σ₀|) := by linarith
  -- Step 5: Match the limits along `atTop`
  have hRHS_tend' : Tendsto
      (fun T : ℝ => I * ((∫ v in (-T)..T, F ((σ₁ : ℂ) + (v : ℂ) * I)) -
        (∫ v in (-T)..T, F ((σ₀ : ℂ) + (v : ℂ) * I))))
      atTop (𝓝 0) := by
    refine hRHS_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hzero : I * ((∫ v : ℝ, F ((σ₁ : ℂ) + (v : ℂ) * I)) -
      (∫ v : ℝ, F ((σ₀ : ℂ) + (v : ℂ) * I))) = 0 :=
    tendsto_nhds_unique hLHS_tend hRHS_tend'
  have heq : (∫ v : ℝ, F ((σ₁ : ℂ) + (v : ℂ) * I)) =
      (∫ v : ℝ, F ((σ₀ : ℂ) + (v : ℂ) * I)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left I_ne_zero)
  unfold lineIntegral
  exact congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) heq

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
