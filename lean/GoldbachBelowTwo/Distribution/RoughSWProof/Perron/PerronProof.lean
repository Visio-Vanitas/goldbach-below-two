import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.Final
import Mathlib.Analysis.MellinInversion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pieces (a)+(c): Perron/Mellin inversion of the 24-fold box weight (`RoughSWPerronPremise`)

Proves `roughSWPerronPremise : RoughSWPerronPremise` completely (standard Lean axioms only):
1. Elementary support, measurability, and Lipschitz continuity of `boxWeight h m`;
2. Laplace transform identity `∫_{t>0} e^{-st} W_m(t) dt = boxKernel h m s` on `Re s > 0`
   by induction on `m` and Fubini;
3. Mellin transform identity `mellin (u ↦ W_m(-log u)) s = boxKernel h m s` on `Re s > 0`
   via the change of variables `u = e^{-t}`;
4. Mellin inversion at `Re s = 3/2` and Fubini (`MeasureTheory.integral_tsum`) against the
   absolutely convergent Dirichlet series `LSeries (roughCoeff g w k χ)`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open Complex MeasureTheory Set Filter
open scoped Topology LSeries.notation
open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Part 1: Support, measurability, and continuity of `boxWeight` -/

private lemma boxWeight_monotone {h : ℝ} (hh : 0 < h) (m : ℕ) : Monotone (boxWeight h m) :=
  (boxWeight_props hh m).1

private lemma boxWeight_measurable {h : ℝ} (hh : 0 < h) (m : ℕ) : Measurable (boxWeight h m) :=
  (boxWeight_monotone hh m).measurable

private lemma boxWeight_eq_zero_of_lt_zero {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∀ {t : ℝ}, t < 0 → boxWeight h m t = 0 := by
  induction m with
  | zero =>
    intro t ht
    simp only [boxWeight]
    exact ite_eq_right_iff.mpr fun h0 => absurd h0 (not_le.mpr ht)
  | succ m ih =>
    intro t ht
    simp only [boxWeight]
    have hzero : ∫ u in (0 : ℝ)..h, boxWeight h m (t - u) = 0 := by
      have hc : ∫ u in (0 : ℝ)..h, boxWeight h m (t - u) = ∫ _u in (0 : ℝ)..h, (0 : ℝ) := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [Set.uIcc_of_le hh.le] at hu
        exact ih (by linarith [hu.1])
      rw [hc, intervalIntegral.integral_zero]
    rw [hzero, mul_zero]

private lemma continuous_boxWeight_succ {h : ℝ} (hh : 0 < h) (m : ℕ) :
    Continuous (boxWeight h (m + 1)) := by
  have hmono := boxWeight_monotone hh m
  have hint : ∀ a b : ℝ, IntervalIntegrable (boxWeight h m) volume a b :=
    fun a b => hmono.intervalIntegrable
  have hbound : ∀ x : ℝ, ‖boxWeight h m x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (boxWeight_nonneg hh m x)]
    exact boxWeight_le_one hh m x
  have hlip : ∀ t₁ t₂ : ℝ,
      |boxWeight h (m + 1) t₁ - boxWeight h (m + 1) t₂| ≤ (2 / h) * |t₁ - t₂| := by
    intro t₁ t₂
    have hshift : ∀ t : ℝ,
        boxWeight h (m + 1) t = h⁻¹ * ∫ r in (t - h)..t, boxWeight h m r := by
      intro t
      simp only [boxWeight]
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left (fun r => boxWeight h m r) t
        (a := (0 : ℝ)) (b := h)
      simp only [sub_zero] at hsub
      exact hsub
    rw [hshift t₁, hshift t₂, ← mul_sub]
    have hdiff : (∫ r in (t₁ - h)..t₁, boxWeight h m r) -
        (∫ r in (t₂ - h)..t₂, boxWeight h m r) =
        (∫ r in (t₁ - h)..(t₂ - h), boxWeight h m r) +
        (∫ r in t₂..t₁, boxWeight h m r) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint (t₁ - h) (t₂ - h)) (hint (t₂ - h) t₂)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint (t₁ - h) t₂) (hint t₂ t₁)
      linarith
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hb1 : |∫ r in (t₁ - h)..(t₂ - h), boxWeight h m r| ≤ 1 * |(t₂ - h) - (t₁ - h)| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁ - h) (b := t₂ - h)
          (C := (1 : ℝ)) (fun x _ => hbound x)
    have hb2 : |∫ r in t₂..t₁, boxWeight h m r| ≤ 1 * |t₁ - t₂| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂) (b := t₁)
          (C := (1 : ℝ)) (fun x _ => hbound x)
    have heq1 : |(t₂ - h) - (t₁ - h)| = |t₁ - t₂| := by
      rw [show (t₂ - h) - (t₁ - h) = -(t₁ - t₂) by ring, abs_neg]
    rw [heq1, one_mul] at hb1
    rw [one_mul] at hb2
    have hsum : |(∫ r in (t₁ - h)..(t₂ - h), boxWeight h m r) +
        (∫ r in t₂..t₁, boxWeight h m r)| ≤ 2 * |t₁ - t₂| :=
      (abs_add_le _ _).trans (by linarith)
    calc h⁻¹ * |(∫ r in (t₁ - h)..(t₂ - h), boxWeight h m r) +
          (∫ r in t₂..t₁, boxWeight h m r)|
        ≤ h⁻¹ * (2 * |t₁ - t₂|) := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hh).le
      _ = (2 / h) * |t₁ - t₂| := by ring
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (2 / h + 1), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have h1 := hlip x t
  have hpos : (0 : ℝ) < 2 / h + 1 := by positivity
  calc |boxWeight h (m + 1) x - boxWeight h (m + 1) t|
      ≤ (2 / h) * |x - t| := h1
    _ ≤ (2 / h + 1) * |x - t| := by nlinarith [abs_nonneg (x - t)]
    _ < (2 / h + 1) * (ε / (2 / h + 1)) := mul_lt_mul_of_pos_left hx hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-! ### Part 2: Laplace transform of `boxWeight h m` equals `boxKernel h m` -/

private lemma norm_exp_neg_mul_ofReal (s : ℂ) (t : ℝ) :
    ‖Complex.exp (-s * (t : ℂ))‖ = Real.exp (-s.re * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma integrableOn_exp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
  have hreal : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  refine hreal.mono' ?_ (ae_of_all _ fun t => (norm_exp_neg_mul_ofReal s t).le)
  exact (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable

private lemma integral_exp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) = 1 / s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  let F : ℝ → ℂ := fun t => -(1 / s) * Complex.exp (-s * (t : ℂ))
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Complex.exp (-s * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -s * (x : ℂ)) (-s) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-s * (x : ℂ)))
        (Complex.exp (-s * (t : ℂ)) * (-s)) t := h1.cexp
    refine (h2.const_mul (-(1 / s))).congr_deriv ?_
    field_simp [hs0]
  have hcont : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 := by
    have hFc : Continuous F :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    exact hFc.continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ => ‖F t‖) = fun t : ℝ => ‖-(1 / s)‖ * Real.exp (-s.re * t) := by
      ext t
      simp only [F, norm_mul, norm_exp_neg_mul_ofReal]
    rw [hnorm]
    have hre : Tendsto (fun t : ℝ => Real.exp (-s.re * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs) tendsto_id)
    simpa using hre.const_mul ‖-(1 / s)‖
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_exp_neg_mul_Ioi hs) htend
  rw [hval]
  simp [F]

private lemma setIntegral_eq_of_subset_ae_zero {s t : Set ℝ} {f : ℝ → ℂ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hdiff : ∀ᵐ x ∂volume, x ∈ t \ s → f x = 0) :
    ∫ x in t, f x = ∫ x in s, f x := by
  rw [← MeasureTheory.integral_indicator ht, ← MeasureTheory.integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [hdiff] with x hx
  by_cases hxs : x ∈ s
  · simp [Set.indicator_of_mem hxs, Set.indicator_of_mem (hst hxs)]
  · by_cases hxt : x ∈ t
    · simp [Set.indicator_of_notMem hxs, Set.indicator_of_mem hxt, hx ⟨hxt, hxs⟩]
    · simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxt]

private lemma integral_exp_neg_mul_interval {s : ℂ} (hs : 0 < s.re) (h : ℝ) :
    ∫ u in (0 : ℝ)..h, Complex.exp (-s * (u : ℂ)) =
      (1 - Complex.exp (-((h : ℂ) * s))) / s := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, zero_re] at hs; exact lt_irrefl 0 hs
  let F : ℝ → ℂ := fun u => -(1 / s) * Complex.exp (-s * (u : ℂ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h, HasDerivAt F (Complex.exp (-s * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -s * (x : ℂ)) (-s) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-s * (x : ℂ)))
        (Complex.exp (-s * (u : ℂ)) * (-s)) u := h1.cexp
    refine (h2.const_mul (-(1 / s))).congr_deriv ?_
    field_simp [hs0]
  have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (-s * (u : ℂ))) volume 0 h :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have heq : -s * (h : ℂ) = -((h : ℂ) * s) := by ring
  rw [heq]
  ring

private lemma laplace_boxWeight_eq_boxKernel {h : ℝ} (hh : 0 < h) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (boxWeight h m t : ℂ) =
      boxKernel h m s := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, zero_re] at hs; exact lt_irrefl 0 hs
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  induction m with
  | zero =>
    have hcongr : Set.EqOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (boxWeight h 0 t : ℂ))
        (fun t : ℝ => Complex.exp (-s * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
      intro t ht
      have h0 : (0 : ℝ) ≤ t := le_of_lt ht
      simp [boxWeight, h0]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_exp_neg_mul_Ioi hs]
    unfold boxKernel
    simp
  | succ m ih =>
    let G : ℝ → ℝ → ℂ := fun t u => Complex.exp (-s * (t : ℂ)) * (boxWeight h m (t - u) : ℂ)
    have hstep : ∀ t : ℝ,
        Complex.exp (-s * (t : ℂ)) * (boxWeight h (m + 1) t : ℂ) =
          (h⁻¹ : ℂ) * ∫ u in Set.Ioc (0 : ℝ) h, G t u := by
      intro t
      simp only [boxWeight, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [intervalIntegral.integral_of_le hh.le]
      have hof : ((∫ u in Set.Ioc (0 : ℝ) h, boxWeight h m (t - u) : ℝ) : ℂ) =
          ∫ u in Set.Ioc (0 : ℝ) h, (boxWeight h m (t - u) : ℂ) := (integral_ofReal).symm
      rw [hof]
      have hpull := integral_const_mul (Complex.exp (-s * (t : ℂ)))
        (fun u : ℝ => (boxWeight h m (t - u) : ℂ)) (μ := volume.restrict (Set.Ioc 0 h))
      rw [mul_left_comm, ← hpull]
    simp_rw [hstep]
    rw [integral_const_mul]
    -- Fubini on `Ioi 0 × Ioc 0 h`
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) h)
    have hG_int : Integrable (Function.uncurry G) (μ.prod ν) := by
      have hmeas : Measurable (Function.uncurry G) := by
        have h1 : Measurable (fun p : ℝ × ℝ => Complex.exp (-s * (p.1 : ℂ))) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable
        have h2 : Measurable (fun p : ℝ × ℝ => (boxWeight h m (p.1 - p.2) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((boxWeight_measurable hh m).comp (measurable_fst.sub measurable_snd))
        exact h1.mul h2
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-s.re * p.1) * (1 : ℝ)) (μ.prod ν) := by
        have hμ : Integrable (fun t : ℝ => Real.exp (-s.re * t)) μ :=
          integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
        have hν : Integrable (fun _ : ℝ => (1 : ℝ)) ν :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        exact hμ.mul_prod hν
      refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, G, norm_mul, norm_exp_neg_mul_ofReal, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (boxWeight_nonneg hh m _)]
      exact mul_le_mul_of_nonneg_left (boxWeight_le_one hh m _) (Real.exp_pos _).le
    have hswap : ∫ t in Set.Ioi (0 : ℝ), ∫ u in Set.Ioc (0 : ℝ) h, G t u =
        ∫ u in Set.Ioc (0 : ℝ) h, ∫ t in Set.Ioi (0 : ℝ), G t u :=
      MeasureTheory.integral_integral_swap hG_int
    rw [hswap]
    have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) h,
        ∫ t in Set.Ioi (0 : ℝ), G t u = Complex.exp (-s * (u : ℂ)) * boxKernel h m s := by
      intro u hu
      have hu_pos : 0 < u := hu.1
      have hsub : Set.Ioi u ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hu_pos.le
      have hdiff_zero : ∀ᵐ t ∂volume, t ∈ Set.Ioi (0 : ℝ) \ Set.Ioi u → G t u = 0 := by
        have hne : ∀ᵐ t : ℝ ∂volume, t ≠ u := by
          rw [ae_iff]
          simp
        filter_upwards [hne] with t htu ht
        have hle : t ≤ u := not_lt.mp ht.2
        have hlt : t - u < 0 := sub_lt_zero.mpr (lt_of_le_of_ne hle htu)
        simp [G, boxWeight_eq_zero_of_lt_zero hh m hlt]
      have hrestr : ∫ t in Set.Ioi (0 : ℝ), G t u = ∫ t in Set.Ioi u, G t u :=
        setIntegral_eq_of_subset_ae_zero measurableSet_Ioi measurableSet_Ioi hsub hdiff_zero
      rw [hrestr]
      -- Shift `t = r + u`
      have hshift : ∫ t in Set.Ioi u, G t u = ∫ r in Set.Ioi (0 : ℝ), G (r + u) u := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Ioi]
        rw [← MeasureTheory.integral_add_right_eq_self _ u]
        congr 1
        ext r
        by_cases hr : 0 < r
        · have hru : u < r + u := by linarith
          simp [Set.indicator_of_mem (show r ∈ Set.Ioi 0 from hr),
            Set.indicator_of_mem (show r + u ∈ Set.Ioi u from hru)]
        · have hru : ¬ u < r + u := by linarith
          simp [Set.indicator_of_notMem (show r ∉ Set.Ioi 0 from hr),
            Set.indicator_of_notMem (show r + u ∉ Set.Ioi u from hru)]
      rw [hshift]
      have hGshift : (fun r : ℝ => G (r + u) u) =
          fun r : ℝ => Complex.exp (-s * (u : ℂ)) *
            (Complex.exp (-s * (r : ℂ)) * (boxWeight h m r : ℂ)) := by
        ext r
        simp only [G, add_sub_cancel_right, Complex.ofReal_add]
        rw [show -s * ((r : ℂ) + (u : ℂ)) = -s * (u : ℂ) + -s * (r : ℂ) by ring,
          Complex.exp_add, mul_assoc]
      rw [hGshift, integral_const_mul, ih]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_mul_const,
      ← intervalIntegral.integral_of_le hh.le, integral_exp_neg_mul_interval hs h]
    unfold boxKernel
    field_simp [hs0, hh0]
    ring

/-! ### Part 3: Mellin transform and convergence of `u ↦ boxWeight h m (-log u)` -/

private lemma mellin_boxWeight_eq_boxKernel {h : ℝ} (hh : 0 < h) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u : ℝ => (boxWeight h m (-Real.log u) : ℂ)) s = boxKernel h m s := by
  unfold mellin
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) • (boxWeight h m (-Real.log u) : ℂ)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun u hu => hu.1
  have hdiff_zero : ∀ᵐ u ∂volume, u ∈ Set.Ioi (0 : ℝ) \ Set.Ioo (0 : ℝ) 1 → f u = 0 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with u hu1 hu
    have hge : 1 ≤ u := by
      by_contra hlt
      exact hu.2 ⟨hu.1, not_le.mp hlt⟩
    have hgt : 1 < u := lt_of_le_of_ne hge hu1.symm
    have hlog : -Real.log u < 0 := neg_lt_zero.mpr (Real.log_pos hgt)
    simp [f, boxWeight_eq_zero_of_lt_zero hh m hlog]
  have hrestr : ∫ u in Set.Ioi (0 : ℝ), f u = ∫ u in Set.Ioo (0 : ℝ) 1, f u :=
    setIntegral_eq_of_subset_ae_zero measurableSet_Ioo measurableSet_Ioi hsub hdiff_zero
  rw [hrestr]
  -- Change of variables `u = Real.exp (-t)` on `Ioi 0`
  let φ : ℝ → ℝ := fun t => Real.exp (-t)
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
      rw [neg_neg, Real.exp_log hu0]
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-Real.exp (-t)) (Set.Ioi 0) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt φ (Real.exp (-t) * (-1)) t := h1.exp
    simpa [mul_neg, mul_one] using h2.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro a _ b _ hab
    have := Real.exp_injective hab
    linarith
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : Set.EqOn
      (fun t : ℝ => |-Real.exp (-t)| • f (φ t))
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (boxWeight h m t : ℂ))
      (Set.Ioi (0 : ℝ)) := by
    intro t _
    simp only [f, φ, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg,
      Complex.real_smul, smul_eq_mul]
    have hcpow : ((Real.exp (-t) : ℝ) : ℂ) ^ (s - 1) = Complex.exp (-(t : ℂ) * (s - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      push_cast
      rfl
    rw [hcpow, Complex.ofReal_exp, ← mul_assoc]
    have hexp : Complex.exp (((-t : ℝ) : ℂ)) * Complex.exp (-(t : ℂ) * (s - 1)) =
        Complex.exp (-s * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact laplace_boxWeight_eq_boxKernel hh m hs

private lemma mellinConvergent_boxWeight {h : ℝ} (hh : 0 < h) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun u : ℝ => (boxWeight h m (-Real.log u) : ℂ)) s := by
  unfold MellinConvergent
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) • (boxWeight h m (-Real.log u) : ℂ)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Measurable (fun u : ℝ => (u : ℂ) ^ (s - 1)) :=
      (Complex.continuous_ofReal.measurable.pow_const (s - 1))
    have h2 : Measurable (fun u : ℝ => (boxWeight h m (-Real.log u) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((boxWeight_measurable hh m).comp Real.measurable_log.neg)
    exact (h1.smul h2).aestronglyMeasurable
  have hint_Ioo : IntegrableOn (fun u : ℝ => u ^ (s.re - 1)) (Set.Ioo (0 : ℝ) 1) := by
    have hi : IntervalIntegrable (fun u : ℝ => u ^ (s.re - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi
  have hdom : IntegrableOn (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun u : ℝ => u ^ (s.re - 1)))
      (Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) => hu.1)]
    exact hint_Ioo
  refine hdom.mono' hmeas ?_
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with u hu0 hu1
  by_cases hu : u < 1
  · have hmem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu⟩
    rw [Set.indicator_of_mem hmem]
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, sub_re, one_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (boxWeight_nonneg hh m _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (boxWeight_le_one hh m _)
  · have hgt : 1 < u := lt_of_le_of_ne (not_lt.mp hu) hu1.symm
    have hnot : u ∉ Set.Ioo (0 : ℝ) 1 := fun h => not_lt.mpr hgt.le h.2
    rw [Set.indicator_of_notMem hnot]
    have hlog : -Real.log u < 0 := neg_lt_zero.mpr (Real.log_pos hgt)
    simp [boxWeight_eq_zero_of_lt_zero hh m hlog]

/-! ### Part 4: Vertical integrability of `boxKernel h 24` and Perron assembly -/

private lemma continuous_boxKernel_line {h : ℝ} (hh : 0 < h) (m : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Continuous (fun v : ℝ => boxKernel h m ((σ : ℂ) + (v : ℂ) * I)) := by
  let sLine : ℝ → ℂ := fun v => (σ : ℂ) + (v : ℂ) * I
  have hsLine : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs0 : ∀ v : ℝ, sLine v ≠ 0 := by
    intro v hv
    have hre := congrArg Complex.re hv
    simp [sLine] at hre
    linarith
  have hnum : Continuous (fun v : ℝ => (1 - Complex.exp (-((h : ℂ) * sLine v))) ^ m) :=
    (continuous_const.sub (Complex.continuous_exp.comp
      ((continuous_const.mul hsLine).neg))).pow m
  have hden : Continuous (fun v : ℝ => sLine v * ((h : ℂ) * sLine v) ^ m) :=
    hsLine.mul ((continuous_const.mul hsLine).pow m)
  exact hnum.div hden fun v =>
    mul_ne_zero (hs0 v) (pow_ne_zero m (mul_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne') (hs0 v)))

private lemma verticalIntegrable_boxKernel {h : ℝ} (hh : 0 < h) :
    Integrable (fun v : ℝ => boxKernel h 24 (((3 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) := by
  let sLine : ℝ → ℂ := fun v => ((3 / 2 : ℝ) : ℂ) + (v : ℂ) * I
  have hs0 : ∀ v : ℝ, sLine v ≠ 0 := by
    intro v hv
    have hre := congrArg Complex.re hv
    simp [sLine] at hre
  have hcont : Continuous (fun v : ℝ => boxKernel h 24 (sLine v)) :=
    continuous_boxKernel_line hh 24 (3 / 2) (by norm_num)
  let C : ℝ := 2 ^ 24 / h ^ 24
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have hre : 0 ≤ (sLine v).re := by simp [sLine]; norm_num
  have hK := norm_boxKernel_le hh 24 hre (hs0 v)
  have hnorm_ge_1 : 1 ≤ ‖sLine v‖ := by
    have : (3 / 2 : ℝ) ≤ ‖sLine v‖ := by
      calc (3 / 2 : ℝ) = (sLine v).re := by simp [sLine]
        _ ≤ ‖sLine v‖ := Complex.re_le_norm _
    linarith
  have hsq : 1 + v ^ 2 ≤ ‖sLine v‖ ^ 2 := by
    have hnormSq : ‖sLine v‖ ^ 2 = (sLine v).re ^ 2 + (sLine v).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnormSq]
    simp only [sLine, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
    nlinarith
  have hpow25 : 1 + v ^ 2 ≤ ‖sLine v‖ ^ 25 := by
    have h23 : 1 ≤ ‖sLine v‖ ^ 23 := one_le_pow₀ hnorm_ge_1
    calc 1 + v ^ 2 = 1 * (1 + v ^ 2) := (one_mul _).symm
      _ ≤ ‖sLine v‖ ^ 23 * ‖sLine v‖ ^ 2 :=
          mul_le_mul h23 hsq (by positivity) (by positivity)
      _ = ‖sLine v‖ ^ 25 := by ring
  have hpos : 0 < 1 + v ^ 2 := by positivity
  calc ‖boxKernel h 24 (sLine v)‖
      ≤ 2 ^ 24 / (h ^ 24 * ‖sLine v‖ ^ 25) := hK
    _ ≤ 2 ^ 24 / (h ^ 24 * (1 + v ^ 2)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow25 (by positivity)
    _ = C * (1 + v ^ 2)⁻¹ := by
        simp only [C]; field_simp

private lemma div_cpow_neg_eq_mul {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (s : ℂ) :
    (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-s) = ((n : ℂ) ^ s)⁻¹ * (N : ℂ) ^ s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hprod : (n : ℂ) = (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) * (N : ℂ) := by
    push_cast
    exact (div_mul_cancel₀ (n : ℂ) hN_c).symm
  have hmul := Complex.mul_cpow_ofReal_nonneg (div_nonneg hn_pos.le hN_pos.le) hN_pos.le (-s)
  rw [Complex.ofReal_natCast, ← hprod] at hmul
  have hNs : (N : ℂ) ^ (-s) * (N : ℂ) ^ s = 1 := by
    rw [cpow_neg, inv_mul_cancel₀]
    rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]
    exact Or.inl hN.ne'
  calc (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-s)
      = (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-s) * ((N : ℂ) ^ (-s) * (N : ℂ) ^ s) := by
          rw [hNs, mul_one]
    _ = ((((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-s) * (N : ℂ) ^ (-s)) * (N : ℂ) ^ s := by ring
    _ = (n : ℂ) ^ (-s) * (N : ℂ) ^ s := by rw [← hmul]
    _ = ((n : ℂ) ^ s)⁻¹ * (N : ℂ) ^ s := by rw [cpow_neg]

private lemma norm_roughCoeff_le_one {j : ℕ} (χ : DirichletCharacter ℂ j) (k : ℕ)
    {g : ℕ → ℝ} (hg : IsSWWeight g) (w : ℝ) (n : ℕ) :
    ‖roughCoeff g w k χ n‖ ≤ 1 := by
  unfold roughCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |(if n.Coprime k then roughSeq g w n else 0 : ℝ)| ≤ 1 := by
    split_ifs
    · unfold roughSeq
      split_ifs
      · exact hg.abs_le_one n
      · simp
    · simp
  exact (mul_le_mul h1 (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- **Pieces (a)+(c) proved**: Perron/Mellin inversion of the 24-fold box-averaged weight at
`Re s = 3/2`. -/
theorem roughSWPerronPremise : RoughSWPerronPremise := by
  intro j _ χ k g hg w h _hh4 hh _hh1 N hN
  have hN_pos : 0 < N := hN
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let a : ℕ → ℂ := roughCoeff g w k χ
  let fC : ℝ → ℂ := fun u => (boxWeight h 24 (-Real.log u) : ℂ)
  let sLine : ℝ → ℂ := fun v => ((3 / 2 : ℝ) : ℂ) + (v : ℂ) * I
  have hsLine_re : ∀ v : ℝ, (sLine v).re = 3 / 2 := fun v => by simp [sLine]
  have hmellin_eq : ∀ v : ℝ, mellin fC (sLine v) = boxKernel h 24 (sLine v) := fun v =>
    mellin_boxWeight_eq_boxKernel hh 24 (by rw [hsLine_re]; norm_num)
  have hvi_box : Integrable (fun v : ℝ => boxKernel h 24 (sLine v)) :=
    verticalIntegrable_boxKernel hh
  have hvi : Integrable (fun v : ℝ => mellin fC (sLine v)) := by
    simpa only [hmellin_eq] using hvi_box
  have hvi_norm : Integrable (fun v : ℝ => ‖boxKernel h 24 (sLine v)‖) := hvi_box.norm
  have hsum : LSeriesSummable a (3 / 2 : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
      (fun n _ => norm_roughCoeff_le_one χ k hg w n) (by norm_num)
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  -- Step 1: Pointwise Mellin inversion for each `n ≥ 1`
  have hterm_id : ∀ n : ℕ, 1 ≤ n →
      ((boxWeight h 24 (Real.log N - Real.log n) : ℝ) : ℂ) * a n =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ v : ℝ, LSeries.term a (sLine v) n * (boxKernel h 24 (sLine v) * (N : ℂ) ^ (sLine v)) := by
    intro n hn1
    have hn_pos : 0 < n := hn1
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hux : 0 < (n : ℝ) / (N : ℝ) := div_pos hn_rpos hN_rpos
    have hcontAt : ContinuousAt fC ((n : ℝ) / (N : ℝ)) := by
      have hlog : ContinuousAt (fun u : ℝ => -Real.log u) ((n : ℝ) / (N : ℝ)) :=
        (Real.continuousAt_log hux.ne').neg
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((continuous_boxWeight_succ hh 23).continuousAt.comp hlog))
    have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) fC hux
      (mellinConvergent_boxWeight hh 24 (by norm_num)) hvi hcontAt
    have hlog_eq : -Real.log ((n : ℝ) / (N : ℝ)) = Real.log N - Real.log n := by
      rw [Real.log_div hn_rpos.ne' hN_rpos.ne']; ring
    have hfC_val : ((boxWeight h 24 (Real.log N - Real.log n) : ℝ) : ℂ) = fC ((n : ℝ) / (N : ℝ)) := by
      simp [fC, hlog_eq]
    rw [hfC_val, ← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpull : (1 / (2 * (Real.pi : ℂ)) *
          ∫ v : ℝ, (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-(sLine v)) • mellin fC (sLine v)) * a n =
        (1 / (2 * (Real.pi : ℂ))) *
          (a n * ∫ v : ℝ, (((n : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-(sLine v)) * mellin fC (sLine v)) := by
      simp only [smul_eq_mul]; ring
    rw [hpull, ← integral_const_mul]
    apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [hmellin_eq v, div_cpow_neg_eq_mul hn_pos hN_pos (sLine v),
      LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)]
    simp only [div_eq_mul_inv]
    ring
  -- Step 2: Extend finite sum `Icc 1 N` to `tsum` over `ℕ`
  have hfin_eq_tsum :
      smoothedSum (roughSeq g w) k h 24 χ N =
        ∑' n : ℕ, (if n = 0 then 0 else
          ((boxWeight h 24 (Real.log N - Real.log n) : ℝ) : ℂ) * a n) := by
    unfold smoothedSum
    rw [tsum_eq_sum (s := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [hn0, ↓reduceIte, a, roughCoeff]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hgt : N < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
        have hlt : Real.log (N : ℝ) - Real.log (n : ℝ) < 0 :=
          sub_lt_zero.mpr (Real.log_lt_log hN_rpos (Nat.cast_lt.mpr hgt))
        rw [boxWeight_eq_zero_of_lt_zero hh 24 hlt, Complex.ofReal_zero, zero_mul]
  rw [hfin_eq_tsum]
  -- Step 3: Swap `∑'` and `∫` via `MeasureTheory.integral_tsum`
  let F : ℕ → ℝ → ℂ := fun n v =>
    LSeries.term a (sLine v) n * (boxKernel h 24 (sLine v) * (N : ℂ) ^ (sLine v))
  have hLHS_terms : ∀ n : ℕ,
      (if n = 0 then 0 else ((boxWeight h 24 (Real.log N - Real.log n) : ℝ) : ℂ) * a n) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, F n v := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, LSeries.term_zero]
    · simp only [hn0, ↓reduceIte]
      exact hterm_id n (Nat.one_le_iff_ne_zero.mpr hn0)
  simp_rw [hLHS_terms]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    have hsLine : Continuous sLine :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc1 : Continuous (fun v : ℝ => LSeries.term a (sLine v) n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div ?_ (fun v => ?_)
        · exact hsLine.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))
        · rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]
          exact Or.inl hn0
    have hc2 : Continuous (fun v : ℝ => boxKernel h 24 (sLine v)) :=
      continuous_boxKernel_line hh 24 (3 / 2) (by norm_num)
    have hc3 : Continuous (fun v : ℝ => (N : ℂ) ^ (sLine v)) :=
      hsLine.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hN_pos.ne'))
    exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
  have hF_norm_le : ∀ (n : ℕ) (v : ℝ),
      ‖F n v‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ *
        ((N : ℝ) ^ (3 / 2 : ℝ) * ‖boxKernel h 24 (sLine v)‖) := by
    intro n v
    simp only [F, norm_mul]
    have ht_norm : ‖LSeries.term a (sLine v) n‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [sLine]
    have hN_norm : ‖(N : ℂ) ^ (sLine v)‖ = (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_rpos]
      simp [sLine]
    rw [ht_norm, hN_norm]
    ring
  have hlint_ne_top : (∑' n : ℕ, ∫⁻ v : ℝ, ‖F n v‖ₑ) ≠ ⊤ := by
    let Cv : ℝ → ℝ := fun v => (N : ℝ) ^ (3 / 2 : ℝ) * ‖boxKernel h 24 (sLine v)‖
    have hCv_int : Integrable Cv := hvi_norm.const_mul _
    have hCv_nn : ∀ v : ℝ, 0 ≤ Cv v := fun v => by positivity
    have hI_lt : (∫⁻ v : ℝ, ENNReal.ofReal (Cv v)) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hCv_nn)).mp hCv_int.hasFiniteIntegral
    have hterm_lint : ∀ n : ℕ,
        (∫⁻ v : ℝ, ‖F n v‖ₑ) = ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ *
          ∫⁻ v : ℝ, ENNReal.ofReal (Cv v) := by
      intro n
      have heq : (fun v : ℝ => ‖F n v‖ₑ) =
          fun v : ℝ => ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ENNReal.ofReal (Cv v) := by
        ext v
        rw [← ofReal_norm, hF_norm_le n v, ENNReal.ofReal_mul (norm_nonneg _)]
      rw [heq, lintegral_const_mul'' _ hCv_int.aemeasurable.ennreal_ofReal]
    simp_rw [hterm_lint, ENNReal.tsum_mul_right]
    have htsum_lt : (∑' n : ℕ, ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_lt_top
    exact (ENNReal.mul_lt_top htsum_lt hI_lt).ne
  rw [tsum_mul_left, ← MeasureTheory.integral_tsum hF_meas hlint_ne_top]
  unfold lineIntegral
  apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hswap : (∑' n : ℕ, F n v) =
      (∑' n : ℕ, LSeries.term a (sLine v) n) * (boxKernel h 24 (sLine v) * (N : ℂ) ^ (sLine v)) :=
    tsum_mul_right
  rw [hswap]
  change LSeries a (sLine v) * (boxKernel h 24 (sLine v) * (N : ℂ) ^ (sLine v)) =
    LSeries a (sLine v) * boxKernel h 24 (sLine v) * (N : ℂ) ^ (sLine v)
  ring

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
