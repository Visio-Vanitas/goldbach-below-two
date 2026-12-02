import GoldbachBelowTwo.Distribution.WP57.TruncationStatements
import GoldbachBelowTwo.Certificates.AllEvenCells.ExpSound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Certified exponential bounds, Lee–Nosal relative error, and Abel summation for `thetaCheb`

Provides:
1. Pure-kernel certified exponential / logarithm bounds via `ExpSound` (`decide +kernel`).
2. Monotonicity of `y ↦ y² e^{-y/2}` on `[4, ∞)` and the Lee–Nosal Theorem 1.2 relative error
   bounds `|θ(t) - t| ≤ 0.0026 t` (for `log t ≥ 16.8`) and `|θ(t) - t| ≤ 0.00004 t`
   (for `log t ≥ 27.88`).
3. Exact Abel summation for `thetaCheb` on `[Y, S]` and `[1, X]`, together with the
   partial-summation upper bound on `(Y, S]`.
-/

open Real Finset MeasureTheory

namespace GoldbachBelowTwo.AllEvenExcl

open GoldbachBelowTwo.Distribution.WP57
open GoldbachBelowTwo.AllEvenCells

/-! ## Certified numeric exponential bounds via `ExpSound` -/

theorem exp_9211_div_2000_ge_100 : (100 : ℝ) ≤ Real.exp (9211 / 2000 : ℝ) := by
  have h := le_exp_of (s := (9211 / 2000 : ℚ)) (n := 100) (by decide +kernel)
  simpa using h

theorem two_mul_log_100_le : 2 * Real.log 100 ≤ 9211 / 1000 := by
  have h := Real.log_le_log (by norm_num) exp_9211_div_2000_ge_100
  rw [Real.log_exp] at h
  linarith

theorem log_100_le : Real.log 100 ≤ 4606 / 1000 := by
  linarith [two_mul_log_100_le]

theorem exp_7_ge_1000 : (1000 : ℝ) ≤ Real.exp (7 : ℝ) := by
  have h := le_exp_of (s := (7 : ℚ)) (n := 1000) (by decide +kernel)
  simpa using h

theorem exp_168_div_10_ge_2657 : (2657 : ℝ) ≤ Real.exp (168 / 10 : ℝ) := by
  have h := le_exp_of (s := (168 / 10 : ℚ)) (n := 2657) (by decide +kernel)
  simpa using h

theorem exp_neg_84_div_10_le : Real.exp (-(84 / 10 : ℝ)) ≤ 23 / 100000 := by
  have h := exp_neg_le_of (s := (84 / 10 : ℚ)) (U := (23 / 100000 : ℚ)) (by decide +kernel)
  simpa using h

theorem exp_neg_1394_div_100_le : Real.exp (-(1394 / 100 : ℝ)) ≤ 10 / 10000000 := by
  have h := exp_neg_le_of (s := (1394 / 100 : ℚ)) (U := (10 / 10000000 : ℚ)) (by decide +kernel)
  simpa using h

theorem exp_106_div_4998_le : Real.exp (106 / 4998 : ℝ) ≤ 103 / 100 := by
  have h := exp_le_of_pos (x := (106 / 4998 : ℚ)) (U := (103 / 100 : ℚ)) (by decide +kernel)
  simpa using h

theorem exp_980_div_4998_le : Real.exp (980 / 4998 : ℝ) ≤ 125 / 100 := by
  have h := exp_le_of_pos (x := (980 / 4998 : ℚ)) (U := (125 / 100 : ℚ)) (by decide +kernel)
  simpa using h

/-! ## Lee–Nosal Theorem 1.2 relative error bounds -/

private lemma antitoneOn_sq_mul_exp_neg_half :
    AntitoneOn (fun y : ℝ => y ^ 2 * Real.exp (-y / 2)) (Set.Ici (4 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 4) ?_ ?_ ?_
  · exact Continuous.continuousOn (by fun_prop)
  · intro y _
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_id.pow 2).mul (((differentiableAt_id.neg).div_const 2).exp)
  · intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (Real.exp (-y / 2) * (-1 / 2)) y := by
      have ha : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) y := by
        simpa using (hasDerivAt_id y).neg.div_const (2 : ℝ)
      exact ha.exp
    have hd : HasDerivAt (fun x : ℝ => x ^ 2 * Real.exp (-x / 2))
        (2 * y * Real.exp (-y / 2) + y ^ 2 * (Real.exp (-y / 2) * (-1 / 2))) y := h1.mul h2
    rw [hd.deriv]
    have hexp : 0 < Real.exp (-y / 2) := Real.exp_pos _
    have hfac : 2 * y * Real.exp (-y / 2) + y ^ 2 * (Real.exp (-y / 2) * (-1 / 2)) =
        y * (4 - y) / 2 * Real.exp (-y / 2) := by ring
    rw [hfac]
    have hneg : y * (4 - y) / 2 ≤ 0 := by nlinarith only [hy]
    exact mul_nonpos_of_nonpos_of_nonneg hneg hexp.le

theorem lee_nosal_rel_of_log_ge
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {y₀ t : ℝ} (hy4 : 4 ≤ y₀) (hy2657 : 2657 ≤ Real.exp y₀) (ht0 : 0 < t) (hlog : y₀ ≤ Real.log t) :
    |thetaCheb t - t| ≤ (y₀ ^ 2 * Real.exp (-y₀ / 2) / 25) * t := by
  have ht_ge : 2657 ≤ t := by
    calc (2657 : ℝ) ≤ Real.exp y₀ := hy2657
      _ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hlog
      _ = t := Real.exp_log ht0
  have h1 := hLN t ht_ge
  have hsqrt : Real.sqrt t = t * Real.exp (-Real.log t / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht0]
    conv_lhs => rw [show Real.log t * (1 / 2 : ℝ) = Real.log t + (-Real.log t / 2) by ring]
    rw [Real.exp_add, Real.exp_log ht0]
  have hmono : (Real.log t) ^ 2 * Real.exp (-Real.log t / 2) ≤ y₀ ^ 2 * Real.exp (-y₀ / 2) :=
    antitoneOn_sq_mul_exp_neg_half hy4 (hy4.trans hlog) hlog
  calc |thetaCheb t - t|
      ≤ Real.sqrt t * (Real.log t) ^ 2 / 25 := h1
    _ = ((Real.log t) ^ 2 * Real.exp (-Real.log t / 2) / 25) * t := by rw [hsqrt]; ring
    _ ≤ (y₀ ^ 2 * Real.exp (-y₀ / 2) / 25) * t := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        exact div_le_div_of_nonneg_right hmono (by norm_num)

theorem lee_nosal_rel_4283
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {t : ℝ} (ht0 : 0 < t) (hlog : 168 / 10 ≤ Real.log t) :
    |thetaCheb t - t| ≤ (26 / 10000 : ℝ) * t := by
  have h := lee_nosal_rel_of_log_ge hLN (by norm_num) exp_168_div_10_ge_2657 ht0 hlog
  have hnum : (168 / 10 : ℝ) ^ 2 * Real.exp (-(168 / 10 : ℝ) / 2) / 25 ≤ 26 / 10000 := by
    have he : Real.exp (-(168 / 10 : ℝ) / 2) ≤ 23 / 100000 := by
      convert exp_neg_84_div_10_le using 2; norm_num
    nlinarith only [he]
  exact h.trans (mul_le_mul_of_nonneg_right hnum ht0.le)

theorem lee_nosal_rel_65
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {t : ℝ} (ht0 : 0 < t) (hlog : 2788 / 100 ≤ Real.log t) :
    |thetaCheb t - t| ≤ (4 / 100000 : ℝ) * t := by
  have h2657 : (2657 : ℝ) ≤ Real.exp (2788 / 100 : ℝ) :=
    exp_168_div_10_ge_2657.trans (Real.exp_le_exp.mpr (by norm_num))
  have h := lee_nosal_rel_of_log_ge hLN (by norm_num) h2657 ht0 hlog
  have hnum : (2788 / 100 : ℝ) ^ 2 * Real.exp (-(2788 / 100 : ℝ) / 2) / 25 ≤ 4 / 100000 := by
    have he : Real.exp (-(2788 / 100 : ℝ) / 2) ≤ 10 / 10000000 := by
      convert exp_neg_1394_div_100_le using 2; norm_num
    nlinarith only [he]
  exact h.trans (mul_le_mul_of_nonneg_right hnum ht0.le)

/-! ## General Abel summation for `thetaCheb` -/

theorem thetaCheb_nonneg' (x : ℝ) : 0 ≤ thetaCheb x := by
  unfold thetaCheb
  refine Finset.sum_nonneg fun p hp => ?_
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  exact Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)

theorem thetaCheb_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : thetaCheb x = 0 := by
  unfold thetaCheb
  refine Finset.sum_eq_zero fun p hp => ?_
  have hmem := Finset.mem_filter.mp hp
  have hlt : p < ⌊x⌋₊ + 1 := Finset.mem_range.mp hmem.1
  have hfl : ⌊x⌋₊ ≤ 1 := by
    by_cases hx0 : 0 ≤ x
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hx0).mpr hx)
    · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)]; omega
  have h2 := hmem.2.two_le
  omega

private lemma primesLE_eq_filter_range' (n : ℕ) :
    Nat.primesLE n = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private lemma sum_primesLE_log_eq_thetaCheb' (X : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p = thetaCheb X := by
  rw [primesLE_eq_filter_range']; rfl

private lemma sum_primesLE_ite_le_log' {X t : ℝ} (ht0 : 0 ≤ t) (htX : t ≤ X) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊, (if (p : ℝ) ≤ t then Real.log p else 0) = thetaCheb t := by
  rw [← Finset.sum_filter]
  unfold thetaCheb
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨_, hp⟩, hpt⟩
    exact ⟨(Nat.le_floor_iff ht0).mpr hpt, hp⟩
  · rintro ⟨hpt, hp⟩
    exact ⟨⟨hpt.trans (Nat.floor_mono htX), hp⟩, (Nat.le_floor_iff ht0).mp hpt⟩

private lemma intervalIntegrable_ite_ge_and_integral'
    {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc c d)) :
    IntervalIntegrable (fun t => if c ≤ t then g t else 0) volume a d ∧
      ∫ t in a..d, (if c ≤ t then g t else 0) = ∫ t in c..d, g t := by
  let f : ℝ → ℝ := fun t => if c ≤ t then g t else 0
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
    rw [MeasureTheory.ae_iff]
    simp
  have hf_ae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc a c → f t = 0 := by
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hac] at hmem
    have hlt : t < c := lt_of_le_of_ne hmem.2 ht
    simp [f, not_le.mpr hlt]
  have hf_ae' : f =ᵐ[volume.restrict (Set.uIoc a c)] (fun _ => (0 : ℝ)) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hf_ae
  have hInt1 : IntervalIntegrable f volume a c :=
    intervalIntegrable_const.congr_ae hf_ae'.symm
  have hEq1 : ∫ t in a..c, f t = 0 := by
    rw [intervalIntegral.integral_congr_ae hf_ae, intervalIntegral.integral_zero]
  have hf_eq2 : ∀ t ∈ Set.uIcc c d, f t = g t := by
    intro t ht
    rw [Set.uIcc_of_le hcd] at ht
    simp [f, ht.1]
  have hInt2 : IntervalIntegrable f volume c d :=
    (hg.intervalIntegrable_of_Icc hcd).congr fun t ht => (hf_eq2 t (Set.uIoc_subset_uIcc ht)).symm
  have hEq2 : ∫ t in c..d, f t = ∫ t in c..d, g t :=
    intervalIntegral.integral_congr hf_eq2
  refine ⟨hInt1.trans hInt2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hEq1, zero_add, hEq2]

private lemma intervalIntegrable_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have hfun : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
    ext t; simp [Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum := intervalIntegrable_sum' s hfs
    have h1 : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1, intervalIntegral.integral_add hfi hsum, ih hfs, Finset.sum_insert hi]

/-- Exact Abel summation for `thetaCheb` over `(Y, S]` for any `C¹` weight `G` on `[Y, S]`. -/
theorem abel_sum_primes_Ioc {Y S : ℝ} (hY0 : 0 ≤ Y) (hYS : Y ≤ S)
    {G G' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc Y S, HasDerivAt G (G' t) t)
    (hcont' : ContinuousOn G' (Set.Icc Y S)) :
    IntervalIntegrable (fun t => thetaCheb t * G' t) volume Y S ∧
      ∑ p ∈ (Nat.primesLE ⌊S⌋₊).filter (fun p : ℕ => Y < (p : ℝ)), G p * Real.log p =
        thetaCheb S * G S - thetaCheb Y * G Y - ∫ t in Y..S, thetaCheb t * G' t := by
  have hS0 : 0 ≤ S := hY0.trans hYS
  let k : ℕ → ℝ → ℝ := fun p t => if (p : ℝ) ≤ t then Real.log p * G' t else 0
  have hpiece : ∀ p ∈ Nat.primesLE ⌊S⌋₊,
      IntervalIntegrable (k p) volume Y S ∧
        ∫ t in Y..S, k p t =
          if Y < (p : ℝ) then Real.log p * (G S - G p) else Real.log p * (G S - G Y) := by
    intro p hp
    have hp_mem := Nat.mem_primesLE.mp hp
    have hpS : (p : ℝ) ≤ S := (Nat.le_floor_iff hS0).mp hp_mem.1
    by_cases hYp : Y < (p : ℝ)
    · have hcontp : ContinuousOn (fun t => Real.log p * G' t) (Set.Icc (p : ℝ) S) :=
        continuousOn_const.mul (hcont'.mono (Set.Icc_subset_Icc_left hYp.le))
      obtain ⟨hInt, hEq⟩ := intervalIntegrable_ite_ge_and_integral' hYp.le hpS hcontp
      refine ⟨hInt, ?_⟩
      simp only [hYp, ↓reduceIte]
      rw [hEq]
      have hdp : ∀ t ∈ Set.uIcc (p : ℝ) S, HasDerivAt (fun x => Real.log p * G x) (Real.log p * G' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hpS] at ht
        exact (hderiv t ⟨hYp.le.trans ht.1, ht.2⟩).const_mul (Real.log p)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdp (hcontp.intervalIntegrable_of_Icc hpS)]
      ring
    · have hpY : (p : ℝ) ≤ Y := not_lt.mp hYp
      have hEqFun : ∀ t ∈ Set.uIcc Y S, k p t = Real.log p * G' t := by
        intro t ht
        rw [Set.uIcc_of_le hYS] at ht
        simp [k, hpY.trans ht.1]
      have hcontY : ContinuousOn (fun t => Real.log p * G' t) (Set.Icc Y S) :=
        continuousOn_const.mul hcont'
      have hInt : IntervalIntegrable (k p) volume Y S :=
        (hcontY.intervalIntegrable_of_Icc hYS).congr fun t ht => (hEqFun t (Set.uIoc_subset_uIcc ht)).symm
      refine ⟨hInt, ?_⟩
      simp only [hYp, ↓reduceIte]
      rw [intervalIntegral.integral_congr hEqFun]
      have hdY : ∀ t ∈ Set.uIcc Y S, HasDerivAt (fun x => Real.log p * G x) (Real.log p * G' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hYS] at ht
        exact (hderiv t ht).const_mul (Real.log p)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdY (hcontY.intervalIntegrable_of_Icc hYS)]
      ring
  have hIntSum : IntervalIntegrable (fun t => ∑ p ∈ Nat.primesLE ⌊S⌋₊, k p t) volume Y S :=
    intervalIntegrable_sum' _ fun p hp => (hpiece p hp).1
  have hEqSum : ∀ t ∈ Set.uIcc Y S,
      ∑ p ∈ Nat.primesLE ⌊S⌋₊, k p t = thetaCheb t * G' t := by
    intro t ht
    rw [Set.uIcc_of_le hYS] at ht
    have h1 : ∑ p ∈ Nat.primesLE ⌊S⌋₊, k p t =
        (∑ p ∈ Nat.primesLE ⌊S⌋₊, (if (p : ℝ) ≤ t then Real.log p else 0)) * G' t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [k]; split_ifs <;> ring
    rw [h1, sum_primesLE_ite_le_log' (hY0.trans ht.1) ht.2]
  have hIntTheta : IntervalIntegrable (fun t => thetaCheb t * G' t) volume Y S :=
    hIntSum.congr fun t ht => hEqSum t (Set.uIoc_subset_uIcc ht)
  refine ⟨hIntTheta, ?_⟩
  have hIntVal : ∫ t in Y..S, thetaCheb t * G' t =
      ∑ p ∈ Nat.primesLE ⌊S⌋₊,
        (if Y < (p : ℝ) then Real.log p * (G S - G p) else Real.log p * (G S - G Y)) := by
    rw [← intervalIntegral.integral_congr hEqSum,
      intervalIntegral_sum' _ fun p hp => (hpiece p hp).1]
    exact Finset.sum_congr rfl fun p hp => (hpiece p hp).2
  have hSplit : ∑ p ∈ Nat.primesLE ⌊S⌋₊,
      (if Y < (p : ℝ) then Real.log p * (G S - G p) else Real.log p * (G S - G Y)) =
      (∑ p ∈ Nat.primesLE ⌊S⌋₊, Real.log p) * G S -
        (∑ p ∈ (Nat.primesLE ⌊S⌋₊).filter (fun p : ℕ => Y < (p : ℝ)), G p * Real.log p) -
        (∑ p ∈ Nat.primesLE ⌊S⌋₊, if (p : ℝ) ≤ Y then Real.log p else 0) * G Y := by
    have h1 : ∀ p ∈ Nat.primesLE ⌊S⌋₊,
        (if Y < (p : ℝ) then Real.log p * (G S - G p) else Real.log p * (G S - G Y)) =
          Real.log p * G S - (if Y < (p : ℝ) then G p * Real.log p else 0) -
            (if (p : ℝ) ≤ Y then Real.log p else 0) * G Y := by
      intro p _
      by_cases h : Y < (p : ℝ)
      · have hnot : ¬ (p : ℝ) ≤ Y := not_le.mpr h
        simp [h, hnot]; ring
      · have hle : (p : ℝ) ≤ Y := not_lt.mp h
        simp [h, hle]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter]
  rw [hIntVal, hSplit, sum_primesLE_log_eq_thetaCheb', sum_primesLE_ite_le_log' hY0 hYS]
  ring

/-- Exact Abel summation for `thetaCheb` over `[1, X]` for any `C¹` weight `G` on `[1, X]`. -/
theorem abel_sum_primes_le {X : ℝ} (hX : 1 ≤ X)
    {G G' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (1 : ℝ) X, HasDerivAt G (G' t) t)
    (hcont' : ContinuousOn G' (Set.Icc (1 : ℝ) X)) :
    IntervalIntegrable (fun t => thetaCheb t * G' t) volume 1 X ∧
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, G p * Real.log p =
        thetaCheb X * G X - ∫ t in (1 : ℝ)..X, thetaCheb t * G' t := by
  obtain ⟨hInt, hEq⟩ := abel_sum_primes_Ioc zero_le_one hX hderiv hcont'
  have hfilt : (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ => (1 : ℝ) < (p : ℝ)) = Nat.primesLE ⌊X⌋₊ := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  rw [hfilt, thetaCheb_eq_zero_of_lt_two (x := 1) (by norm_num), zero_mul, sub_zero] at hEq
  exact ⟨hInt, hEq⟩

/-- Partial-summation upper bound on `(Y, S]` given `|θ(t) - t| ≤ ε t` on `[Y, S]`. -/
theorem abel_sum_primes_Ioc_le {Y S ε : ℝ} (hY0 : 0 ≤ Y) (hYS : Y ≤ S)
    {G G' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc Y S, HasDerivAt G (G' t) t)
    (hcont' : ContinuousOn G' (Set.Icc Y S))
    (hrel : ∀ t ∈ Set.Icc Y S, |thetaCheb t - t| ≤ ε * t) :
    ∑ p ∈ (Nat.primesLE ⌊S⌋₊).filter (fun p : ℕ => Y < (p : ℝ)), G p * Real.log p ≤
      (∫ t in Y..S, G t) + ε * (|G S| * S + |G Y| * Y + ∫ t in Y..S, t * |G' t|) := by
  obtain ⟨hIntTheta, hEq⟩ := abel_sum_primes_Ioc hY0 hYS hderiv hcont'
  have hcontG : ContinuousOn G (Set.Icc Y S) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hIntG : IntervalIntegrable G volume Y S := hcontG.intervalIntegrable_of_Icc hYS
  have hIntTG' : IntervalIntegrable (fun t => t * G' t) volume Y S :=
    (continuousOn_id.mul hcont').intervalIntegrable_of_Icc hYS
  have hIntAbs : IntervalIntegrable (fun t => t * |G' t|) volume Y S :=
    (continuousOn_id.mul hcont'.abs).intervalIntegrable_of_Icc hYS
  -- Integration by parts for the main term: S G(S) - Y G(Y) - ∫_Y^S t G'(t) = ∫_Y^S G(t)
  have hIBP : S * G S - Y * G Y - ∫ t in Y..S, t * G' t = ∫ t in Y..S, G t := by
    have hd : ∀ t ∈ Set.uIcc Y S, HasDerivAt (fun x => x * G x) (G t + t * G' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hYS] at ht
      have h : HasDerivAt (fun x => x * G x) (1 * G t + t * G' t) t :=
        (hasDerivAt_id' t).mul (hderiv t ht)
      simpa using h
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hIntG.add hIntTG')
    rw [intervalIntegral.integral_add hIntG hIntTG'] at hF
    linarith
  have hIntErr : IntervalIntegrable (fun t => -(thetaCheb t - t) * G' t) volume Y S := by
    have hfun : (fun t => -(thetaCheb t - t) * G' t) = fun t => t * G' t - thetaCheb t * G' t := by
      ext t; ring
    rw [hfun]
    exact hIntTG'.sub hIntTheta
  have hIntErrBound : ∫ t in Y..S, -(thetaCheb t - t) * G' t ≤ ε * ∫ t in Y..S, t * |G' t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hYS hIntErr (hIntAbs.const_mul ε) fun t ht => ?_
    have h1 : -(thetaCheb t - t) * G' t ≤ |-(thetaCheb t - t) * G' t| := le_abs_self _
    rw [abs_mul, abs_neg] at h1
    have h2 : |thetaCheb t - t| * |G' t| ≤ (ε * t) * |G' t| :=
      mul_le_mul_of_nonneg_right (hrel t ht) (abs_nonneg _)
    linarith
  have hBndS : (thetaCheb S - S) * G S ≤ ε * (|G S| * S) := by
    calc (thetaCheb S - S) * G S ≤ |(thetaCheb S - S) * G S| := le_abs_self _
      _ = |thetaCheb S - S| * |G S| := abs_mul _ _
      _ ≤ (ε * S) * |G S| := mul_le_mul_of_nonneg_right (hrel S ⟨hYS, le_rfl⟩) (abs_nonneg _)
      _ = ε * (|G S| * S) := by ring
  have hBndY : -((thetaCheb Y - Y) * G Y) ≤ ε * (|G Y| * Y) := by
    calc -((thetaCheb Y - Y) * G Y) ≤ |-((thetaCheb Y - Y) * G Y)| := le_abs_self _
      _ = |thetaCheb Y - Y| * |G Y| := by rw [abs_neg, abs_mul]
      _ ≤ (ε * Y) * |G Y| := mul_le_mul_of_nonneg_right (hrel Y ⟨le_rfl, hYS⟩) (abs_nonneg _)
      _ = ε * (|G Y| * Y) := by ring
  have hDiffInt : (∫ t in Y..S, t * G' t) - (∫ t in Y..S, thetaCheb t * G' t) =
      ∫ t in Y..S, -(thetaCheb t - t) * G' t := by
    rw [← intervalIntegral.integral_sub hIntTG' hIntTheta]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hEq]
  linarith

end GoldbachBelowTwo.AllEvenExcl
