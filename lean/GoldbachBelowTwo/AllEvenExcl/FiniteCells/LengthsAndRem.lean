import GoldbachBelowTwo.AllEvenExcl.FiniteCells.QuadFiber
import GoldbachBelowTwo.AllEvenExcl.FiniteCells.ThetaBounds
import GoldbachBelowTwo.AllEvenExcl.HalfLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Length-sum and remainder-sum bounds for finite cells (paper §4.1)

Proves from Rosser–Schoenfeld (3.6) and Lee–Nosal Theorem 1.2:
1. `lenSumW_le_of_leenosal_4283` (`D = 0.256`, `log N ≥ 42.83`) and
   `lenSumW_le_of_leenosal_65` (`D = 0.2501`, `log N ≥ 65`).
2. `lenSumQ_le_of_leenosal_4283` (`D = 0.338`, `log N ≥ 42.83`) and
   `lenSumQ_le_of_leenosal_65` (`D = 0.3334`, `log N ≥ 65`).
3. `remSum_linear_le_jR` and `remSum_quad_le_jR`: the per-fibre remainder prime sums bounded
   by `jR C.quad a K · √N / L` (times `supWeight C.quad`).
-/

open Real Finset MeasureTheory

namespace GoldbachBelowTwo.AllEvenExcl

open GoldbachBelowTwo.Distribution.WP57

/-! ## Shared `u`-integral and step-function helpers -/

private lemma intervalIntegrable_ite_ge_and_integral''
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

private lemma intervalIntegrable_sum'' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have hfun : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
    ext t; simp [Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_sum'' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum := intervalIntegrable_sum'' s hfs
    have h1 : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1, intervalIntegral.integral_add hfi hsum, ih hfs, Finset.sum_insert hi]

private lemma rpow_sub_eq_u_integral' {b : ℝ} {N r : ℕ} (m : ℝ)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hr : r.Prime) (hrN : r * r ≤ N) :
    let X : ℝ → ℝ := fun u => (N : ℝ) ^ (u / (1 + u))
    let f : ℝ → ℝ := fun u =>
      if (r : ℝ) ≤ X u then (m * Real.log r / u ^ 2) * (r : ℝ) ^ (m / u) else 0
    IntervalIntegrable f volume b 1 ∧
      ∫ u in b..1, f u = (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r)) ^ m - (r : ℝ) ^ m := by
  intro X f
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have hr0 : (0 : ℝ) < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have hrN_real : (r : ℝ) * r ≤ N := by exact_mod_cast hrN
  have hN0 : (0 : ℝ) < N := by nlinarith only [hr0, hrN_real]
  have hlogN : 2 * Real.log r ≤ Real.log N := by
    have h1 := Real.log_le_log (by positivity) hrN_real
    rw [Real.log_mul hr0.ne' hr0.ne'] at h1
    linarith
  have hdenom : 0 < Real.log N - Real.log r := by linarith
  let uStar : ℝ := Real.log r / (Real.log N - Real.log r)
  have huStar_pos : 0 < uStar := div_pos hlogr hdenom
  have huStar_le1 : uStar ≤ 1 := (div_le_one hdenom).mpr (by linarith)
  let u0 : ℝ := max b uStar
  have hbu0 : b ≤ u0 := le_max_left b uStar
  have hu01 : u0 ≤ 1 := max_le hb1.le huStar_le1
  have hu0_pos : 0 < u0 := lt_of_lt_of_le hb0 hbu0
  have hiff : ∀ u ∈ Set.uIcc b 1, ((r : ℝ) ≤ X u ↔ u0 ≤ u) := by
    intro u hu
    rw [Set.uIcc_of_le hb1.le] at hu
    have hX_pos : 0 < X u := Real.rpow_pos_of_pos hN0 _
    have h1 : (r : ℝ) ≤ X u ↔ Real.log r ≤ Real.log (X u) :=
      (Real.log_le_log_iff hr0 hX_pos).symm
    have h2 : Real.log (X u) = u / (1 + u) * Real.log N := by
      simp only [X, Real.log_rpow hN0]
    rw [h1, h2]
    have h3 : Real.log r ≤ u / (1 + u) * Real.log N ↔ uStar ≤ u := by
      have h1u : (0 : ℝ) < 1 + u := by linarith [hu.1]
      rw [div_mul_eq_mul_div, le_div_iff₀ h1u]
      constructor
      · intro h; rw [div_le_iff₀ hdenom]; linarith
      · intro h; rw [div_le_iff₀ hdenom] at h; linarith
    rw [h3]
    simp only [u0, max_le_iff, hu.1, true_and]
  let g : ℝ → ℝ := fun u => (m * Real.log r / u ^ 2) * (r : ℝ) ^ (m / u)
  let f' : ℝ → ℝ := fun u => if u0 ≤ u then g u else 0
  have hcont : ContinuousOn g (Set.Icc u0 1) := by
    refine (continuousOn_const.div (continuousOn_id.pow 2) fun u hu => ?_).mul ?_
    · exact pow_ne_zero 2 (lt_of_lt_of_le hu0_pos hu.1).ne'
    · exact continuousOn_const.rpow (continuousOn_const.div continuousOn_id fun u hu =>
        (lt_of_lt_of_le hu0_pos hu.1).ne') (fun _ _ => Or.inl hr0.ne')
  obtain ⟨hInt', hEq'⟩ := intervalIntegrable_ite_ge_and_integral'' hbu0 hu01 hcont
  have hfeq : ∀ u ∈ Set.uIcc b 1, f u = f' u := by
    intro u hu
    simp only [f, f', g, hiff u hu]
  have hInt : IntervalIntegrable f volume b 1 :=
    hInt'.congr fun u hu => (hfeq u (Set.uIoc_subset_uIcc hu)).symm
  have hEq : ∫ u in b..1, f u = ∫ u in u0..1, g u := by
    rw [intervalIntegral.integral_congr hfeq, hEq']
  have hderiv : ∀ u ∈ Set.uIcc u0 1,
      HasDerivAt (fun x : ℝ => -((r : ℝ) ^ (m / x))) (g u) u := by
    intro u hu
    rw [Set.uIcc_of_le hu01] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu.1
    have hfun : (fun x : ℝ => -((r : ℝ) ^ (m / x))) =
        fun x => -Real.exp ((m * Real.log r) * x⁻¹) := by
      ext x
      rw [Real.rpow_def_of_pos hr0]
      congr 2; ring
    rw [hfun]
    have hd := (((hasDerivAt_inv hu_pos.ne').const_mul (m * Real.log r)).exp).neg
    convert hd using 1
    simp only [g, Real.rpow_def_of_pos hr0]
    have hexp : Real.exp (Real.log r * (m / u)) = Real.exp (m * Real.log r * u⁻¹) := by
      congr 1; ring
    rw [hexp]
    have hu_ne : u ≠ 0 := hu_pos.ne'
    field_simp [hu_ne]
  have hFTC : ∫ u in u0..1, g u = (r : ℝ) ^ (m / u0) - (r : ℝ) ^ m := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hu01)]
    simp only [div_one]
    ring
  have hrStar : (r : ℝ) ^ (1 / uStar) = (N : ℝ) / r := by
    rw [Real.rpow_def_of_pos hr0]
    have h1 : Real.log r * (1 / uStar) = Real.log N - Real.log r := by
      simp only [uStar]
      field_simp [hlogr.ne', hdenom.ne']
    rw [h1, Real.exp_sub, Real.exp_log hN0, Real.exp_log hr0]
  have hrMin : (r : ℝ) ^ (1 / u0) = min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) := by
    rcases le_total b uStar with hle | hle
    · have hu0_eq : u0 = uStar := max_eq_right hle
      rw [hu0_eq, hrStar]
      symm
      refine min_eq_right ?_
      rw [← hrStar]
      exact Real.rpow_le_rpow_of_exponent_le hr1.le (one_div_le_one_div_of_le hb0 hle)
    · have hu0_eq : u0 = b := max_eq_left hle
      rw [hu0_eq]
      symm
      refine min_eq_left ?_
      rw [← hrStar]
      exact Real.rpow_le_rpow_of_exponent_le hr1.le (one_div_le_one_div_of_le huStar_pos hle)
  have hpowm : (r : ℝ) ^ (m / u0) = (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r)) ^ m := by
    rw [← hrMin, ← Real.rpow_mul hr0.le]
    congr 1; ring
  exact ⟨hInt, by rw [hEq, hFTC, hpowm]⟩

private lemma integral_inv_sq' {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∫ u in b..1, (1 : ℝ) / u ^ 2 = (1 - b) / b := by
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / u ^ 2) (Set.Icc b 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
      pow_ne_zero 2 (lt_of_lt_of_le hb0 hu.1).ne'
  have hderiv : ∀ u ∈ Set.uIcc b 1, HasDerivAt (fun x : ℝ => -x⁻¹) ((1 : ℝ) / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hb1] at hu
    have hu_ne : u ≠ 0 := (lt_of_lt_of_le hb0 hu.1).ne'
    have hd := (hasDerivAt_inv hu_ne).neg
    convert hd using 1
    field_simp [hu_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hb1)]
  field_simp [hb0.ne']
  ring

private lemma primesLE_sqrt_filter_le_X' {N : ℕ} {u : ℝ} (hN : 0 < N)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ((Nat.primesLE (Nat.sqrt N)).filter (fun r : ℕ => (r : ℝ) ≤ (N : ℝ) ^ (u / (1 + u)))) =
      Nat.primesLE ⌊(N : ℝ) ^ (u / (1 + u))⌋₊ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := (N : ℝ) ^ (u / (1 + u))
  have hX0 : 0 ≤ X := (Real.rpow_pos_of_pos hN0 _).le
  have hX_le_sqrt : X ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hfl_le : ⌊X⌋₊ ≤ Nat.sqrt N := by
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.floor_mono hX_le_sqrt
  ext r
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, hr⟩, hrX⟩
    exact ⟨(Nat.le_floor_iff hX0).mpr hrX, hr⟩
  · rintro ⟨hrX, hr⟩
    exact ⟨⟨hrX.trans hfl_le, hr⟩, (Nat.le_floor_iff hX0).mp hrX⟩

/-! ## `log (X / 100)` lower bounds from `log N ≥ 42.83` or `65` -/

private lemma log_X_div_100_ge {N : ℕ} {a u : ℝ} (hL : a ≤ Real.log N) (ha : 0 < a)
    (hu : bAll ≤ u) :
    2499 / 4999 * a - 4606 / 1000 ≤ Real.log ((N : ℝ) ^ (u / (1 + u)) / 100) := by
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact_mod_cast hpos
  have hu0 : 0 < u := lt_of_lt_of_le bAll_pos hu
  have hXpos : 0 < (N : ℝ) ^ (u / (1 + u)) := Real.rpow_pos_of_pos hN0 _
  have hratio : (2499 / 4999 : ℝ) ≤ u / (1 + u) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    unfold bAll at hu
    linarith
  rw [Real.log_div hXpos.ne' (by norm_num), Real.log_rpow hN0]
  have h1 : (2499 / 4999 : ℝ) * a ≤ u / (1 + u) * Real.log N :=
    mul_le_mul hratio hL ha.le (by positivity)
  linarith [log_100_le]

private lemma X_div_100_bounds_4283
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} {u : ℝ} (hL : (4283 / 100 : ℝ) ≤ Real.log N) (hu : bAll ≤ u) :
    let X : ℝ := (N : ℝ) ^ (u / (1 + u))
    1 ≤ X / 100 ∧ X / 100 ≤ X ∧
      ∀ t ∈ Set.Icc (X / 100) X, |thetaCheb t - t| ≤ (26 / 10000 : ℝ) * t := by
  intro X
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact_mod_cast hpos
  have hXpos : 0 < X := Real.rpow_pos_of_pos hN0 _
  have hlogY : (168 / 10 : ℝ) ≤ Real.log (X / 100) := by
    have h := log_X_div_100_ge hL (by norm_num) hu
    linarith
  have hY1 : 1 ≤ X / 100 := by
    have h := Real.exp_le_exp.mpr hlogY
    rw [Real.exp_log (by positivity)] at h
    have h2 := exp_168_div_10_ge_2657
    linarith
  refine ⟨hY1, by linarith, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht.1
  have hlogt : (168 / 10 : ℝ) ≤ Real.log t := hlogY.trans (Real.log_le_log (by positivity) ht.1)
  exact lee_nosal_rel_4283 hLN ht0 hlogt

private lemma X_div_100_bounds_65
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} {u : ℝ} (hL : (65 : ℝ) ≤ Real.log N) (hu : bAll ≤ u) :
    let X : ℝ := (N : ℝ) ^ (u / (1 + u))
    1 ≤ X / 100 ∧ X / 100 ≤ X ∧
      ∀ t ∈ Set.Icc (X / 100) X, |thetaCheb t - t| ≤ (4 / 100000 : ℝ) * t := by
  intro X
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact_mod_cast hpos
  have hXpos : 0 < X := Real.rpow_pos_of_pos hN0 _
  have hlogY : (2788 / 100 : ℝ) ≤ Real.log (X / 100) := by
    have h := log_X_div_100_ge hL (by norm_num) hu
    linarith
  have hY1 : 1 ≤ X / 100 := by
    have h := Real.exp_le_exp.mpr (show (168 / 10 : ℝ) ≤ Real.log (X / 100) by linarith)
    rw [Real.exp_log (by positivity)] at h
    have h2 := exp_168_div_10_ge_2657
    linarith
  refine ⟨hY1, by linarith, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ht.1
  have hlogt : (2788 / 100 : ℝ) ≤ Real.log t := hlogY.trans (Real.log_le_log (by positivity) ht.1)
  exact lee_nosal_rel_65 hLN ht0 hlogt

/-! ## Linear length-sum bound (`lenSumW`) -/

private lemma sum_rpow_log_le' {α X Y ε : ℝ} (hα : 1 ≤ α) (hY1 : 1 ≤ Y) (hYX : Y ≤ X)
    (hrel : ∀ t ∈ Set.Icc Y X, |thetaCheb t - t| ≤ ε * t) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) ^ α * Real.log p ≤
      X ^ (α + 1) * (1 + ε - α / (α + 1) * (1 - ε) * (1 - (Y / X) ^ (α + 1))) := by
  have hX1 : 1 ≤ X := hY1.trans hYX
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := by linarith
  have hderivG : ∀ t ∈ Set.Icc (1 : ℝ) X, HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α - 1)) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
  have hcontG' : ContinuousOn (fun t : ℝ => α * t ^ (α - 1)) (Set.Icc (1 : ℝ) X) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [ht.1]))
  obtain ⟨hInt, hEq⟩ := abel_sum_primes_le hX1 hderivG hcontG'
  have hInt1 : IntervalIntegrable (fun t => thetaCheb t * (α * t ^ (α - 1))) volume 1 Y :=
    hInt.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hY1, hYX⟩)))
  have hInt2 : IntervalIntegrable (fun t => thetaCheb t * (α * t ^ (α - 1))) volume Y X :=
    hInt.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hY1, hYX⟩)))
  have hSplit : ∫ t in (1 : ℝ)..X, thetaCheb t * (α * t ^ (α - 1)) =
      (∫ t in (1 : ℝ)..Y, thetaCheb t * (α * t ^ (α - 1))) +
        ∫ t in Y..X, thetaCheb t * (α * t ^ (α - 1)) :=
    (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
  have hNonneg1 : 0 ≤ ∫ t in (1 : ℝ)..Y, thetaCheb t * (α * t ^ (α - 1)) := by
    refine intervalIntegral.integral_nonneg hY1 fun t ht => ?_
    exact mul_nonneg (thetaCheb_nonneg' t) (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [ht.1]) _))
  have hcontLow : ContinuousOn (fun t : ℝ => (1 - ε) * α * t ^ α) (Set.Icc Y X) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [ht.1]))
  have hLowInt : ∫ t in Y..X, (1 - ε) * α * t ^ α =
      α / (α + 1) * (1 - ε) * (X ^ (α + 1) - Y ^ (α + 1)) := by
    have hα1 : α + 1 ≠ 0 := by linarith
    have hderiv : ∀ t ∈ Set.uIcc Y X,
        HasDerivAt (fun x : ℝ => α / (α + 1) * (1 - ε) * x ^ (α + 1))
          ((1 - ε) * α * t ^ α) t := by
      intro t ht
      rw [Set.uIcc_of_le hYX] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hd := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht0)).const_mul
        (α / (α + 1) * (1 - ε))
      convert hd using 1
      have hsub : α + 1 - 1 = α := by ring
      rw [hsub]
      field_simp [hα1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontLow.intervalIntegrable_of_Icc hYX)]
    ring
  have hMono2 : ∫ t in Y..X, (1 - ε) * α * t ^ α ≤
      ∫ t in Y..X, thetaCheb t * (α * t ^ (α - 1)) := by
    refine intervalIntegral.integral_mono_on hYX (hcontLow.intervalIntegrable_of_Icc hYX) hInt2 fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le hY0 ht.1
    have hpow : t * t ^ (α - 1) = t ^ α := by
      calc t * t ^ (α - 1) = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
        _ = t ^ (1 + (α - 1)) := (Real.rpow_add ht0 1 (α - 1)).symm
        _ = t ^ α := by congr 1; ring
    have hle : (1 - ε) * t ≤ thetaCheb t := by
      have := (abs_le.mp (hrel t ht)).1; linarith
    have hfac : 0 ≤ α * t ^ (α - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
    calc (1 - ε) * α * t ^ α
        = ((1 - ε) * t) * (α * t ^ (α - 1)) := by rw [← hpow]; ring
      _ ≤ thetaCheb t * (α * t ^ (α - 1)) := mul_le_mul_of_nonneg_right hle hfac
  have hXpow : X * X ^ α = X ^ (α + 1) := by
    calc X * X ^ α = X ^ (1 : ℝ) * X ^ α := by rw [Real.rpow_one]
      _ = X ^ (1 + α) := (Real.rpow_add hX0 1 α).symm
      _ = X ^ (α + 1) := by congr 1; ring
  have hX_hi : thetaCheb X ≤ (1 + ε) * X := by
    have := (abs_le.mp (hrel X ⟨hYX, le_rfl⟩)).2; linarith
  have hTop : thetaCheb X * X ^ α ≤ (1 + ε) * X ^ (α + 1) := by
    calc thetaCheb X * X ^ α
        ≤ ((1 + ε) * X) * X ^ α := mul_le_mul_of_nonneg_right hX_hi (Real.rpow_nonneg hX0.le _)
      _ = (1 + ε) * X ^ (α + 1) := by rw [mul_assoc, hXpow]
  have hYpow : X ^ (α + 1) - Y ^ (α + 1) = X ^ (α + 1) * (1 - (Y / X) ^ (α + 1)) := by
    rw [Real.div_rpow hY0.le hX0.le]
    have hne : X ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hX0 _).ne'
    field_simp [hne]
  rw [hYpow] at hLowInt
  have hLow2 : α / (α + 1) * (1 - ε) * (X ^ (α + 1) * (1 - (Y / X) ^ (α + 1))) ≤
      ∫ t in Y..X, thetaCheb t * (α * t ^ (α - 1)) := by
    linarith [hLowInt, hMono2]
  have hAlg : (1 + ε) * X ^ (α + 1) -
      α / (α + 1) * (1 - ε) * (X ^ (α + 1) * (1 - (Y / X) ^ (α + 1))) =
      X ^ (α + 1) * (1 + ε - α / (α + 1) * (1 - ε) * (1 - (Y / X) ^ (α + 1))) := by ring
  linarith [hEq, hSplit, hNonneg1, hLow2, hTop, hAlg]

private lemma lenSumW_le_of_rel {N : ℕ} {ε D : ℝ} (hN : 0 < N)
    (hε1 : ε ≤ 1)
    (hD : 1 + ε - 3 / 4 * (1 - ε) * (1 - (1 / 100 : ℝ) ^ (4 : ℝ)) ≤ D)
    (hbounds : ∀ u ∈ Set.Icc bAll 1,
      let X : ℝ := (N : ℝ) ^ (u / (1 + u))
      1 ≤ X / 100 ∧ X / 100 ≤ X ∧ ∀ t ∈ Set.Icc (X / 100) X, |thetaCheb t - t| ≤ ε * t) :
    lenSumW bAll N ≤ D * (1 - bAll) / bAll * N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb0 : 0 < bAll := bAll_pos
  have hb1 : bAll < 1 := by unfold bAll; norm_num
  let X : ℝ → ℝ := fun u => (N : ℝ) ^ (u / (1 + u))
  let F : ℕ → ℝ → ℝ := fun r u =>
    if (r : ℝ) ≤ X u then (1 / (u ^ 2 * N)) * ((r : ℝ) ^ (1 + 2 / u) * Real.log r) else 0
  have hterm : ∀ r ∈ Nat.primesLE (Nat.sqrt N),
      IntervalIntegrable (F r) volume bAll 1 ∧ ∫ u in bAll..1, F r u = lenWR bAll N r := by
    intro r hrR
    have hr_mem := Nat.mem_primesLE.mp hrR
    have hrN : r * r ≤ N := (Nat.mul_self_le_mul_self hr_mem.1).trans (Nat.sqrt_le N)
    obtain ⟨hInt2, hEq2⟩ := rpow_sub_eq_u_integral' (b := bAll) (N := N) (r := r) 2 hb0 hb1
      hr_mem.2 hrN
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_mem.2.pos
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_mem.2.one_lt.le
    have hF_eq : F r = fun u =>
        ((r : ℝ) / (2 * N)) *
          (if (r : ℝ) ≤ X u then (2 * Real.log r / u ^ 2) * (r : ℝ) ^ (2 / u) else 0) := by
      ext u
      simp only [F]
      split_ifs
      · have hpow : (r : ℝ) ^ (1 + 2 / u) = (r : ℝ) * (r : ℝ) ^ (2 / u) := by
          rw [Real.rpow_add hr0, Real.rpow_one]
        rw [hpow]
        field_simp [hN0.ne']
      · ring
    refine ⟨by rw [hF_eq]; exact hInt2.const_mul _, ?_⟩
    rw [hF_eq, intervalIntegral.integral_const_mul, hEq2]
    have hr_le_rpow : (r : ℝ) ≤ (r : ℝ) ^ (1 / bAll) := by
      conv_lhs => rw [← Real.rpow_one (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 ((one_le_div hb0).mpr hb1.le)
    have hr_le_div : (r : ℝ) ≤ (N : ℝ) / r := by
      rw [le_div_iff₀ hr0]; exact_mod_cast hrN
    have hnonneg : 0 ≤ min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) - r :=
      sub_nonneg.mpr (le_min hr_le_rpow hr_le_div)
    have hlen : (r : ℝ) + lenR bAll N r = min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) := by
      unfold lenR; rw [max_eq_right hnonneg]; ring
    unfold lenWR
    rw [hlen, Real.rpow_two, Real.rpow_two]
    ring
  have hSumEq : lenSumW bAll N = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := by
    unfold lenSumW
    rw [intervalIntegral_sum'' _ fun r hr => (hterm r hr).1]
    exact Finset.sum_congr rfl fun r hr => (hterm r hr).2.symm
  have hIntSum := intervalIntegrable_sum'' _ fun r hr => (hterm r hr).1
  have hIntRHS : IntervalIntegrable (fun u => (D * N) * (1 / u ^ 2)) volume bAll 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb1.le ?_
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun u hu => ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le hb0 hu.1).ne'
  have hPointwise : ∀ u ∈ Set.Icc bAll 1,
      ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u ≤ (D * N) * (1 / u ^ 2) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hb0 hu.1
    have h1u : (1 : ℝ) ≤ 1 / u := (one_le_div hu0).mpr hu.2
    set α : ℝ := 1 + 2 / u with hα_def
    have hα3 : (3 : ℝ) ≤ α := by
      have : 2 / u = 2 * (1 / u) := by ring
      linarith
    have hfac : ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u =
        (1 / (u ^ 2 * N)) * ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ α * Real.log r := by
      rw [← primesLE_sqrt_filter_le_X' hN hu0 hu.2, Finset.mul_sum, Finset.sum_filter]
    rw [hfac]
    obtain ⟨hY1, hYX, hrel⟩ := hbounds u hu
    have hT := sum_rpow_log_le' (by linarith : 1 ≤ α) hY1 hYX hrel
    have hXpow : (X u) ^ (α + 1) = (N : ℝ) ^ 2 := by
      simp only [X, hα_def]
      rw [← Real.rpow_mul hN0.le]
      have hexp : u / (1 + u) * (1 + 2 / u + 1) = 2 := by
        have h1u_ne : (1 : ℝ) + u ≠ 0 := by linarith
        field_simp [hu0.ne', h1u_ne]; ring
      rw [hexp, Real.rpow_two]
    have hYXratio : X u / 100 / X u = (1 : ℝ) / 100 := by
      have hXne : X u ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
      field_simp [hXne]
    have htail : ((1 : ℝ) / 100) ^ (α + 1) ≤ ((1 : ℝ) / 100) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hfrac : (3 : ℝ) / 4 ≤ α / (α + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hbracket : 1 + ε - α / (α + 1) * (1 - ε) * (1 - (X u / 100 / X u) ^ (α + 1)) ≤ D := by
      rw [hYXratio]
      have h100_le : ((1 : ℝ) / 100) ^ (4 : ℝ) ≤ 1 := by norm_num
      have hprod : (3 / 4 : ℝ) * (1 - ε) * (1 - ((1 : ℝ) / 100) ^ (4 : ℝ)) ≤
          α / (α + 1) * (1 - ε) * (1 - ((1 : ℝ) / 100) ^ (α + 1)) := by
        refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right hfrac (by linarith)
      linarith
    have hT' : ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ α * Real.log r ≤ D * (N : ℝ) ^ 2 := by
      rw [hXpow] at hT
      have := mul_le_mul_of_nonneg_left hbracket (sq_nonneg (N : ℝ))
      linarith
    calc (1 / (u ^ 2 * N)) * ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ α * Real.log r
        ≤ (1 / (u ^ 2 * N)) * (D * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hT' (by positivity)
      _ = (D * N) * (1 / u ^ 2) := by field_simp [hN0.ne', hu0.ne']
  calc lenSumW bAll N
      = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := hSumEq
    _ ≤ ∫ u in bAll..1, (D * N) * (1 / u ^ 2) :=
        intervalIntegral.integral_mono_on hb1.le hIntSum hIntRHS hPointwise
    _ = (D * N) * ∫ u in bAll..1, (1 : ℝ) / u ^ 2 := intervalIntegral.integral_const_mul _ _
    _ = (D * N) * ((1 - bAll) / bAll) := by rw [integral_inv_sq' hb0 hb1.le]
    _ = D * (1 - bAll) / bAll * N := by ring

theorem lenSumW_le_of_leenosal_4283
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} (hL : (4283 / 100 : ℝ) ≤ Real.log N) :
    lenSumW bAll N ≤ 256 / 1000 * (1 - bAll) / bAll * N := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact hpos
  exact lenSumW_le_of_rel (ε := 26 / 10000) (D := 256 / 1000) hN (by norm_num) (by norm_num)
    fun u hu => X_div_100_bounds_4283 hLN hL hu.1

theorem lenSumW_le_of_leenosal_65
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} (hL : (65 : ℝ) ≤ Real.log N) :
    lenSumW bAll N ≤ 2501 / 10000 * (1 - bAll) / bAll * N := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact hpos
  exact lenSumW_le_of_rel (ε := 4 / 100000) (D := 2501 / 10000) hN (by norm_num) (by norm_num)
    fun u hu => X_div_100_bounds_65 hLN hL hu.1

/-! ## Quadratic length-sum bound (`lenSumQ`) -/

private lemma quad_inner_sum_le {k X N ε : ℝ} (hk : 1 ≤ k) (hN : 0 < N) (hX : 0 < X)
    (hXN : X ^ (k + 1) = N) (hY1 : 1 ≤ X / 100) (hε0 : 0 ≤ ε)
    (hrel : ∀ t ∈ Set.Icc (X / 100) X, |thetaCheb t - t| ≤ ε * t) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊,
        ((p : ℝ) ^ (2 * k + 1) / N - (p : ℝ) ^ (3 * k + 2) / N ^ 2) * Real.log p ≤
      (1 / 12 + ε * (8 / 27 + 1 / 12) + 1 / 10 ^ 8) * N := by
  set Y : ℝ := X / 100 with hYdef
  have hYX : Y ≤ X := by rw [hYdef]; linarith
  have hX1 : 1 ≤ X := hY1.trans hYX
  let h : ℝ → ℝ := fun t => t ^ (2 * k + 1) / N - t ^ (3 * k + 2) / N ^ 2
  let h' : ℝ → ℝ := fun t =>
    (2 * k + 1) * t ^ (2 * k) / N - (3 * k + 2) * t ^ (3 * k + 1) / N ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have d1 : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / N) ((2 * k + 1) * t ^ (2 * k) / N) t := by
      have := (Real.hasDerivAt_rpow_const (x := t) (p := 2 * k + 1) (Or.inr (by linarith))).div_const N
      convert this using 1
      have : 2 * k + 1 - 1 = 2 * k := by ring
      rw [this]
    have d2 : HasDerivAt (fun x : ℝ => x ^ (3 * k + 2) / N ^ 2)
        ((3 * k + 2) * t ^ (3 * k + 1) / N ^ 2) t := by
      have := (Real.hasDerivAt_rpow_const (x := t) (p := 3 * k + 2) (Or.inr (by linarith))).div_const (N ^ 2)
      convert this using 1
      have : 3 * k + 2 - 1 = 3 * k + 1 := by ring
      rw [this]
    exact d1.sub d2
  have hcont_h : Continuous h := by
    refine (Continuous.div_const (continuous_id.rpow_const fun _ => Or.inr (by linarith)) _).sub
      (Continuous.div_const (continuous_id.rpow_const fun _ => Or.inr (by linarith)) _)
  have hcont_h' : Continuous h' := by
    refine (Continuous.div_const (continuous_const.mul
      (continuous_id.rpow_const fun _ => Or.inr (by linarith))) _).sub
      (Continuous.div_const (continuous_const.mul
      (continuous_id.rpow_const fun _ => Or.inr (by linarith))) _)
  -- Values at 0 and X
  have h0 : h 0 = 0 := by
    simp only [h]
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    ring
  have hX_zero : h X = 0 := by
    simp only [h]
    have h2 : X ^ (2 * k + 1) = X ^ k * N := by
      rw [← hXN, ← Real.rpow_add hX]; congr 1; ring
    have h3 : X ^ (3 * k + 2) = X ^ k * N ^ 2 := by
      rw [← hXN, sq, ← Real.rpow_add hX, ← Real.rpow_add hX]; congr 1; ring
    rw [h2, h3]
    field_simp [hN.ne']
    ring
  -- Nonnegativity of h on [0, X]
  have hh_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) X, 0 ≤ h t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [h0]
    · simp only [h]
      have hpow : t ^ (3 * k + 2) = t ^ (2 * k + 1) * t ^ (k + 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hleN : t ^ (k + 1) ≤ N := by
        rw [← hXN]
        exact Real.rpow_le_rpow ht.1 ht.2 (by linarith)
      rw [hpow]
      have hfac : t ^ (2 * k + 1) / N - t ^ (2 * k + 1) * t ^ (k + 1) / N ^ 2 =
          t ^ (2 * k + 1) / N ^ 2 * (N - t ^ (k + 1)) := by field_simp [hN.ne']
      rw [hfac]
      exact mul_nonneg (by positivity) (by linarith)
  -- Exact integral ∫_0^X h(t) = N / (6(k+1)) ≤ N/12
  have hInt_h_val : ∫ t in (0 : ℝ)..X, h t = N / (6 * (k + 1)) := by
    let H : ℝ → ℝ := fun t =>
      t ^ (2 * k + 2) / ((2 * k + 2) * N) - t ^ (3 * k + 3) / ((3 * k + 3) * N ^ 2)
    have hdH : ∀ t ∈ Set.uIcc (0 : ℝ) X, HasDerivAt H (h t) t := by
      intro t _
      have d1 := (Real.hasDerivAt_rpow_const (x := t) (p := 2 * k + 2) (Or.inr (by linarith))).div_const
        ((2 * k + 2) * N)
      have d2 := (Real.hasDerivAt_rpow_const (x := t) (p := 3 * k + 3) (Or.inr (by linarith))).div_const
        ((3 * k + 3) * N ^ 2)
      convert d1.sub d2 using 1
      simp only [h]
      have e1 : 2 * k + 2 - 1 = 2 * k + 1 := by ring
      have e2 : 3 * k + 3 - 1 = 3 * k + 2 := by ring
      rw [e1, e2]
      have hk1 : k + 1 ≠ 0 := by linarith
      field_simp [hN.ne', hk1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdH
      (hcont_h.continuousOn.intervalIntegrable_of_Icc hX.le)]
    simp only [H]
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    have h2 : X ^ (2 * k + 2) = N ^ 2 := by
      rw [← hXN, sq, ← Real.rpow_add hX]; congr 1; ring
    have h3 : X ^ (3 * k + 3) = N ^ 3 := by
      rw [← hXN, pow_three, ← Real.rpow_add hX, ← Real.rpow_add hX]; congr 1; ring
    rw [h2, h3]
    have hk1 : k + 1 ≠ 0 := by linarith
    field_simp [hN.ne', hk1]
    ring
  have hInt_h_le : ∫ t in (0 : ℝ)..X, h t ≤ N / 12 := by
    rw [hInt_h_val, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith only [hk, hN]
  -- Abel summation on [1, X]
  obtain ⟨hIntTheta, hAbel⟩ := abel_sum_primes_le hX1 (fun t _ => hderiv t) hcont_h'.continuousOn
  rw [hX_zero, mul_zero, zero_sub] at hAbel
  have hIntTheta1 : IntervalIntegrable (fun t => thetaCheb t * h' t) volume 1 Y :=
    hIntTheta.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hY1, hYX⟩)))
  have hIntTheta2 : IntervalIntegrable (fun t => thetaCheb t * h' t) volume Y X :=
    hIntTheta.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hY1, hYX⟩)))
  have hSplitTheta : ∫ t in (1 : ℝ)..X, thetaCheb t * h' t =
      (∫ t in (1 : ℝ)..Y, thetaCheb t * h' t) + ∫ t in Y..X, thetaCheb t * h' t :=
    (intervalIntegral.integral_add_adjacent_intervals hIntTheta1 hIntTheta2).symm
  -- h'(t) ≥ 0 on [1, Y]
  have hh'_pos_on_1Y : ∀ t ∈ Set.Icc (1 : ℝ) Y, 0 ≤ h' t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hpow : t ^ (3 * k + 1) = t ^ (2 * k) * t ^ (k + 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hdiv : t ^ (k + 1) / N ≤ (1 / 100 : ℝ) ^ (2 : ℝ) := by
      rw [← hXN, ← Real.div_rpow ht0.le hX.le]
      have htX : t / X ≤ 1 / 100 := by
        rw [div_le_iff₀ hX]; rw [hYdef] at ht; linarith [ht.2]
      calc (t / X) ^ (k + 1) ≤ (1 / 100 : ℝ) ^ (k + 1) :=
            Real.rpow_le_rpow (by positivity) htX (by linarith)
        _ ≤ (1 / 100 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    simp only [h', hpow]
    have hfac : (2 * k + 1) * t ^ (2 * k) / N - (3 * k + 2) * (t ^ (2 * k) * t ^ (k + 1)) / N ^ 2 =
        t ^ (2 * k) / N * ((2 * k + 1) - (3 * k + 2) * (t ^ (k + 1) / N)) := by
      field_simp [hN.ne']
    rw [hfac]
    apply mul_nonneg (by positivity)
    have h100 : ((1 / 100 : ℝ) ^ (2 : ℝ)) = 1 / 10000 := by norm_num
    rw [h100] at hdiv
    nlinarith only [hk, hdiv]
  have hPart1_nonneg : 0 ≤ ∫ t in (1 : ℝ)..Y, thetaCheb t * h' t :=
    intervalIntegral.integral_nonneg hY1 fun t ht =>
      mul_nonneg (thetaCheb_nonneg' t) (hh'_pos_on_1Y t ht)
  -- Integration by parts helper for t * h'(t) on any [a, b]
  have hIBP : ∀ a b : ℝ, ∫ t in a..b, t * h' t = (b * h b - a * h a) - ∫ t in a..b, h t := by
    intro a b
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => x * h x) (h t + t * h' t) t := by
      intro t _
      have hm : HasDerivAt (fun x : ℝ => x * h x) (1 * h t + t * h' t) t :=
        (hasDerivAt_id' t).mul (hderiv t)
      simpa using hm
    have hInt1 : IntervalIntegrable h volume a b := hcont_h.intervalIntegrable a b
    have hInt2 : IntervalIntegrable (fun t => t * h' t) volume a b :=
      (continuous_id.mul hcont_h').intervalIntegrable a b
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hInt1.add hInt2)
    rw [intervalIntegral.integral_add hInt1 hInt2] at hF
    linarith
  -- Bound Y * h(Y) ≤ N / 10^8
  have hYhY : Y * h Y ≤ 1 / 10 ^ 8 * N := by
    have hY0 : 0 < Y := by linarith
    have h1 : Y * h Y ≤ Y ^ (2 * k + 2) / N := by
      simp only [h]
      have hpow : Y * Y ^ (2 * k + 1) = Y ^ (2 * k + 2) := by
        calc Y * Y ^ (2 * k + 1) = Y ^ (1 : ℝ) * Y ^ (2 * k + 1) := by rw [Real.rpow_one]
          _ = Y ^ (1 + (2 * k + 1)) := (Real.rpow_add hY0 _ _).symm
          _ = Y ^ (2 * k + 2) := by congr 1; ring
      have hsub : 0 ≤ Y * (Y ^ (3 * k + 2) / N ^ 2) := by positivity
      calc Y * (Y ^ (2 * k + 1) / N - Y ^ (3 * k + 2) / N ^ 2)
          = Y * Y ^ (2 * k + 1) / N - Y * (Y ^ (3 * k + 2) / N ^ 2) := by ring
        _ ≤ Y ^ (2 * k + 2) / N := by rw [hpow]; linarith
    have h2 : Y ^ (2 * k + 2) / N = N * (1 / 100 : ℝ) ^ (2 * k + 2) := by
      have hYX' : Y = X * (1 / 100 : ℝ) := by rw [hYdef]; ring
      rw [hYX', Real.mul_rpow hX.le (by norm_num)]
      have hX2 : X ^ (2 * k + 2) = N ^ 2 := by
        rw [← hXN, sq, ← Real.rpow_add hX]; congr 1; ring
      rw [hX2]; field_simp [hN.ne']
    have h3 : (1 / 100 : ℝ) ^ (2 * k + 2) ≤ (1 / 100 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h4 : (1 / 100 : ℝ) ^ (4 : ℝ) = 1 / 10 ^ 8 := by norm_num
    rw [h2] at h1
    rw [h4] at h3
    nlinarith only [h1, h3, hN]
  -- Bound ∫_0^X t * |h'(t)| ≤ (8/27 + 1/12) * N by splitting at t₀
  set s₀ : ℝ := (2 * k + 1) / (3 * k + 2) with hs0def
  have hs0_pos : 0 < s₀ := div_pos (by linarith) (by linarith)
  have hs0_lt1 : s₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set t₀ : ℝ := X * s₀ ^ (1 / (k + 1)) with ht0def
  have ht0_pos : 0 < t₀ := mul_pos hX (Real.rpow_pos_of_pos hs0_pos _)
  have ht0_le_X : t₀ ≤ X := by
    have : s₀ ^ (1 / (k + 1)) ≤ 1 := Real.rpow_le_one hs0_pos.le hs0_lt1.le (by positivity)
    nlinarith only [hX, this]
  have ht0_pow : t₀ ^ (k + 1) = s₀ * N := by
    rw [ht0def, Real.mul_rpow hX.le (Real.rpow_nonneg hs0_pos.le _), hXN,
      ← Real.rpow_mul hs0_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    ring
  have hsign1 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, 0 ≤ h' t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [h']; rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; norm_num
    · have hpow : t ^ (3 * k + 1) = t ^ (2 * k) * t ^ (k + 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hle : t ^ (k + 1) ≤ s₀ * N := by
        rw [← ht0_pow]; exact Real.rpow_le_rpow ht.1 ht.2 (by linarith)
      simp only [h', hpow]
      have hfac : (2 * k + 1) * t ^ (2 * k) / N - (3 * k + 2) * (t ^ (2 * k) * t ^ (k + 1)) / N ^ 2 =
          t ^ (2 * k) / N ^ 2 * ((2 * k + 1) * N - (3 * k + 2) * t ^ (k + 1)) := by
        field_simp [hN.ne']
      rw [hfac]
      apply mul_nonneg (by positivity)
      have h32 : (3 * k + 2) * (s₀ * N) = (2 * k + 1) * N := by
        rw [hs0def]; field_simp [show 3 * k + 2 ≠ 0 by linarith]
      nlinarith only [hk, hle, h32]
  have hsign2 : ∀ t ∈ Set.Icc t₀ X, h' t ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ht0_pos ht.1
    have hpow : t ^ (3 * k + 1) = t ^ (2 * k) * t ^ (k + 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hge : s₀ * N ≤ t ^ (k + 1) := by
      rw [← ht0_pow]; exact Real.rpow_le_rpow ht0_pos.le ht.1 (by linarith)
    simp only [h', hpow]
    have hfac : (2 * k + 1) * t ^ (2 * k) / N - (3 * k + 2) * (t ^ (2 * k) * t ^ (k + 1)) / N ^ 2 =
        t ^ (2 * k) / N ^ 2 * ((2 * k + 1) * N - (3 * k + 2) * t ^ (k + 1)) := by
      field_simp [hN.ne']
    rw [hfac]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have h32 : (3 * k + 2) * (s₀ * N) = (2 * k + 1) * N := by
      rw [hs0def]; field_simp [show 3 * k + 2 ≠ 0 by linarith]
    nlinarith only [hk, hge, h32]
  have ht0_val : t₀ * h t₀ ≤ 4 / 27 * N := by
    have h2 : t₀ * t₀ ^ (2 * k + 1) = (t₀ ^ (k + 1)) ^ 2 := by
      calc t₀ * t₀ ^ (2 * k + 1) = t₀ ^ (1 : ℝ) * t₀ ^ (2 * k + 1) := by rw [Real.rpow_one]
        _ = t₀ ^ (2 * k + 2) := by rw [← Real.rpow_add ht0_pos]; congr 1; ring
        _ = (t₀ ^ (k + 1)) ^ 2 := by rw [sq, ← Real.rpow_add ht0_pos]; congr 1; ring
    have h3 : t₀ * t₀ ^ (3 * k + 2) = (t₀ ^ (k + 1)) ^ 3 := by
      calc t₀ * t₀ ^ (3 * k + 2) = t₀ ^ (1 : ℝ) * t₀ ^ (3 * k + 2) := by rw [Real.rpow_one]
        _ = t₀ ^ (3 * k + 3) := by rw [← Real.rpow_add ht0_pos]; congr 1; ring
        _ = (t₀ ^ (k + 1)) ^ 3 := by rw [pow_three, ← Real.rpow_add ht0_pos, ← Real.rpow_add ht0_pos]; congr 1; ring
    have hEq : t₀ * h t₀ = N * (s₀ ^ 2 * (1 - s₀)) := by
      simp only [h]
      calc t₀ * (t₀ ^ (2 * k + 1) / N - t₀ ^ (3 * k + 2) / N ^ 2)
          = (t₀ * t₀ ^ (2 * k + 1)) / N - (t₀ * t₀ ^ (3 * k + 2)) / N ^ 2 := by ring
        _ = (s₀ * N) ^ 2 / N - (s₀ * N) ^ 3 / N ^ 2 := by rw [h2, h3, ht0_pow]
        _ = N * (s₀ ^ 2 * (1 - s₀)) := by field_simp [hN.ne']
    rw [hEq]
    have hcub : s₀ ^ 2 * (1 - s₀) ≤ 4 / 27 := by
      have : 4 / 27 - s₀ ^ 2 * (1 - s₀) = (s₀ + 1 / 3) * (s₀ - 2 / 3) ^ 2 := by ring
      nlinarith only [hs0_pos, sq_nonneg (s₀ - 2 / 3), this]
    nlinarith only [hN, hcub]
  have hIntAbs_0X : ∫ t in (0 : ℝ)..X, t * |h' t| ≤ (8 / 27 + 1 / 12) * N := by
    have hIntAbs1 : IntervalIntegrable (fun t => t * |h' t|) volume 0 t₀ :=
      (continuous_id.mul hcont_h'.abs).intervalIntegrable 0 t₀
    have hIntAbs2 : IntervalIntegrable (fun t => t * |h' t|) volume t₀ X :=
      (continuous_id.mul hcont_h'.abs).intervalIntegrable t₀ X
    rw [← intervalIntegral.integral_add_adjacent_intervals hIntAbs1 hIntAbs2]
    have hEq1 : ∫ t in (0 : ℝ)..t₀, t * |h' t| = ∫ t in (0 : ℝ)..t₀, t * h' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_pos.le] at ht
      rw [abs_of_nonneg (hsign1 t ht)]
    have hEq2 : ∫ t in t₀..X, t * |h' t| = -(∫ t in t₀..X, t * h' t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_le_X] at ht
      rw [abs_of_nonpos (hsign2 t ht)]; ring
    rw [hEq1, hEq2, hIBP 0 t₀, hIBP t₀ X, h0, hX_zero]
    have hInt_h_0t0 : 0 ≤ ∫ t in (0 : ℝ)..t₀, h t :=
      intervalIntegral.integral_nonneg ht0_pos.le fun t ht => hh_nonneg t ⟨ht.1, ht.2.trans ht0_le_X⟩
    have hInt_h_split : (∫ t in (0 : ℝ)..t₀, h t) + (∫ t in t₀..X, h t) = ∫ t in (0 : ℝ)..X, h t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_h.intervalIntegrable 0 t₀) (hcont_h.intervalIntegrable t₀ X)
    linarith [ht0_val, hInt_h_le, hInt_h_0t0, hInt_h_split]
  -- Now bound `- ∫_Y^X thetaCheb t * h'(t)`
  have hIntTh' : IntervalIntegrable (fun t => t * h' t) volume Y X :=
    (continuous_id.mul hcont_h').intervalIntegrable Y X
  have hIntErr : IntervalIntegrable (fun t => -(thetaCheb t - t) * h' t) volume Y X := by
    have hfun : (fun t => -(thetaCheb t - t) * h' t) = fun t => t * h' t - thetaCheb t * h' t := by
      ext t; ring
    rw [hfun]
    exact hIntTh'.sub hIntTheta2
  have hIntAbsYX : IntervalIntegrable (fun t => t * |h' t|) volume Y X :=
    (continuous_id.mul hcont_h'.abs).intervalIntegrable Y X
  have hErrBound : ∫ t in Y..X, -(thetaCheb t - t) * h' t ≤ ε * ∫ t in (0 : ℝ)..X, t * |h' t| := by
    have h1 : ∫ t in Y..X, -(thetaCheb t - t) * h' t ≤ ε * ∫ t in Y..X, t * |h' t| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hYX hIntErr (hIntAbsYX.const_mul ε) fun t ht => ?_
      have ha : -(thetaCheb t - t) * h' t ≤ |-(thetaCheb t - t) * h' t| := le_abs_self _
      rw [abs_mul, abs_neg] at ha
      have hb : |thetaCheb t - t| * |h' t| ≤ (ε * t) * |h' t| :=
        mul_le_mul_of_nonneg_right (hrel t ht) (abs_nonneg _)
      linarith
    have h2 : ∫ t in Y..X, t * |h' t| ≤ ∫ t in (0 : ℝ)..X, t * |h' t| := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_id.mul hcont_h'.abs).intervalIntegrable 0 Y) hIntAbsYX
      dsimp only [Pi.mul_apply, id_eq] at hsp
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..Y, t * |h' t| :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht => mul_nonneg ht.1 (abs_nonneg _)
      linarith
    have := mul_le_mul_of_nonneg_left h2 hε0
    linarith
  have hInt_h_YX_le : ∫ t in Y..X, h t ≤ ∫ t in (0 : ℝ)..X, h t := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hcont_h.intervalIntegrable (μ := volume) 0 Y) (hcont_h.intervalIntegrable (μ := volume) Y X)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..Y, h t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht => hh_nonneg t ⟨ht.1, ht.2.trans hYX⟩
    linarith
  have hDiffYX : (∫ t in Y..X, t * h' t) - (∫ t in Y..X, thetaCheb t * h' t) =
      ∫ t in Y..X, -(thetaCheb t - t) * h' t := by
    rw [← intervalIntegral.integral_sub hIntTh' hIntTheta2]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hMainYX := hIBP Y X
  rw [hX_zero, mul_zero, zero_sub] at hMainYX
  have hEpsMul : ε * ∫ t in (0 : ℝ)..X, t * |h' t| ≤ ε * ((8 / 27 + 1 / 12) * N) :=
    mul_le_mul_of_nonneg_left hIntAbs_0X hε0
  have hRes : ∑ p ∈ Nat.primesLE ⌊X⌋₊, h p * Real.log p ≤
      (1 / 12 + ε * (8 / 27 + 1 / 12) + 1 / 10 ^ 8) * N := by
    linarith [hAbel, hSplitTheta, hPart1_nonneg, hMainYX, hDiffYX, hErrBound, hEpsMul,
      hYhY, hInt_h_YX_le, hInt_h_le]
  exact hRes

private lemma lenSumQ_le_of_rel {N : ℕ} {ε D : ℝ} (hN : 0 < N)
    (hε0 : 0 ≤ ε)
    (hD : 4 * (1 / 12 + ε * (8 / 27 + 1 / 12) + 1 / 10 ^ 8) ≤ D)
    (hbounds : ∀ u ∈ Set.Icc bAll 1,
      let X : ℝ := (N : ℝ) ^ (u / (1 + u))
      1 ≤ X / 100 ∧ X / 100 ≤ X ∧ ∀ t ∈ Set.Icc (X / 100) X, |thetaCheb t - t| ≤ ε * t) :
    lenSumQ bAll N ≤ (1 / 4 : ℝ) * D * (1 - bAll) / bAll * N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb0 : 0 < bAll := bAll_pos
  have hb1 : bAll < 1 := by unfold bAll; norm_num
  let X : ℝ → ℝ := fun u => (N : ℝ) ^ (u / (1 + u))
  let F : ℕ → ℝ → ℝ := fun r u =>
    if (r : ℝ) ≤ X u then
      (1 / u ^ 2) * (((r : ℝ) ^ (2 * (1 / u) + 1) / N - (r : ℝ) ^ (3 * (1 / u) + 2) / N ^ 2) *
        Real.log r)
    else 0
  have hterm : ∀ r ∈ Nat.primesLE (Nat.sqrt N),
      IntervalIntegrable (F r) volume bAll 1 ∧ ∫ u in bAll..1, F r u = lenQR bAll N r := by
    intro r hrR
    have hr_mem := Nat.mem_primesLE.mp hrR
    have hrN : r * r ≤ N := (Nat.mul_self_le_mul_self hr_mem.1).trans (Nat.sqrt_le N)
    obtain ⟨hInt2, hEq2⟩ := rpow_sub_eq_u_integral' (b := bAll) (N := N) (r := r) 2 hb0 hb1
      hr_mem.2 hrN
    obtain ⟨hInt3, hEq3⟩ := rpow_sub_eq_u_integral' (b := bAll) (N := N) (r := r) 3 hb0 hb1
      hr_mem.2 hrN
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_mem.2.pos
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_mem.2.one_lt.le
    have hF_eq : F r = fun u =>
        ((r : ℝ) / (2 * N)) *
          (if (r : ℝ) ≤ X u then (2 * Real.log r / u ^ 2) * (r : ℝ) ^ (2 / u) else 0) -
        ((r : ℝ) ^ 2 / (3 * (N : ℝ) ^ 2)) *
          (if (r : ℝ) ≤ X u then (3 * Real.log r / u ^ 2) * (r : ℝ) ^ (3 / u) else 0) := by
      ext u
      simp only [F]
      split_ifs
      · have hpow2 : (r : ℝ) ^ (2 * (1 / u) + 1) = (r : ℝ) * (r : ℝ) ^ (2 / u) := by
          rw [show (2 : ℝ) * (1 / u) + 1 = 1 + 2 / u by ring, Real.rpow_add hr0, Real.rpow_one]
        have hpow3 : (r : ℝ) ^ (3 * (1 / u) + 2) = (r : ℝ) ^ 2 * (r : ℝ) ^ (3 / u) := by
          rw [show (3 : ℝ) * (1 / u) + 2 = 2 + 3 / u by ring, Real.rpow_add hr0, Real.rpow_two]
        rw [hpow2, hpow3]
        field_simp [hN0.ne']
      · ring
    refine ⟨by rw [hF_eq]; exact (hInt2.const_mul _).sub (hInt3.const_mul _), ?_⟩
    rw [hF_eq, intervalIntegral.integral_sub (hInt2.const_mul _) (hInt3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hEq2, hEq3]
    have hr_le_rpow : (r : ℝ) ≤ (r : ℝ) ^ (1 / bAll) := by
      conv_lhs => rw [← Real.rpow_one (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 ((one_le_div hb0).mpr hb1.le)
    have hr_le_div : (r : ℝ) ≤ (N : ℝ) / r := by
      rw [le_div_iff₀ hr0]; exact_mod_cast hrN
    have hnonneg : 0 ≤ min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) - r :=
      sub_nonneg.mpr (le_min hr_le_rpow hr_le_div)
    have hlen : (r : ℝ) + lenR bAll N r = min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) := by
      unfold lenR; rw [max_eq_right hnonneg]; ring
    unfold lenQR
    rw [hlen, Real.rpow_two, Real.rpow_two]
    have h3a : (min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r)) ^ (3 : ℝ) =
        (min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    have h3b : (r : ℝ) ^ (3 : ℝ) = (r : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h3a, h3b]
    ring
  have hSumEq : lenSumQ bAll N = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := by
    unfold lenSumQ
    rw [intervalIntegral_sum'' _ fun r hr => (hterm r hr).1]
    exact Finset.sum_congr rfl fun r hr => (hterm r hr).2.symm
  have hIntSum := intervalIntegrable_sum'' _ fun r hr => (hterm r hr).1
  have hIntRHS : IntervalIntegrable (fun u => ((1 / 4 : ℝ) * D * N) * (1 / u ^ 2)) volume bAll 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb1.le ?_
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun u hu => ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le hb0 hu.1).ne'
  have hPointwise : ∀ u ∈ Set.Icc bAll 1,
      ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u ≤ ((1 / 4 : ℝ) * D * N) * (1 / u ^ 2) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hb0 hu.1
    have hk : (1 : ℝ) ≤ 1 / u := (one_le_div hu0).mpr hu.2
    have hfac : ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u =
        (1 / u ^ 2) * ∑ r ∈ Nat.primesLE ⌊X u⌋₊,
          ((r : ℝ) ^ (2 * (1 / u) + 1) / N - (r : ℝ) ^ (3 * (1 / u) + 2) / N ^ 2) * Real.log r := by
      rw [← primesLE_sqrt_filter_le_X' hN hu0 hu.2, Finset.mul_sum, Finset.sum_filter]
    rw [hfac]
    obtain ⟨hY1, -, hrel⟩ := hbounds u hu
    have hXpos : 0 < X u := Real.rpow_pos_of_pos hN0 _
    have hXN : (X u) ^ (1 / u + 1) = (N : ℝ) := by
      simp only [X]
      rw [← Real.rpow_mul hN0.le]
      have hexp : u / (1 + u) * (1 / u + 1) = 1 := by
        have h1u : (1 : ℝ) + u ≠ 0 := by linarith
        field_simp [hu0.ne', h1u]
      rw [hexp, Real.rpow_one]
    have hT := quad_inner_sum_le hk hN0 hXpos hXN hY1 hε0 hrel
    have hT' : ∑ r ∈ Nat.primesLE ⌊X u⌋₊,
        ((r : ℝ) ^ (2 * (1 / u) + 1) / N - (r : ℝ) ^ (3 * (1 / u) + 2) / N ^ 2) * Real.log r ≤
        (1 / 4 : ℝ) * D * N := by
      nlinarith only [hT, hD, hN0]
    calc (1 / u ^ 2) * _ ≤ (1 / u ^ 2) * ((1 / 4 : ℝ) * D * N) :=
          mul_le_mul_of_nonneg_left hT' (by positivity)
      _ = ((1 / 4 : ℝ) * D * N) * (1 / u ^ 2) := mul_comm _ _
  calc lenSumQ bAll N
      = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := hSumEq
    _ ≤ ∫ u in bAll..1, ((1 / 4 : ℝ) * D * N) * (1 / u ^ 2) :=
        intervalIntegral.integral_mono_on hb1.le hIntSum hIntRHS hPointwise
    _ = ((1 / 4 : ℝ) * D * N) * ∫ u in bAll..1, (1 : ℝ) / u ^ 2 := intervalIntegral.integral_const_mul _ _
    _ = ((1 / 4 : ℝ) * D * N) * ((1 - bAll) / bAll) := by rw [integral_inv_sq' hb0 hb1.le]
    _ = (1 / 4 : ℝ) * D * (1 - bAll) / bAll * N := by ring

theorem lenSumQ_le_of_leenosal_4283
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} (hL : (4283 / 100 : ℝ) ≤ Real.log N) :
    lenSumQ bAll N ≤ (1 / 4 : ℝ) * (338 / 1000) * (1 - bAll) / bAll * N := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact hpos
  exact lenSumQ_le_of_rel (ε := 26 / 10000) (D := 338 / 1000) hN (by norm_num) (by norm_num)
    fun u hu => X_div_100_bounds_4283 hLN hL hu.1

theorem lenSumQ_le_of_leenosal_65
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} (hL : (65 : ℝ) ≤ Real.log N) :
    lenSumQ bAll N ≤ (1 / 4 : ℝ) * (3334 / 10000) * (1 - bAll) / bAll * N := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact hpos
  exact lenSumQ_le_of_rel (ε := 4 / 100000) (D := 3334 / 10000) hN (by norm_num) (by norm_num)
    fun u hu => X_div_100_bounds_65 hLN hL hu.1

/-! ## Remainder prime-sum bounds (`jR`) -/

private lemma rem_pointwise_le_K_t2 {N r : ℕ} {c : ℝ} (hN : 0 < N)
    (hLc : Real.log N ≤ c) (hrR : r ∈ Nat.primesLE (Nat.sqrt N)) :
    (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N ≤
      Real.exp ((1 - bAll) * c / (2 * bAll)) * ((r : ℝ) / Real.sqrt N) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr_mem := Nat.mem_primesLE.mp hrR
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_mem.2.pos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_mem.2.one_lt.le
  have hrN : r * r ≤ N := (Nat.mul_self_le_mul_self hr_mem.1).trans (Nat.sqrt_le N)
  have hrS : (r : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt hr0.le hN0.le, sq]; exact_mod_cast hrN
  have hb0 : 0 < bAll := bAll_pos
  have hb1 : bAll < 1 := by unfold bAll; norm_num
  have hnonneg : 0 ≤ min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) - r := by
    refine sub_nonneg.mpr (le_min ?_ ?_)
    · conv_lhs => rw [← Real.rpow_one (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 ((one_le_div hb0).mpr hb1.le)
    · rw [le_div_iff₀ hr0]; exact_mod_cast hrN
  have hlen : (r : ℝ) + lenR bAll N r ≤ (r : ℝ) ^ (1 / bAll) := by
    unfold lenR
    rw [max_eq_right hnonneg]
    linarith [min_le_left ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r)]
  have hpow : (r : ℝ) ^ (1 / bAll) = (r : ℝ) * (r : ℝ) ^ ((1 - bAll) / bAll) := by
    calc (r : ℝ) ^ (1 / bAll) = (r : ℝ) ^ (1 + (1 - bAll) / bAll) := by
          congr 1; field_simp [hb0.ne']; ring
      _ = (r : ℝ) ^ (1 : ℝ) * (r : ℝ) ^ ((1 - bAll) / bAll) := Real.rpow_add hr0 _ _
      _ = (r : ℝ) * (r : ℝ) ^ ((1 - bAll) / bAll) := by rw [Real.rpow_one]
  have hK : (r : ℝ) ^ ((1 - bAll) / bAll) ≤ Real.exp ((1 - bAll) * c / (2 * bAll)) := by
    have hexp_pos : 0 ≤ (1 - bAll) / bAll := by positivity
    calc (r : ℝ) ^ ((1 - bAll) / bAll)
        ≤ (Real.sqrt N) ^ ((1 - bAll) / bAll) := Real.rpow_le_rpow hr0.le hrS hexp_pos
      _ = Real.exp (Real.log (Real.sqrt N) * ((1 - bAll) / bAll)) :=
          Real.rpow_def_of_pos (Real.sqrt_pos.mpr hN0) _
      _ = Real.exp ((1 - bAll) * Real.log N / (2 * bAll)) := by
          rw [Real.log_sqrt hN0.le]; congr 1; ring
      _ ≤ Real.exp ((1 - bAll) * c / (2 * bAll)) := by
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLc (by linarith)) (by positivity)
  have hsq : ((r : ℝ) / Real.sqrt N) ^ 2 = (r : ℝ) ^ 2 / N := by
    rw [div_pow, Real.sq_sqrt hN0.le]
  rw [hsq]
  calc (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N
      ≤ (r : ℝ) * (r : ℝ) ^ (1 / bAll) / N := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hr0.le) hN0.le
    _ = (r : ℝ) ^ ((1 - bAll) / bAll) * ((r : ℝ) ^ 2 / N) := by rw [hpow]; ring
    _ ≤ Real.exp ((1 - bAll) * c / (2 * bAll)) * ((r : ℝ) ^ 2 / N) :=
        mul_le_mul_of_nonneg_right hK (by positivity)

private lemma rem_pointwise_le_one {N r : ℕ} (hN : 0 < N)
    (hrR : r ∈ Nat.primesLE (Nat.sqrt N)) :
    (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr_mem := Nat.mem_primesLE.mp hrR
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_mem.2.pos
  have hrN : (r : ℝ) * r ≤ N := by
    exact_mod_cast (Nat.mul_self_le_mul_self hr_mem.1).trans (Nat.sqrt_le N)
  rw [div_le_one hN0]
  unfold lenR
  rcases le_total (min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) - r) 0 with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]
    have hmin : min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) ≤ N / r := min_le_right _ _
    have hmul : (r : ℝ) * (N / r) = N := by field_simp [hr0.ne']
    nlinarith only [hr0, hmin, hmul]

private lemma inv_log_sqrt_div_100_le {N : ℕ} {a : ℝ}
    (ha : (4283 / 100 : ℝ) ≤ a) (hLa : a ≤ Real.log N) :
    0 < Real.log (Real.sqrt N / 100) ∧
      1 / Real.log (Real.sqrt N / 100) ≤ 2 / (1 - 9211 / 1000 / a) / Real.log N := by
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hLa; linarith
    · exact_mod_cast hpos
  have hS0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hlogY : Real.log (Real.sqrt N / 100) = Real.log N / 2 - Real.log 100 := by
    rw [Real.log_div hS0.ne' (by norm_num), Real.log_sqrt hN0.le]
  have hLpos : 0 < Real.log N := by linarith
  have ha_pos : 0 < a := by linarith
  have h1m : 0 < 1 - 9211 / 1000 / a := by
    have : 9211 / 1000 / a ≤ 9211 / 1000 / (4283 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
    linarith
  have hlow : (Real.log N / 2) * (1 - 9211 / 1000 / a) ≤ Real.log (Real.sqrt N / 100) := by
    rw [hlogY]
    have hdiv : 9211 / 1000 / Real.log N ≤ 9211 / 1000 / a :=
      div_le_div_of_nonneg_left (by norm_num) ha_pos hLa
    have hmul : (Real.log N / 2) * (9211 / 1000 / Real.log N) = 9211 / 2000 := by
      field_simp [hLpos.ne']; ring
    have h2 : (Real.log N / 2) * (9211 / 1000 / Real.log N) ≤ (Real.log N / 2) * (9211 / 1000 / a) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    linarith [two_mul_log_100_le]
  have hpos : 0 < Real.log (Real.sqrt N / 100) := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hpos, ?_⟩
  have hAlg : 2 / (1 - 9211 / 1000 / a) / Real.log N = 1 / ((Real.log N / 2) * (1 - 9211 / 1000 / a)) := by
    field_simp [hLpos.ne', h1m.ne']
  rw [hAlg]
  exact one_div_le_one_div_of_le (by positivity) hlow

private lemma remSum_split_bound
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    {N : ℕ} {a : ℝ} (ha : (4283 / 100 : ℝ) ≤ a) (hLa : a ≤ Real.log N)
    {w : ℕ → ℝ} {G : ℝ → ℝ}
    (hw1 : ∀ r ∈ Nat.primesLE (Nat.sqrt N), w r ≤ 1)
    (hwG : ∀ r ∈ Nat.primesLE (Nat.sqrt N), w r ≤ G r)
    (hG0 : ∀ r ∈ Nat.primesLE (Nat.sqrt N), 0 ≤ G r)
    {B : ℝ}
    (hLarge : ∑ r ∈ (Nat.primesLE ⌊Real.sqrt N⌋₊).filter (fun r : ℕ => Real.sqrt N / 100 < (r : ℝ)),
        G r * Real.log r ≤ B * Real.sqrt N) :
    ∑ r ∈ Nat.primesLE (Nat.sqrt N), w r ≤
      2 * (B + 12551 / 1000000) / (1 - 9211 / 1000 / a) * Real.sqrt N / Real.log N := by
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hLa; linarith
    · exact_mod_cast hpos
  set S : ℝ := Real.sqrt N with hSdef
  set Y : ℝ := S / 100 with hYdef
  have hS0 : 0 < S := Real.sqrt_pos.mpr hN0
  have hY0 : 0 < Y := by positivity
  have hlogY_ge : (168 / 10 : ℝ) ≤ Real.log Y := by
    rw [hYdef, Real.log_div hS0.ne' (by norm_num), hSdef, Real.log_sqrt hN0.le]
    linarith [log_100_le]
  have hYgt1 : 1 < Y := by
    have h := Real.exp_le_exp.mpr hlogY_ge
    rw [Real.exp_log hY0] at h
    have h2 := exp_168_div_10_ge_2657
    linarith
  obtain ⟨hlogY_pos, hinv⟩ := inv_log_sqrt_div_100_le ha hLa
  have hflS : Nat.sqrt N = ⌊S⌋₊ := Real.nat_floor_real_sqrt_eq_nat_sqrt.symm
  rw [hflS, ← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊S⌋₊) (fun r : ℕ => Y < (r : ℝ))]
  -- Small primes: r ≤ Y
  have hSmall : ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => ¬ Y < (r : ℝ)), w r ≤
      12551 / 1000000 * S / Real.log Y := by
    have hcard : ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => ¬ Y < (r : ℝ)), w r ≤
        (((Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => ¬ Y < (r : ℝ))).card : ℝ) := by
      have := Finset.sum_le_sum (s := (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => ¬ Y < (r : ℝ)))
        fun r hr => hw1 r (hflS ▸ (Finset.mem_filter.mp hr).1)
      simpa using this
    have hsub : (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => ¬ Y < (r : ℝ)) ⊆ Nat.primesLE ⌊Y⌋₊ := by
      intro r hr
      have h := Finset.mem_filter.mp hr
      rw [Nat.mem_primesLE] at h ⊢
      exact ⟨(Nat.le_floor_iff hY0.le).mpr (not_lt.mp h.2), h.1.2⟩
    have hpi : (((Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => ¬ Y < (r : ℝ))).card : ℝ) ≤
        (Nat.primeCounting ⌊Y⌋₊ : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hsub
    have hrs := hrs36 Y hYgt1
    have hnum : 125506 / 100000 * Y / Real.log Y ≤ 12551 / 1000000 * S / Real.log Y := by
      rw [hYdef]
      apply div_le_div_of_nonneg_right _ hlogY_pos.le
      nlinarith only [hS0]
    linarith
  -- Large primes: Y < r ≤ S
  have hBig : ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), w r ≤
      B * S / Real.log Y := by
    have h1 : ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), w r ≤
        (1 / Real.log Y) *
          ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), G r * Real.log r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have h := Finset.mem_filter.mp hr
      have hrS : r ∈ Nat.primesLE (Nat.sqrt N) := hflS ▸ h.1
      have hlogr : Real.log Y ≤ Real.log r := Real.log_le_log hY0 h.2.le
      have hratio : 1 ≤ Real.log r / Real.log Y := (one_le_div hlogY_pos).mpr hlogr
      calc w r ≤ G r := hwG r hrS
        _ ≤ G r * (Real.log r / Real.log Y) := le_mul_of_one_le_right (hG0 r hrS) hratio
        _ = 1 / Real.log Y * (G r * Real.log r) := by ring
    calc ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), w r
        ≤ (1 / Real.log Y) * (B * S) :=
          h1.trans (mul_le_mul_of_nonneg_left hLarge (by positivity))
      _ = B * S / Real.log Y := by ring
  -- Combine and apply 1 / log Y ≤ 2 / (1 - 9.211 / a) / L
  have hBpos : 0 ≤ B + 12551 / 1000000 := by
    have hnn : 0 ≤ ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), G r * Real.log r := by
      refine Finset.sum_nonneg fun r hr => ?_
      have h := Finset.mem_filter.mp hr
      exact mul_nonneg (hG0 r (hflS ▸ h.1))
        (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h.1).2.one_lt.le))
    have hB0 : 0 ≤ B := by nlinarith only [hnn, hLarge, hS0]
    linarith
  have hsum : (B * S / Real.log Y) + (12551 / 1000000 * S / Real.log Y) =
      ((B + 12551 / 1000000) * S) * (1 / Real.log Y) := by ring
  calc (∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), w r) +
        (∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => ¬ Y < (r : ℝ)), w r)
      ≤ B * S / Real.log Y + 12551 / 1000000 * S / Real.log Y := add_le_add hBig hSmall
    _ = ((B + 12551 / 1000000) * S) * (1 / Real.log Y) := hsum
    _ ≤ ((B + 12551 / 1000000) * S) * (2 / (1 - 9211 / 1000 / a) / Real.log N) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg hBpos hS0.le)
    _ = 2 * (B + 12551 / 1000000) / (1 - 9211 / 1000 / a) * S / Real.log N := by ring

/-- Linear-weight remainder sum bounded by `jR false a K · √N / L`. -/
theorem remSum_linear_le_jR
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} {a c : ℝ} (ha : (4283 / 100 : ℝ) ≤ a) (hLa : a ≤ Real.log N)
    (hLc : Real.log N ≤ c) (hc980 : c ≤ 980) :
    ∑ r ∈ Nat.primesLE (Nat.sqrt N), (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N ≤
      jR false a (Real.exp ((1 - bAll) * c / (2 * bAll))) * Real.sqrt N / Real.log N := by
  have hLpos : 0 < Real.log N := by linarith
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hLa; linarith
    · exact_mod_cast hpos
  have hNpos : 0 < N := by exact_mod_cast hN0
  set K : ℝ := Real.exp ((1 - bAll) * c / (2 * bAll)) with hKdef
  have hKpos : 0 < K := Real.exp_pos _
  have hKle : K ≤ 125 / 100 := by
    have heq : (1 - bAll) * c / (2 * bAll) = c / 4998 := by unfold bAll; ring
    rw [hKdef, heq]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_980_div_4998_le
  unfold jR
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mul_div_assoc, min_mul_of_nonneg _ _ (div_nonneg (Real.sqrt_nonneg N) hLpos.le)]
  refine le_min ?_ ?_
  · -- Branch 1: trivial bound π(√N) ≤ 2.51012 √N / L
    have h1 : ∑ r ∈ Nat.primesLE (Nat.sqrt N), (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N ≤
        (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have := Finset.sum_le_sum fun r hr => rem_pointwise_le_one hNpos hr
      simpa using this
    simpa only [mul_div_assoc] using h1.trans (pi_sqrt_le hrs36 hLpos)
  · -- Branch 2: partial summation with g(t) = K t²
    set S : ℝ := Real.sqrt N with hSdef
    set Y : ℝ := S / 100 with hYdef
    have hS0 : 0 < S := Real.sqrt_pos.mpr hN0
    have hY0 : 0 < Y := by positivity
    have hYS : Y ≤ S := by rw [hYdef]; linarith
    let G : ℝ → ℝ := fun x => K * (x / S) ^ 2
    let G' : ℝ → ℝ := fun x => 2 * K * x / S ^ 2
    have hderiv : ∀ t ∈ Set.Icc Y S, HasDerivAt G (G' t) t := by
      intro t _
      have hd : HasDerivAt (fun x : ℝ => K / S ^ 2 * x ^ 2) (K / S ^ 2 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (K / S ^ 2)
      have hfun : G = fun x : ℝ => K / S ^ 2 * x ^ 2 := by ext x; simp only [G]; ring
      rw [hfun]
      convert hd using 1
      simp only [G']; ring
    have hcont' : ContinuousOn G' (Set.Icc Y S) :=
      Continuous.continuousOn (by fun_prop)
    have hlogY_ge : (168 / 10 : ℝ) ≤ Real.log Y := by
      rw [hYdef, Real.log_div hS0.ne' (by norm_num), hSdef, Real.log_sqrt hN0.le]
      linarith [log_100_le]
    have hrel : ∀ t ∈ Set.Icc Y S, |thetaCheb t - t| ≤ (26 / 10000 : ℝ) * t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hY0 ht.1
      exact lee_nosal_rel_4283 hLN ht0 (hlogY_ge.trans (Real.log_le_log hY0 ht.1))
    have hAbel := abel_sum_primes_Ioc_le hY0.le hYS hderiv hcont' hrel
    have hIntG : ∫ t in Y..S, G t ≤ K / 3 * S := by
      have hInt0 : ∫ t in (0 : ℝ)..S, G t = K / 3 * S := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) S,
            HasDerivAt (fun x : ℝ => K / (3 * S ^ 2) * x ^ 3) (G t) t := by
          intro t _
          have := (hasDerivAt_pow 3 t).const_mul (K / (3 * S ^ 2))
          convert this using 1
          simp only [G]; field_simp [hS0.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hS0.le)]
        field_simp [hS0.ne']; ring
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((Continuous.continuousOn (by fun_prop) : ContinuousOn G (Set.Icc 0 Y)).intervalIntegrable_of_Icc (μ := volume) hY0.le)
        ((Continuous.continuousOn (by fun_prop) : ContinuousOn G (Set.Icc Y S)).intervalIntegrable_of_Icc (μ := volume) hYS)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..Y, G t :=
        intervalIntegral.integral_nonneg hY0.le fun t _ => by simp only [G]; positivity
      linarith
    have hIntAbs : ∫ t in Y..S, t * |G' t| ≤ 2 / 3 * K * S := by
      have hEq : ∫ t in Y..S, t * |G' t| = ∫ t in Y..S, 2 * K / S ^ 2 * t ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hYS] at ht
        have hpos : 0 ≤ G' t := by simp only [G']; have := hY0.le.trans ht.1; positivity
        rw [abs_of_nonneg hpos]; simp only [G']; ring
      rw [hEq]
      have hInt0 : ∫ t in (0 : ℝ)..S, 2 * K / S ^ 2 * t ^ 2 = 2 / 3 * K * S := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) S,
            HasDerivAt (fun x : ℝ => 2 * K / (3 * S ^ 2) * x ^ 3) (2 * K / S ^ 2 * t ^ 2) t := by
          intro t _
          have := (hasDerivAt_pow 3 t).const_mul (2 * K / (3 * S ^ 2))
          convert this using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hS0.le)]
        field_simp [hS0.ne']; ring
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((Continuous.continuousOn (by fun_prop) : ContinuousOn (fun t => 2 * K / S ^ 2 * t ^ 2)
          (Set.Icc 0 Y)).intervalIntegrable_of_Icc (μ := volume) hY0.le)
        ((Continuous.continuousOn (by fun_prop) : ContinuousOn (fun t => 2 * K / S ^ 2 * t ^ 2)
          (Set.Icc Y S)).intervalIntegrable_of_Icc (μ := volume) hYS)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..Y, 2 * K / S ^ 2 * t ^ 2 :=
        intervalIntegral.integral_nonneg hY0.le fun t _ => by positivity
      linarith
    have hGS : |G S| * S = K * S := by
      simp only [G, div_self hS0.ne', one_pow, mul_one, abs_of_pos hKpos]
    have hGY : |G Y| * Y = K / 1000000 * S := by
      simp only [G, hYdef]
      have h1 : S / 100 / S = 1 / 100 := by field_simp [hS0.ne']
      rw [h1, abs_of_nonneg (by positivity)]
      ring
    have hLarge : ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), G r * Real.log r ≤
        (K / 3 + 11 / 1000) * S := by
      nlinarith only [hAbel, hIntG, hIntAbs, hGS, hGY, hS0, hKpos, hKle]
    rw [← mul_div_assoc]
    exact remSum_split_bound hrs36 ha hLa
      (fun r hr => rem_pointwise_le_one hNpos hr)
      (fun r hr => rem_pointwise_le_K_t2 hNpos hLc hr)
      (fun r _ => by simp only [G]; positivity)
      hLarge

/-- Quadratic-weight remainder sum bounded by `(1 / 4) · jR true a K · √N / L`. -/
theorem remSum_quad_le_jR
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hLN : ∀ x : ℝ, 2657 ≤ x → |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25)
    {N : ℕ} {a c : ℝ} (ha : (4283 / 100 : ℝ) ≤ a) (hLa : a ≤ Real.log N)
    (hLc : Real.log N ≤ c) (hc106 : c ≤ 106) :
    ∑ r ∈ Nat.primesLE (Nat.sqrt N),
        maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N) ≤
      (1 / 4 : ℝ) * jR true a (Real.exp ((1 - bAll) * c / (2 * bAll))) *
        Real.sqrt N / Real.log N := by
  have hLpos : 0 < Real.log N := by linarith
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hLa; linarith
    · exact_mod_cast hpos
  have hNpos : 0 < N := by exact_mod_cast hN0
  set K : ℝ := Real.exp ((1 - bAll) * c / (2 * bAll)) with hKdef
  have hK1 : 1 ≤ K := by
    have heq : (1 - bAll) * c / (2 * bAll) = c / 4998 := by unfold bAll; ring
    rw [hKdef, heq]; exact Real.one_le_exp (by linarith)
  have hKle : K ≤ 103 / 100 := by
    have heq : (1 - bAll) * c / (2 * bAll) = c / 4998 := by unfold bAll; ring
    rw [hKdef, heq]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_106_div_4998_le
  -- Factor out 1/4 by multiplying the sum by 4
  suffices h4 : ∑ r ∈ Nat.primesLE (Nat.sqrt N),
      (4 * maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N)) ≤
      jR true a K * Real.sqrt N / Real.log N by
    rw [← Finset.mul_sum] at h4
    calc ∑ r ∈ Nat.primesLE (Nat.sqrt N),
          maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N)
        = (1 / 4 : ℝ) * (4 * ∑ r ∈ Nat.primesLE (Nat.sqrt N),
            maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N)) := by ring
      _ ≤ (1 / 4 : ℝ) * (jR true a K * Real.sqrt N / Real.log N) :=
          mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = (1 / 4 : ℝ) * jR true a K * Real.sqrt N / Real.log N := by ring
  unfold jR
  simp only [↓reduceIte]
  rw [mul_div_assoc, min_mul_of_nonneg _ _ (div_nonneg (Real.sqrt_nonneg N) hLpos.le)]
  refine le_min ?_ ?_
  · -- Branch 1: trivial bound ≤ π(√N) ≤ 2.51012 √N / L
    have h1 : ∑ r ∈ Nat.primesLE (Nat.sqrt N),
        4 * maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N) ≤
        (Nat.primeCounting (Nat.sqrt N) : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have := Finset.sum_le_sum fun r (_ : r ∈ Nat.primesLE (Nat.sqrt N)) =>
        show 4 * maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N) ≤ 1 by
          linarith [maxQuadOn_le_quarter ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N)]
      simpa using this
    simpa only [mul_div_assoc] using h1.trans (pi_sqrt_le hrs36 hLpos)
  · -- Branch 2: partial summation with g(t) = 4(K t² - t⁴)
    set S : ℝ := Real.sqrt N with hSdef
    set Y : ℝ := S / 100 with hYdef
    have hS0 : 0 < S := Real.sqrt_pos.mpr hN0
    have hY0 : 0 < Y := by positivity
    have hYS : Y ≤ S := by rw [hYdef]; linarith
    let G : ℝ → ℝ := fun x => 4 * (K * (x / S) ^ 2 - (x / S) ^ 4)
    let G' : ℝ → ℝ := fun x => 8 * K * x / S ^ 2 - 16 * x ^ 3 / S ^ 4
    have hderiv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
      intro t
      have d1 : HasDerivAt (fun x : ℝ => (4 * K / S ^ 2) * x ^ 2) ((4 * K / S ^ 2) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (4 * K / S ^ 2)
      have d2 : HasDerivAt (fun x : ℝ => (4 / S ^ 4) * x ^ 4) ((4 / S ^ 4) * (4 * t ^ 3)) t := by
        simpa using (hasDerivAt_pow 4 t).const_mul (4 / S ^ 4)
      have hfun : G = fun x : ℝ => (4 * K / S ^ 2) * x ^ 2 - (4 / S ^ 4) * x ^ 4 := by
        ext x; simp only [G]; ring
      rw [hfun]
      convert d1.sub d2 using 1
      simp only [G']; ring
    have hcontG : Continuous G := by fun_prop
    have hcontG' : Continuous G' := by fun_prop
    have hG_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) S, 0 ≤ G x := by
      intro x hx
      simp only [G]
      have hx1 : x / S ≤ 1 := (div_le_one hS0).mpr hx.2
      have hxq : (x / S) ^ 2 ≤ 1 := by nlinarith only [hx.1, hx1, div_nonneg hx.1 hS0.le]
      have hfac : K * (x / S) ^ 2 - (x / S) ^ 4 = (x / S) ^ 2 * (K - (x / S) ^ 2) := by ring
      rw [hfac]
      nlinarith only [sq_nonneg (x / S), hK1, hxq]
    have hlogY_ge : (168 / 10 : ℝ) ≤ Real.log Y := by
      rw [hYdef, Real.log_div hS0.ne' (by norm_num), hSdef, Real.log_sqrt hN0.le]
      linarith [log_100_le]
    have hrel : ∀ t ∈ Set.Icc Y S, |thetaCheb t - t| ≤ (26 / 10000 : ℝ) * t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hY0 ht.1
      exact lee_nosal_rel_4283 hLN ht0 (hlogY_ge.trans (Real.log_le_log hY0 ht.1))
    have hAbel := abel_sum_primes_Ioc_le hY0.le hYS (fun t _ => hderiv t) hcontG'.continuousOn hrel
    -- Main integral ∫_Y^S G ≤ ∫_0^S G = 4(K/3 - 1/5) S
    have hIntG : ∫ t in Y..S, G t ≤ 4 * (K / 3 - 1 / 5) * S := by
      have hInt0 : ∫ t in (0 : ℝ)..S, G t = 4 * (K / 3 - 1 / 5) * S := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) S,
            HasDerivAt (fun x : ℝ => 4 * K / (3 * S ^ 2) * x ^ 3 - 4 / (5 * S ^ 4) * x ^ 5)
              (G t) t := by
          intro t _
          have d1 := (hasDerivAt_pow 3 t).const_mul (4 * K / (3 * S ^ 2))
          have d2 := (hasDerivAt_pow 5 t).const_mul (4 / (5 * S ^ 4))
          convert d1.sub d2 using 1
          simp only [G]; field_simp [hS0.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hcontG.intervalIntegrable 0 S)]
        field_simp [hS0.ne']; ring
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hcontG.intervalIntegrable (μ := volume) 0 Y) (hcontG.intervalIntegrable (μ := volume) Y S)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..Y, G t :=
        intervalIntegral.integral_nonneg hY0.le fun t ht => hG_nonneg t ⟨ht.1, ht.2.trans hYS⟩
      linarith
    -- Total variation bound: ∫_Y^S t |G'(t)| ≤ S ∫_0^S |G'(t)| ≤ 2 K² S
    set x₀ : ℝ := S * Real.sqrt (K / 2) with hx0def
    have hx0_pos : 0 < x₀ := mul_pos hS0 (Real.sqrt_pos.mpr (by linarith))
    have hx0_le_S : x₀ ≤ S := by
      have hsq : Real.sqrt (K / 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith
      nlinarith only [hS0, hsq]
    have hx0_sq : (x₀ / S) ^ 2 = K / 2 := by
      rw [hx0def, mul_div_cancel_left₀ _ hS0.ne', Real.sq_sqrt (by linarith)]
    have hGx0 : G x₀ = K ^ 2 := by
      simp only [G]
      have h4p : (x₀ / S) ^ 4 = ((x₀ / S) ^ 2) ^ 2 := by ring
      rw [h4p, hx0_sq]; ring
    have hG0 : G 0 = 0 := by simp only [G]; ring
    have hIntAbs : ∫ t in Y..S, t * |G' t| ≤ 2 * K ^ 2 * S := by
      have hstep1 : ∫ t in Y..S, t * |G' t| ≤ S * ∫ t in Y..S, |G' t| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hYS
          ((continuous_id.mul hcontG'.abs).intervalIntegrable Y S)
          ((hcontG'.abs.intervalIntegrable Y S).const_mul S) fun t ht => ?_
        exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      have hstep2 : ∫ t in Y..S, |G' t| ≤ ∫ t in (0 : ℝ)..S, |G' t| := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hcontG'.abs.intervalIntegrable (μ := volume) 0 Y)
          (hcontG'.abs.intervalIntegrable (μ := volume) Y S)
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..Y, |G' t| :=
          intervalIntegral.integral_nonneg hY0.le fun t _ => abs_nonneg _
        linarith
      have hstep3 : ∫ t in (0 : ℝ)..S, |G' t| ≤ 2 * K ^ 2 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcontG'.abs.intervalIntegrable 0 x₀) (hcontG'.abs.intervalIntegrable x₀ S)]
        have h1 : ∫ t in (0 : ℝ)..x₀, |G' t| = ∫ t in (0 : ℝ)..x₀, G' t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hx0_pos.le] at ht
          have hfac : G' t = 8 * t / S ^ 2 * (K - 2 * (t / S) ^ 2) := by
            simp only [G']; field_simp [hS0.ne']; ring
          have ht2 : (t / S) ^ 2 ≤ K / 2 := by
            rw [← hx0_sq]
            exact pow_le_pow_left₀ (div_nonneg ht.1 hS0.le) (div_le_div_of_nonneg_right ht.2 hS0.le) 2
          rw [abs_of_nonneg]; rw [hfac]
          exact mul_nonneg (by have := ht.1; positivity) (by linarith)
        have h2 : ∫ t in x₀..S, |G' t| = -(∫ t in x₀..S, G' t) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hx0_le_S] at ht
          have hfac : G' t = 8 * t / S ^ 2 * (K - 2 * (t / S) ^ 2) := by
            simp only [G']; field_simp [hS0.ne']; ring
          have ht2 : K / 2 ≤ (t / S) ^ 2 := by
            rw [← hx0_sq]
            exact pow_le_pow_left₀ (div_nonneg hx0_pos.le hS0.le)
              (div_le_div_of_nonneg_right ht.1 hS0.le) 2
          have hle0 : G' t ≤ 0 := by
            rw [hfac]
            exact mul_nonpos_of_nonneg_of_nonpos (by have := hx0_pos.le.trans ht.1; positivity) (by linarith)
          rw [abs_of_nonpos hle0]
        rw [h1, h2,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            (hcontG'.intervalIntegrable 0 x₀),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            (hcontG'.intervalIntegrable x₀ S),
          hG0, hGx0]
        have hGS0 : 0 ≤ G S := hG_nonneg S ⟨hS0.le, le_rfl⟩
        linarith
      have := mul_le_mul_of_nonneg_left (hstep2.trans hstep3) hS0.le
      linarith
    have hGS : |G S| * S = 4 * (K - 1) * S := by
      have h1 : G S = 4 * (K - 1) := by
        simp only [G, div_self hS0.ne', one_pow, mul_one]
      rw [h1, abs_of_nonneg (by linarith)]
    have hGY : |G Y| * Y ≤ 1 / 1000 * S := by
      have hnn : 0 ≤ G Y := hG_nonneg Y ⟨hY0.le, hYS⟩
      rw [abs_of_nonneg hnn]
      simp only [G, hYdef]
      have h1 : S / 100 / S = 1 / 100 := by field_simp [hS0.ne']
      rw [h1]
      nlinarith only [hS0, hK1, hKle]
    have hLarge : ∑ r ∈ (Nat.primesLE ⌊S⌋₊).filter (fun r : ℕ => Y < (r : ℝ)), G r * Real.log r ≤
        (4 * (K / 3 - 1 / 5) + 65 / 10000) * S := by
      have hKsq : K ^ 2 ≤ (103 / 100 : ℝ) ^ 2 := by nlinarith only [hK1, hKle]
      nlinarith only [hAbel, hIntG, hIntAbs, hGS, hGY, hS0, hK1, hKle, hKsq]
    rw [← mul_div_assoc]
    exact remSum_split_bound hrs36 ha hLa
      (fun r _ => by
        linarith [maxQuadOn_le_quarter ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N)])
      (fun r hr => by
        have hr_mem := Nat.mem_primesLE.mp hr
        have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_mem.2.pos
        have hlen0 : 0 ≤ lenR bAll N r := le_max_left _ _
        have hx01 : (r : ℝ) ^ 2 / N ≤ (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N := by
          rw [div_le_div_iff_of_pos_right hN0]; nlinarith only [hr0, hlen0]
        have hx0eq : (r : ℝ) ^ 2 / N = ((r : ℝ) / S) ^ 2 := by
          rw [div_pow, hSdef, Real.sq_sqrt hN0.le]
        have hle := maxQuadOn_le_Kt2_sub_t4 hx01 hx0eq (rem_pointwise_le_K_t2 hNpos hLc hr)
        simp only [G]
        linarith)
      (fun r hr => by
        have hr_mem := Nat.mem_primesLE.mp hr
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        have hrS : (r : ℝ) ≤ S := by
          rw [hSdef, Real.le_sqrt hr0 hN0.le, sq]
          exact_mod_cast (Nat.mul_self_le_mul_self hr_mem.1).trans (Nat.sqrt_le N)
        exact hG_nonneg r ⟨hr0, hrS⟩)
      hLarge

end GoldbachBelowTwo.AllEvenExcl
