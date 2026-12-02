import GoldbachBelowTwo.Analytic.AngleIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Continuous `(s, u)` integral bound for the two special cells (paper §4.1, lines 274–295)

Proves:
```
L * ∑_{k < M} (Y_k / N) * (∫_{R_k}^{Y_k} dr / log r) * (∫_{R_k}^{U_k} q dq / log q)
  ≤ (N / 2) * e^{3h} * (1 + 1/(1.88 a)) * ((1 - b)/b + 6h / (0.94 a))
```
via 1D substitutions `r = e^x`, `q = e^y`, `s = x + y`, compact-rectangle Fubini on
`[0.47 L, 0.5 L] × [0.94 L, L + h]`, angular scaling `x = u s`, `AngleIntegral.angle_integral`,
and elementary FTC on `e^{2(s - L)}` and `(L - s) e^{2(s - L)}`.
-/

open Real Finset MeasureTheory intervalIntegral

namespace GoldbachBelowTwo.AllEvenExcl

/-! ### Elementary 1D integral helpers -/

/-- Substitution `r = exp x`: `∫ r in exp u..exp v, r / log r = ∫ x in u..v, exp (2x) / x`. -/
lemma integral_div_log_exp {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ r in Real.exp u..Real.exp v, r / Real.log r =
      ∫ x in u..v, Real.exp (2 * x) / x := by
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt Real.exp (Real.exp x) x :=
    fun x _ => Real.hasDerivAt_exp x
  have hcont_g' : ContinuousOn Real.exp (Set.uIcc u v) := Real.continuous_exp.continuousOn
  have hcont_f : ContinuousOn (fun r => r / Real.log r) (Real.exp '' Set.uIcc u v) := by
    refine ContinuousOn.div continuousOn_id ?_ ?_
    · refine Real.continuousOn_log.mono ?_
      rintro r ⟨x, _, rfl⟩
      exact (Real.exp_pos x).ne'
    · rintro r ⟨x, hx, rfl⟩
      rw [Set.uIcc_of_le huv] at hx
      change Real.log (Real.exp x) ≠ 0
      rw [Real.log_exp]
      linarith [hx.1]
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_g' hcont_f
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Function.comp_apply, Real.log_exp]
  have he : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]; ring

/-- Angular integral bound: for `u_lo = b/(1+b) - h/((1+b)(0.94 a))`, `u_hi = 1/2 + h/(2(0.94 a))`,
`∫ u in u_lo..u_hi, 1 / (u (1 - u)) ≤ (1 - b)/b + 6h / (0.94 a)`. -/
lemma angular_integral_le {a h b : ℝ}
    (ha : 228 ≤ a) (hh : 0 < h) (hh_le : h ≤ 1 / 10000) (hb : b = 2499 / 2500) :
    let u_lo := b / (1 + b) - h / ((1 + b) * (94 / 100 * a))
    let u_hi := 1 / 2 + h / (2 * (94 / 100 * a))
    ∫ u in u_lo..u_hi, 1 / (u * (1 - u)) ≤ (1 - b) / b + 6 * h / (94 / 100 * a) := by
  dsimp only
  subst hb
  set u_lo := (2499 / 2500 : ℝ) / (1 + 2499 / 2500) -
    h / ((1 + 2499 / 2500) * (94 / 100 * a)) with hu_lo_def
  set u_mid := (2499 / 2500 : ℝ) / (1 + 2499 / 2500) with hu_mid_def
  set u_hi := (1 / 2 : ℝ) + h / (2 * (94 / 100 * a)) with hu_hi_def
  have hlo_ge : (49 / 100 : ℝ) ≤ u_lo := by
    have h1 : h / ((1 + 2499 / 2500) * (94 / 100 * a)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [ha, hh_le]
    rw [hu_lo_def]; linarith
  have hhi_le : u_hi ≤ 51 / 100 := by
    have h1 : h / (2 * (94 / 100 * a)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [ha, hh_le]
    rw [hu_hi_def]; linarith
  have hlo_mid : u_lo ≤ u_mid := by
    rw [hu_lo_def, hu_mid_def]
    linarith [show 0 ≤ h / ((1 + 2499 / 2500) * (94 / 100 * a)) by positivity]
  have hmid_half : u_mid ≤ 1 / 2 := by rw [hu_mid_def]; norm_num
  have hhalf_hi : (1 / 2 : ℝ) ≤ u_hi := by
    rw [hu_hi_def]
    linarith [show 0 ≤ h / (2 * (94 / 100 * a)) by positivity]
  have hint_fn : ∀ c d : ℝ, 49 / 100 ≤ c → c ≤ d → d ≤ 51 / 100 →
      IntervalIntegrable (fun u => 1 / (u * (1 - u))) volume c d := by
    intro c d hc hcd hd
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hcd]
    refine ContinuousOn.div continuousOn_const
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn ?_
    intro u hu
    have hu1 : (0 : ℝ) < u := by linarith [hu.1]
    have hu2 : (0 : ℝ) < 1 - u := by linarith [hu.2]
    exact (mul_pos hu1 hu2).ne'
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_fn u_lo u_mid hlo_ge hlo_mid (by linarith))
    (hint_fn u_mid (1 / 2) (by linarith) hmid_half (by norm_num))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_fn u_lo (1 / 2) hlo_ge (le_trans hlo_mid hmid_half) (by norm_num))
    (hint_fn (1 / 2) u_hi (by norm_num) hhalf_hi hhi_le)
  have hmid : ∫ u in u_mid..(1 / 2 : ℝ), 1 / (u * (1 - u)) ≤
      (1 - (2499 / 2500 : ℝ)) / (2499 / 2500) := by
    rw [hu_mid_def, AngleIntegral.angle_integral (by norm_num) (by norm_num)]
    have hlog := Real.log_le_sub_one_of_pos (x := 1 / (2499 / 2500 : ℝ)) (by norm_num)
    linarith
  have hpt : ∀ u : ℝ, 49 / 100 ≤ u → u ≤ 51 / 100 →
      1 / (u * (1 - u)) ≤ 1 / (49 / 100 : ℝ) ^ 2 := fun u hu1 hu2 => by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hu1, hu2]
  have hleft : ∫ u in u_lo..u_mid, 1 / (u * (1 - u)) ≤
      (u_mid - u_lo) * (1 / (49 / 100 : ℝ) ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on hlo_mid
      (hint_fn u_lo u_mid hlo_ge hlo_mid (by linarith)) intervalIntegrable_const
      (fun u hu => hpt u (le_trans hlo_ge hu.1) (le_trans hu.2 (by linarith)))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hright : ∫ u in (1 / 2 : ℝ)..u_hi, 1 / (u * (1 - u)) ≤
      (u_hi - 1 / 2) * (1 / (49 / 100 : ℝ) ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on hhalf_hi
      (hint_fn (1 / 2) u_hi (by norm_num) hhalf_hi hhi_le) intervalIntegrable_const
      (fun u hu => hpt u (by linarith [hu.1]) (le_trans hu.2 hhi_le))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hext : (u_mid - u_lo) * (1 / (49 / 100 : ℝ) ^ 2) +
      (u_hi - 1 / 2) * (1 / (49 / 100 : ℝ) ^ 2) ≤ 6 * h / (94 / 100 * a) := by
    have heq : (u_mid - u_lo) * (1 / (49 / 100 : ℝ) ^ 2) +
        (u_hi - 1 / 2) * (1 / (49 / 100 : ℝ) ^ 2) =
        ((1 / (1 + 2499 / 2500 : ℝ) + 1 / 2) / (49 / 100 : ℝ) ^ 2) * (h / (94 / 100 * a)) := by
      rw [hu_lo_def, hu_mid_def, hu_hi_def]; ring
    rw [heq]
    have hc : (1 / (1 + 2499 / 2500 : ℝ) + 1 / 2) / (49 / 100 : ℝ) ^ 2 ≤ 6 := by norm_num
    have hpos : 0 ≤ h / (94 / 100 * a) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hc hpos
    exact hmul.trans_eq (by ring)
  linarith

private lemma hasDerivAt_radial_antideriv (L x : ℝ) :
    HasDerivAt (fun s => ((L - s) / 2 + 1 / 4) * Real.exp (2 * (s - L)))
      ((L - x) * Real.exp (2 * (x - L))) x := by
  have hd1 : HasDerivAt (fun s => (L - s) / 2 + 1 / 4) (-(1 / 2)) x := by
    have h1 : HasDerivAt (fun s => L - s) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub L
    have h2 : HasDerivAt (fun s => (L - s) / 2) ((-1 : ℝ) / 2) x := h1.div_const 2
    have h3 := h2.add_const (1 / 4 : ℝ)
    convert h3 using 1; ring
  have hd2 : HasDerivAt (fun s => Real.exp (2 * (s - L))) (2 * Real.exp (2 * (x - L))) x := by
    have h1 : HasDerivAt (fun s => 2 * (s - L)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const L).const_mul 2
    have h2 : HasDerivAt (fun s => Real.exp (2 * (s - L))) (Real.exp (2 * (x - L)) * 2) x :=
      h1.exp
    convert h2 using 1; ring
  have hmul := hd1.mul hd2
  convert hmul using 1; ring

private lemma integral_exp_two_sub (L c d : ℝ) :
    ∫ s in c..d, Real.exp (2 * (s - L)) =
      (1 / 2) * Real.exp (2 * (d - L)) - (1 / 2) * Real.exp (2 * (c - L)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (1 / 2 : ℝ) * Real.exp (2 * (s - L)))
  · intro x _
    have h1 : HasDerivAt (fun s => 2 * (s - L)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const L).const_mul 2
    have h2 := h1.exp.const_mul (1 / 2 : ℝ)
    convert h2 using 1; ring
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _

/-- Radial integral bound:
`∫ s in (0.94 L)..(L + h), (L / s) * exp (2 * (s - L)) ≤ (1 / 2) * exp (2h) * (1 + 1 / (1.88 a))`. -/
lemma radial_integral_le {a L h : ℝ} (ha : 0 < a) (haL : a ≤ L) (hh : 0 < h) :
    ∫ s in (94 / 100 * L)..(L + h), (L / s) * Real.exp (2 * (s - L)) ≤
      (1 / 2) * Real.exp (2 * h) * (1 + 1 / (188 / 100 * a)) := by
  have hL : 0 < L := lt_of_lt_of_le ha haL
  have hint_lhs : ∀ c d : ℝ, 94 / 100 * L ≤ c → c ≤ d →
      IntervalIntegrable (fun s => (L / s) * Real.exp (2 * (s - L))) volume c d := by
    intro c d hc hcd
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hcd]
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const continuousOn_id ?_)
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    intro s hs
    exact (by linarith [hs.1] : (0 : ℝ) < s).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_lhs (94 / 100 * L) L le_rfl (by linarith))
    (hint_lhs L (L + h) (by linarith) (by linarith))
  have hint_lin : ∫ s in (94 / 100 * L)..L, (L - s) * Real.exp (2 * (s - L)) ≤ 1 / 4 := by
    have heq : ∫ s in (94 / 100 * L)..L, (L - s) * Real.exp (2 * (s - L)) =
        ((L - L) / 2 + 1 / 4) * Real.exp (2 * (L - L)) -
          ((L - 94 / 100 * L) / 2 + 1 / 4) * Real.exp (2 * (94 / 100 * L - L)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => ((L - s) / 2 + 1 / 4) * Real.exp (2 * (s - L)))
      · intro x _; exact hasDerivAt_radial_antideriv L x
      · exact ((continuous_const.sub continuous_id).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _
    rw [heq]
    have hterm_pos : 0 ≤ ((L - 94 / 100 * L) / 2 + 1 / 4) * Real.exp (2 * (94 / 100 * L - L)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    simp only [sub_self, zero_div, zero_add, mul_zero, Real.exp_zero, mul_one]
    linarith
  have hleft : ∫ s in (94 / 100 * L)..L, (L / s) * Real.exp (2 * (s - L)) ≤
      (∫ s in (94 / 100 * L)..L, Real.exp (2 * (s - L))) +
        (1 / (94 / 100 * L)) * ∫ s in (94 / 100 * L)..L, (L - s) * Real.exp (2 * (s - L)) := by
    have hcont1 : IntervalIntegrable (fun s => Real.exp (2 * (s - L))) volume (94 / 100 * L) L :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hcont2 : IntervalIntegrable (fun s => (L - s) * Real.exp (2 * (s - L)))
        volume (94 / 100 * L) L :=
      ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hcont1 (hcont2.const_mul _)]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hint_lhs (94 / 100 * L) L le_rfl (by linarith)) (hcont1.add (hcont2.const_mul _)) ?_
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hLs : L / s ≤ 1 + (1 / (94 / 100 * L)) * (L - s) := by
      have h1 : L / s = 1 + (L - s) / s := by field_simp [hs0.ne']; ring
      rw [h1]
      have h2 : (L - s) / s ≤ (L - s) / (94 / 100 * L) :=
        div_le_div_of_nonneg_left (by linarith [hs.2]) (by positivity) hs.1
      have h3 : (L - s) / (94 / 100 * L) = 1 / (94 / 100 * L) * (L - s) := by ring
      linarith
    have he := (Real.exp_pos (2 * (s - L))).le
    have hmul := mul_le_mul_of_nonneg_right hLs he
    linarith
  have hright : ∫ s in L..(L + h), (L / s) * Real.exp (2 * (s - L)) ≤
      ∫ s in L..(L + h), Real.exp (2 * (s - L)) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hint_lhs L (L + h) (by linarith) (by linarith))
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _) ?_
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hLs : L / s ≤ 1 := (div_le_one hs0).mpr hs.1
    nlinarith only [hLs, Real.exp_pos (2 * (s - L))]
  have hsum_exp : (∫ s in (94 / 100 * L)..L, Real.exp (2 * (s - L))) +
      (∫ s in L..(L + h), Real.exp (2 * (s - L))) ≤ (1 / 2) * Real.exp (2 * h) := by
    rw [integral_exp_two_sub, integral_exp_two_sub]
    have hpos : 0 ≤ (1 / 2 : ℝ) * Real.exp (2 * (94 / 100 * L - L)) := by positivity
    have heq : 2 * (L + h - L) = 2 * h := by ring
    rw [heq]; linarith
  have hlin_term : (1 / (94 / 100 * L)) * (1 / 4) ≤
      (1 / 2) * Real.exp (2 * h) * (1 / (188 / 100 * a)) := by
    have h1 : (1 / (94 / 100 * L)) * (1 / 4) = (1 / 2) * (1 / (188 / 100 * L)) := by ring
    rw [h1]
    have h2 : 1 / (188 / 100 * L) ≤ 1 / (188 / 100 * a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : (1 : ℝ) ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)
    have h4 : 0 ≤ 1 / (188 / 100 * a) := by positivity
    nlinarith only [h2, h3, h4]
  have hlin_mul : (1 / (94 / 100 * L)) *
      ∫ s in (94 / 100 * L)..L, (L - s) * Real.exp (2 * (s - L)) ≤ (1 / (94 / 100 * L)) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hint_lin (by positivity)
  linarith

/-! ### Kernel integrability and Fubini on `[0.47 L, 0.5 L] × [0.94 L, L + h]` -/

/-- The truncated `(x, s)` kernel `K(x, s) = 1_{u_lo s ≤ x ≤ u_hi s} e^{2s} / (x (s - x))`. -/
noncomputable def rectKernel (u_lo u_hi x s : ℝ) : ℝ :=
  if u_lo * s ≤ x ∧ x ≤ u_hi * s then Real.exp (2 * s) / (x * (s - x)) else 0

private lemma rectKernel_nonneg {u_lo u_hi L x s : ℝ}
    (hL : 0 < L) (hx1 : 47 / 100 * L ≤ x) (hx2 : x ≤ 1 / 2 * L)
    (hs1 : 94 / 100 * L ≤ s) :
    0 ≤ rectKernel u_lo u_hi x s := by
  unfold rectKernel
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (mul_pos (by linarith) (by linarith)).le
  · exact le_rfl

private lemma rectKernel_integrable_prod {u_lo u_hi L h : ℝ} (hL : 0 < L) :
    Integrable (Function.uncurry (rectKernel u_lo u_hi))
      ((volume.restrict (Set.Ioc (47 / 100 * L) (1 / 2 * L))).prod
        (volume.restrict (Set.Ioc (94 / 100 * L) (L + h)))) := by
  set Ix := Set.Ioc (47 / 100 * L) (1 / 2 * L)
  set Is := Set.Ioc (94 / 100 * L) (L + h)
  set C_bound : ℝ := Real.exp (2 * (L + h)) / ((47 / 100 * L) * (44 / 100 * L))
  have hmeas : Measurable (Function.uncurry (rectKernel u_lo u_hi)) := by
    unfold Function.uncurry rectKernel
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le (measurable_const.mul measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.mul measurable_snd))
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).div
        (measurable_fst.mul (measurable_snd.sub measurable_fst))
  have hfin1 : IsFiniteMeasure (volume.restrict Ix) := ⟨by simp [Ix]⟩
  have hfin2 : IsFiniteMeasure (volume.restrict Is) := ⟨by simp [Is]⟩
  refine (integrable_const C_bound).mono' hmeas.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨x, s⟩ ⟨hx, hs⟩
  simp only [Function.uncurry, rectKernel]
  split_ifs
  · have hx0 : 0 < x := by linarith [hx.1]
    have hsx0 : 0 < s - x := by linarith [hx.2, hs.1]
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (mul_pos hx0 hsx0).le)]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [hs.2]))
      (mul_pos (by linarith) (by linarith))
      (mul_le_mul hx.1.le (by linarith [hx.2, hs.1]) (by linarith) hx0.le)
  · rw [norm_zero]; positivity

private lemma rectKernel_intervalIntegrable_s {u_lo u_hi L h x : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hx1 : 47 / 100 * L ≤ x) (hx2 : x ≤ 1 / 2 * L) :
    IntervalIntegrable (fun s => rectKernel u_lo u_hi x s) volume (94 / 100 * L) (L + h) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  set C_bound : ℝ := Real.exp (2 * (L + h)) / ((47 / 100 * L) * (44 / 100 * L))
  have hmeas : Measurable (fun s => rectKernel u_lo u_hi x s) := by
    unfold rectKernel
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le (measurable_const.mul measurable_id) measurable_const).inter
        (measurableSet_le measurable_const (measurable_const.mul measurable_id))
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).div
        (measurable_const.mul (measurable_id.sub measurable_const))
  refine (integrableOn_const (C := C_bound) (by simp)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [rectKernel]
  split_ifs
  · have hx0 : 0 < x := by linarith
    have hsx0 : 0 < s - x := by linarith [hs.1]
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (mul_pos hx0 hsx0).le)]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [hs.2]))
      (mul_pos (by linarith) (by linarith))
      (mul_le_mul hx1 (by linarith [hs.1]) (by linarith) hx0.le)
  · rw [norm_zero]; positivity

/-- Inner `x`-integral bound for fixed `s ∈ [0.94 L, L + h]`. -/
private lemma rectKernel_inner_x_le {u_lo u_hi L s : ℝ}
    (hL : 0 < L) (hlo_ge : 49 / 100 ≤ u_lo) (hlo_hi : u_lo ≤ u_hi) (hhi_le : u_hi ≤ 51 / 100)
    (hs0 : 0 < s) :
    ∫ x in (47 / 100 * L)..(1 / 2 * L), rectKernel u_lo u_hi x s ≤
      (Real.exp (2 * s) / s) * ∫ u in u_lo..u_hi, 1 / (u * (1 - u)) := by
  have hlos_his : u_lo * s ≤ u_hi * s := mul_le_mul_of_nonneg_right hlo_hi hs0.le
  have hstep1 : ∫ x in (47 / 100 * L)..(1 / 2 * L), rectKernel u_lo u_hi x s ≤
      ∫ x in (u_lo * s)..(u_hi * s), Real.exp (2 * s) / (x * (s - x)) := by
    rw [intervalIntegral.integral_of_le (by linarith : 47 / 100 * L ≤ 1 / 2 * L),
      intervalIntegral.integral_of_le hlos_his]
    set Ix := Set.Ioc (47 / 100 * L) (1 / 2 * L)
    have hset_eq : (∫ x in Ix, rectKernel u_lo u_hi x s) =
        ∫ x in Ix ∩ Set.Icc (u_lo * s) (u_hi * s), Real.exp (2 * s) / (x * (s - x)) := by
      rw [← MeasureTheory.setIntegral_indicator measurableSet_Icc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [rectKernel, Set.indicator, Set.mem_Icc]
    rw [hset_eq]
    have hint_Icc : IntegrableOn (fun x => Real.exp (2 * s) / (x * (s - x)))
        (Set.Icc (u_lo * s) (u_hi * s)) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      refine ContinuousOn.div continuousOn_const
        (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn ?_
      intro x hx
      have hx0 : 0 < x := by nlinarith only [hx.1, hlo_ge, hs0]
      have hsx0 : 0 < s - x := by nlinarith only [hx.2, hhi_le, hs0]
      exact (mul_pos hx0 hsx0).ne'
    have hsub_ae : (Ix ∩ Set.Icc (u_lo * s) (u_hi * s) : Set ℝ) ≤ᵐ[volume]
        Set.Icc (u_lo * s) (u_hi * s) := Filter.Eventually.of_forall fun _ hx => hx.2
    have hmono := MeasureTheory.setIntegral_mono_set hint_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
        have hx0 : 0 < x := by nlinarith only [hx.1, hlo_ge, hs0]
        have hsx0 : 0 < s - x := by nlinarith only [hx.2, hhi_le, hs0]
        exact div_nonneg (Real.exp_pos _).le (mul_pos hx0 hsx0).le)
      hsub_ae
    exact hmono.trans_eq MeasureTheory.integral_Icc_eq_integral_Ioc
  have hstep2 : ∫ x in (u_lo * s)..(u_hi * s), Real.exp (2 * s) / (x * (s - x)) =
      (Real.exp (2 * s) / s) * ∫ u in u_lo..u_hi, 1 / (u * (1 - u)) := by
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun x => Real.exp (2 * s) / (x * (s - x))) (a := u_lo) (b := u_hi) hs0.ne'
    have hcongr : ∫ u in u_lo..u_hi, Real.exp (2 * s) / ((u * s) * (s - u * s)) =
        (Real.exp (2 * s) / s ^ 2) * ∫ u in u_lo..u_hi, 1 / (u * (1 - u)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      field_simp [hs0.ne']
    rw [hcongr, smul_eq_mul] at hcomp
    have hmul := congrArg (s * ·) hcomp
    rw [← mul_assoc s s⁻¹, mul_inv_cancel₀ hs0.ne', one_mul] at hmul
    rw [← hmul]
    field_simp [hs0.ne']
  exact hstep1.trans_eq hstep2

/-- Single-block upper bound in terms of `rectKernel`. -/
private lemma continuous_integral_block_le
    {a L h b Δ xk xk1 : ℝ}
    (ha : 228 ≤ a) (haL : a ≤ L) (hh : 0 < h)
    (hbpos : 0 < b) (hb1 : b ≤ 1)
    (hΔpos : 0 < Δ) (hΔ : Δ ≤ h)
    (hxk_lo : 47 / 100 * L ≤ xk) (hxk1_eq : xk1 = xk + Δ) (hxk1_hi : xk1 ≤ 1 / 2 * L) :
    let u_lo := b / (1 + b) - h / ((1 + b) * (94 / 100 * a))
    let u_hi := 1 / 2 + h / (2 * (94 / 100 * a))
    let Rk := Real.exp xk
    let Yk := Real.exp xk1
    let Uk := min (Real.exp L / Rk) (Yk ^ (1 / b))
    (Yk / Real.exp L) *
      (∫ r in Rk..Yk, 1 / Real.log r) *
      (∫ q in Rk..Uk, q / Real.log q) ≤
    (Real.exp h / Real.exp L) *
      ∫ x in xk..xk1, ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s := by
  dsimp only
  set u_lo := b / (1 + b) - h / ((1 + b) * (94 / 100 * a)) with hu_lo_def
  set u_hi := 1 / 2 + h / (2 * (94 / 100 * a)) with hu_hi_def
  set Rk := Real.exp xk
  set Yk := Real.exp xk1
  set Uk := min (Real.exp L / Rk) (Yk ^ (1 / b))
  have hL : 0 < L := by linarith
  have hR_pos : 0 < Rk := Real.exp_pos _
  have hY_pos : 0 < Yk := Real.exp_pos _
  have hU_pos : 0 < Uk := lt_min (div_pos (Real.exp_pos _) hR_pos) (Real.rpow_pos_of_pos hY_pos _)
  have hlogU_eq : Real.log Uk = min (L - xk) (xk1 / b) := by
    have h1 : Real.log (Real.exp L / Rk) = L - xk := by
      rw [Real.log_div (Real.exp_pos _).ne' hR_pos.ne', Real.log_exp, Real.log_exp]
    have h2 : Real.log (Yk ^ (1 / b)) = xk1 / b := by
      rw [Real.log_rpow hY_pos, Real.log_exp]; ring
    rw [← h1, ← h2]
    rcases le_total (Real.exp L / Rk) (Yk ^ (1 / b)) with hle | hle
    · simp only [Uk]
      rw [min_eq_left hle, min_eq_left (Real.log_le_log (div_pos (Real.exp_pos _) hR_pos) hle)]
    · simp only [Uk]
      rw [min_eq_right hle, min_eq_right (Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hle)]
  have hxk_le_logU : xk ≤ Real.log Uk := by
    rw [hlogU_eq]
    refine le_min (by linarith) ?_
    rw [le_div_iff₀ hbpos]
    nlinarith only [hxk_lo, hxk1_eq, hΔpos, hb1, hL]
  have hRY : Rk ≤ Yk := Real.exp_le_exp.mpr (by linarith)
  have h1a : Yk * (∫ r in Rk..Yk, 1 / Real.log r) ≤
      Real.exp h * ∫ r in Rk..Yk, r / Real.log r := by
    have hR_gt1 : 1 < Rk := Real.one_lt_exp_iff.mpr (by linarith)
    have hint1 : IntervalIntegrable (fun r => 1 / Real.log r) volume Rk Yk := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hRY]
      exact continuousOn_const.div
        (Real.continuousOn_log.mono fun r hr => (lt_trans zero_lt_one (lt_of_lt_of_le hR_gt1 hr.1)).ne')
        (fun r hr => (Real.log_pos (lt_of_lt_of_le hR_gt1 hr.1)).ne')
    have hint2 : IntervalIntegrable (fun r => r / Real.log r) volume Rk Yk := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hRY]
      exact continuousOn_id.div
        (Real.continuousOn_log.mono fun r hr => (lt_trans zero_lt_one (lt_of_lt_of_le hR_gt1 hr.1)).ne')
        (fun r hr => (Real.log_pos (lt_of_lt_of_le hR_gt1 hr.1)).ne')
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hRY (hint1.const_mul _) (hint2.const_mul _) ?_
    intro r hr
    have hlp : 0 < Real.log r := Real.log_pos (lt_of_lt_of_le hR_gt1 hr.1)
    have hYr : Yk ≤ Real.exp h * r := by
      calc Yk = Real.exp Δ * Rk := by
            simp only [Rk, Yk, ← Real.exp_add]; congr 1; linarith
        _ ≤ Real.exp h * r := mul_le_mul (Real.exp_le_exp.mpr hΔ) hr.1 hR_pos.le (Real.exp_pos _).le
    calc Yk * (1 / Real.log r) = Yk / Real.log r := by ring
      _ ≤ (Real.exp h * r) / Real.log r := div_le_div_of_nonneg_right hYr hlp.le
      _ = Real.exp h * (r / Real.log r) := by ring
  have hsub_r : ∫ r in Rk..Yk, r / Real.log r = ∫ x in xk..xk1, Real.exp (2 * x) / x :=
    integral_div_log_exp (by linarith) (by linarith)
  have hsub_q : ∫ q in Rk..Uk, q / Real.log q = ∫ y in xk..Real.log Uk, Real.exp (2 * y) / y := by
    have := integral_div_log_exp (u := xk) (v := Real.log Uk) (by linarith) hxk_le_logU
    simpa [Rk, Real.exp_log hU_pos] using this
  have hq_nonneg : 0 ≤ ∫ q in Rk..Uk, q / Real.log q := by
    rw [hsub_q]
    exact intervalIntegral.integral_nonneg hxk_le_logU fun y hy =>
      div_nonneg (Real.exp_pos _).le (by linarith [hy.1])
  have hprod_le : (∫ x in xk..xk1, Real.exp (2 * x) / x) *
      (∫ y in xk..Real.log Uk, Real.exp (2 * y) / y) ≤
      ∫ x in xk..xk1, ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s := by
    rw [← intervalIntegral.integral_mul_const]
    have hint_L : IntervalIntegrable
        (fun x => (Real.exp (2 * x) / x) * ∫ y in xk..Real.log Uk, Real.exp (2 * y) / y)
        volume xk xk1 := by
      refine IntervalIntegrable.mul_const ?_ _
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_id (fun x hx => (by linarith [hx.1] : (0 : ℝ) < x).ne')
    have hint_R : IntervalIntegrable
        (fun x => ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s) volume xk xk1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hsub_Ix : Set.Ioc xk xk1 ⊆ Set.Ioc (47 / 100 * L) (1 / 2 * L) := fun x hx =>
        ⟨lt_of_le_of_lt hxk_lo hx.1, le_trans hx.2 hxk1_hi⟩
      have hprod_int := (rectKernel_integrable_prod (u_lo := u_lo) (u_hi := u_hi) (h := h) hL).integral_prod_left
      have heq_fn : (fun x => ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s) =
          (fun x => ∫ s, rectKernel u_lo u_hi x s ∂(volume.restrict (Set.Ioc (94 / 100 * L) (L + h)))) := by
        ext x; exact intervalIntegral.integral_of_le (by linarith)
      rw [heq_fn]
      exact MeasureTheory.IntegrableOn.mono_set hprod_int hsub_Ix
    refine intervalIntegral.integral_mono_on (by linarith) hint_L hint_R ?_
    intro x hx
    rw [← intervalIntegral.integral_const_mul]
    have hrewrite : (∫ y in xk..Real.log Uk, (Real.exp (2 * x) / x) * (Real.exp (2 * y) / y)) =
        ∫ s in (x + xk)..(x + Real.log Uk), Real.exp (2 * s) / (x * (s - x)) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun s => Real.exp (2 * s) / (x * (s - x))) x (a := xk) (b := Real.log Uk)
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have h1 : Real.exp (2 * (x + y)) = Real.exp (2 * x) * Real.exp (2 * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]; ring
    rw [hrewrite]
    have hs_lo : 94 / 100 * L ≤ x + xk := by linarith [hx.1]
    have hs_le : x + xk ≤ x + Real.log Uk := by linarith
    have hs_hi : x + Real.log Uk ≤ L + h := by
      have hlog_le : Real.log Uk ≤ L - xk := by rw [hlogU_eq]; exact min_le_left _ _
      linarith [hx.2]
    have hcongr_K : ∫ s in (x + xk)..(x + Real.log Uk), Real.exp (2 * s) / (x * (s - x)) =
        ∫ s in (x + xk)..(x + Real.log Uk), rectKernel u_lo u_hi x s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hs_le] at hs
      have hs_ge_94a : 94 / 100 * a ≤ s := by linarith [hs.1]
      have hx_le_hi : x ≤ u_hi * s := by
        have h1 : 2 * x ≤ s + h := by linarith [hs.1, hx.2, hxk1_eq, hΔ]
        have h2 : h / 2 ≤ h / (2 * (94 / 100 * a)) * s := by
          have h3 : 1 ≤ s / (94 / 100 * a) := (one_le_div (by positivity)).mpr hs_ge_94a
          have h4 : h / (2 * (94 / 100 * a)) * s = (h / 2) * (s / (94 / 100 * a)) := by
            have ha0 : (94 / 100 * a : ℝ) ≠ 0 := by positivity
            field_simp [ha0]
          rw [h4]
          nlinarith only [h3, hh]
        rw [hu_hi_def]; linarith
      have hlo_le_x : u_lo * s ≤ x := by
        have hlog_le : Real.log Uk ≤ xk1 / b := by rw [hlogU_eq]; exact min_le_right _ _
        have h1 : s - x ≤ (x + h) / b := by
          have : xk1 ≤ x + h := by linarith [hx.1, hxk1_eq, hΔ]
          exact le_trans (by linarith [hs.2]) (div_le_div_of_nonneg_right this hbpos.le)
        have h2 : b * (s - x) ≤ x + h := by
          have := (le_div_iff₀ hbpos).mp h1; linarith
        have h4 : b / (1 + b) * s - h / (1 + b) ≤ x := by
          rw [show b / (1 + b) * s - h / (1 + b) = (b * s - h) / (1 + b) by ring]
          rw [div_le_iff₀ (by linarith)]; linarith
        have h5 : h / (1 + b) ≤ h / ((1 + b) * (94 / 100 * a)) * s := by
          have h6 : 1 ≤ s / (94 / 100 * a) := (one_le_div (by positivity)).mpr hs_ge_94a
          have h7 : h / ((1 + b) * (94 / 100 * a)) * s = (h / (1 + b)) * (s / (94 / 100 * a)) := by
            have h1b : (1 + b : ℝ) ≠ 0 := by linarith
            have ha0 : (94 / 100 * a : ℝ) ≠ 0 := by positivity
            field_simp [h1b, ha0]
          rw [h7]
          have h8 : 0 ≤ h / (1 + b) := by positivity
          nlinarith only [h6, h8]
        rw [hu_lo_def]; linarith
      simp only [rectKernel, hlo_le_x, hx_le_hi, and_self, ↓reduceIte]
    rw [hcongr_K]
    have hKint := rectKernel_intervalIntegrable_s (u_lo := u_lo) (u_hi := u_hi)
      hL hh (le_trans hxk_lo hx.1) (le_trans hx.2 hxk1_hi)
    have hsub1 : Set.uIcc (94 / 100 * L) (x + xk) ⊆ Set.uIcc (94 / 100 * L) (L + h) :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hs_lo, by linarith⟩)
    have hsub2 : Set.uIcc (x + xk) (L + h) ⊆ Set.uIcc (94 / 100 * L) (L + h) :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hs_lo, by linarith⟩)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)
    have hsub3 : Set.uIcc (x + xk) (x + Real.log Uk) ⊆ Set.uIcc (94 / 100 * L) (L + h) :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hs_lo, by linarith⟩)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hs_hi⟩)
    have hsub4 : Set.uIcc (x + Real.log Uk) (L + h) ⊆ Set.uIcc (94 / 100 * L) (L + h) :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hs_hi⟩)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hKint.mono_set hsub1) (hKint.mono_set hsub2)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hKint.mono_set hsub3) (hKint.mono_set hsub4)
    have hnn1 : 0 ≤ ∫ s in (94 / 100 * L)..(x + xk), rectKernel u_lo u_hi x s :=
      intervalIntegral.integral_nonneg hs_lo fun s hs =>
        rectKernel_nonneg hL (le_trans hxk_lo hx.1) (le_trans hx.2 hxk1_hi) hs.1
    have hnn2 : 0 ≤ ∫ s in (x + Real.log Uk)..(L + h), rectKernel u_lo u_hi x s :=
      intervalIntegral.integral_nonneg hs_hi fun s hs =>
        rectKernel_nonneg hL (le_trans hxk_lo hx.1) (le_trans hx.2 hxk1_hi) (by linarith [hs.1])
    linarith
  calc (Yk / Real.exp L) * (∫ r in Rk..Yk, 1 / Real.log r) * (∫ q in Rk..Uk, q / Real.log q)
      = (1 / Real.exp L) * (Yk * ∫ r in Rk..Yk, 1 / Real.log r) * (∫ q in Rk..Uk, q / Real.log q) := by ring
    _ ≤ (1 / Real.exp L) * (Real.exp h * ∫ r in Rk..Yk, r / Real.log r) *
          (∫ q in Rk..Uk, q / Real.log q) := by
        apply mul_le_mul_of_nonneg_right _ hq_nonneg
        exact mul_le_mul_of_nonneg_left h1a (by positivity)
    _ = (Real.exp h / Real.exp L) *
          ((∫ x in xk..xk1, Real.exp (2 * x) / x) * (∫ y in xk..Real.log Uk, Real.exp (2 * y) / y)) := by
        rw [hsub_r, hsub_q]; ring
    _ ≤ (Real.exp h / Real.exp L) *
          ∫ x in xk..xk1, ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

/-! ### Main summed continuous integral bound -/

/-- The summed continuous integral over the `M` rectangles on `[0.47 L, L/2]`. -/
theorem continuous_integral_sum_le
    {a L h b : ℝ} {M : ℕ}
    (ha : 228 ≤ a) (haL : a ≤ L) (hh : 0 < h) (hh_le : h ≤ 1 / 10000)
    (hb : b = 2499 / 2500)
    (hM : 1 ≤ M) (hΔ : 3 / 100 * L / (M : ℝ) ≤ h) :
    let Δ := 3 / 100 * L / (M : ℝ)
    let R := fun k : ℕ => Real.exp (47 / 100 * L + (k : ℝ) * Δ)
    let Y := fun k : ℕ => Real.exp (47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ)
    let U := fun k : ℕ => min (Real.exp L / R k) ((Y k) ^ (1 / b))
    L * ∑ k ∈ Finset.range M,
        (Y k / Real.exp L) *
          (∫ r in R k..Y k, 1 / Real.log r) *
          (∫ q in R k..U k, q / Real.log q) ≤
      (Real.exp L / 2) * Real.exp (3 * h) * (1 + 1 / (188 / 100 * a)) *
        ((1 - b) / b + 6 * h / (94 / 100 * a)) := by
  dsimp only
  set Δ := 3 / 100 * L / (M : ℝ) with hΔdef
  set R := fun k : ℕ => Real.exp (47 / 100 * L + (k : ℝ) * Δ)
  set Y := fun k : ℕ => Real.exp (47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ)
  set U := fun k : ℕ => min (Real.exp L / R k) ((Y k) ^ (1 / b))
  have hL : 0 < L := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hΔpos : 0 < Δ := by rw [hΔdef]; positivity
  have hbpos : 0 < b := by rw [hb]; norm_num
  have hb1 : b ≤ 1 := by rw [hb]; norm_num
  set u_lo := b / (1 + b) - h / ((1 + b) * (94 / 100 * a)) with hu_lo_def
  set u_hi := 1 / 2 + h / (2 * (94 / 100 * a)) with hu_hi_def
  have hlo_ge : (49 / 100 : ℝ) ≤ u_lo := by
    rw [hu_lo_def, hb]
    have h1 : h / ((1 + 2499 / 2500) * (94 / 100 * a)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [ha, hh_le]
    linarith
  have hhi_le : u_hi ≤ 51 / 100 := by
    rw [hu_hi_def]
    have h1 : h / (2 * (94 / 100 * a)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [ha, hh_le]
    linarith
  have hK_int_prod := rectKernel_integrable_prod (u_lo := u_lo) (u_hi := u_hi) (h := h) hL
  -- Step 1 & 2: Sum blocks and merge adjacent `x`-intervals into `[0.47 L, 0.5 L]`
  have hsum_blocks : ∑ k ∈ Finset.range M,
        (Y k / Real.exp L) * (∫ r in R k..Y k, 1 / Real.log r) *
          (∫ q in R k..U k, q / Real.log q) ≤
      (Real.exp h / Real.exp L) *
        ∫ x in (47 / 100 * L)..(1 / 2 * L),
          ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s := by
    have hblock : ∀ k ∈ Finset.range M,
        (Y k / Real.exp L) * (∫ r in R k..Y k, 1 / Real.log r) *
          (∫ q in R k..U k, q / Real.log q) ≤
        (Real.exp h / Real.exp L) *
          ∫ x in (47 / 100 * L + (k : ℝ) * Δ)..(47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ),
            ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s := by
      intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      have hk1M : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
      have hmul : ((k + 1 : ℕ) : ℝ) * Δ ≤ 3 / 100 * L := by
        rw [hΔdef, mul_div_assoc', div_le_iff₀ hMpos]; nlinarith only [hk1M, hL]
      have hkΔ0 : 0 ≤ (k : ℝ) * Δ := by positivity
      exact continuous_integral_block_le ha haL hh hbpos hb1 hΔpos hΔ
        (by linarith) (by push_cast; ring) (by linarith)
    refine (sum_le_sum hblock).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    set F : ℝ → ℝ := fun x => ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s
    have hF_int : IntervalIntegrable F volume (47 / 100 * L) (1 / 2 * L) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have heq : F = (fun x => ∫ s, rectKernel u_lo u_hi x s ∂(volume.restrict (Set.Ioc (94 / 100 * L) (L + h)))) := by
        ext x; exact intervalIntegral.integral_of_le (by linarith)
      rw [heq]
      exact hK_int_prod.integral_prod_left
    have hmerge := intervalIntegral.sum_integral_adjacent_intervals
      (f := F) (a := fun k : ℕ => 47 / 100 * L + (k : ℝ) * Δ) (n := M)
      (fun k hk => by
        have hk1M : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
        have hkΔ0 : 0 ≤ (k : ℝ) * Δ := by positivity
        have hlo : 47 / 100 * L ≤ 47 / 100 * L + (k : ℝ) * Δ := by linarith
        have hstep : 47 / 100 * L + (k : ℝ) * Δ ≤ 47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ := by
          push_cast; linarith
        have hhi : 47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ ≤ 1 / 2 * L := by
          have hmul : ((k + 1 : ℕ) : ℝ) * Δ ≤ 3 / 100 * L := by
            rw [hΔdef, mul_div_assoc', div_le_iff₀ hMpos]; nlinarith only [hk1M, hL]
          linarith
        exact hF_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hlo, le_trans hstep hhi⟩)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_trans hlo hstep, hhi⟩)))
    have h0 : 47 / 100 * L + (0 : ℕ) * Δ = 47 / 100 * L := by simp
    have hM_end : 47 / 100 * L + (M : ℝ) * Δ = 1 / 2 * L := by
      rw [hΔdef]; field_simp [hMpos.ne']; ring
    rw [h0, hM_end] at hmerge
    exact le_of_eq hmerge
  -- Step 3: Swap `x` and `s` via Fubini
  have hfubini : (∫ x in (47 / 100 * L)..(1 / 2 * L),
        ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s) =
      ∫ s in (94 / 100 * L)..(L + h),
        ∫ x in (47 / 100 * L)..(1 / 2 * L), rectKernel u_lo u_hi x s := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : 94 / 100 * L ≤ L + h),
      intervalIntegral.integral_of_le (by linarith : 47 / 100 * L ≤ 1 / 2 * L)]
    exact MeasureTheory.integral_integral_swap hK_int_prod
  -- Step 4: Apply inner `x`-integral bound for each `s ∈ [0.94 L, L + h]`
  set Iang := ∫ u in u_lo..u_hi, 1 / (u * (1 - u))
  have hlo_hi : u_lo ≤ u_hi := by
    rw [hu_lo_def, hu_hi_def, hb]
    have h1 : 0 ≤ h / ((1 + 2499 / 2500 : ℝ) * (94 / 100 * a)) := by positivity
    have h2 : 0 ≤ h / (2 * (94 / 100 * a)) := by positivity
    linarith
  have hinner_le : (∫ s in (94 / 100 * L)..(L + h),
        ∫ x in (47 / 100 * L)..(1 / 2 * L), rectKernel u_lo u_hi x s) ≤
      (∫ s in (94 / 100 * L)..(L + h), Real.exp (2 * s) / s) * Iang := by
    rw [← intervalIntegral.integral_mul_const]
    have hint_L : IntervalIntegrable
        (fun s => ∫ x in (47 / 100 * L)..(1 / 2 * L), rectKernel u_lo u_hi x s)
        volume (94 / 100 * L) (L + h) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have heq : (fun s => ∫ x in (47 / 100 * L)..(1 / 2 * L), rectKernel u_lo u_hi x s) =
          (fun s => ∫ x, rectKernel u_lo u_hi x s ∂(volume.restrict (Set.Ioc (47 / 100 * L) (1 / 2 * L)))) := by
        ext s; exact intervalIntegral.integral_of_le (by linarith)
      rw [heq]
      exact hK_int_prod.integral_prod_right
    have hint_R : IntervalIntegrable (fun s => (Real.exp (2 * s) / s) * Iang)
        volume (94 / 100 * L) (L + h) := by
      refine IntervalIntegrable.mul_const ?_ _
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_id (fun s hs => (by linarith [hs.1] : (0 : ℝ) < s).ne')
    refine intervalIntegral.integral_mono_on (by linarith) hint_L hint_R ?_
    intro s hs
    exact rectKernel_inner_x_le hL hlo_ge hlo_hi hhi_le (by linarith [hs.1])
  -- Step 5: Combine with `angular_integral_le` and `radial_integral_le`
  have hang := angular_integral_le ha hh hh_le hb
  have hrad := radial_integral_le (by linarith : 0 < a) haL hh
  have hrad_eq : L / Real.exp L * (∫ s in (94 / 100 * L)..(L + h), Real.exp (2 * s) / s) =
      Real.exp L * ∫ s in (94 / 100 * L)..(L + h), (L / s) * Real.exp (2 * (s - L)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have he : Real.exp (2 * s) = Real.exp L * Real.exp L * Real.exp (2 * (s - L)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [he]
    have hne : Real.exp L ≠ 0 := (Real.exp_pos L).ne'
    field_simp [hne]
  have hang_nonneg : 0 ≤ Iang := by
    refine intervalIntegral.integral_nonneg hlo_hi fun u hu => ?_
    exact div_nonneg zero_le_one (mul_pos (by linarith [hu.1]) (by linarith [hu.2])).le
  calc L * ∑ k ∈ Finset.range M,
        (Y k / Real.exp L) * (∫ r in R k..Y k, 1 / Real.log r) * (∫ q in R k..U k, q / Real.log q)
      ≤ L * ((Real.exp h / Real.exp L) *
          ∫ x in (47 / 100 * L)..(1 / 2 * L),
            ∫ s in (94 / 100 * L)..(L + h), rectKernel u_lo u_hi x s) :=
        mul_le_mul_of_nonneg_left hsum_blocks hL.le
    _ = Real.exp h * (L / Real.exp L *
          ∫ s in (94 / 100 * L)..(L + h),
            ∫ x in (47 / 100 * L)..(1 / 2 * L), rectKernel u_lo u_hi x s) := by
        rw [hfubini]; ring
    _ ≤ Real.exp h * (L / Real.exp L *
          ((∫ s in (94 / 100 * L)..(L + h), Real.exp (2 * s) / s) * Iang)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = Real.exp h * (Real.exp L *
          (∫ s in (94 / 100 * L)..(L + h), (L / s) * Real.exp (2 * (s - L)))) * Iang := by
        rw [← mul_assoc (L / Real.exp L), hrad_eq]; ring
    _ ≤ Real.exp h * (Real.exp L * ((1 / 2) * Real.exp (2 * h) * (1 + 1 / (188 / 100 * a)))) *
          ((1 - b) / b + 6 * h / (94 / 100 * a)) := by
        have h1 : Real.exp h * (Real.exp L *
            (∫ s in (94 / 100 * L)..(L + h), (L / s) * Real.exp (2 * (s - L)))) ≤
            Real.exp h * (Real.exp L * ((1 / 2) * Real.exp (2 * h) * (1 + 1 / (188 / 100 * a)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad (Real.exp_pos _).le)
            (Real.exp_pos _).le
        exact mul_le_mul h1 hang hang_nonneg (by positivity)
    _ = (Real.exp L / 2) * Real.exp (3 * h) * (1 + 1 / (188 / 100 * a)) *
          ((1 - b) / b + 6 * h / (94 / 100 * a)) := by
        have he3 : Real.exp h * Real.exp (2 * h) = Real.exp (3 * h) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp h * (Real.exp L * ((1 / 2) * Real.exp (2 * h) * (1 + 1 / (188 / 100 * a)))) *
              ((1 - b) / b + 6 * h / (94 / 100 * a))
            = (Real.exp L / 2) * (Real.exp h * Real.exp (2 * h)) * (1 + 1 / (188 / 100 * a)) *
                ((1 - b) / b + 6 * h / (94 / 100 * a)) := by ring
          _ = _ := by rw [he3]

end GoldbachBelowTwo.AllEvenExcl
