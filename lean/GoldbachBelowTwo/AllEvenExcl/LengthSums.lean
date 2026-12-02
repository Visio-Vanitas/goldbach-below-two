import GoldbachBelowTwo.AllEvenExcl.HalfLine
import GoldbachBelowTwo.AllEvenExcl.Bridge
import GoldbachBelowTwo.Distribution.WP57.TruncationStatements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Length-sum bounds `lenSum` and `lenSumW` from `DusartThetaPremise` (paper §4.1–§4.2)

Proves the two length-sum fields of `HalfLineExclPremises` (`D = .501`, `L ≥ 4600`) and
`BridgeExclPremises` (`D = .2501`, `980 ≤ L ≤ 4600`) from the single existing A-class
premise `GoldbachBelowTwo.Distribution.WP57.DusartThetaPremise`, following the exact
`u`-integral and Abel partial-summation proof in `paper/global-details.tex` (§4.1,
"The lengths and the weights on the individual intervals"):

1. For each prime `r ≤ √N`, `min(r^{1/b}, N/r)^m - r^m = ∫_b^1 1_{r ≤ N^{u/(1+u)}} (m log r / u²) r^{m/u} du`
   (`m = 1` for constant weight `lenSum`, `m = 2` for linear weight `lenSumW`).
2. Swapping the finite prime sum with the 1D `u`-integral yields inner sums
   `∑_{p ≤ X} p^α log p` with `X = N^{u/(1+u)}` and `α = 1/u` (constant weight) or
   `α = 1 + 2/u` (linear weight).
3. Exact Abel summation `∑_{p ≤ X} p^α log p = θ(X) X^α - α ∫_1^X θ(t) t^{α-1} dt`
   combined with `θ(t) ≥ 0` on `[1, X/1000]` and `|θ(t) - t| ≤ 10⁻⁵ t` on `[X/1000, X]`
   (from `DusartThetaPremise`, since `log(X/1000) ≥ 479`) bounds the inner sum by
   `D · N` (with `D = .501` and `D = .2501` respectively).
4. Integrating `1 / u²` over `[b, 1]` yields `(1 - b) / b`.
-/

open Real Finset MeasureTheory

namespace GoldbachBelowTwo.AllEvenExcl

open GoldbachBelowTwo.Distribution.WP57

/-! ## Step-function interval integral helper -/

private lemma intervalIntegrable_ite_ge_and_integral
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
  have hInt1 : IntervalIntegrable f volume a c := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a c := intervalIntegrable_const
    exact h0.congr_ae hf_ae'.symm
  have hEq1 : ∫ t in a..c, f t = 0 := by
    rw [intervalIntegral.integral_congr_ae hf_ae, intervalIntegral.integral_zero]
  have hf_eq2 : ∀ t ∈ Set.uIcc c d, f t = g t := by
    intro t ht
    rw [Set.uIcc_of_le hcd] at ht
    simp [f, ht.1]
  have hInt2 : IntervalIntegrable f volume c d := by
    refine (hg.intervalIntegrable_of_Icc hcd).congr fun t ht => ?_
    exact (hf_eq2 t (Set.uIoc_subset_uIcc ht)).symm
  have hEq2 : ∫ t in c..d, f t = ∫ t in c..d, g t :=
    intervalIntegral.integral_congr hf_eq2
  refine ⟨hInt1.trans hInt2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hEq1, zero_add, hEq2]

private lemma intervalIntegrable_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have hfun : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
    ext t; simp [Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_sum s hfs
    have h1 : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1, intervalIntegral.integral_add hfi hsum, ih hfs, Finset.sum_insert hi]

/-! ## `thetaCheb` helpers and Abel summation -/

private lemma thetaCheb_nonneg (x : ℝ) : 0 ≤ thetaCheb x := by
  unfold thetaCheb
  refine Finset.sum_nonneg fun p hp => ?_
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  exact Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)

private lemma primesLE_eq_filter_range (n : ℕ) :
    Nat.primesLE n = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private lemma sum_primesLE_log_eq_thetaCheb (X : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p = thetaCheb X := by
  rw [primesLE_eq_filter_range]; rfl

private lemma sum_primesLE_ite_le_log {X t : ℝ} (ht0 : 0 ≤ t) (htX : t ≤ X) :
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

private lemma abel_sum_rpow_log {α X : ℝ} (hX : 1 ≤ X) :
    IntervalIntegrable (fun t => thetaCheb t * (α * t ^ (α - 1))) volume 1 X ∧
      thetaCheb X * X ^ α - ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) ^ α * Real.log p =
        ∫ t in (1 : ℝ)..X, thetaCheb t * (α * t ^ (α - 1)) := by
  have hX0 : 0 ≤ X := by linarith
  let k : ℕ → ℝ → ℝ := fun p t =>
    if (p : ℝ) ≤ t then Real.log p * (α * t ^ (α - 1)) else 0
  have hpiece : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
      IntervalIntegrable (k p) volume 1 X ∧
        ∫ t in (1 : ℝ)..X, k p t = Real.log p * (X ^ α - (p : ℝ) ^ α) := by
    intro p hp
    have hp_mem := Nat.mem_primesLE.mp hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_mem.2.one_lt.le
    have hpX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX0).mp hp_mem.1
    have hcont : ContinuousOn (fun t : ℝ => Real.log p * (α * t ^ (α - 1))) (Set.Icc (p : ℝ) X) := by
      refine continuousOn_const.mul (continuousOn_const.mul ?_)
      exact continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [ht.1])
    obtain ⟨hInt, hEq⟩ := intervalIntegrable_ite_ge_and_integral hp1 hpX hcont
    refine ⟨hInt, ?_⟩
    rw [hEq]
    have hderiv : ∀ t ∈ Set.uIcc (p : ℝ) X,
        HasDerivAt (fun x : ℝ => Real.log p * x ^ α) (Real.log p * (α * t ^ (α - 1))) t := by
      intro t ht
      rw [Set.uIcc_of_le hpX] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).const_mul (Real.log p)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hpX)]
    ring
  have hIntSum : IntervalIntegrable (fun t => ∑ p ∈ Nat.primesLE ⌊X⌋₊, k p t) volume 1 X :=
    intervalIntegrable_sum _ fun p hp => (hpiece p hp).1
  have hEqSum : ∀ t ∈ Set.uIcc (1 : ℝ) X,
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, k p t = thetaCheb t * (α * t ^ (α - 1)) := by
    intro t ht
    rw [Set.uIcc_of_le hX] at ht
    have h1 : ∑ p ∈ Nat.primesLE ⌊X⌋₊, k p t =
        (∑ p ∈ Nat.primesLE ⌊X⌋₊, (if (p : ℝ) ≤ t then Real.log p else 0)) * (α * t ^ (α - 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [k]
      split_ifs <;> ring
    rw [h1, sum_primesLE_ite_le_log (by linarith [ht.1]) ht.2]
  have hIntTheta : IntervalIntegrable (fun t => thetaCheb t * (α * t ^ (α - 1))) volume 1 X :=
    hIntSum.congr fun t ht => hEqSum t (Set.uIoc_subset_uIcc ht)
  refine ⟨hIntTheta, ?_⟩
  rw [← intervalIntegral.integral_congr hEqSum,
    intervalIntegral_sum _ fun p hp => (hpiece p hp).1]
  have hsum : ∑ p ∈ Nat.primesLE ⌊X⌋₊, ∫ t in (1 : ℝ)..X, k p t =
      ∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log p * X ^ α - (p : ℝ) ^ α * Real.log p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hpiece p hp).2]
    ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_primesLE_log_eq_thetaCheb]

private lemma sum_rpow_log_le {α X Y ε : ℝ} (hα : 1 ≤ α) (hY1 : 1 ≤ Y) (hYX : Y ≤ X)
    (hX_hi : thetaCheb X ≤ (1 + ε) * X)
    (h_lo : ∀ t ∈ Set.Icc Y X, (1 - ε) * t ≤ thetaCheb t) :
    ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) ^ α * Real.log p ≤
      X ^ (α + 1) * (1 + ε - α / (α + 1) * (1 - ε) * (1 - (Y / X) ^ (α + 1))) := by
  have hX1 : 1 ≤ X := hY1.trans hYX
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨hInt, hEq⟩ := abel_sum_rpow_log (α := α) hX1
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
    exact mul_nonneg (thetaCheb_nonneg t) (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [ht.1]) _))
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
    have hle := h_lo t ht
    have hfac : 0 ≤ α * t ^ (α - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
    calc (1 - ε) * α * t ^ α
        = ((1 - ε) * t) * (α * t ^ (α - 1)) := by rw [← hpow]; ring
      _ ≤ thetaCheb t * (α * t ^ (α - 1)) := mul_le_mul_of_nonneg_right hle hfac
  have hXpow : X * X ^ α = X ^ (α + 1) := by
    calc X * X ^ α = X ^ (1 : ℝ) * X ^ α := by rw [Real.rpow_one]
      _ = X ^ (1 + α) := (Real.rpow_add hX0 1 α).symm
      _ = X ^ (α + 1) := by congr 1; ring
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

/-! ## Numeric bounds from `DusartThetaPremise` for `log N ≥ 980` -/

private lemma dusart_bounds_on_X {N : ℕ} {u : ℝ}
    (hD : DusartThetaPremise) (hL : (980 : ℝ) ≤ Real.log N)
    (hu1 : bAll ≤ u) :
    let X : ℝ := (N : ℝ) ^ (u / (1 + u))
    1 ≤ X / 1000 ∧ X / 1000 ≤ X ∧
      thetaCheb X ≤ (1 + 1 / 100000) * X ∧
      ∀ t ∈ Set.Icc (X / 1000) X, (1 - 1 / 100000) * t ≤ thetaCheb t := by
  intro X
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact_mod_cast hpos
  have hb : bAll = 2499 / 2500 := rfl
  have hu0 : 0 < u := lt_of_lt_of_le bAll_pos hu1
  have hXpos : 0 < X := Real.rpow_pos_of_pos hN0 _
  have hratio : (2499 / 4999 : ℝ) ≤ u / (1 + u) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    rw [hb] at hu1
    linarith
  have hlogX : (489 : ℝ) ≤ Real.log X := by
    have h1 : Real.log X = (u / (1 + u)) * Real.log N := by
      simp only [X, Real.log_rpow hN0]
    rw [h1]
    have h2 : (2499 / 4999 : ℝ) * 980 ≤ (u / (1 + u)) * Real.log N :=
      mul_le_mul hratio hL (by norm_num) (by positivity)
    linarith
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp10 : (1000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2le 10
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢
    linarith
  have hlog1000 : Real.log 1000 ≤ 10 := by
    have h1 := Real.log_le_log (by norm_num) hexp10
    rwa [Real.log_exp] at h1
  have hlogY : (479 : ℝ) ≤ Real.log (X / 1000) := by
    rw [Real.log_div hXpos.ne' (by norm_num)]
    linarith
  have hY_ge_dusart : (3594641 : ℝ) ≤ X / 1000 := by
    have h1 : (2 : ℝ) ^ 22 ≤ (Real.exp 1) ^ 22 := pow_le_pow_left₀ (by norm_num) h2le 22
    rw [← Real.exp_nat_mul] at h1
    have h2 : (3594641 : ℝ) ≤ Real.exp 22 := by
      norm_num at h1 ⊢
      linarith
    have h3 : Real.exp 22 ≤ Real.exp (Real.log (X / 1000)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_log (by positivity)] at h3
    linarith
  have hrel : ∀ t : ℝ, X / 1000 ≤ t → |thetaCheb t - t| ≤ (1 / 100000) * t := by
    intro t ht
    have ht_ge : (3594641 : ℝ) ≤ t := hY_ge_dusart.trans ht
    have ht_pos : 0 < t := by linarith
    have hlogt : (400 : ℝ) ≤ Real.log t := by
      have := Real.log_le_log (by positivity) ht
      linarith
    have hd := hD t ht_ge
    have hsq : (160000 : ℝ) ≤ Real.log t ^ 2 := by nlinarith only [hlogt]
    have hstep : (2 / 10 : ℝ) * t / Real.log t ^ 2 ≤ (2 / 10 : ℝ) * t / 160000 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq
    have hnum : (2 / 10 : ℝ) * t / 160000 ≤ (1 / 100000) * t := by linarith
    exact hd.trans (hstep.trans hnum)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have h := (abs_le.mp (hrel X (by linarith))).2
    linarith
  · intro t ht
    have h := (abs_le.mp (hrel t ht.1)).1
    linarith

/-! ## Exact `u`-integral identity for a single prime `r ≤ √N` -/

private lemma rpow_sub_eq_u_integral {b : ℝ} {N r : ℕ} (m : ℝ)
    (hb0 : 0 < b) (hb1 : b < 1) (hm : 0 < m)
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
  -- Equivalence `(r : ℝ) ≤ X u ↔ u0 ≤ u` for `u ∈ [b, 1]`
  have hiff : ∀ u ∈ Set.uIcc b 1, ((r : ℝ) ≤ X u ↔ u0 ≤ u) := by
    intro u hu
    rw [Set.uIcc_of_le hb1.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hb0 hu.1
    have hX_pos : 0 < X u := Real.rpow_pos_of_pos hN0 _
    have h1 : (r : ℝ) ≤ X u ↔ Real.log r ≤ Real.log (X u) :=
      (Real.log_le_log_iff hr0 hX_pos).symm
    have h2 : Real.log (X u) = u / (1 + u) * Real.log N := by
      simp only [X, Real.log_rpow hN0]
    rw [h1, h2]
    have h3 : Real.log r ≤ u / (1 + u) * Real.log N ↔ uStar ≤ u := by
      have h1u : (0 : ℝ) < 1 + u := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h1u]
      constructor
      · intro h
        rw [div_le_iff₀ hdenom]
        linarith
      · intro h
        rw [div_le_iff₀ hdenom] at h
        linarith
    rw [h3]
    simp only [u0, max_le_iff, hu.1, true_and]
  -- Apply step-function integral lemma on `[b, 1]` split at `u0`
  let g : ℝ → ℝ := fun u => (m * Real.log r / u ^ 2) * (r : ℝ) ^ (m / u)
  let f' : ℝ → ℝ := fun u => if u0 ≤ u then g u else 0
  have hcont : ContinuousOn g (Set.Icc u0 1) := by
    refine (continuousOn_const.div (continuousOn_id.pow 2) fun u hu => ?_).mul ?_
    · exact pow_ne_zero 2 (lt_of_lt_of_le hu0_pos hu.1).ne'
    · exact continuousOn_const.rpow (continuousOn_const.div continuousOn_id fun u hu =>
        (lt_of_lt_of_le hu0_pos hu.1).ne') (fun _ _ => Or.inl hr0.ne')
  obtain ⟨hInt', hEq'⟩ := intervalIntegrable_ite_ge_and_integral hbu0 hu01 hcont
  have hfeq : ∀ u ∈ Set.uIcc b 1, f u = f' u := by
    intro u hu
    simp only [f, f', g, hiff u hu]
  have hInt : IntervalIntegrable f volume b 1 :=
    hInt'.congr fun u hu => (hfeq u (Set.uIoc_subset_uIcc hu)).symm
  have hEq : ∫ u in b..1, f u = ∫ u in u0..1, g u := by
    rw [intervalIntegral.integral_congr hfeq, hEq']
  -- Evaluate `∫ u in u0..1, g u = r^{m/u0} - r^m` by FTC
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
  -- Show `r^{1/u0} = min(r^{1/b}, N/r)` and raise to power `m`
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

/-! ## Integral of `1 / u²` over `[b, 1]` -/

private lemma integral_inv_sq {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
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

/-! ## Main length-sum bounds -/

private lemma primesLE_sqrt_filter_le_X {N : ℕ} {u : ℝ} (hN : 0 < N)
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

/-- Constant-weight length sum `lenSum bAll N ≤ 0.501 (1 - bAll) / bAll · N` for `log N ≥ 4600`,
derived from `DusartThetaPremise`. -/
theorem lenSum_le_of_dusart (hD : DusartThetaPremise) :
    ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
      lenSum bAll N ≤ 501 / 1000 * (1 - bAll) / bAll * N := by
  intro N _hNe hL4600
  have hL : (980 : ℝ) ≤ Real.log N := by linarith
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact_mod_cast hpos
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hb0 : 0 < bAll := bAll_pos
  have hb1 : bAll < 1 := by unfold bAll; norm_num
  let X : ℝ → ℝ := fun u => (N : ℝ) ^ (u / (1 + u))
  let F : ℕ → ℝ → ℝ := fun r u =>
    if (r : ℝ) ≤ X u then (1 * Real.log r / u ^ 2) * (r : ℝ) ^ (1 / u) else 0
  have hterm : ∀ r ∈ Nat.primesLE (Nat.sqrt N),
      IntervalIntegrable (F r) volume bAll 1 ∧ ∫ u in bAll..1, F r u = lenR bAll N r := by
    intro r hrR
    have hr_mem := Nat.mem_primesLE.mp hrR
    have hrN : r * r ≤ N := (Nat.mul_self_le_mul_self hr_mem.1).trans (Nat.sqrt_le N)
    obtain ⟨hInt, hEq⟩ := rpow_sub_eq_u_integral (b := bAll) (N := N) (r := r) 1 hb0 hb1 one_pos
      hr_mem.2 hrN
    refine ⟨hInt, ?_⟩
    rw [hEq, Real.rpow_one, Real.rpow_one]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_mem.2.pos
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_mem.2.one_lt.le
    have hr_le_rpow : (r : ℝ) ≤ (r : ℝ) ^ (1 / bAll) := by
      conv_lhs => rw [← Real.rpow_one (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 ((one_le_div hb0).mpr hb1.le)
    have hr_le_div : (r : ℝ) ≤ (N : ℝ) / r := by
      rw [le_div_iff₀ hr0]
      exact_mod_cast hrN
    have hnonneg : 0 ≤ min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) - r :=
      sub_nonneg.mpr (le_min hr_le_rpow hr_le_div)
    unfold lenR
    rw [max_eq_right hnonneg]
  have hSumEq : lenSum bAll N = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := by
    unfold lenSum
    rw [intervalIntegral_sum _ fun r hr => (hterm r hr).1]
    exact Finset.sum_congr rfl fun r hr => (hterm r hr).2.symm
  have hIntSum : IntervalIntegrable (fun u => ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u) volume bAll 1 :=
    intervalIntegrable_sum _ fun r hr => (hterm r hr).1
  have hIntRHS : IntervalIntegrable (fun u => (501 / 1000 * N) * (1 / u ^ 2)) volume bAll 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb1.le ?_
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun u hu => ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le hb0 hu.1).ne'
  have hPointwise : ∀ u ∈ Set.Icc bAll 1,
      ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u ≤ (501 / 1000 * N) * (1 / u ^ 2) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hb0 hu.1
    have hα : (1 : ℝ) ≤ 1 / u := (one_le_div hu0).mpr hu.2
    have hfac : ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u =
        (1 / u ^ 2) * ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ (1 / u) * Real.log r := by
      rw [← primesLE_sqrt_filter_le_X hNpos hu0 hu.2, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [F]
      split_ifs <;> ring
    rw [hfac]
    obtain ⟨hY1, hYX, hX_hi, h_lo⟩ := dusart_bounds_on_X hD hL hu.1
    have hT := sum_rpow_log_le hα hY1 hYX hX_hi h_lo
    have hXpow : (X u) ^ (1 / u + 1) = (N : ℝ) := by
      simp only [X]
      rw [← Real.rpow_mul hN0.le]
      have hexp : u / (1 + u) * (1 / u + 1) = 1 := by
        have h1u : (1 : ℝ) + u ≠ 0 := by linarith
        field_simp [hu0.ne', h1u]
      rw [hexp, Real.rpow_one]
    have hYXratio : X u / 1000 / X u = (1 : ℝ) / 1000 := by
      have hXne : X u ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
      field_simp [hXne]
    have htail : ((1 : ℝ) / 1000) ^ (1 / u + 1) ≤ (1 : ℝ) / 1000000 := by
      have h1 : ((1 : ℝ) / 1000) ^ (1 / u + 1) ≤ ((1 : ℝ) / 1000) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h2 : ((1 : ℝ) / 1000) ^ (2 : ℝ) = (1 : ℝ) / 1000000 := by norm_num
      linarith
    have hfrac : (1 : ℝ) / 2 ≤ (1 / u) / (1 / u + 1) := by
      have h1 : (1 / u) / (1 / u + 1) = 1 / (1 + u) := by
        have h1u : (1 : ℝ) + u ≠ 0 := by linarith
        field_simp [hu0.ne', h1u]
      rw [h1, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith [hu.2]
    have hbracket : 1 + 1 / 100000 -
        (1 / u) / (1 / u + 1) * (1 - 1 / 100000) * (1 - (X u / 1000 / X u) ^ (1 / u + 1)) ≤
        501 / 1000 := by
      rw [hYXratio]
      have hprod : (1 / 2 : ℝ) * (1 - 1 / 100000) * (1 - 1 / 1000000) ≤
          (1 / u) / (1 / u + 1) * (1 - 1 / 100000) * (1 - ((1 : ℝ) / 1000) ^ (1 / u + 1)) := by
        refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right hfrac (by norm_num)
      linarith
    have hT' : ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ (1 / u) * Real.log r ≤ 501 / 1000 * N := by
      rw [hXpow] at hT
      have := mul_le_mul_of_nonneg_left hbracket hN0.le
      linarith
    calc (1 / u ^ 2) * ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ (1 / u) * Real.log r
        ≤ (1 / u ^ 2) * (501 / 1000 * N) := mul_le_mul_of_nonneg_left hT' (by positivity)
      _ = (501 / 1000 * N) * (1 / u ^ 2) := mul_comm _ _
  calc lenSum bAll N
      = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := hSumEq
    _ ≤ ∫ u in bAll..1, (501 / 1000 * N) * (1 / u ^ 2) :=
        intervalIntegral.integral_mono_on hb1.le hIntSum hIntRHS hPointwise
    _ = (501 / 1000 * N) * ∫ u in bAll..1, (1 : ℝ) / u ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ = (501 / 1000 * N) * ((1 - bAll) / bAll) := by rw [integral_inv_sq hb0 hb1.le]
    _ = 501 / 1000 * (1 - bAll) / bAll * N := by ring

/-- Linear-weight length sum `lenSumW bAll N ≤ 0.2501 (1 - bAll) / bAll · N` for `980 ≤ log N ≤ 4600`,
derived from `DusartThetaPremise`. -/
theorem lenSumW_le_of_dusart (hD : DusartThetaPremise) :
    ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
      lenSumW bAll N ≤ 2501 / 10000 * (1 - bAll) / bAll * N := by
  intro N _hNe hL _hLu
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp at hL; linarith
    · exact_mod_cast hpos
  have hNpos : 0 < N := by exact_mod_cast hN0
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
    obtain ⟨hInt2, hEq2⟩ := rpow_sub_eq_u_integral (b := bAll) (N := N) (r := r) 2 hb0 hb1
      (by norm_num) hr_mem.2 hrN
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
      rw [le_div_iff₀ hr0]
      exact_mod_cast hrN
    have hnonneg : 0 ≤ min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) - r :=
      sub_nonneg.mpr (le_min hr_le_rpow hr_le_div)
    have hlen : (r : ℝ) + lenR bAll N r = min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) := by
      unfold lenR
      rw [max_eq_right hnonneg]
      ring
    unfold lenWR
    rw [hlen, Real.rpow_two, Real.rpow_two]
    ring
  have hSumEq : lenSumW bAll N = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := by
    unfold lenSumW
    rw [intervalIntegral_sum _ fun r hr => (hterm r hr).1]
    exact Finset.sum_congr rfl fun r hr => (hterm r hr).2.symm
  have hIntSum : IntervalIntegrable (fun u => ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u) volume bAll 1 :=
    intervalIntegrable_sum _ fun r hr => (hterm r hr).1
  have hIntRHS : IntervalIntegrable (fun u => (2501 / 10000 * N) * (1 / u ^ 2)) volume bAll 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb1.le ?_
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) fun u hu => ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le hb0 hu.1).ne'
  have hPointwise : ∀ u ∈ Set.Icc bAll 1,
      ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u ≤ (2501 / 10000 * N) * (1 / u ^ 2) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hb0 hu.1
    have h1u : (1 : ℝ) ≤ 1 / u := (one_le_div hu0).mpr hu.2
    set α : ℝ := 1 + 2 / u with hα_def
    have hα3 : (3 : ℝ) ≤ α := by
      have h2u : 2 / u = 2 * (1 / u) := by ring
      linarith [hα_def, h2u, h1u]
    have hα1 : (1 : ℝ) ≤ α := by linarith
    have hfac : ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u =
        (1 / (u ^ 2 * N)) * ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ α * Real.log r := by
      rw [← primesLE_sqrt_filter_le_X hNpos hu0 hu.2, Finset.mul_sum, Finset.sum_filter]
    rw [hfac]
    obtain ⟨hY1, hYX, hX_hi, h_lo⟩ := dusart_bounds_on_X hD hL hu.1
    have hT := sum_rpow_log_le hα1 hY1 hYX hX_hi h_lo
    have hXpow : (X u) ^ (α + 1) = (N : ℝ) ^ 2 := by
      simp only [X, hα_def]
      rw [← Real.rpow_mul hN0.le]
      have hexp : u / (1 + u) * (1 + 2 / u + 1) = 2 := by
        have h1u_ne : (1 : ℝ) + u ≠ 0 := by linarith
        field_simp [hu0.ne', h1u_ne]
        ring
      rw [hexp, Real.rpow_two]
    have hYXratio : X u / 1000 / X u = (1 : ℝ) / 1000 := by
      have hXne : X u ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
      field_simp [hXne]
    have htail : ((1 : ℝ) / 1000) ^ (α + 1) ≤ (1 : ℝ) / 1000000 := by
      have h1 : ((1 : ℝ) / 1000) ^ (α + 1) ≤ ((1 : ℝ) / 1000) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h2 : ((1 : ℝ) / 1000) ^ (2 : ℝ) = (1 : ℝ) / 1000000 := by norm_num
      linarith
    have hfrac : (3 : ℝ) / 4 ≤ α / (α + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hbracket : 1 + 1 / 100000 -
        α / (α + 1) * (1 - 1 / 100000) * (1 - (X u / 1000 / X u) ^ (α + 1)) ≤
        2501 / 10000 := by
      rw [hYXratio]
      have hprod : (3 / 4 : ℝ) * (1 - 1 / 100000) * (1 - 1 / 1000000) ≤
          α / (α + 1) * (1 - 1 / 100000) * (1 - ((1 : ℝ) / 1000) ^ (α + 1)) := by
        refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right hfrac (by norm_num)
      linarith
    have hT' : ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ α * Real.log r ≤
        2501 / 10000 * (N : ℝ) ^ 2 := by
      rw [hXpow] at hT
      have := mul_le_mul_of_nonneg_left hbracket (sq_nonneg (N : ℝ))
      linarith
    calc (1 / (u ^ 2 * N)) * ∑ r ∈ Nat.primesLE ⌊X u⌋₊, (r : ℝ) ^ α * Real.log r
        ≤ (1 / (u ^ 2 * N)) * (2501 / 10000 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hT' (by positivity)
      _ = (2501 / 10000 * N) * (1 / u ^ 2) := by
          have hNne : (N : ℝ) ≠ 0 := hN0.ne'
          have hune : u ≠ 0 := hu0.ne'
          field_simp [hNne, hune]
  calc lenSumW bAll N
      = ∫ u in bAll..1, ∑ r ∈ Nat.primesLE (Nat.sqrt N), F r u := hSumEq
    _ ≤ ∫ u in bAll..1, (2501 / 10000 * N) * (1 / u ^ 2) :=
        intervalIntegral.integral_mono_on hb1.le hIntSum hIntRHS hPointwise
    _ = (2501 / 10000 * N) * ∫ u in bAll..1, (1 : ℝ) / u ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ = (2501 / 10000 * N) * ((1 - bAll) / bAll) := by rw [integral_inv_sq hb0 hb1.le]
    _ = 2501 / 10000 * (1 - bAll) / bAll * N := by ring

/-! ## Constructors for `HalfLineExclPremises` and `BridgeExclPremises` -/

/-- Build `HalfLineExclPremises` purely from Rosser–Schoenfeld (3.6) and `DusartThetaPremise`. -/
theorem halfLineExclPremises_of_rs36_dusart
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hD : DusartThetaPremise) :
    HalfLineExclPremises where
  rs36 := hrs36
  lenSum_le := lenSum_le_of_dusart hD

/-- Build `BridgeExclPremises` purely from Rosser–Schoenfeld (3.6) and `DusartThetaPremise`. -/
theorem bridgeExclPremises_of_rs36_dusart
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hD : DusartThetaPremise) :
    BridgeExclPremises where
  rs36 := hrs36
  lenSumW_le := lenSumW_le_of_dusart hD

/-- Alias for `halfLineExclPremises_of_rs36_dusart`. -/
theorem halfLineExclPremises_of_dusart
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hD : DusartThetaPremise) :
    HalfLineExclPremises :=
  halfLineExclPremises_of_rs36_dusart hrs36 hD

/-- Alias for `bridgeExclPremises_of_rs36_dusart`. -/
theorem bridgeExclPremises_of_dusart
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hD : DusartThetaPremise) :
    BridgeExclPremises :=
  bridgeExclPremises_of_rs36_dusart hrs36 hD

/-- `halfline_exclusion` derived purely from Rosser–Schoenfeld (3.6) and `DusartThetaPremise`. -/
theorem halfline_exclusion_of_rs36_dusart
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hD : DusartThetaPremise) :
    ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
      (countWith N (ExclSqf bAll) : ℝ) ≤ tailBound (501 / 1000) (Real.log N) * H N :=
  halfline_exclusion_of (halfLineExclPremises_of_rs36_dusart hrs36 hD)

/-- `bridge_exclusion` derived purely from Rosser–Schoenfeld (3.6) and `DusartThetaPremise`. -/
theorem bridge_exclusion_of_rs36_dusart
    (hrs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hD : DusartThetaPremise) :
    ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
      exclSum bAll N (cellWeight false) ≤
        tailBound (2501 / 10000) (Real.log N) * CN N * N / Real.log N :=
  bridge_exclusion_of (bridgeExclPremises_of_rs36_dusart hrs36 hD)

end GoldbachBelowTwo.AllEvenExcl
