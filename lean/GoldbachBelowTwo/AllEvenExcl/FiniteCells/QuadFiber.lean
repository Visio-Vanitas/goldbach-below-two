import GoldbachBelowTwo.AllEvenExcl.WeightedCount
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Weighted fibres for finite cells: linear remainder refinement & quadratic superlevel sets

Follows `paper/global-details.tex` §4.1 ("The lengths and the weights on the individual intervals"):
1. For the linear weight `f(x) = x`, refines `wsum_excl_le` so each fibre `r` carries its own
   supremum `r (r + lenR b N r) / N` in the remainder term (instead of bounding it crudely by `1`).
2. For the quadratic weight `f(x) = x (1 - x)`, integrates the arithmetic large-sieve bound over
   the superlevel intervals `y ≤ f(rq/N)` to obtain
   `(∑_{q ∈ S} f(rq/N)) G_N(Q) ≤ lenQR b N r + maxQuadOn (r²/N) (r(r+H)/N) · (1 + ⌊Q⌋²)`.
-/

open Real Finset MeasureTheory

namespace GoldbachBelowTwo.AllEvenExcl

/-! ## Step-function interval integral helpers -/

private lemma intervalIntegrable_ite_le_and_integral
    {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (v : ℝ) :
    IntervalIntegrable (fun t => if t ≤ c then v else 0) volume a d ∧
      ∫ t in a..d, (if t ≤ c then v else 0) = (c - a) * v := by
  let f : ℝ → ℝ := fun t => if t ≤ c then v else 0
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
    rw [MeasureTheory.ae_iff]
    simp
  have hf_eq1 : ∀ t ∈ Set.uIcc a c, f t = v := by
    intro t ht
    rw [Set.uIcc_of_le hac] at ht
    simp [f, ht.2]
  have hInt1 : IntervalIntegrable f volume a c :=
    intervalIntegrable_const.congr fun t ht => (hf_eq1 t (Set.uIoc_subset_uIcc ht)).symm
  have hEq1 : ∫ t in a..c, f t = (c - a) * v := by
    rw [intervalIntegral.integral_congr hf_eq1, intervalIntegral.integral_const, smul_eq_mul]
  have hf_ae2 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc c d → f t = 0 := by
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hcd] at hmem
    have hgt : c < t := lt_of_le_of_ne hmem.1.le (Ne.symm ht)
    simp [f, not_le.mpr hgt]
  have hf_ae2' : f =ᵐ[volume.restrict (Set.uIoc c d)] (fun _ => (0 : ℝ)) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hf_ae2
  have hInt2 : IntervalIntegrable f volume c d :=
    intervalIntegrable_const.congr_ae hf_ae2'.symm
  have hEq2 : ∫ t in c..d, f t = 0 := by
    rw [intervalIntegral.integral_congr_ae hf_ae2, intervalIntegral.integral_zero]
  refine ⟨hInt1.trans hInt2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2, hEq1, hEq2, add_zero]

private lemma intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have hfun : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
    ext t; simp [Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum := intervalIntegrable_finset_sum s hfs
    have h1 : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [h1, intervalIntegral.integral_add hfi hsum, ih hfs, Finset.sum_insert hi]

/-! ## Refined linear weighted exclusion (keeping per-fibre supremum in remainder) -/

/-- Linearly weighted exclusion with exact per-fibre remainder supremum `r (r + lenR b N r) / N`. -/
theorem wsum_linear_excl_le {N : ℕ} (hNe : Even N) (hN : 0 < N) {b Q : ℝ} (hb : 0 < b) (hQ : 0 ≤ Q)
    (hG : 0 < GN N Q) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf b (N - p)) :
    ∑ p ∈ E, ((N - p : ℕ) : ℝ) / N ≤ ⌊Q⌋₊ + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊ +
      (lenSumW b N +
        (∑ r ∈ Nat.primesLE (Nat.sqrt N), (r : ℝ) * (r + lenR b N r) / N) *
          (1 + (⌊Q⌋₊ : ℝ) ^ 2)) / GN N Q := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set E1 : Finset ℕ := E.filter (fun p : ℕ => (p : ℝ) ≤ Q)
  set E' : Finset ℕ := E.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Q)
  set E2 : Finset ℕ := E'.filter (fun p : ℕ => ((N - p).minFac : ℝ) ≤ Q)
  set E3 : Finset ℕ := E'.filter (fun p : ℕ => ¬ ((N - p).minFac : ℝ) ≤ Q)
  set w : ℕ → ℝ := fun p => ((N - p : ℕ) : ℝ) / N with hw
  have hw1 : ∀ p, w p ≤ 1 := fun p => by
    simp only [hw]; rw [div_le_one hN0]; exact_mod_cast Nat.sub_le N p
  have hs1 : ∑ p ∈ E, w p = ∑ p ∈ E1, w p + ∑ p ∈ E', w p := (sum_filter_add_sum_filter_not _ _ _).symm
  have hs2 : ∑ p ∈ E', w p = ∑ p ∈ E2, w p + ∑ p ∈ E3, w p := (sum_filter_add_sum_filter_not _ _ _).symm
  have hle_card : ∀ F : Finset ℕ, ∑ p ∈ F, w p ≤ F.card := fun F => by
    have := sum_le_sum (fun p (_ : p ∈ F) => hw1 p)
    simpa using this
  have h1 : (E1.card : ℝ) ≤ ⌊Q⌋₊ := by
    exact_mod_cast card_le_floor (fun p hp => (hE p (mem_filter.mp hp).1).2.1)
      (fun p hp => (mem_filter.mp hp).2)
  have h2 : (E2.card : ℝ) ≤ (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊ := by
    exact_mod_cast card_le_floor_mul hb (fun p hp => hE p (mem_filter.mp (mem_filter.mp hp).1).1)
      (fun p hp => (mem_filter.mp hp).2)
  set R := Nat.primesLE (Nat.sqrt N)
  set c : ℝ := 1 + (⌊Q⌋₊ : ℝ) ^ 2 with hcdef
  have hmaps3 : ∀ p ∈ E3, (N - p).minFac ∈ R := by
    intro p hp
    have hpE := (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hr, -, hrq, hm, -⟩ := excl_decomp (hE p hpE).2.2
    have := (hE p hpE).1
    simp only [R, Nat.mem_primesLE]
    refine ⟨Nat.le_sqrt.2 ?_, hr⟩
    have : (N - p).minFac * (N - p).minFac ≤ (N - p).minFac * ((N - p) / (N - p).minFac) :=
      Nat.mul_le_mul_left _ hrq.le
    omega
  have hfib : ∀ r ∈ R, ∑ p ∈ E3.filter (fun p => (N - p).minFac = r), w p ≤
      (lenWR b N r + (r : ℝ) * (r + lenR b N r) / N * c) / GN N Q := by
    intro r hrR
    have hr := Nat.prime_of_mem_primesLE hrR
    set F := E3.filter (fun p => (N - p).minFac = r)
    rw [le_div_iff₀ hG]
    have hlen0 : 0 ≤ lenR b N r := le_max_left _ _
    have hW0 : 0 ≤ lenWR b N r := by
      unfold lenWR
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      apply div_nonneg _ (by positivity)
      apply mul_nonneg this; nlinarith only [this, hlen0]
    by_cases hrQ : Q < r
    swap
    · have : F = ∅ := by
        refine filter_false_of_mem (fun p hp heq => ?_)
        exact (mem_filter.mp hp).2 (heq ▸ (not_lt.mp hrQ))
      rw [this, sum_empty, zero_mul]
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have : 0 ≤ c := by positivity
      positivity
    have hfacts : ∀ p ∈ F, p < N ∧ p.Prime ∧ r * ((N - p) / r) = N - p ∧
        ((N - p) / r).Prime ∧ r < (N - p) / r ∧ (((N - p) / r : ℕ) : ℝ) ^ b < r ∧ ¬ (p : ℝ) ≤ Q := by
      intro p hp
      have hpF := mem_filter.mp hp
      have hp' := mem_filter.mp (mem_filter.mp hpF.1).1
      obtain ⟨hpN, hpp, hex⟩ := hE p hp'.1
      obtain ⟨-, hqp, hrq, hm, hqb⟩ := excl_decomp hex
      rw [hpF.2] at hqp hrq hm hqb
      exact ⟨hpN, hpp, hm, hqp, hrq, hqb, hp'.2⟩
    have hcardS : ∑ p ∈ F, w p = r / N * ∑ q ∈ F.image (fun p => (N - p) / r), (q : ℝ) := by
      rw [sum_image (fun p hp p' hp' heq => by
        have e1 := (hfacts p hp).2.2.1
        have e2 := (hfacts p' hp').2.2.1
        have := (hfacts p hp).1
        have := (hfacts p' hp').1
        rw [heq] at e1
        omega), mul_sum]
      refine sum_congr rfl (fun p hp => ?_)
      simp only [hw]
      rw [show ((N - p : ℕ) : ℝ) = (r : ℝ) * ((N - p) / r : ℕ) by
        exact_mod_cast (hfacts p hp).2.2.1.symm]
      ring
    rw [hcardS]
    have hmain := sum_mul_GN_le hNe hr hQ hrQ (F.image (fun p => (N - p) / r)) (lenR b N r) hlen0
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hpN, hpp, hm, hqp, hrq, hqb, -⟩ := hfacts p hp
        have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
        constructor
        · exact_mod_cast hrq.le
        · have hq0 : (0 : ℝ) ≤ ((N - p) / r : ℕ) := Nat.cast_nonneg _
          have hA : (((N - p) / r : ℕ) : ℝ) ≤ (r : ℝ) ^ (1 / b) := by
            calc (((N - p) / r : ℕ) : ℝ) = ((((N - p) / r : ℕ) : ℝ) ^ b) ^ (1 / b) := by
                  rw [← Real.rpow_mul hq0, mul_one_div_cancel hb.ne', Real.rpow_one]
              _ ≤ (r : ℝ) ^ (1 / b) := Real.rpow_le_rpow (by positivity) hqb.le (by positivity)
          have hB : (((N - p) / r : ℕ) : ℝ) ≤ (N : ℝ) / r := by
            rw [le_div_iff₀ hr0]
            have : (N - p) / r * r ≤ N := by rw [mul_comm]; omega
            exact_mod_cast this
          have := le_min hA hB
          unfold lenR
          have := le_max_right 0 (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) - r)
          linarith)
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hpN, hpp, hm, hqp, hrq, hqb, hpQ⟩ := hfacts p hp
        have hNp : N - r * ((N - p) / r) = p := by omega
        refine ⟨hqp, hrQ.trans (by exact_mod_cast hrq), by omega, by rw [hNp]; exact hpp,
          by rw [hNp]; exact not_le.mp hpQ⟩)
    have hrN0 : (0 : ℝ) ≤ r / N := by positivity
    calc r / N * (∑ q ∈ F.image (fun p => (N - p) / r), (q : ℝ)) * GN N Q
        = r / N * ((∑ q ∈ F.image (fun p => (N - p) / r), (q : ℝ)) * GN N Q) := by ring
      _ ≤ r / N * (r * lenR b N r + lenR b N r ^ 2 / 2 + (r + lenR b N r) * c) :=
          mul_le_mul_of_nonneg_left hmain hrN0
      _ = lenWR b N r + (r : ℝ) * (r + lenR b N r) / N * c := by
          unfold lenWR; field_simp; ring
  have h3 : ∑ p ∈ E3, w p ≤
      (lenSumW b N +
        (∑ r ∈ R, (r : ℝ) * (r + lenR b N r) / N) * c) / GN N Q := by
    rw [← sum_fiberwise_of_maps_to hmaps3]
    refine (sum_le_sum hfib).trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, ← sum_mul, lenSumW]
  have := hle_card E1
  have := hle_card E2
  show ∑ p ∈ E, w p ≤ _
  rw [hs1, hs2]
  linarith

/-! ## Quadratic superlevel-set geometry and exact 1D integral -/

/-- Supremum of `x ↦ x (1 - x)` on `[x₀, x₁] ⊆ [0, 1]`. -/
noncomputable def maxQuadOn (x₀ x₁ : ℝ) : ℝ :=
  if x₁ ≤ 1 / 2 then x₁ * (1 - x₁)
  else if 1 / 2 ≤ x₀ then x₀ * (1 - x₀)
  else 1 / 4

/-- `∫_r^{r+H_r} (r t / N)(1 - r t / N) dt`. -/
noncomputable def lenQR (b : ℝ) (N r : ℕ) : ℝ :=
  (r : ℝ) * (((r : ℝ) + lenR b N r) ^ 2 - (r : ℝ) ^ 2) / (2 * N) -
    (r : ℝ) ^ 2 * (((r : ℝ) + lenR b N r) ^ 3 - (r : ℝ) ^ 3) / (3 * (N : ℝ) ^ 2)

/-- `∑_{r ≤ √N prime} lenQR b N r`. -/
noncomputable def lenSumQ (b : ℝ) (N : ℕ) : ℝ := ∑ r ∈ Nat.primesLE (Nat.sqrt N), lenQR b N r

theorem maxQuadOn_nonneg {x₀ x₁ : ℝ} (h0 : 0 ≤ x₀) (h01 : x₀ ≤ x₁) (h1 : x₁ ≤ 1) :
    0 ≤ maxQuadOn x₀ x₁ := by
  unfold maxQuadOn
  split_ifs
  · nlinarith only [h0, h01, h1]
  · nlinarith only [h0, h01, h1]
  · norm_num

theorem maxQuadOn_le_quarter (x₀ x₁ : ℝ) : maxQuadOn x₀ x₁ ≤ 1 / 4 := by
  unfold maxQuadOn
  split_ifs
  · nlinarith only [sq_nonneg (x₁ - 1 / 2)]
  · nlinarith only [sq_nonneg (x₀ - 1 / 2)]
  · norm_num

theorem quad_le_maxQuadOn {x₀ x₁ x : ℝ} (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁) :
    x * (1 - x) ≤ maxQuadOn x₀ x₁ := by
  unfold maxQuadOn
  split_ifs with h1 h2
  · nlinarith only [hx1, h1]
  · nlinarith only [hx0, h2]
  · nlinarith only [sq_nonneg (x - 1 / 2)]

theorem maxQuadOn_le_Kt2_sub_t4 {x₀ x₁ t K : ℝ} (h01 : x₀ ≤ x₁)
    (hx₀ : x₀ = t ^ 2) (hx₁ : x₁ ≤ K * t ^ 2) :
    maxQuadOn x₀ x₁ ≤ K * t ^ 2 - t ^ 4 := by
  have h0 : 0 ≤ x₀ := by rw [hx₀]; positivity
  have hpoint : ∀ x : ℝ, x₀ ≤ x → x ≤ x₁ → x * (1 - x) ≤ K * t ^ 2 - t ^ 4 := by
    intro x hlo hhi
    have ht2 : t ^ 2 ≤ x := hx₀ ▸ hlo
    have hsq : t ^ 4 ≤ x ^ 2 := by nlinarith only [h0, hx₀, ht2]
    nlinarith only [hhi, hx₁, hsq]
  unfold maxQuadOn
  split_ifs with h1 h2
  · exact hpoint x₁ h01 le_rfl
  · exact hpoint x₀ le_rfl h01
  · have h := hpoint (1 / 2) (le_of_not_ge h2) (le_of_not_ge h1)
    linarith

private lemma integral_sqrt_quarter_sub {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 4) :
    ∫ y in a..b, Real.sqrt (1 / 4 - y) =
      2 / 3 * ((1 / 4 - a) ^ (3 / 2 : ℝ) - (1 / 4 - b) ^ (3 / 2 : ℝ)) := by
  let F : ℝ → ℝ := fun y => -(2 / 3) * (1 / 4 - y) ^ (3 / 2 : ℝ)
  have hcontF : ContinuousOn F (Set.Icc a b) := by
    refine continuousOn_const.mul ?_
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr (by norm_num)
  have hcontf : ContinuousOn (fun y : ℝ => Real.sqrt (1 / 4 - y)) (Set.Icc a b) :=
    (continuousOn_const.sub continuousOn_id).sqrt
  have hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt F (Real.sqrt (1 / 4 - y)) y := by
    intro y hy
    have hpos : 0 < 1 / 4 - y := by linarith [hy.2, hb]
    have h1 : HasDerivAt (fun x : ℝ => 1 / 4 - x) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (1 / 4 : ℝ)
    have h2 := h1.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')
    have h3 := h2.const_mul (-(2 / 3 : ℝ))
    convert h3 using 1
    rw [Real.sqrt_eq_rpow]
    have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [hsub]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcontF hderiv
    (hcontf.intervalIntegrable_of_Icc hab)]
  simp only [F]
  ring

private lemma rpow_three_halves_sq {d : ℝ} (hd : 0 ≤ d) :
    (d ^ 2) ^ (3 / 2 : ℝ) = d ^ 3 := by
  rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd]
  norm_num

private lemma integral_min_half_add_sqrt {x M : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hM1 : M ≤ 1 / 4) (hfxM : x * (1 - x) ≤ M) :
    ∫ y in (0 : ℝ)..M, min x (1 / 2 + Real.sqrt (1 / 4 - y)) =
      if x ≤ 1 / 2 then M * x
      else M / 2 + (x ^ 2 / 2 - x ^ 3 / 3 - 1 / 12) - 2 / 3 * (1 / 4 - M) ^ (3 / 2 : ℝ) := by
  split_ifs with hx
  · have hEq : ∀ y ∈ Set.uIcc (0 : ℝ) M, min x (1 / 2 + Real.sqrt (1 / 4 - y)) = x := by
      intro y _
      exact min_eq_left (by linarith [Real.sqrt_nonneg (1 / 4 - y)])
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  · push Not at hx
    set c := x * (1 - x) with hc
    have hc0 : 0 ≤ c := by nlinarith only [hx0, hx1]
    have hcont : ContinuousOn (fun y : ℝ => min x (1 / 2 + Real.sqrt (1 / 4 - y))) (Set.Icc 0 M) :=
      Continuous.continuousOn (by fun_prop)
    have hInt1 : IntervalIntegrable (fun y : ℝ => min x (1 / 2 + Real.sqrt (1 / 4 - y))) volume 0 c :=
      (hcont.mono (Set.Icc_subset_Icc_right hfxM)).intervalIntegrable_of_Icc hc0
    have hInt2 : IntervalIntegrable (fun y : ℝ => min x (1 / 2 + Real.sqrt (1 / 4 - y))) volume c M :=
      (hcont.mono (Set.Icc_subset_Icc_left hc0)).intervalIntegrable_of_Icc hfxM
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
    have hEq1 : ∀ y ∈ Set.uIcc (0 : ℝ) c, min x (1 / 2 + Real.sqrt (1 / 4 - y)) = x := by
      intro y hy
      rw [Set.uIcc_of_le hc0] at hy
      apply min_eq_left
      have hsq : (x - 1 / 2) ^ 2 ≤ 1 / 4 - y := by nlinarith only [hy.2, hc]
      have hsr : x - 1 / 2 ≤ Real.sqrt (1 / 4 - y) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ x - 1 / 2)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have hEq2 : ∀ y ∈ Set.uIcc c M,
        min x (1 / 2 + Real.sqrt (1 / 4 - y)) = 1 / 2 + Real.sqrt (1 / 4 - y) := by
      intro y hy
      rw [Set.uIcc_of_le hfxM] at hy
      apply min_eq_right
      have hsq : 1 / 4 - y ≤ (x - 1 / 2) ^ 2 := by nlinarith only [hy.1, hc]
      have hsr : Real.sqrt (1 / 4 - y) ≤ x - 1 / 2 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ x - 1 / 2)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    rw [intervalIntegral.integral_congr hEq1, intervalIntegral.integral_congr hEq2]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hIntSqrt : IntervalIntegrable (fun y : ℝ => Real.sqrt (1 / 4 - y)) volume c M :=
      ((continuousOn_const.sub continuousOn_id).sqrt).intervalIntegrable_of_Icc hfxM
    rw [intervalIntegral.integral_add intervalIntegrable_const hIntSqrt,
      intervalIntegral.integral_const, smul_eq_mul, integral_sqrt_quarter_sub hfxM hM1]
    have hqc : 1 / 4 - c = (x - 1 / 2) ^ 2 := by rw [hc]; ring
    rw [hqc, rpow_three_halves_sq (by linarith)]
    rw [hc]
    ring

private lemma integral_max_half_sub_sqrt {x M : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hM1 : M ≤ 1 / 4) (hfxM : x * (1 - x) ≤ M) :
    ∫ y in (0 : ℝ)..M, max x (1 / 2 - Real.sqrt (1 / 4 - y)) =
      if 1 / 2 ≤ x then M * x
      else M / 2 + (x ^ 2 / 2 - x ^ 3 / 3 - 1 / 12) + 2 / 3 * (1 / 4 - M) ^ (3 / 2 : ℝ) := by
  split_ifs with hx
  · have hEq : ∀ y ∈ Set.uIcc (0 : ℝ) M, max x (1 / 2 - Real.sqrt (1 / 4 - y)) = x := by
      intro y _
      exact max_eq_left (by linarith [Real.sqrt_nonneg (1 / 4 - y)])
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  · push Not at hx
    set c := x * (1 - x) with hc
    have hc0 : 0 ≤ c := by nlinarith only [hx0, hx1]
    have hcont : ContinuousOn (fun y : ℝ => max x (1 / 2 - Real.sqrt (1 / 4 - y))) (Set.Icc 0 M) :=
      Continuous.continuousOn (by fun_prop)
    have hInt1 : IntervalIntegrable (fun y : ℝ => max x (1 / 2 - Real.sqrt (1 / 4 - y))) volume 0 c :=
      (hcont.mono (Set.Icc_subset_Icc_right hfxM)).intervalIntegrable_of_Icc hc0
    have hInt2 : IntervalIntegrable (fun y : ℝ => max x (1 / 2 - Real.sqrt (1 / 4 - y))) volume c M :=
      (hcont.mono (Set.Icc_subset_Icc_left hc0)).intervalIntegrable_of_Icc hfxM
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
    have hEq1 : ∀ y ∈ Set.uIcc (0 : ℝ) c, max x (1 / 2 - Real.sqrt (1 / 4 - y)) = x := by
      intro y hy
      rw [Set.uIcc_of_le hc0] at hy
      apply max_eq_left
      have hsq : (1 / 2 - x) ^ 2 ≤ 1 / 4 - y := by nlinarith only [hy.2, hc]
      have hsr : 1 / 2 - x ≤ Real.sqrt (1 / 4 - y) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 / 2 - x)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have hEq2 : ∀ y ∈ Set.uIcc c M,
        max x (1 / 2 - Real.sqrt (1 / 4 - y)) = 1 / 2 - Real.sqrt (1 / 4 - y) := by
      intro y hy
      rw [Set.uIcc_of_le hfxM] at hy
      apply max_eq_right
      have hsq : 1 / 4 - y ≤ (1 / 2 - x) ^ 2 := by nlinarith only [hy.1, hc]
      have hsr : Real.sqrt (1 / 4 - y) ≤ 1 / 2 - x := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 / 2 - x)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    rw [intervalIntegral.integral_congr hEq1, intervalIntegral.integral_congr hEq2]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hIntSqrt : IntervalIntegrable (fun y : ℝ => Real.sqrt (1 / 4 - y)) volume c M :=
      ((continuousOn_const.sub continuousOn_id).sqrt).intervalIntegrable_of_Icc hfxM
    rw [intervalIntegral.integral_sub intervalIntegrable_const hIntSqrt,
      intervalIntegral.integral_const, smul_eq_mul, integral_sqrt_quarter_sub hfxM hM1]
    have hqc : 1 / 4 - c = (1 / 2 - x) ^ 2 := by rw [hc]; ring
    rw [hqc, rpow_three_halves_sq (by linarith)]
    rw [hc]
    ring

/-- Superlevel-set layer-cake identity for `f(x) = x (1 - x)` on `[x₀, x₁] ⊆ [0, 1]`. -/
theorem integral_quad_superlevel_width {x₀ x₁ : ℝ} (h0 : 0 ≤ x₀) (h01 : x₀ ≤ x₁) (h1 : x₁ ≤ 1) :
    ∫ y in (0 : ℝ)..maxQuadOn x₀ x₁,
      (min x₁ (1 / 2 + Real.sqrt (1 / 4 - y)) - max x₀ (1 / 2 - Real.sqrt (1 / 4 - y))) =
      (x₁ ^ 2 / 2 - x₁ ^ 3 / 3) - (x₀ ^ 2 / 2 - x₀ ^ 3 / 3) := by
  set M := maxQuadOn x₀ x₁ with hMdef
  have hM0 : 0 ≤ M := maxQuadOn_nonneg h0 h01 h1
  have hM1 : M ≤ 1 / 4 := maxQuadOn_le_quarter x₀ x₁
  have hfx0 : x₀ * (1 - x₀) ≤ M := quad_le_maxQuadOn le_rfl h01
  have hfx1 : x₁ * (1 - x₁) ≤ M := quad_le_maxQuadOn h01 le_rfl
  have hIntR : IntervalIntegrable (fun y : ℝ => min x₁ (1 / 2 + Real.sqrt (1 / 4 - y))) volume 0 M :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hM0
  have hIntL : IntervalIntegrable (fun y : ℝ => max x₀ (1 / 2 - Real.sqrt (1 / 4 - y))) volume 0 M :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hM0
  rw [intervalIntegral.integral_sub hIntR hIntL,
    integral_min_half_add_sqrt (h0.trans h01) h1 hM1 hfx1,
    integral_max_half_sub_sqrt h0 (h01.trans h1) hM1 hfx0]
  by_cases h1h : x₁ ≤ 1 / 2
  · have h0h : ¬ (1 / 2 ≤ x₀) ∨ x₀ = 1 / 2 := by
      rcases lt_or_eq_of_le (h01.trans h1h) with h | h
      · exact Or.inl (not_le.mpr h)
      · exact Or.inr h
    have hMeq : M = x₁ * (1 - x₁) := by simp only [hMdef, maxQuadOn, h1h, ↓reduceIte]
    rcases h0h with h0lt | h0eq
    · simp only [h1h, h0lt, ↓reduceIte, hMeq]
      have hq : 1 / 4 - x₁ * (1 - x₁) = (1 / 2 - x₁) ^ 2 := by ring
      rw [hq, rpow_three_halves_sq (by linarith)]
      ring
    · have hx1eq : x₁ = 1 / 2 := by linarith
      rw [h0eq, hx1eq]
      simp [hMeq]
  · by_cases h0h : 1 / 2 ≤ x₀
    · have hMeq : M = x₀ * (1 - x₀) := by simp only [hMdef, maxQuadOn, h1h, h0h, ↓reduceIte]
      simp only [h1h, h0h, ↓reduceIte, hMeq]
      have hq : 1 / 4 - x₀ * (1 - x₀) = (x₀ - 1 / 2) ^ 2 := by ring
      rw [hq, rpow_three_halves_sq (by linarith)]
      ring
    · have hMeq : M = 1 / 4 := by simp only [hMdef, maxQuadOn, h1h, h0h, ↓reduceIte]
      simp only [h1h, h0h, ↓reduceIte, hMeq]
      norm_num

/-! ## Quadratic weighted fibre & full quadratic exclusion bound -/

/-- Quadratic weighted fibre bound via superlevel-set integration of `card_mul_GN_le`. -/
theorem quad_sum_mul_GN_le {N r : ℕ} (hNe : Even N) (hN : 0 < N) (hr : r.Prime) {Q : ℝ}
    (hQ : 0 ≤ Q) (hrQ : Q < r) (S : Finset ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hrTN : (r : ℝ) * (r + H) ≤ N)
    (hS : ∀ q ∈ S, (r : ℝ) ≤ q ∧ (q : ℝ) ≤ r + H)
    (hq : ∀ q ∈ S, q.Prime ∧ Q < q ∧ r * q ≤ N ∧ (N - r * q).Prime ∧ Q < ((N - r * q : ℕ) : ℝ)) :
    (∑ q ∈ S, cellWeight true ((r : ℝ) * q / N)) * GN N Q ≤
      ((r : ℝ) * ((r + H) ^ 2 - (r : ℝ) ^ 2) / (2 * N) -
        (r : ℝ) ^ 2 * ((r + H) ^ 3 - (r : ℝ) ^ 3) / (3 * (N : ℝ) ^ 2)) +
        maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * (r + H) / N) * (1 + (⌊Q⌋₊ : ℝ) ^ 2) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  set x₀ : ℝ := (r : ℝ) ^ 2 / N with hx0def
  set x₁ : ℝ := (r : ℝ) * (r + H) / N with hx1def
  have hx0_nonneg : 0 ≤ x₀ := by positivity
  have hx01 : x₀ ≤ x₁ := by
    rw [hx0def, hx1def, div_le_div_iff_of_pos_right hN0]
    nlinarith only [hr0, hH]
  have hx1_le1 : x₁ ≤ 1 := by
    rw [hx1def, div_le_one hN0]
    exact hrTN
  set M : ℝ := maxQuadOn x₀ x₁ with hMdef
  have hM0 : 0 ≤ M := maxQuadOn_nonneg hx0_nonneg hx01 hx1_le1
  have hM1 : M ≤ 1 / 4 := maxQuadOn_le_quarter x₀ x₁
  set c : ℝ := 1 + (⌊Q⌋₊ : ℝ) ^ 2 with hcdef
  let φ : ℕ → ℝ := fun q => cellWeight true ((r : ℝ) * q / N)
  have hφ_range : ∀ q ∈ S, 0 ≤ φ q ∧ φ q ≤ M := by
    intro q hqS
    obtain ⟨h1, h2⟩ := hS q hqS
    have hxq0 : x₀ ≤ (r : ℝ) * q / N := by
      rw [hx0def, div_le_div_iff_of_pos_right hN0]
      nlinarith only [hr0, h1]
    have hxq1 : (r : ℝ) * q / N ≤ x₁ := by
      rw [hx1def, div_le_div_iff_of_pos_right hN0]
      nlinarith only [hr0, h2]
    have hxq_nonneg : 0 ≤ (r : ℝ) * q / N := hx0_nonneg.trans hxq0
    have hxq_le1 : (r : ℝ) * q / N ≤ 1 := hxq1.trans hx1_le1
    refine ⟨?_, ?_⟩
    · simp only [φ, cellWeight, ↓reduceIte]
      nlinarith only [hxq_nonneg, hxq_le1]
    · simp only [φ, cellWeight, ↓reduceIte]
      exact quad_le_maxQuadOn hxq0 hxq1
  let lhsF : ℝ → ℝ := fun y => ∑ q ∈ S, (if y ≤ φ q then GN N Q else 0)
  let rhsF : ℝ → ℝ := fun y =>
    (N : ℝ) / r * (min x₁ (1 / 2 + Real.sqrt (1 / 4 - y)) - max x₀ (1 / 2 - Real.sqrt (1 / 4 - y))) + c
  have hpiece : ∀ q ∈ S,
      IntervalIntegrable (fun y => if y ≤ φ q then GN N Q else 0) volume 0 M ∧
        ∫ y in (0 : ℝ)..M, (if y ≤ φ q then GN N Q else 0) = φ q * GN N Q := by
    intro q hqS
    obtain ⟨h0q, hMq⟩ := hφ_range q hqS
    obtain ⟨hI, hE⟩ := intervalIntegrable_ite_le_and_integral h0q hMq (GN N Q)
    exact ⟨hI, by simpa using hE⟩
  have hIntL : IntervalIntegrable lhsF volume 0 M :=
    intervalIntegrable_finset_sum S fun q hqS => (hpiece q hqS).1
  have hEqL : ∫ y in (0 : ℝ)..M, lhsF y = (∑ q ∈ S, φ q) * GN N Q := by
    rw [intervalIntegral_finset_sum S fun q hqS => (hpiece q hqS).1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q hqS => (hpiece q hqS).2
  have hIntR : IntervalIntegrable rhsF volume 0 M :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hM0
  have hPoint : ∀ y ∈ Set.Icc (0 : ℝ) M, lhsF y ≤ rhsF y := by
    intro y hy
    set Sy := S.filter (fun q => y ≤ φ q)
    have hlhs : lhsF y = (Sy.card : ℝ) * GN N Q := by
      simp only [lhsF, Sy, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hlhs]
    set xL := max x₀ (1 / 2 - Real.sqrt (1 / 4 - y))
    set xR := min x₁ (1 / 2 + Real.sqrt (1 / 4 - y))
    -- Show xL ≤ xR using the maximizer x_m ∈ [x₀, x₁]
    have hxLR : xL ≤ xR := by
      have hex : ∃ xm : ℝ, x₀ ≤ xm ∧ xm ≤ x₁ ∧ xm * (1 - xm) = M := by
        unfold maxQuadOn at hMdef
        split_ifs at hMdef with h1 h2
        · exact ⟨x₁, hx01, le_rfl, hMdef.symm⟩
        · exact ⟨x₀, le_rfl, hx01, hMdef.symm⟩
        · exact ⟨1 / 2, le_of_not_ge h2, le_of_not_ge h1, by linarith⟩
      obtain ⟨xm, hxm0, hxm1, hxmeq⟩ := hex
      have hsq : (xm - 1 / 2) ^ 2 ≤ 1 / 4 - y := by nlinarith only [hy.2, hxmeq]
      have habs : |xm - 1 / 2| ≤ Real.sqrt (1 / 4 - y) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      have ⟨hlo, hhi⟩ := abs_le.mp habs
      have h1 : xL ≤ xm := max_le hxm0 (by linarith)
      have h2 : xm ≤ xR := le_min hxm1 (by linarith)
      exact h1.trans h2
    have hwidth : 0 ≤ (N : ℝ) / r * (xR - xL) := mul_nonneg (by positivity) (sub_nonneg.mpr hxLR)
    have hSy_in : ∀ q ∈ Sy, (N : ℝ) / r * xL ≤ (q : ℝ) ∧
        (q : ℝ) ≤ (N : ℝ) / r * xL + (N : ℝ) / r * (xR - xL) := by
      intro q hqSy
      have hqS := (Finset.mem_filter.mp hqSy).1
      have hqy := (Finset.mem_filter.mp hqSy).2
      obtain ⟨h1, h2⟩ := hS q hqS
      set x := (r : ℝ) * q / N with hxdef
      have hxq0 : x₀ ≤ x := by
        rw [hx0def, hxdef, div_le_div_iff_of_pos_right hN0]; nlinarith only [hr0, h1]
      have hxq1 : x ≤ x₁ := by
        rw [hx1def, hxdef, div_le_div_iff_of_pos_right hN0]; nlinarith only [hr0, h2]
      have hqy' : y ≤ x * (1 - x) := by simpa only [φ, cellWeight, ↓reduceIte, hxdef] using hqy
      have hsq : (x - 1 / 2) ^ 2 ≤ 1 / 4 - y := by nlinarith only [hqy']
      have habs : |x - 1 / 2| ≤ Real.sqrt (1 / 4 - y) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      have ⟨hlo, hhi⟩ := abs_le.mp habs
      have hLx : xL ≤ x := max_le hxq0 (by linarith)
      have hxR : x ≤ xR := le_min hxq1 (by linarith)
      have hqeq : (q : ℝ) = (N : ℝ) / r * x := by
        rw [hxdef]; field_simp [hN0.ne', hr0.ne']
      rw [hqeq]
      constructor
      · exact mul_le_mul_of_nonneg_left hLx (by positivity)
      · calc (N : ℝ) / r * x ≤ (N : ℝ) / r * xR := mul_le_mul_of_nonneg_left hxR (by positivity)
          _ = (N : ℝ) / r * xL + (N : ℝ) / r * (xR - xL) := by ring
    have hls := card_mul_GN_le hNe hr hQ hrQ Sy ((N : ℝ) / r * xL) ((N : ℝ) / r * (xR - xL))
      hwidth hSy_in (fun q hqSy => hq q (Finset.mem_filter.mp hqSy).1)
    simp only [rhsF, hcdef]
    linarith
  have hMono := intervalIntegral.integral_mono_on hM0 hIntL hIntR hPoint
  rw [hEqL] at hMono
  have hIntW : IntervalIntegrable
      (fun y : ℝ => min x₁ (1 / 2 + Real.sqrt (1 / 4 - y)) - max x₀ (1 / 2 - Real.sqrt (1 / 4 - y)))
      volume 0 M :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hM0
  have hEqR : ∫ y in (0 : ℝ)..M, rhsF y =
      ((r : ℝ) * ((r + H) ^ 2 - (r : ℝ) ^ 2) / (2 * N) -
        (r : ℝ) ^ 2 * ((r + H) ^ 3 - (r : ℝ) ^ 3) / (3 * (N : ℝ) ^ 2)) + M * c := by
    simp only [rhsF]
    rw [intervalIntegral.integral_add (hIntW.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      integral_quad_superlevel_width hx0_nonneg hx01 hx1_le1]
    rw [hx0def, hx1def]
    field_simp [hN0.ne', hr0.ne']
    ring
  rw [hEqR] at hMono
  exact hMono

/-- Quadratically weighted exclusion with per-fibre `lenQR` and `maxQuadOn` remainder. -/
theorem wsum_quad_excl_le {N : ℕ} (hNe : Even N) (hN : 0 < N) {b Q : ℝ} (hb : 0 < b) (hQ : 0 ≤ Q)
    (hG : 0 < GN N Q) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf b (N - p)) :
    ∑ p ∈ E, cellWeight true (((N - p : ℕ) : ℝ) / N) ≤
      (1 / 4 : ℝ) * (⌊Q⌋₊ + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊) +
        (lenSumQ b N +
          (∑ r ∈ Nat.primesLE (Nat.sqrt N),
            maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * (r + lenR b N r) / N)) *
            (1 + (⌊Q⌋₊ : ℝ) ^ 2)) / GN N Q := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set E1 : Finset ℕ := E.filter (fun p : ℕ => (p : ℝ) ≤ Q)
  set E' : Finset ℕ := E.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Q)
  set E2 : Finset ℕ := E'.filter (fun p : ℕ => ((N - p).minFac : ℝ) ≤ Q)
  set E3 : Finset ℕ := E'.filter (fun p : ℕ => ¬ ((N - p).minFac : ℝ) ≤ Q)
  set w : ℕ → ℝ := fun p => cellWeight true (((N - p : ℕ) : ℝ) / N) with hw
  have hw4 : ∀ p, w p ≤ 1 / 4 := fun p => by
    simp only [hw, cellWeight, ↓reduceIte]
    nlinarith only [sq_nonneg (((N - p : ℕ) : ℝ) / N - 1 / 2)]
  have hs1 : ∑ p ∈ E, w p = ∑ p ∈ E1, w p + ∑ p ∈ E', w p := (sum_filter_add_sum_filter_not _ _ _).symm
  have hs2 : ∑ p ∈ E', w p = ∑ p ∈ E2, w p + ∑ p ∈ E3, w p := (sum_filter_add_sum_filter_not _ _ _).symm
  have hle_card : ∀ F : Finset ℕ, ∑ p ∈ F, w p ≤ (1 / 4 : ℝ) * F.card := fun F => by
    have := sum_le_sum (fun p (_ : p ∈ F) => hw4 p)
    simpa [mul_comm] using this
  have h1 : (E1.card : ℝ) ≤ ⌊Q⌋₊ := by
    exact_mod_cast card_le_floor (fun p hp => (hE p (mem_filter.mp hp).1).2.1)
      (fun p hp => (mem_filter.mp hp).2)
  have h2 : (E2.card : ℝ) ≤ (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊ := by
    exact_mod_cast card_le_floor_mul hb (fun p hp => hE p (mem_filter.mp (mem_filter.mp hp).1).1)
      (fun p hp => (mem_filter.mp hp).2)
  set R := Nat.primesLE (Nat.sqrt N)
  set c : ℝ := 1 + (⌊Q⌋₊ : ℝ) ^ 2 with hcdef
  have hmaps3 : ∀ p ∈ E3, (N - p).minFac ∈ R := by
    intro p hp
    have hpE := (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hr, -, hrq, hm, -⟩ := excl_decomp (hE p hpE).2.2
    have := (hE p hpE).1
    simp only [R, Nat.mem_primesLE]
    refine ⟨Nat.le_sqrt.2 ?_, hr⟩
    have : (N - p).minFac * (N - p).minFac ≤ (N - p).minFac * ((N - p) / (N - p).minFac) :=
      Nat.mul_le_mul_left _ hrq.le
    omega
  have hfib : ∀ r ∈ R, ∑ p ∈ E3.filter (fun p => (N - p).minFac = r), w p ≤
      (lenQR b N r + maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * (r + lenR b N r) / N) * c) / GN N Q := by
    intro r hrR
    have hr := Nat.prime_of_mem_primesLE hrR
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
    have hrN : (r : ℝ) * r ≤ N := by
      exact_mod_cast (Nat.mul_self_le_mul_self (Nat.le_of_mem_primesLE hrR)).trans (Nat.sqrt_le N)
    set F := E3.filter (fun p => (N - p).minFac = r)
    rw [le_div_iff₀ hG]
    have hlen0 : 0 ≤ lenR b N r := le_max_left _ _
    have hrT : (r : ℝ) * (r + lenR b N r) ≤ N := by
      unfold lenR
      rcases le_total (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) - r) 0 with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]
        have : min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) ≤ N / r := min_le_right _ _
        have : (r : ℝ) * (N / r) = N := by field_simp [hr0.ne']
        nlinarith only [hr0, ‹min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) ≤ N / r›, this]
    have hQ0' : 0 ≤ lenQR b N r := by
      set x₀ : ℝ := (r : ℝ) ^ 2 / N
      set x₁ : ℝ := (r : ℝ) * (r + lenR b N r) / N
      have hx0 : 0 ≤ x₀ := by positivity
      have hx01 : x₀ ≤ x₁ := by
        rw [div_le_div_iff_of_pos_right hN0]; nlinarith only [hr0, hlen0]
      have hx1 : x₁ ≤ 1 := (div_le_one hN0).mpr hrT
      have hAlg : lenQR b N r = (N : ℝ) / r * ((x₁ ^ 2 / 2 - x₁ ^ 3 / 3) - (x₀ ^ 2 / 2 - x₀ ^ 3 / 3)) := by
        unfold lenQR; simp only [x₀, x₁]; field_simp [hN0.ne', hr0.ne']; ring
      rw [hAlg]
      apply mul_nonneg (by positivity)
      have hfac : (x₁ ^ 2 / 2 - x₁ ^ 3 / 3) - (x₀ ^ 2 / 2 - x₀ ^ 3 / 3) =
          (x₁ - x₀) * (3 * (x₁ + x₀) - 2 * (x₁ ^ 2 + x₁ * x₀ + x₀ ^ 2)) / 6 := by ring
      rw [hfac]
      apply div_nonneg _ (by norm_num)
      apply mul_nonneg (by linarith)
      have h1 : x₁ ^ 2 ≤ x₁ := by nlinarith only [hx0, hx01, hx1]
      have h2 : x₀ ^ 2 ≤ x₀ := by nlinarith only [hx0, hx01, hx1]
      have h3 : x₁ * x₀ ≤ x₀ := by nlinarith only [hx0, hx01, hx1]
      linarith
    have hM0 : 0 ≤ maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * (r + lenR b N r) / N) := by
      refine maxQuadOn_nonneg (by positivity) ?_ ((div_le_one hN0).mpr hrT)
      rw [div_le_div_iff_of_pos_right hN0]; nlinarith only [hr0, hlen0]
    by_cases hrQ : Q < r
    swap
    · have : F = ∅ := by
        refine filter_false_of_mem (fun p hp heq => ?_)
        exact (mem_filter.mp hp).2 (heq ▸ (not_lt.mp hrQ))
      rw [this, sum_empty, zero_mul]
      have : 0 ≤ c := by positivity
      positivity
    have hfacts : ∀ p ∈ F, p < N ∧ p.Prime ∧ r * ((N - p) / r) = N - p ∧
        ((N - p) / r).Prime ∧ r < (N - p) / r ∧ (((N - p) / r : ℕ) : ℝ) ^ b < r ∧ ¬ (p : ℝ) ≤ Q := by
      intro p hp
      have hpF := mem_filter.mp hp
      have hp' := mem_filter.mp (mem_filter.mp hpF.1).1
      obtain ⟨hpN, hpp, hex⟩ := hE p hp'.1
      obtain ⟨-, hqp, hrq, hm, hqb⟩ := excl_decomp hex
      rw [hpF.2] at hqp hrq hm hqb
      exact ⟨hpN, hpp, hm, hqp, hrq, hqb, hp'.2⟩
    have hsum_img : ∑ p ∈ F, w p =
        ∑ q ∈ F.image (fun p => (N - p) / r), cellWeight true ((r : ℝ) * q / N) := by
      rw [sum_image (fun p hp p' hp' heq => by
        have e1 := (hfacts p hp).2.2.1
        have e2 := (hfacts p' hp').2.2.1
        have := (hfacts p hp).1
        have := (hfacts p' hp').1
        rw [heq] at e1
        omega)]
      refine sum_congr rfl (fun p hp => ?_)
      simp only [hw]
      congr 1
      rw [show ((N - p : ℕ) : ℝ) = (r : ℝ) * ((N - p) / r : ℕ) by
        exact_mod_cast (hfacts p hp).2.2.1.symm]
    rw [hsum_img]
    have hmain := quad_sum_mul_GN_le hNe hN hr hQ hrQ (F.image (fun p => (N - p) / r))
      (lenR b N r) hlen0 hrT
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hpN, hpp, hm, hqp, hrq, hqb, -⟩ := hfacts p hp
        constructor
        · exact_mod_cast hrq.le
        · have hq0 : (0 : ℝ) ≤ ((N - p) / r : ℕ) := Nat.cast_nonneg _
          have hA : (((N - p) / r : ℕ) : ℝ) ≤ (r : ℝ) ^ (1 / b) := by
            calc (((N - p) / r : ℕ) : ℝ) = ((((N - p) / r : ℕ) : ℝ) ^ b) ^ (1 / b) := by
                  rw [← Real.rpow_mul hq0, mul_one_div_cancel hb.ne', Real.rpow_one]
              _ ≤ (r : ℝ) ^ (1 / b) := Real.rpow_le_rpow (by positivity) hqb.le (by positivity)
          have hB : (((N - p) / r : ℕ) : ℝ) ≤ (N : ℝ) / r := by
            rw [le_div_iff₀ hr0]
            have : (N - p) / r * r ≤ N := by rw [mul_comm]; omega
            exact_mod_cast this
          have := le_min hA hB
          unfold lenR
          have := le_max_right 0 (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) - r)
          linarith)
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hpN, hpp, hm, hqp, hrq, hqb, hpQ⟩ := hfacts p hp
        have hNp : N - r * ((N - p) / r) = p := by omega
        refine ⟨hqp, hrQ.trans (by exact_mod_cast hrq), by omega, by rw [hNp]; exact hpp,
          by rw [hNp]; exact not_le.mp hpQ⟩)
    simpa only [lenQR, hcdef] using hmain
  have h3 : ∑ p ∈ E3, w p ≤
      (lenSumQ b N +
        (∑ r ∈ R, maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * (r + lenR b N r) / N)) * c) / GN N Q := by
    rw [← sum_fiberwise_of_maps_to hmaps3]
    refine (sum_le_sum hfib).trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, ← sum_mul, lenSumQ]
  have := hle_card E1
  have := hle_card E2
  show ∑ p ∈ E, w p ≤ _
  rw [hs1, hs2]
  linarith

end GoldbachBelowTwo.AllEvenExcl
