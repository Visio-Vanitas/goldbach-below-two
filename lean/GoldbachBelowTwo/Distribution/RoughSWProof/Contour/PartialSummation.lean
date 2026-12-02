import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Partial summation: `|L(s,χ)| ≤ j|s|/Re s` (Lemma `dist-rough-sw`, piece 1)

Paper (`distribution.tex`, proof of Lemma `dist-rough-sw`): "For a nonprincipal character
modulo `j`, partial summation gives `|L(s,χ)| ≤ j|s|/Re s` on `Re s > 0`."

Proved here (no premise): `norm_LFunction_le_mul_norm_div_re`.
The argument follows `RightHalfPlaneLandau.norm_LFunction_le_of_sixteenth_le_re` (k2 port),
with the sharp character-sum bound `‖∑_{n ≤ M} χ(n)‖ ≤ j` and the exact telescoping.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Contour

open Complex Set Filter Topology Metric MeasureTheory

noncomputable section

private lemma cpow_sub_eq_integral_of_pos' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {s : ℂ}
    (hs : s ≠ 0) :
    (x : ℂ) ^ (-s) - (y : ℂ) ^ (-s) = s * ∫ t in x..y, (t : ℂ) ^ (-s - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := Set.notMem_uIcc_of_lt hx (hx.trans_le hxy)
  have hr : (-s - 1) ≠ -1 := fun h => hs (by linear_combination -h)
  have hs' : -s ≠ 0 := neg_ne_zero.mpr hs
  rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
  have e : -s - 1 + 1 = -s := by ring
  rw [e, mul_div_assoc', eq_div_iff hs']
  ring

private lemma norm_cpow_sub_le_rpow_diff' {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      (‖s‖ / s.re) * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  rw [cpow_sub_eq_integral_of_pos' hx (by linarith) hs0, norm_mul]
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := Set.notMem_uIcc_of_lt hx (by linarith)
  have hint_norm : ‖∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)‖ ≤
      ∫ t in x..(x + 1), t ^ (-s.re - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht => ?_) ?_
    · have ht0 : 0 < t := lt_trans hx ht.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp
    · refine (continuousOn_id.rpow_const fun t ht => Or.inl ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact (lt_of_lt_of_le hx ht.1).ne'
  have hint_eq : ∫ t in x..(x + 1), t ^ (-s.re - 1) =
      (x ^ (-s.re) - (x + 1) ^ (-s.re)) / s.re := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have e : -s.re - 1 + 1 = -s.re := by ring
    rw [e, div_neg, ← neg_div, neg_sub]
  calc ‖s‖ * ‖∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * ((x ^ (-s.re) - (x + 1) ^ (-s.re)) / s.re) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans_eq hint_eq) (norm_nonneg _)
    _ = (‖s‖ / s.re) * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by ring

private lemma norm_cpow_sub_le_rpow_point' {a x : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxa : x ≤ a + 1) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hxpos : 0 < x := lt_of_lt_of_le ha hax
  rw [cpow_sub_eq_integral_of_pos' hxpos hxa hs0, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hC : ∀ t ∈ Set.uIoc x (a + 1), ‖(t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le hxa] at ht
    have hta : a ≤ t := le_trans hax ht.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le ha hta)]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos ha hta (by linarith)
  calc ‖∫ t in x..(a + 1), (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) * |a + 1 - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ a ^ (-s.re - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
        rw [abs_of_nonneg (by linarith)]; linarith
    _ = a ^ (-s.re - 1) := mul_one _

/-- Sharp character-sum bound: `‖∑_{1 ≤ n ≤ M} χ(n)‖ ≤ j` for nonprincipal `χ mod j`. -/
theorem norm_charSum_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  have hmod0 : ∑ n ∈ Finset.range q, χ (n : ZMod q) = 0 := by
    have hbij : Function.Bijective (fun i : Fin q => ((i : ℕ) : ZMod q)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => Fin.ext ?_, by simp [ZMod.card]⟩
      have h1 := congrArg ZMod.val hab
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h1
    rw [Finset.sum_range, Fintype.sum_bijective _ hbij (fun i => χ ((i : ℕ) : ZMod q)) χ
      (fun _ => rfl)]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hrange : ∀ K : ℕ, ‖∑ n ∈ Finset.range K, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih =>
      by_cases hK : K < q
      · calc ‖∑ n ∈ Finset.range K, χ (n : ZMod q)‖
            ≤ ∑ n ∈ Finset.range K, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun n _ => χ.norm_le_one _
          _ = K := by simp
          _ ≤ q := by exact_mod_cast hK.le
      · obtain ⟨K', rfl⟩ : ∃ K', K = q + K' := ⟨K - q, by omega⟩
        rw [Finset.sum_range_add, hmod0, zero_add]
        simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
        exact ih K' (by have := NeZero.pos q; omega)
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by have := NeZero.pos q; omega
    subst hq1
    apply hχ
    ext u
    have : u = 1 := Subsingleton.elim _ _
    simp [this]
  have hχ0 : χ ((0 : ℕ) : ZMod q) = 0 := by
    simpa using χ.map_zero' (by omega)
  have hsplit : ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) =
      (∑ n ∈ Finset.range (M + 1), χ (n : ZMod q)) - χ ((0 : ℕ) : ZMod q) := by
    have hI : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), zero_add, hI]
    ring
  rw [hsplit, hχ0, sub_zero]
  exact hrange (M + 1)

/-- **Piece 1** (paper: "partial summation gives `|L(s,χ)| ≤ j|s|/Re s` on `Re s > 0`"). -/
theorem norm_LFunction_le_mul_norm_div_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs_pos : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  let Ap : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)
  let dterm : ℂ → ℕ → ℂ := fun w n => Ap n * ((n : ℂ) ^ (-w) - ((n : ℂ) + 1) ^ (-w))
  let G : ℂ → ℂ := fun w => ∑' n : ℕ, dterm w n
  let B : ℝ := (q : ℝ)
  have hB : ∀ M : ℕ, ‖Ap M‖ ≤ B := norm_charSum_Icc_le χ hχ
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hdterm_zero : ∀ w : ℂ, dterm w 0 = 0 := fun w => by simp [dterm, Ap]
  have hdterm_le : ∀ {w : ℂ}, 0 < w.re → ∀ n : ℕ,
      ‖dterm w n‖ ≤ B * (‖w‖ * (n : ℝ) ^ (-w.re - 1)) := by
    intro w hw n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hdterm_zero, norm_zero]
      exact mul_nonneg hB0 (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have key := norm_cpow_sub_le_rpow_point' hx le_rfl (by linarith) hw
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [← hcast, Complex.ofReal_natCast] at key
      dsimp only [dterm]
      rw [norm_mul]
      exact mul_le_mul (hB n) key (norm_nonneg _) hB0
  have hsummable : ∀ {w : ℂ}, 0 < w.re → Summable (dterm w) := by
    intro w hw
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hdterm_le hw) ?_).of_norm
    exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left ‖w‖).mul_left B
  have hpart_id : ∀ (w : ℂ) (M : ℕ),
      ∑ n ∈ Finset.range (M + 1), dterm w n + Ap M * ((M : ℂ) + 1) ^ (-w) =
        ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * (n : ℂ) ^ (-w) := by
    intro w M
    induction M with
    | zero => simp [hdterm_zero, Ap]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ← ih]
      dsimp only [dterm, Ap]
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
    intro s0 hs0
    have hs0' : 0 < s0.re := hs0
    let U : Set ℂ := {w : ℂ | s0.re / 2 < w.re} ∩ ball 0 (‖s0‖ + 1)
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    have hs0U : s0 ∈ U := ⟨by show s0.re / 2 < s0.re; linarith, by simp⟩
    have hdiff : DifferentiableOn ℂ (fun w => ∑' n, dterm w n) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun n : ℕ => B * ((‖s0‖ + 1) * (n : ℝ) ^ (-(s0.re / 2) - 1)))
        (((Real.summable_nat_rpow.mpr (by linarith)).mul_left _).mul_left _) ?_ hUo ?_
      · intro n w hw
        have hw0 : w ≠ 0 := fun h => by
          have h1 : s0.re / 2 < w.re := hw.1
          rw [h, zero_re] at h1
          linarith
        refine DifferentiableAt.differentiableWithinAt ?_
        dsimp only [dterm]
        exact ((differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr hw0))).sub
          (differentiableAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr hw0)))).const_mul _
      · intro n w hw
        have h1 : s0.re / 2 < w.re := hw.1
        have h2 : ‖w‖ < ‖s0‖ + 1 := by simpa using hw.2
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [hdterm_zero, norm_zero]
          exact mul_nonneg hB0 (mul_nonneg (by positivity)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        · refine (hdterm_le (by linarith) n).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hB0
          exact mul_le_mul h2.le
            (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    exact (hdiff.differentiableAt (hUo.mem_nhds hs0U)).differentiableWithinAt
  have hL_eq_G : ∀ {w : ℂ}, 0 < w.re → DirichletCharacter.LFunction χ w = G w := by
    intro w hw
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
    have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hG_diff.analyticOnNhd hU
    have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] G := by
      have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
      have hsumL := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
      have ht1 := (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have ht_d := ((hsummable (by linarith : 0 < z.re)).hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
      have ht_rem : Tendsto (fun M : ℕ => Ap M * ((M : ℂ) + 1) ^ (-z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg : Tendsto (fun M : ℕ => B * ((M : ℝ) + 1) ^ (-z.re)) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul B
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hg
        have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hcast : ((M : ℂ) + 1) = (((M : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hM, Complex.neg_re]
        exact mul_le_mul_of_nonneg_right (hB M) (Real.rpow_nonneg hM.le _)
      have ht2 := (ht_d.add ht_rem).congr (hpart_id z)
      rw [add_zero] at ht2
      refine tendsto_nhds_unique (ht1.congr fun M => ?_) ht2
      dsimp only [Function.comp_apply]
      have hIcc_range : ∑ n ∈ Finset.range (M + 1), LSeries.term (χ ·) z n =
          ∑ n ∈ Finset.Icc 1 M, LSeries.term (χ ·) z n := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M),
          LSeries.term_zero, zero_add]
        have hI : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hI]
      rw [hIcc_range]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
    exact hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an
      (convex_halfSpace_re_gt 0).isPreconnected (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hw
  rw [hL_eq_G hs_pos]
  -- telescoping majorant, starting at `n = 1`
  have hsplitG : G s = dterm s 0 + ∑' i : ℕ, dterm s (i + 1) :=
    by
      have := ((hsummable hs_pos).sum_add_tsum_nat_add 1).symm
      simpa using this
  rw [hsplitG, hdterm_zero, zero_add]
  let maj : ℕ → ℝ := fun i => B * ((‖s‖ / s.re) *
    ((((i + 1 : ℕ) : ℝ)) ^ (-s.re) - (((i + 1 + 1 : ℕ) : ℝ)) ^ (-s.re)))
  have hterm_maj : ∀ i : ℕ, ‖dterm s (i + 1)‖ ≤ maj i := by
    intro i
    dsimp only [dterm, maj]
    rw [norm_mul]
    have hx : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have key := norm_cpow_sub_le_rpow_diff' hx hs_pos
    have hcast1 : (((i + 1 : ℕ) : ℂ) + 1) = ((((i + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; ring
    have hcast2 : (((i + 1 : ℕ) : ℝ) + 1) = ((i + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [← hcast1, Complex.ofReal_natCast, hcast2] at key
    exact mul_le_mul (hB (i + 1)) key (norm_nonneg _) hB0
  have hmaj_nn : ∀ i : ℕ, 0 ≤ maj i := by
    intro i
    dsimp only [maj]
    refine mul_nonneg hB0 (mul_nonneg (div_nonneg (norm_nonneg _) hs_pos.le) (sub_nonneg.mpr ?_))
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast (by omega : i + 1 ≤ i + 1 + 1)) (by linarith)
  have hpart_maj : ∀ n : ℕ, ∑ i ∈ Finset.range n, maj i ≤ B * (‖s‖ / s.re) := by
    intro n
    dsimp only [maj]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub']
    have h1 : (((0 + 1 : ℕ) : ℝ)) ^ (-s.re) = 1 := by simp
    have hend_nn : 0 ≤ (((n + 1 : ℕ) : ℝ)) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
    have hc_nn : 0 ≤ B * (‖s‖ / s.re) := mul_nonneg hB0 (div_nonneg (norm_nonneg _) hs_pos.le)
    rw [h1]
    calc B * ((‖s‖ / s.re) * (1 - (((n + 1 : ℕ) : ℝ)) ^ (-s.re)))
        = (B * (‖s‖ / s.re)) * (1 - (((n + 1 : ℕ) : ℝ)) ^ (-s.re)) := by ring
      _ ≤ (B * (‖s‖ / s.re)) * 1 := mul_le_mul_of_nonneg_left (by linarith) hc_nn
      _ = B * (‖s‖ / s.re) := mul_one _
  have hsf := summable_of_sum_range_le hmaj_nn hpart_maj
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_maj hsf
  have := (norm_tsum_le_tsum_norm hsn).trans
    ((Summable.tsum_le_tsum hterm_maj hsn hsf).trans (Real.tsum_le_of_sum_range_le hmaj_nn hpart_maj))
  calc _ ≤ B * (‖s‖ / s.re) := this
    _ = (q : ℝ) * ‖s‖ / s.re := by dsimp [B]; ring

end

end GoldbachBelowTwo.Distribution.RoughSWProof.Contour
