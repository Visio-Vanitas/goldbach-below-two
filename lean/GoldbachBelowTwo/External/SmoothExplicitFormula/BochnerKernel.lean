import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.ExponentialBounds
import GoldbachBelowTwo.External.SmoothExplicitFormula.KernelMellinDecay

/-!
# Bochner-Positive Log-Autocorrelation Smooth Kernel (`1 + 2`)

Constructs and certifies in Lean `v4.36.0` (zero `sorry`, zero custom `axiom`) an explicit
`C²` compactly supported log-autocorrelation kernel `bochnerKernel` (`δ = 1 / 50`,
`∫_0^1 Φ = 1`, `Φ_max = 47 / 10 ≤ 100 / 17`) together with its centered companion
`bochnerAuxKernel`:

1. **Autocorrelation Construction (`bochnerAuto`)**:
   - Base profile `bochnerBase v = (361 / 400 - v^2) * (1 + v^2)` on `[-19/20, 19/20]`;
   - Exact convolution identity `bochnerAuto w = ∫ v in (-19/20)..(19/20), f_ext v * f_ext (v + w)`;
   - Global `C²` regularity `ContDiff ℝ 2 bochnerAuto`, non-negativity, evenness, and monotony on `[0, 19/10]`.
2. **Admissible Normalized Kernel (`bochnerKernel`)**:
   - `bochnerKernel_admissible : External.SmoothedKernelAdmissible bochnerKernel (1 / 50)`;
   - `integral_bochnerKernel : ∫ u in (0 : ℝ)..1, bochnerKernel u = 1`;
   - `bochnerKernel_le : ∀ u, bochnerKernel u ≤ 47 / 10`;
   - `bochnerAuxKernel_one_le : bochnerAuxKernel 1 ≤ 3 / 2`.
3. **Factorized Mellin Transform & Critical-Line Bochner Positivity**:
   - `mellin_bochnerAuxKernel_eq`:
     `mellin bochnerAuxKernel s = (bochnerLaplace (s - 1/2) * bochnerLaplace (1/2 - s)) / bochnerNorm`;
   - `mellin_bochnerKernel_eq`:
     `mellin bochnerKernel s = exp ((s - 1/2) * (-39/20)) * mellin bochnerAuxKernel s`;
   - `norm_mellin_bochnerKernel_crit_eq`: along `s = 1/2 + γ * I`, `mellin bochnerAuxKernel s` is real
     and non-negative, and `‖mellin bochnerKernel (1/2 + γ * I)‖ = (mellin bochnerAuxKernel (1/2 + γ * I)).re`;
   - Explicit 0-, 1-, and 2-fold integration-by-parts bounds on `bochnerLaplace` across vertical
     and horizontal strips (`O(|y|⁻⁴)` decay for `mellin bochnerAuxKernel` and `mellin bochnerKernel`).
-/

namespace GoldbachBelowTwo.K2.SmoothExplicitFormula

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators

noncomputable section

/-! ### Part 1: Elementary Exponential Rational Enclosures -/

private lemma exp_one_bounds_rat :
    (2718281 / 1000000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (2718282 / 1000000 : ℝ) := by
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

private lemma exp_rat_le_of_pow {p q : ℕ} (hq : 0 < q) {B : ℝ} (hB : 0 ≤ B)
    (hpow : (2718282 / 1000000 : ℝ) ^ p ≤ B ^ q) :
    Real.exp ((p : ℝ) / (q : ℝ)) ≤ B := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : (Real.exp ((p : ℝ) / (q : ℝ))) ^ q = (Real.exp 1) ^ p := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp [hqR.ne']
  have h2 : (Real.exp 1) ^ p ≤ (2718282 / 1000000 : ℝ) ^ p :=
    pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_bounds_rat.2.le p
  have h3 : (Real.exp ((p : ℝ) / (q : ℝ))) ^ q ≤ B ^ q := by linarith
  by_contra hlt
  push Not at hlt
  have h4 : B ^ q < (Real.exp ((p : ℝ) / (q : ℝ))) ^ q := pow_lt_pow_left₀ hlt hB hq.ne'
  linarith

private lemma exp_77_20_lt_50 : Real.exp (77 / 20 : ℝ) < 50 := by
  have hle : Real.exp (77 / 20 : ℝ) ≤ (49 : ℝ) := by
    simpa using exp_rat_le_of_pow (p := 77) (q := 20) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma one_fiftieth_lt_exp_neg_77_20 : (1 / 50 : ℝ) < Real.exp (-(77 / 20 : ℝ)) := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos _) exp_77_20_lt_50

private lemma exp_neg_one_twentieth_lt_49_50 : Real.exp (-(1 / 20 : ℝ)) < 49 / 50 := by
  have h1 : (21 / 20 : ℝ) ≤ Real.exp (1 / 20 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
  have h2 : (50 / 49 : ℝ) < Real.exp (1 / 20 : ℝ) := lt_of_lt_of_le (by norm_num) h1
  have h3 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 50 / 49) h2
  rw [ ← Real.exp_neg] at h3
  simpa using h3

private lemma exp_19_40_le : Real.exp (19 / 40 : ℝ) ≤ 160802 / 100000 := by
  simpa using exp_rat_le_of_pow (p := 19) (q := 40) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_neg_19_40_ge : (100000 / 160802 : ℝ) ≤ Real.exp (-(19 / 40 : ℝ)) := by
  rw [Real.exp_neg]
  have h := inv_anti₀ (Real.exp_pos _) exp_19_40_le
  simpa using h

private lemma exp_39_40_le : Real.exp (39 / 40 : ℝ) ≤ 265117 / 100000 := by
  simpa using exp_rat_le_of_pow (p := 39) (q := 40) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_neg_39_40_ge : (100000 / 265117 : ℝ) ≤ Real.exp (-(39 / 40 : ℝ)) := by
  rw [Real.exp_neg]
  have h := inv_anti₀ (Real.exp_pos _) exp_39_40_le
  simpa using h

private lemma exp_19_20_le : Real.exp (19 / 20 : ℝ) ≤ 13 / 5 := by
  simpa using exp_rat_le_of_pow (p := 19) (q := 20) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_19_20_ge : (2585 / 1000 : ℝ) ≤ Real.exp (19 / 20 : ℝ) := by
  have h1 : (2585 / 1000 : ℝ) ^ (20 : ℕ) ≤ (2718281 / 1000000 : ℝ) ^ (19 : ℕ) := by norm_num
  have h2 : (2718281 / 1000000 : ℝ) ^ (19 : ℕ) ≤ (Real.exp 1) ^ (19 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) exp_one_bounds_rat.1.le 19
  have h3 : (Real.exp 1) ^ (19 : ℕ) = (Real.exp (19 / 20 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; norm_num
  have h4 : (2585 / 1000 : ℝ) ^ (20 : ℕ) ≤ (Real.exp (19 / 20 : ℝ)) ^ (20 : ℕ) := by linarith
  by_contra hlt
  push Not at hlt
  have h5 : (Real.exp (19 / 20 : ℝ)) ^ (20 : ℕ) < (2585 / 1000 : ℝ) ^ (20 : ℕ) :=
    pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
  linarith

/-! ### Part 2: Base Quartic Profile & Exact Autocorrelation Polynomial -/

/-- Even concave quartic profile `(361/400 - v^2) * (1 + v^2)` on `[-19/20, 19/20]`. -/
def bochnerBase (v : ℝ) : ℝ :=
  (361 / 400 - v ^ 2) * (1 + v ^ 2)

/-- Compactly supported extension of `bochnerBase` to `ℝ`. -/
def bochnerBaseExt (v : ℝ) : ℝ :=
  if |v| ≤ 19 / 20 then bochnerBase v else 0

lemma bochnerBase_even (v : ℝ) : bochnerBase (-v) = bochnerBase v := by
  unfold bochnerBase; ring

lemma bochnerBaseExt_even (v : ℝ) : bochnerBaseExt (-v) = bochnerBaseExt v := by
  unfold bochnerBaseExt
  rw [abs_neg, bochnerBase_even]

lemma bochnerBase_at_edge : bochnerBase (19 / 20) = 0 ∧ bochnerBase (-(19 / 20)) = 0 := by
  unfold bochnerBase; constructor <;> norm_num

lemma bochnerBaseExt_nonneg (v : ℝ) : 0 ≤ bochnerBaseExt v := by
  unfold bochnerBaseExt bochnerBase
  split_ifs with h
  · have hv2 : v ^ 2 ≤ 361 / 400 := by
      have h1 := abs_le.mp h
      nlinarith
    nlinarith [sq_nonneg v]
  · exact le_rfl

lemma continuous_bochnerBaseExt : Continuous bochnerBaseExt := by
  have heq : bochnerBaseExt = fun v =>
      if v ∈ Iic (19 / 20 : ℝ) then
        (if v ∈ Iic (-(19 / 20 : ℝ)) then (0 : ℝ) else bochnerBase v)
      else 0 := by
    ext v
    unfold bochnerBaseExt
    simp only [mem_Iic]
    rcases le_or_gt v (-(19 / 20 : ℝ)) with hlo | hlo
    · rcases eq_or_lt_of_le hlo with rfl | hlt
      · norm_num [bochnerBase]
      · have habs : ¬ |v| ≤ 19 / 20 := by
          rw [abs_of_neg (by linarith)]; linarith
        simp [habs, hlo, show v ≤ 19 / 20 by linarith]
    · rcases le_or_gt v (19 / 20 : ℝ) with hhi | hhi
      · have habs : |v| ≤ 19 / 20 := abs_le.mpr ⟨hlo.le, hhi⟩
        simp [habs, hhi, not_le.mpr hlo]
      · have habs : ¬ |v| ≤ 19 / 20 := by
          rw [abs_of_pos (by linarith)]; linarith
        simp [habs, not_le.mpr hhi]
  rw [heq]
  have hc_base : Continuous bochnerBase := by unfold bochnerBase; fun_prop
  have hc_inner : Continuous (fun v : ℝ => if v ∈ Iic (-(19 / 20 : ℝ)) then (0 : ℝ) else bochnerBase v) := by
    refine Continuous.if_le continuous_const hc_base continuous_id continuous_const ?_
    intro x hx
    have hx' : x = -(19 / 20 : ℝ) := hx
    rw [hx', bochnerBase_at_edge.2]
  refine Continuous.if_le hc_inner continuous_const continuous_id continuous_const ?_
  intro x hx
  have hx' : x = (19 / 20 : ℝ) := hx
  simp [hx', bochnerBase_at_edge.1]

lemma hasCompactSupport_bochnerBaseExt : HasCompactSupport bochnerBaseExt := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(19 / 20 : ℝ)) (b := 19 / 20)) fun v hv => ?_
  unfold bochnerBaseExt
  rw [if_neg]
  intro habs
  exact hv (abs_le.mp habs)

/-- Exact degree-9 polynomial representation of `(bochnerBase ⋆ bochnerBase)(w)` for `w ∈ [0, 19/10]`. -/
def bochnerAutoPoly (w : ℝ) : ℝ :=
  10787672511379 / 10080000000000 - (20703047843 / 11200000000) * w ^ 2 +
    (209062681 / 96000000) * w ^ 3 - (5398033 / 4000000) * w ^ 4 +
    (577093 / 1600000) * w ^ 5 - (13 / 7000) * w ^ 7 - (1 / 630) * w ^ 9

/-- Quotient polynomial `bochnerAutoPoly w / (19/10 - w)^3`. -/
private def bochnerAutoQuot (w : ℝ) : ℝ :=
  1572776281 / 10080000000 + (82777699 / 336000000) * w -
    (341689 / 33600000) * w ^ 2 + (75259 / 630000) * w ^ 3 +
    (761 / 21000) * w ^ 4 + (19 / 2100) * w ^ 5 + (1 / 630) * w ^ 6

private lemma bochnerAutoPoly_factor (w : ℝ) :
    bochnerAutoPoly w = (19 / 10 - w) ^ 3 * bochnerAutoQuot w := by
  unfold bochnerAutoPoly bochnerAutoQuot; ring

/-- Smooth symmetric `|w|^3` spline `posCube w + posCube (-w)`. -/
private def absCube (w : ℝ) : ℝ :=
  posCube w + posCube (-w)

private lemma contDiff_two_absCube : ContDiff ℝ 2 absCube :=
  contDiff_two_posCube.add (contDiff_two_posCube.comp contDiff_neg)

private lemma absCube_eq_abs_pow_three (w : ℝ) : absCube w = |w| ^ 3 := by
  unfold absCube posCube
  rcases le_or_gt 0 w with hw | hw
  · rcases eq_or_lt_of_le hw with rfl | hpos
    · norm_num
    · have hnw : ¬ 0 ≤ -w := by linarith
      simp [hw, hnw, abs_of_pos hpos]
  · have hnw : 0 ≤ -w := by linarith
    simp [not_le.mpr hw, hnw, abs_of_neg hw]

private def bochnerAutoCore (w : ℝ) : ℝ :=
  10787672511379 / 10080000000000 - (20703047843 / 11200000000) * w ^ 2 +
    (209062681 / 96000000) * absCube w - (5398033 / 4000000) * w ^ 4 +
    (577093 / 1600000) * (w ^ 2 * absCube w) - (13 / 7000) * (w ^ 4 * absCube w) -
    (1 / 630) * (w ^ 6 * absCube w)

/-- Globally `C²` compactly supported autocorrelation `bochnerBaseExt ⋆ bochnerBaseExt`. -/
def bochnerAuto (w : ℝ) : ℝ :=
  bochnerAutoCore w +
    posCube (w - 19 / 10) * bochnerAutoQuot w +
    posCube (-w - 19 / 10) * bochnerAutoQuot (-w)

theorem contDiff_two_bochnerAuto : ContDiff ℝ 2 bochnerAuto := by
  have hc_core : ContDiff ℝ 2 bochnerAutoCore := by
    unfold bochnerAutoCore
    have h2 : ContDiff ℝ 2 (fun w : ℝ => w ^ 2) := contDiff_id.pow 2
    have h4 : ContDiff ℝ 2 (fun w : ℝ => w ^ 4) := contDiff_id.pow 4
    have h6 : ContDiff ℝ 2 (fun w : ℝ => w ^ 6) := contDiff_id.pow 6
    have ha := contDiff_two_absCube
    exact ((((((contDiff_const.sub (contDiff_const.mul h2)).add (contDiff_const.mul ha)).sub
      (contDiff_const.mul h4)).add (contDiff_const.mul (h2.mul ha))).sub
      (contDiff_const.mul (h4.mul ha))).sub (contDiff_const.mul (h6.mul ha)))
  have hc_quot : ContDiff ℝ 2 bochnerAutoQuot := by unfold bochnerAutoQuot; fun_prop
  have hc1 : ContDiff ℝ 2 (fun w : ℝ => posCube (w - 19 / 10) * bochnerAutoQuot w) :=
    (contDiff_two_posCube.comp (contDiff_id.sub contDiff_const)).mul hc_quot
  have hc2 : ContDiff ℝ 2 (fun w : ℝ => posCube (-w - 19 / 10) * bochnerAutoQuot (-w)) :=
    (contDiff_two_posCube.comp (contDiff_neg.sub contDiff_const)).mul (hc_quot.comp contDiff_neg)
  unfold bochnerAuto
  exact (hc_core.add hc1).add hc2

private lemma bochnerAutoCore_eq_poly_abs (w : ℝ) :
    bochnerAutoCore w = bochnerAutoPoly |w| := by
  unfold bochnerAutoCore bochnerAutoPoly
  rw [absCube_eq_abs_pow_three]
  have h2 : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
  have h4 : w ^ 4 = |w| ^ 4 := by calc w ^ 4 = (w ^ 2) ^ 2 := by ring
    _ = (|w| ^ 2) ^ 2 := by rw [h2]
    _ = |w| ^ 4 := by ring
  have h6 : w ^ 6 = |w| ^ 6 := by calc w ^ 6 = (w ^ 2) ^ 3 := by ring
    _ = (|w| ^ 2) ^ 3 := by rw [h2]
    _ = |w| ^ 6 := by ring
  rw [h2, h4, h6]
  ring

theorem bochnerAuto_even (w : ℝ) : bochnerAuto (-w) = bochnerAuto w := by
  unfold bochnerAuto
  rw [bochnerAutoCore_eq_poly_abs, bochnerAutoCore_eq_poly_abs, abs_neg, neg_neg]
  ring

theorem bochnerAuto_eq_ite (w : ℝ) :
    bochnerAuto w = if |w| ≤ 19 / 10 then bochnerAutoPoly |w| else 0 := by
  unfold bochnerAuto
  rw [bochnerAutoCore_eq_poly_abs]
  split_ifs with h
  · have h1 := (abs_le.mp h).2
    have h2 := (abs_le.mp h).1
    have hp1 : posCube (w - 19 / 10) = 0 := by
      unfold posCube
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · norm_num
      · simp [not_le.mpr (show w - 19 / 10 < 0 by linarith)]
    have hp2 : posCube (-w - 19 / 10) = 0 := by
      unfold posCube
      rcases eq_or_lt_of_le h2 with h_eq | hlt
      · have hw_eq : w = -(19 / 10 : ℝ) := h_eq.symm
        rw [hw_eq]; norm_num
      · simp [not_le.mpr (show -w - 19 / 10 < 0 by linarith)]
    rw [hp1, hp2]; ring
  · push Not at h
    rcases lt_or_ge w 0 with hw_neg | hw_nn
    · rw [abs_of_neg hw_neg] at h ⊢
      have hp1 : posCube (w - 19 / 10) = 0 := by
        unfold posCube; simp [not_le.mpr (show w - 19 / 10 < 0 by linarith)]
      have hp2 : posCube (-w - 19 / 10) = (-w - 19 / 10) ^ 3 := by
        unfold posCube; simp [show 0 ≤ -w - 19 / 10 by linarith]
      rw [hp1, hp2, bochnerAutoPoly_factor (-w)]; ring
    · rw [abs_of_nonneg hw_nn] at h ⊢
      have hp1 : posCube (w - 19 / 10) = (w - 19 / 10) ^ 3 := by
        unfold posCube; simp [show 0 ≤ w - 19 / 10 by linarith]
      have hp2 : posCube (-w - 19 / 10) = 0 := by
        unfold posCube; simp [not_le.mpr (show -w - 19 / 10 < 0 by linarith)]
      rw [hp1, hp2, bochnerAutoPoly_factor w]; ring

private def bochnerConvAntideriv (w v : ℝ) : ℝ :=
  (((130321 / 160000 : ℝ) + (-14079 / 160000 : ℝ) * w ^ 2 + (-361 / 400 : ℝ) * w ^ 4) / (1 : ℝ)) * v ^ 1 +
    (((-14079 / 80000 : ℝ) * w + (-361 / 100 : ℝ) * w ^ 3) / (2 : ℝ)) * v ^ 2 +
    (((-14079 / 80000 : ℝ) + (-864879 / 160000 : ℝ) * w ^ 2 + (39 / 400 : ℝ) * w ^ 4) / (3 : ℝ)) * v ^ 3 +
    (((-287279 / 80000 : ℝ) * w + (39 / 100 : ℝ) * w ^ 3) / (4 : ℝ)) * v ^ 4 +
    (((-287279 / 160000 : ℝ) + (273 / 400 : ℝ) * w ^ 2 + (1 : ℝ) * w ^ 4) / (5 : ℝ)) * v ^ 5 +
    (((117 / 200 : ℝ) * w + (4 : ℝ) * w ^ 3) / (6 : ℝ)) * v ^ 6 +
    (((39 / 200 : ℝ) + (6 : ℝ) * w ^ 2) / (7 : ℝ)) * v ^ 7 +
    (((4 : ℝ) * w) / (8 : ℝ)) * v ^ 8 +
    (((1 : ℝ)) / (9 : ℝ)) * v ^ 9

private lemma integral_bochnerBase_conv_nonneg {w : ℝ} (_hw0 : 0 ≤ w) (_hw1 : w ≤ 19 / 10) :
    ∫ v in (-(19 / 20) : ℝ)..(19 / 20 - w), bochnerBase v * bochnerBase (v + w) =
      bochnerAutoPoly w := by
  have hd : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20 - w),
      HasDerivAt (bochnerConvAntideriv w) (bochnerBase v * bochnerBase (v + w)) v := by
    intro v _
    unfold bochnerConvAntideriv bochnerBase
    let c1 : ℝ := ((130321 / 160000 : ℝ) + (-14079 / 160000 : ℝ) * w ^ 2 + (-361 / 400 : ℝ) * w ^ 4) / (1 : ℝ)
    let c2 : ℝ := ((-14079 / 80000 : ℝ) * w + (-361 / 100 : ℝ) * w ^ 3) / (2 : ℝ)
    let c3 : ℝ := ((-14079 / 80000 : ℝ) + (-864879 / 160000 : ℝ) * w ^ 2 + (39 / 400 : ℝ) * w ^ 4) / (3 : ℝ)
    let c4 : ℝ := ((-287279 / 80000 : ℝ) * w + (39 / 100 : ℝ) * w ^ 3) / (4 : ℝ)
    let c5 : ℝ := ((-287279 / 160000 : ℝ) + (273 / 400 : ℝ) * w ^ 2 + (1 : ℝ) * w ^ 4) / (5 : ℝ)
    let c6 : ℝ := ((117 / 200 : ℝ) * w + (4 : ℝ) * w ^ 3) / (6 : ℝ)
    let c7 : ℝ := ((39 / 200 : ℝ) + (6 : ℝ) * w ^ 2) / (7 : ℝ)
    let c8 : ℝ := ((4 : ℝ) * w) / (8 : ℝ)
    let c9 : ℝ := ((1 : ℝ)) / (9 : ℝ)
    have hsum := (((((((((hasDerivAt_pow 1 v).const_mul c1).fun_add
      ((hasDerivAt_pow 2 v).const_mul c2)).fun_add
      ((hasDerivAt_pow 3 v).const_mul c3)).fun_add
      ((hasDerivAt_pow 4 v).const_mul c4)).fun_add
      ((hasDerivAt_pow 5 v).const_mul c5)).fun_add
      ((hasDerivAt_pow 6 v).const_mul c6)).fun_add
      ((hasDerivAt_pow 7 v).const_mul c7)).fun_add
      ((hasDerivAt_pow 8 v).const_mul c8)).fun_add
      ((hasDerivAt_pow 9 v).const_mul c9)
    exact hsum.congr_deriv (by dsimp [c1, c2, c3, c4, c5, c6, c7, c8, c9]; ring)
  have hint : IntervalIntegrable (fun v => bochnerBase v * bochnerBase (v + w))
      volume (-(19 / 20)) (19 / 20 - w) := by
    unfold bochnerBase
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold bochnerConvAntideriv bochnerAutoPoly
  ring

/-- Exact convolution identity `bochnerAuto w = ∫_{\mathbb{R}} bochnerBaseExt v * bochnerBaseExt (v + w) dv`. -/
theorem bochnerAuto_eq_integral_real (w : ℝ) :
    bochnerAuto w = ∫ v : ℝ, bochnerBaseExt v * bochnerBaseExt (v + w) := by
  have hsupp_eq : ∫ v : ℝ, bochnerBaseExt v * bochnerBaseExt (v + w) =
      ∫ v in (-(19 / 20) : ℝ)..(19 / 20), bochnerBaseExt v * bochnerBaseExt (v + w) := by
    have hle : (-(19 / 20) : ℝ) ≤ 19 / 20 := by norm_num
    rw [intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
    have habs : ¬ |v| ≤ 19 / 20 := fun ha => hv (abs_le.mp ha)
    unfold bochnerBaseExt
    rw [ite_eq_right_iff.mpr (fun h => (habs h).elim), zero_mul]
  rw [hsupp_eq]
  have hnonneg_case : ∀ u : ℝ, 0 ≤ u →
      bochnerAuto u = ∫ v in (-(19 / 20) : ℝ)..(19 / 20), bochnerBaseExt v * bochnerBaseExt (v + u) := by
    intro u hu
    rw [bochnerAuto_eq_ite, abs_of_nonneg hu]
    split_ifs with hu_hi
    · have hc : Continuous (fun v : ℝ => bochnerBaseExt v * bochnerBaseExt (v + u)) :=
        continuous_bochnerBaseExt.mul (continuous_bochnerBaseExt.comp (continuous_id.add continuous_const))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-(19 / 20)) (19 / 20 - u))
        (hc.intervalIntegrable (19 / 20 - u) (19 / 20))]
      have h1 : ∫ v in (-(19 / 20) : ℝ)..(19 / 20 - u), bochnerBaseExt v * bochnerBaseExt (v + u) =
          ∫ v in (-(19 / 20) : ℝ)..(19 / 20 - u), bochnerBase v * bochnerBase (v + u) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le (by linarith)] at hv
        unfold bochnerBaseExt
        have hv_abs : |v| ≤ 19 / 20 := abs_le.mpr ⟨hv.1, by linarith [hv.2]⟩
        have hvu_abs : |v + u| ≤ 19 / 20 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
        simp [hv_abs, hvu_abs]
      have h2 : ∫ v in (19 / 20 - u : ℝ)..(19 / 20), bochnerBaseExt v * bochnerBaseExt (v + u) = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by linarith)] at hv
        rcases eq_or_lt_of_le hv.1 with rfl | hlt
        · unfold bochnerBaseExt
          have he : 19 / 20 - u + u = (19 / 20 : ℝ) := by ring
          rw [he]
          simp [bochnerBase_at_edge.1]
        · unfold bochnerBaseExt
          have habs : ¬ |v + u| ≤ 19 / 20 := by
            rw [abs_of_pos (by linarith)]; linarith
          simp [habs]
      rw [h1, h2, add_zero, integral_bochnerBase_conv_nonneg hu hu_hi]
    · push Not at hu_hi
      symm
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num)] at hv
      unfold bochnerBaseExt
      have habs : ¬ |v + u| ≤ 19 / 20 := by
        rw [abs_of_pos (by linarith [hv.1])]; linarith [hv.1]
      simp [habs]
  rcases le_or_gt 0 w with hw | hw
  · exact hnonneg_case w hw
  · rw [← bochnerAuto_even, hnonneg_case (-w) (by linarith)]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ => bochnerBaseExt x * bochnerBaseExt (x + -w)) (a := -(19 / 20 : ℝ)) (b := 19 / 20)
    rw [neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have he : -v + -w = -(v + w) := by ring
    rw [he, bochnerBaseExt_even, bochnerBaseExt_even]

theorem bochnerAuto_nonneg (w : ℝ) : 0 ≤ bochnerAuto w := by
  rw [bochnerAuto_eq_integral_real]
  exact integral_nonneg fun v => mul_nonneg (bochnerBaseExt_nonneg v) (bochnerBaseExt_nonneg _)

private def bochnerAutoDeriv (w : ℝ) : ℝ :=
  -(20703047843 / 5600000000) * w + (209062681 / 32000000) * w ^ 2 -
    (5398033 / 1000000) * w ^ 3 + (2885465 / 1600000) * w ^ 4 -
    (91 / 7000) * w ^ 6 - (1 / 70) * w ^ 8

private def bochnerAutoDerivQuot (w : ℝ) : ℝ :=
  -(57349163 / 56000000) + (8195727 / 11200000) * w - (15447 / 35000) * w ^ 2 -
    (587 / 3500) * w ^ 3 - (19 / 350) * w ^ 4 - (1 / 70) * w ^ 5

private lemma hasDerivAt_bochnerAutoPoly (w : ℝ) :
    HasDerivAt bochnerAutoPoly (bochnerAutoDeriv w) w := by
  unfold bochnerAutoPoly bochnerAutoDeriv
  have h := ((((((hasDerivAt_const w (10787672511379 / 10080000000000 : ℝ)).fun_sub
    ((hasDerivAt_pow 2 w).const_mul (20703047843 / 11200000000 : ℝ))).fun_add
    ((hasDerivAt_pow 3 w).const_mul (209062681 / 96000000 : ℝ))).fun_sub
    ((hasDerivAt_pow 4 w).const_mul (5398033 / 4000000 : ℝ))).fun_add
    ((hasDerivAt_pow 5 w).const_mul (577093 / 1600000 : ℝ))).fun_sub
    ((hasDerivAt_pow 7 w).const_mul (13 / 7000 : ℝ))).fun_sub
    ((hasDerivAt_pow 9 w).const_mul (1 / 630 : ℝ))
  exact h.congr_deriv (by ring)

private lemma bochnerAutoDeriv_nonpos {w : ℝ} (hw0 : 0 ≤ w) (_hw1 : w ≤ 19 / 10) :
    bochnerAutoDeriv w ≤ 0 := by
  have hfac : bochnerAutoDeriv w = w * (19 / 10 - w) ^ 2 * bochnerAutoDerivQuot w := by
    unfold bochnerAutoDeriv bochnerAutoDerivQuot; ring
  have hq_neg : bochnerAutoDerivQuot w ≤ 0 := by
    unfold bochnerAutoDerivQuot
    nlinarith [sq_nonneg (w - 5 / 6), pow_nonneg hw0 3, pow_nonneg hw0 4, pow_nonneg hw0 5]
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw0 (sq_nonneg _)) hq_neg

theorem antitoneOn_bochnerAutoPoly : AntitoneOn bochnerAutoPoly (Icc 0 (19 / 10)) := by
  have hd : Differentiable ℝ bochnerAutoPoly := fun w => (hasDerivAt_bochnerAutoPoly w).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (19 / 10)) hd.continuous.continuousOn
    hd.differentiableOn fun w hw => ?_
  rw [interior_Icc] at hw
  rw [(hasDerivAt_bochnerAutoPoly w).deriv]
  exact bochnerAutoDeriv_nonpos hw.1.le hw.2.le

/-! ### Part 3: Normalization Constant, `bochnerKernel`, & `SmoothedKernelAdmissible` -/

/-- Exact Laplace transform of `bochnerBase` on `[-19/20, 19/20]`. -/
def bochnerLaplace (z : ℂ) : ℂ :=
  ∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBase v : ℂ)

/-- Real normalization integral `∫_{-19/20}^{19/20} exp(v/2) bochnerBase v dv`. -/
def bochnerHalfIntegral : ℝ :=
  ∫ v in (-(19 / 20) : ℝ)..(19 / 20), Real.exp (v / 2) * bochnerBase v

/-- Exact `L¹` normalization constant `exp(-39/40) * bochnerHalfIntegral^2`. -/
def bochnerNorm : ℝ :=
  Real.exp (-(39 / 40 : ℝ)) * bochnerHalfIntegral ^ 2

private def bochnerHalfAntideriv (v : ℝ) : ℝ :=
  Real.exp (v / 2) * (-153551 / 200 + (19239 / 50) * v - (19239 / 200) * v ^ 2 + 16 * v ^ 3 - 2 * v ^ 4)

private lemma bochnerHalfIntegral_eq_closed :
    bochnerHalfIntegral =
      (1235459 / 1000 : ℝ) * Real.exp (-(19 / 40 : ℝ)) -
        (476941 / 1000 : ℝ) * Real.exp (19 / 40 : ℝ) := by
  unfold bochnerHalfIntegral
  have hd : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20),
      HasDerivAt bochnerHalfAntideriv (Real.exp (v / 2) * bochnerBase v) v := by
    intro v _
    unfold bochnerHalfAntideriv bochnerBase
    have he : HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (Real.exp (v / 2) * (1 / 2)) v := by
      simpa using ((hasDerivAt_id v).div_const (2 : ℝ)).exp
    have hp : HasDerivAt
        (fun x : ℝ => -153551 / 200 + (19239 / 50) * x - (19239 / 200) * x ^ 2 + 16 * x ^ 3 - 2 * x ^ 4)
        (19239 / 50 - (19239 / 100) * v + 48 * v ^ 2 - 8 * v ^ 3) v := by
      have h1 := ((((hasDerivAt_const v (-153551 / 200 : ℝ)).fun_add
        ((hasDerivAt_id v).const_mul (19239 / 50 : ℝ))).fun_sub
        ((hasDerivAt_pow 2 v).const_mul (19239 / 200 : ℝ))).fun_add
        ((hasDerivAt_pow 3 v).const_mul 16)).fun_sub ((hasDerivAt_pow 4 v).const_mul 2)
      exact h1.congr_deriv (by simp; ring)
    exact (he.fun_mul hp).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun v => Real.exp (v / 2) * bochnerBase v) volume (-(19 / 20)) (19 / 20) := by
    unfold bochnerBase
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold bochnerHalfAntideriv
  have h1 : (19 / 20 : ℝ) / 2 = 19 / 40 := by norm_num
  have h2 : (-(19 / 20) : ℝ) / 2 = -(19 / 40 : ℝ) := by norm_num
  rw [h1, h2]
  ring

theorem bochnerNorm_ge : (718 / 1000 : ℝ) ≤ bochnerNorm := by
  have hhalf_lb : (138 / 100 : ℝ) ≤ bochnerHalfIntegral := by
    rw [bochnerHalfIntegral_eq_closed]
    linarith [exp_neg_19_40_ge, exp_19_40_le]
  have hsq : (138 / 100 : ℝ) ^ 2 ≤ bochnerHalfIntegral ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf_lb 2
  unfold bochnerNorm
  have hm := mul_le_mul exp_neg_39_40_ge hsq (by positivity) (Real.exp_pos _).le
  linarith

theorem bochnerNorm_pos : 0 < bochnerNorm :=
  lt_of_lt_of_le (by norm_num) bochnerNorm_ge

/-- Normalized Bochner-positive smooth kernel on `[1/50, 49/50]` (`∫_0^1 Φ = 1`). -/
def bochnerKernel (u : ℝ) : ℝ :=
  if 0 < u then u ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log u + 39 / 20) / bochnerNorm else 0

/-- Centered companion kernel `t^{-1/2} bochnerAuto (log t) / bochnerNorm` on `[exp(-19/10), exp(19/10)]`. -/
def bochnerAuxKernel (t : ℝ) : ℝ :=
  if 0 < t then t ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log t) / bochnerNorm else 0

theorem bochnerKernel_nonneg (u : ℝ) : 0 ≤ bochnerKernel u := by
  unfold bochnerKernel
  split_ifs with hu
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (bochnerAuto_nonneg _)) bochnerNorm_pos.le
  · exact le_rfl

theorem bochnerAuxKernel_nonneg (t : ℝ) : 0 ≤ bochnerAuxKernel t := by
  unfold bochnerAuxKernel
  split_ifs with ht
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (bochnerAuto_nonneg _)) bochnerNorm_pos.le
  · exact le_rfl

theorem bochnerAuxKernel_one_le : bochnerAuxKernel 1 ≤ 3 / 2 := by
  unfold bochnerAuxKernel
  rw [if_pos zero_lt_one, Real.one_rpow, one_mul, Real.log_one, bochnerAuto_eq_ite, abs_zero,
    if_pos (by norm_num)]
  have hp0 : bochnerAutoPoly 0 = 10787672511379 / 10080000000000 := by
    unfold bochnerAutoPoly; norm_num
  rw [hp0, div_le_iff₀ bochnerNorm_pos]
  linarith [bochnerNorm_ge]

theorem bochnerKernel_supp_lo_exp {u : ℝ} (hu : u ≤ Real.exp (-(77 / 20 : ℝ))) :
    bochnerKernel u = 0 := by
  unfold bochnerKernel
  split_ifs with hpos
  · rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [Real.log_exp, bochnerAuto_eq_ite]
      have hw : -(77 / 20 : ℝ) + 39 / 20 = -(19 / 10 : ℝ) := by norm_num
      rw [hw, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 10)]
      simp [bochnerAutoPoly_factor]
    · have hlog : Real.log u < -(77 / 20 : ℝ) := (Real.log_lt_iff_lt_exp hpos).mpr hlt
      have hnot : ¬ |Real.log u + 39 / 20| ≤ 19 / 10 := by
        intro habs
        have h1 := (abs_le.mp habs).1
        linarith
      rw [bochnerAuto_eq_ite]
      simp [hnot]
  · rfl

theorem bochnerKernel_supp_hi_exp {u : ℝ} (hu : Real.exp (-(1 / 20 : ℝ)) ≤ u) :
    bochnerKernel u = 0 := by
  have hpos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  unfold bochnerKernel
  rw [if_pos hpos]
  rcases eq_or_lt_of_le hu with rfl | hlt
  · rw [Real.log_exp, bochnerAuto_eq_ite]
    have hw : -(1 / 20 : ℝ) + 39 / 20 = (19 / 10 : ℝ) := by norm_num
    rw [hw, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 10)]
    simp [bochnerAutoPoly_factor]
  · have hlog : -(1 / 20 : ℝ) < Real.log u := (Real.lt_log_iff_exp_lt hpos).mpr hlt
    have hnot : ¬ |Real.log u + 39 / 20| ≤ 19 / 10 := by
      intro habs
      have h2 := (abs_le.mp habs).2
      linarith
    rw [bochnerAuto_eq_ite]
    simp [hnot]

theorem bochnerKernel_supp_lo (u : ℝ) (hu : u ≤ 1 / 50) : bochnerKernel u = 0 :=
  bochnerKernel_supp_lo_exp (hu.trans one_fiftieth_lt_exp_neg_77_20.le)

theorem bochnerKernel_supp_hi (u : ℝ) (hu : 49 / 50 ≤ u) : bochnerKernel u = 0 :=
  bochnerKernel_supp_hi_exp (exp_neg_one_twentieth_lt_49_50.le.trans hu)

theorem bochnerKernel_contDiff_two : ContDiff ℝ 2 bochnerKernel := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x (Real.exp (-(77 / 20 : ℝ))) with hlt | hge
  · have hev : bochnerKernel =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact bochnerKernel_supp_lo_exp (le_of_lt hu)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hge
    let g : ℝ → ℝ := fun u => u ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log u + 39 / 20) / bochnerNorm
    have hev : bochnerKernel =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hx_pos] with u hu
      unfold bochnerKernel
      exact if_pos hu
    have hrpow : ContDiffAt ℝ 2 (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) x :=
      (Real.contDiffAt_rpow_const_of_ne hx_pos.ne').of_le le_top
    have hlog : ContDiffAt ℝ 2 (fun u : ℝ => Real.log u + 39 / 20) x :=
      ((Real.contDiffAt_log.mpr hx_pos.ne').of_le le_top).add contDiffAt_const
    have hauto : ContDiffAt ℝ 2 (fun u : ℝ => bochnerAuto (Real.log u + 39 / 20)) x :=
      (contDiff_two_bochnerAuto.contDiffAt).comp x hlog
    exact ((hrpow.mul hauto).div_const bochnerNorm).congr_of_eventuallyEq hev

/-- Pointwise upper bound `bochnerKernel u ≤ 47 / 10` (`4.7 ≤ 100 / 17`). -/
theorem bochnerKernel_le (u : ℝ) : bochnerKernel u ≤ 47 / 10 := by
  by_cases hpos : 0 < u
  · unfold bochnerKernel
    rw [if_pos hpos, bochnerAuto_eq_ite]
    split_ifs with habs
    · set w : ℝ := Real.log u + 39 / 20
      have hu_eq : u = Real.exp (w - 39 / 20) := by
        dsimp [w]; rw [add_sub_cancel_right, Real.exp_log hpos]
      have hrpow_eq : u ^ (-(1 / 2 : ℝ)) = Real.exp (39 / 40 : ℝ) * Real.exp (-w / 2) := by
        rw [hu_eq, ← Real.exp_mul, ← Real.exp_add]
        congr 1; ring
      rw [hrpow_eq, div_le_iff₀ bochnerNorm_pos]
      have h718 := bochnerNorm_ge
      rcases le_or_gt 0 w with hw_nn | hw_neg
      · rw [abs_of_nonneg hw_nn]
        have he1 : Real.exp (-w / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hp_le : bochnerAutoPoly w ≤ bochnerAutoPoly 0 :=
          antitoneOn_bochnerAutoPoly ⟨le_rfl, by norm_num⟩ ⟨hw_nn, (abs_le.mp habs).2⟩ hw_nn
        have hp0 : bochnerAutoPoly 0 = 10787672511379 / 10080000000000 := by
          unfold bochnerAutoPoly; norm_num
        have hprod : (Real.exp (39 / 40 : ℝ) * Real.exp (-w / 2)) * bochnerAutoPoly w ≤
            (265117 / 100000 : ℝ) * (10787672511379 / 10080000000000) := by
          have hp_nn : 0 ≤ bochnerAutoPoly w := by
            have h := bochnerAuto_nonneg w
            rwa [bochnerAuto_eq_ite, if_pos habs, abs_of_nonneg hw_nn] at h
          calc (Real.exp (39 / 40 : ℝ) * Real.exp (-w / 2)) * bochnerAutoPoly w
              ≤ ((265117 / 100000 : ℝ) * 1) * (10787672511379 / 10080000000000) := by
                refine mul_le_mul (mul_le_mul exp_39_40_le he1 (Real.exp_pos _).le (by norm_num))
                  (hp_le.trans_eq hp0) hp_nn (by norm_num)
            _ = _ := by ring
        linarith
      · set t : ℝ := -w
        have ht_pos : 0 < t := by dsimp [t]; linarith
        have ht_hi : t ≤ 19 / 10 := by
          have h1 := (abs_le.mp habs).1; dsimp [t]; linarith
        have habs_t : |w| = t := by dsimp [t]; rw [abs_of_neg hw_neg]
        have hew : -w / 2 = t / 2 := rfl
        rw [habs_t]
        have hp_nn : 0 ≤ bochnerAutoPoly t := by
          have h := bochnerAuto_nonneg w
          rwa [bochnerAuto_eq_ite, if_pos habs, habs_t] at h
        have hpanel : ∀ (t0 t1 B : ℝ), 0 ≤ t0 → t1 ≤ 19 / 10 → t0 ≤ t → t ≤ t1 →
            Real.exp (t1 / 2) ≤ B →
            (265117 / 100000 : ℝ) * B * bochnerAutoPoly t0 ≤ (47 / 10 : ℝ) * (718 / 1000) →
            (Real.exp (39 / 40 : ℝ) * Real.exp (-w / 2)) * bochnerAutoPoly t ≤
              (47 / 10 : ℝ) * bochnerNorm := by
          intro t0 t1 B ht0 ht1 hlo hhi hB hub
          rw [hew]
          have hexp_le : Real.exp (t / 2) ≤ B :=
            (Real.exp_le_exp.mpr (by linarith)).trans hB
          have hB_nn : 0 ≤ B := le_trans (Real.exp_pos _).le hexp_le
          have hp_le : bochnerAutoPoly t ≤ bochnerAutoPoly t0 :=
            antitoneOn_bochnerAutoPoly ⟨ht0, by linarith⟩ ⟨by linarith, ht_hi⟩ hlo
          have h1 : (Real.exp (39 / 40 : ℝ) * Real.exp (t / 2)) * bochnerAutoPoly t ≤
              (265117 / 100000 : ℝ) * B * bochnerAutoPoly t0 := by
            calc (Real.exp (39 / 40 : ℝ) * Real.exp (t / 2)) * bochnerAutoPoly t
                ≤ ((265117 / 100000 : ℝ) * B) * bochnerAutoPoly t0 :=
                  mul_le_mul (mul_le_mul exp_39_40_le hexp_le (Real.exp_pos _).le (by norm_num))
                    hp_le hp_nn (by positivity)
              _ = _ := by ring
          linarith
        rcases le_or_gt t (1 / 5) with h1 | h1
        · refine hpanel 0 (1 / 5) (111 / 100) le_rfl (by norm_num) ht_pos.le h1 ?_ ?_
          · rw [show (1 / 5 : ℝ) / 2 = ((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) by norm_num]
            exact exp_rat_le_of_pow (B := 111 / 100) (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num)
          · unfold bochnerAutoPoly; norm_num
        · rcases le_or_gt t (2 / 5) with h2 | h2
          · refine hpanel (1 / 5) (2 / 5) (123 / 100) (by norm_num) (by norm_num) h1.le h2 ?_ ?_
            · rw [show (2 / 5 : ℝ) / 2 = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
              exact exp_rat_le_of_pow (B := 123 / 100) (p := 1) (q := 5) (by norm_num) (by norm_num) (by norm_num)
            · unfold bochnerAutoPoly; norm_num
          · rcases le_or_gt t (3 / 5) with h3 | h3
            · refine hpanel (2 / 5) (3 / 5) (136 / 100) (by norm_num) (by norm_num) h2.le h3 ?_ ?_
              · rw [show (3 / 5 : ℝ) / 2 = ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) by norm_num]
                exact exp_rat_le_of_pow (B := 136 / 100) (p := 3) (q := 10) (by norm_num) (by norm_num) (by norm_num)
              · unfold bochnerAutoPoly; norm_num
            · rcases le_or_gt t 1 with h4 | h4
              · refine hpanel (3 / 5) 1 (165 / 100) (by norm_num) (by norm_num) h3.le h4 ?_ ?_
                · rw [show (1 : ℝ) / 2 = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num]
                  exact exp_rat_le_of_pow (B := 165 / 100) (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num)
                · unfold bochnerAutoPoly; norm_num
              · refine hpanel 1 (19 / 10) (13 / 5) (by norm_num) le_rfl h4.le ht_hi ?_ ?_
                · rw [show (19 / 10 : ℝ) / 2 = 19 / 20 by norm_num]
                  exact exp_19_20_le
                · unfold bochnerAutoPoly; norm_num
    · rw [mul_zero, zero_div]; norm_num
  · unfold bochnerKernel; rw [if_neg hpos]; norm_num

/-! ### Part 4: Convolution–Laplace Factorization & Unit `L¹` Mass -/

/-- Convolution–Laplace factorization on `[-19/10, 19/10]`. -/
theorem integral_exp_bochnerAuto_eq (z : ℂ) :
    ∫ w in (-19 / 10 : ℝ)..(19 / 10), Complex.exp (z * (w : ℂ)) * (bochnerAuto w : ℂ) =
      bochnerLaplace z * bochnerLaplace (-z) := by
  let F : ℝ → ℝ → ℂ := fun w v =>
    Complex.exp (z * (w : ℂ)) * (bochnerBaseExt v : ℂ) * (bochnerBaseExt (v + w) : ℂ)
  have hF_cont : Continuous F.uncurry := by
    change Continuous (fun p : ℝ × ℝ =>
      Complex.exp (z * (p.1 : ℂ)) * (bochnerBaseExt p.2 : ℂ) * (bochnerBaseExt (p.2 + p.1) : ℂ))
    have hc1 : Continuous (fun p : ℝ × ℝ => Complex.exp (z * (p.1 : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
    have hc2 : Continuous (fun p : ℝ × ℝ => (bochnerBaseExt p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_bochnerBaseExt.comp continuous_snd)
    have hc3 : Continuous (fun p : ℝ × ℝ => (bochnerBaseExt (p.2 + p.1) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_bochnerBaseExt.comp (continuous_snd.add continuous_fst))
    exact (hc1.mul hc2).mul hc3
  have hF_supp : HasCompactSupport F.uncurry := by
    refine HasCompactSupport.intro
      ((isCompact_Icc (a := -(19 / 10 : ℝ)) (b := 19 / 10)).prod
        (isCompact_Icc (a := -(19 / 20 : ℝ)) (b := 19 / 20))) ?_
    rintro ⟨w, v⟩ hwv
    change Complex.exp (z * (w : ℂ)) * (bochnerBaseExt v : ℂ) * (bochnerBaseExt (v + w) : ℂ) = 0
    by_cases hv : |v| ≤ 19 / 20
    · by_cases hvw : |v + w| ≤ 19 / 20
      · exfalso
        apply hwv
        refine ⟨⟨?_, ?_⟩, abs_le.mp hv⟩
        · linarith [(abs_le.mp hv).2, (abs_le.mp hvw).1]
        · linarith [(abs_le.mp hv).1, (abs_le.mp hvw).2]
      · unfold bochnerBaseExt
        rw [if_neg hvw, Complex.ofReal_zero, mul_zero]
    · unfold bochnerBaseExt
      rw [if_neg hv, Complex.ofReal_zero, mul_zero, zero_mul]
  have hswap := MeasureTheory.integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
    (μ := volume) (ν := volume)
  have hLHS : ∫ w : ℝ, (∫ v : ℝ, F w v) =
      ∫ w in (-19 / 10 : ℝ)..(19 / 10), Complex.exp (z * (w : ℂ)) * (bochnerAuto w : ℂ) := by
    have hin : ∀ w : ℝ, ∫ v : ℝ, F w v = Complex.exp (z * (w : ℂ)) * (bochnerAuto w : ℂ) := by
      intro w
      have heq : (fun v : ℝ => F w v) = fun v : ℝ =>
          Complex.exp (z * (w : ℂ)) * Complex.ofRealLI (bochnerBaseExt v * bochnerBaseExt (v + w)) := by
        ext v; dsimp [F]; push_cast; ring
      rw [heq, integral_const_mul, Complex.ofRealLI.integral_comp_comm,
        ← bochnerAuto_eq_integral_real w]
      rfl
    simp_rw [hin]
    rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc,
      show (-19 / 10 : ℝ) = -(19 / 10 : ℝ) by norm_num]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
    have habs : ¬ |w| ≤ 19 / 10 := fun ha => hw (abs_le.mp ha)
    rw [bochnerAuto_eq_ite]
    simp [habs]
  have hlap_ext : ∀ ζ : ℂ,
      ∫ u : ℝ, Complex.exp (ζ * (u : ℂ)) * (bochnerBaseExt u : ℂ) = bochnerLaplace ζ := by
    intro ζ
    unfold bochnerLaplace
    rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc]
    have h1 : ∫ u : ℝ, Complex.exp (ζ * (u : ℂ)) * (bochnerBaseExt u : ℂ) =
        ∫ u in Icc (-(19 / 20) : ℝ) (19 / 20), Complex.exp (ζ * (u : ℂ)) * (bochnerBaseExt u : ℂ) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have habs : ¬ |u| ≤ 19 / 20 := fun ha => hu (abs_le.mp ha)
      unfold bochnerBaseExt
      simp [habs]
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    unfold bochnerBaseExt
    simp [abs_le.mpr hu]
  have hRHS : ∫ v : ℝ, (∫ w : ℝ, F w v) = bochnerLaplace z * bochnerLaplace (-z) := by
    have hin : ∀ v : ℝ, ∫ w : ℝ, F w v =
        (Complex.exp (-z * (v : ℂ)) * (bochnerBaseExt v : ℂ)) * bochnerLaplace z := by
      intro v
      have htr := integral_add_left_eq_self (μ := volume)
        (fun u : ℝ => Complex.exp (z * ((u - v : ℝ) : ℂ)) * (bochnerBaseExt v : ℂ) * (bochnerBaseExt u : ℂ)) v
      have hcongr : (fun w : ℝ => Complex.exp (z * ((v + w - v : ℝ) : ℂ)) *
          (bochnerBaseExt v : ℂ) * (bochnerBaseExt (v + w) : ℂ)) = fun w : ℝ => F w v := by
        ext w; dsimp [F]; rw [add_sub_cancel_left]
      rw [hcongr] at htr
      rw [htr]
      have hpull : (fun u : ℝ => Complex.exp (z * ((u - v : ℝ) : ℂ)) *
          (bochnerBaseExt v : ℂ) * (bochnerBaseExt u : ℂ)) =
          fun u : ℝ => (Complex.exp (-z * (v : ℂ)) * (bochnerBaseExt v : ℂ)) *
            (Complex.exp (z * (u : ℂ)) * (bochnerBaseExt u : ℂ)) := by
        ext u
        push_cast
        have hexp : Complex.exp (z * ((u : ℂ) - (v : ℂ))) =
            Complex.exp (-z * (v : ℂ)) * Complex.exp (z * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hpull, integral_const_mul, hlap_ext z]
    simp_rw [hin, integral_mul_const, hlap_ext (-z)]
    ring
  rw [← hLHS, hswap, hRHS]

private lemma bochnerLaplace_even (z : ℂ) : bochnerLaplace (-z) = bochnerLaplace z := by
  unfold bochnerLaplace
  have h := intervalIntegral.integral_comp_neg
    (fun v : ℝ => Complex.exp ((-z) * (v : ℂ)) * (bochnerBase v : ℂ))
    (a := -(19 / 20 : ℝ)) (b := 19 / 20)
  rw [neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [bochnerBase_even]
  push_cast
  have hz : -z * -(v : ℂ) = z * (v : ℂ) := by ring
  rw [hz]

private lemma bochnerLaplace_half : bochnerLaplace (1 / 2 : ℂ) = (bochnerHalfIntegral : ℂ) := by
  unfold bochnerLaplace bochnerHalfIntegral
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun v _ => ?_
  push_cast
  congr 2; ring

/-- Exact unit `L¹` mass `∫_0^1 bochnerKernel u du = 1`. -/
theorem integral_bochnerKernel : ∫ u in (0 : ℝ)..1, bochnerKernel u = 1 := by
  have hc : Continuous bochnerKernel := bochnerKernel_contDiff_two.continuous
  let a_exp : ℝ := Real.exp (-(77 / 20 : ℝ))
  let b_exp : ℝ := Real.exp (-(1 / 20 : ℝ))
  have ha0 : 0 ≤ a_exp := (Real.exp_pos _).le
  have hab : a_exp ≤ b_exp := Real.exp_le_exp.mpr (by norm_num)
  have hb1 : b_exp ≤ 1 := exp_neg_one_twentieth_lt_49_50.le.trans (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 b_exp) (hc.intervalIntegrable b_exp 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a_exp) (hc.intervalIntegrable a_exp b_exp)]
  have hz1 : ∫ u in (0 : ℝ)..a_exp, bochnerKernel u = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le ha0] at hu
    exact bochnerKernel_supp_lo_exp hu.2
  have hz3 : ∫ u in b_exp..1, bochnerKernel u = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hb1] at hu
    exact bochnerKernel_supp_hi_exp hu.1
  rw [hz1, hz3, zero_add, add_zero]
  let φ : ℝ → ℝ := fun w => Real.exp (w - 39 / 20)
  have hφ_deriv : ∀ w ∈ Set.uIcc (-19 / 10 : ℝ) (19 / 10), HasDerivAt φ (φ w) w := by
    intro w _
    simpa [φ] using ((hasDerivAt_id w).sub_const (39 / 20 : ℝ)).exp
  have hφ_cont : ContinuousOn φ (Set.uIcc (-19 / 10 : ℝ) (19 / 10)) := by
    unfold φ; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv hφ_deriv hφ_cont hc
  have hfa : φ (-19 / 10) = a_exp := by unfold φ a_exp; congr 1; norm_num
  have hfb : φ (19 / 10) = b_exp := by unfold φ b_exp; congr 1; norm_num
  rw [hfa, hfb] at hsub
  rw [← hsub]
  have hsimp : ∫ w in (-19 / 10 : ℝ)..(19 / 10), (bochnerKernel ∘ φ) w * φ w =
      (Real.exp (-(39 / 40 : ℝ)) / bochnerNorm) *
        ∫ w in (-19 / 10 : ℝ)..(19 / 10), Real.exp (w / 2) * bochnerAuto w := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [Function.comp_apply, φ]
    unfold bochnerKernel
    rw [if_pos (Real.exp_pos _), Real.log_exp]
    have hrp : (Real.exp (w - 39 / 20)) ^ (-(1 / 2 : ℝ)) * Real.exp (w - 39 / 20) =
        Real.exp (-(39 / 40 : ℝ)) * Real.exp (w / 2) := by
      rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hw_eq : w - 39 / 20 + 39 / 20 = w := by ring
    rw [hw_eq]
    calc (Real.exp (w - 39 / 20)) ^ (-(1 / 2 : ℝ)) * bochnerAuto w / bochnerNorm *
          Real.exp (w - 39 / 20)
        = ((Real.exp (w - 39 / 20)) ^ (-(1 / 2 : ℝ)) * Real.exp (w - 39 / 20)) *
            bochnerAuto w / bochnerNorm := by ring
      _ = (Real.exp (-(39 / 40 : ℝ)) / bochnerNorm) * (Real.exp (w / 2) * bochnerAuto w) := by
          rw [hrp]; ring
  rw [hsimp]
  have hid := congrArg Complex.re (integral_exp_bochnerAuto_eq (1 / 2 : ℂ))
  rw [bochnerLaplace_even, bochnerLaplace_half] at hid
  have hLHS_re : (∫ w in (-(19 / 10) : ℝ)..(19 / 10),
      Complex.exp ((1 / 2 : ℂ) * (w : ℂ)) * (bochnerAuto w : ℂ)).re =
      ∫ w in (-(19 / 10) : ℝ)..(19 / 10), Real.exp (w / 2) * bochnerAuto w := by
    have hcongr : ∫ w in (-(19 / 10) : ℝ)..(19 / 10),
        Complex.exp ((1 / 2 : ℂ) * (w : ℂ)) * (bochnerAuto w : ℂ) =
        ∫ w in (-(19 / 10) : ℝ)..(19 / 10), ((Real.exp (w / 2) * bochnerAuto w : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      push_cast
      congr 2; ring
    rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hRHS_re : ((bochnerHalfIntegral : ℂ) * (bochnerHalfIntegral : ℂ)).re =
      bochnerHalfIntegral ^ 2 := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hnorm_eq : (-(19 / 10) : ℝ) = (-19 / 10 : ℝ) := by norm_num
  rw [hnorm_eq] at hLHS_re
  rw [hLHS_re, hRHS_re] at hid
  rw [hid]
  have hh_ne : bochnerHalfIntegral ≠ 0 := by
    intro h0
    have hn0 : bochnerNorm = 0 := by unfold bochnerNorm; rw [h0]; simp
    exact bochnerNorm_pos.ne' hn0
  unfold bochnerNorm
  field_simp [hh_ne, (Real.exp_pos _).ne']

/-- Unconditional proof that `bochnerKernel` satisfies `External.SmoothedKernelAdmissible` at `δ = 1 / 50`. -/
theorem bochnerKernel_admissible :
    External.SmoothedKernelAdmissible bochnerKernel (1 / 50) where
  delta_pos := by norm_num
  delta_lt_half := by norm_num
  nonneg := bochnerKernel_nonneg
  supp_lo := fun u hu => bochnerKernel_supp_lo u hu.le
  supp_hi := fun u hu => bochnerKernel_supp_hi u (by linarith)
  contDiff_two := bochnerKernel_contDiff_two
  l1_pos := by rw [integral_bochnerKernel]; norm_num

/-! ### Part 5: Mellin Factorization, Critical-Line Positivity, & Strip Decay -/

private lemma exp_real_cpow_eq (y : ℝ) (z : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ z = Complex.exp ((y : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]

private lemma intervalIntegral_comp_exp_shift (c : ℝ) (G : ℂ → ℂ) (hG : ContinuousOn (fun u : ℝ => G u) (Ioi 0)) :
    ∫ w in (-19 / 10 : ℝ)..(19 / 10),
      G (Real.exp (w + c)) * ((Real.exp (w + c) : ℝ) : ℂ) =
      ∫ u in Real.exp (-19 / 10 + c)..Real.exp (19 / 10 + c), G u := by
  let φ : ℝ → ℝ := fun w => Real.exp (w + c)
  have hφ_deriv : ∀ w ∈ Set.uIcc (-19 / 10 : ℝ) (19 / 10), HasDerivAt φ (φ w) w := by
    intro w _
    simpa [φ] using ((hasDerivAt_id w).add_const c).exp
  have hφ_cont : ContinuousOn φ (Set.uIcc (-19 / 10 : ℝ) (19 / 10)) := by unfold φ; fun_prop
  have hG_im : ContinuousOn (fun u : ℝ => G u) (φ '' Set.uIcc (-19 / 10 : ℝ) (19 / 10)) := by
    refine hG.mono ?_
    rintro _ ⟨w, _, rfl⟩
    exact Real.exp_pos _
  have hsmul := intervalIntegral.integral_deriv_smul_comp' hφ_deriv hφ_cont hG_im
  rw [← hsmul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  simp only [φ, Function.comp_apply, Complex.real_smul]
  ring

/-- Shorthand for `mellin bochnerKernel`. -/
def mellinBochner (s : ℂ) : ℂ :=
  mellin (fun u : ℝ => (bochnerKernel u : ℂ)) s

/-- Shorthand for `mellin bochnerAuxKernel`. -/
def mellinBochnerAux (s : ℂ) : ℂ :=
  mellin (fun t : ℝ => (bochnerAuxKernel t : ℂ)) s

theorem mellinBochner_one : mellinBochner 1 = 1 := by
  unfold mellinBochner
  rw [mellin_eq_intervalIntegral_of_admissible bochnerKernel_admissible 1,
    show (1 : ℝ) - 1 / 50 = 49 / 50 by norm_num]
  have h1 : ∫ t in (1 / 50 : ℝ)..(49 / 50), (t : ℂ) ^ ((1 : ℂ) - 1) * (bochnerKernel t : ℂ) =
      ∫ t in (1 / 50 : ℝ)..(49 / 50), (bochnerKernel t : ℂ) :=
    intervalIntegral.integral_congr fun _ _ => by simp
  have h2 := integral_zero_one_eq_interval_of_admissible bochnerKernel_admissible
  rw [show (1 : ℝ) - 1 / 50 = 49 / 50 by norm_num] at h2
  rw [h1, intervalIntegral.integral_ofReal, ← h2, integral_bochnerKernel, Complex.ofReal_one]

/-- Exact Laplace factorization of `mellinBochnerAux s` on all of `ℂ`. -/
theorem mellinBochnerAux_eq_laplace (s : ℂ) :
    mellinBochnerAux s =
      (bochnerLaplace (s - 1 / 2) * bochnerLaplace (1 / 2 - s)) / (bochnerNorm : ℂ) := by
  unfold mellinBochnerAux
  let a_e : ℝ := Real.exp (-19 / 10 : ℝ)
  let b_e : ℝ := Real.exp (19 / 10 : ℝ)
  have ha_pos : 0 < a_e := Real.exp_pos _
  have hab : a_e ≤ b_e := Real.exp_le_exp.mpr (by norm_num)
  have hc_aux : ContinuousOn bochnerAuxKernel (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hev : bochnerAuxKernel =ᶠ[𝓝 t]
        fun x => x ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log x) / bochnerNorm := by
      filter_upwards [Ioi_mem_nhds ht'] with x hx
      unfold bochnerAuxKernel; exact if_pos hx
    have hc_pt : ContinuousAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log x) / bochnerNorm) t :=
      (((Real.continuousAt_rpow_const t _ (Or.inl ht'.ne')).mul
        (contDiff_two_bochnerAuto.continuous.continuousAt.comp (Real.continuousAt_log ht'.ne'))).div_const _)
    exact (hc_pt.congr hev.symm).continuousWithinAt
  have hsupp_out : ∀ t ∈ Ioi (0 : ℝ), (t ≤ a_e ∨ b_e ≤ t) → bochnerAuxKernel t = 0 := by
    intro t ht hbd
    have ht' : 0 < t := ht
    unfold bochnerAuxKernel
    rw [if_pos ht', bochnerAuto_eq_ite]
    rcases hbd with hlo | hhi
    · rcases eq_or_lt_of_le hlo with rfl | hlt
      · have hw_eq : |Real.log a_e| = 19 / 10 := by
          dsimp [a_e]; rw [Real.log_exp, abs_of_neg (by norm_num)]; norm_num
        rw [hw_eq, ite_eq_left_iff.mpr (fun hn => (hn le_rfl).elim), bochnerAutoPoly_factor]
        norm_num
      · have hlog : Real.log t < -19 / 10 := (Real.log_lt_iff_lt_exp ht').mpr hlt
        rw [ite_eq_right_iff.mpr (fun h => by rw [abs_of_neg (by linarith)] at h; linarith)]; simp
    · rcases eq_or_lt_of_le hhi with rfl | hlt
      · have hw_eq : |Real.log b_e| = 19 / 10 := by
          dsimp [b_e]; rw [Real.log_exp, abs_of_pos (by norm_num)]
        rw [hw_eq, ite_eq_left_iff.mpr (fun hn => (hn le_rfl).elim), bochnerAutoPoly_factor]
        norm_num
      · have hlog : 19 / 10 < Real.log t := (Real.lt_log_iff_exp_lt ht').mpr hlt
        rw [ite_eq_right_iff.mpr (fun h => by rw [abs_of_pos (by linarith)] at h; linarith)]; simp
  have hc_prod : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (bochnerAuxKernel t : ℂ)) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    exact ((continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht'.ne')).continuousWithinAt).smul
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hc_aux t ht))
  have hunion : Ioi (0 : ℝ) = Ioc 0 a_e ∪ Ioc a_e b_e ∪ Ioi b_e := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x a_e with h1 | h1
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · rcases le_or_gt x b_e with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | hx) <;> linarith [ha_pos]
  have hdisj1 : Disjoint (Ioc (0 : ℝ) a_e) (Ioc a_e b_e) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2.1
  have hdisj2 : Disjoint (Ioc (0 : ℝ) a_e ∪ Ioc a_e b_e) (Ioi b_e) := by
    refine Set.disjoint_left.mpr fun _ hx1 hx2 => ?_
    rcases hx1 with hx1 | hx1 <;> linarith [hx1.2, mem_Ioi.mp hx2]
  have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (bochnerAuxKernel t : ℂ)) (Ioc 0 a_e) :=
    integrableOn_zero.congr_fun
      (fun t ht => by rw [hsupp_out t ht.1 (Or.inl ht.2), Complex.ofReal_zero, smul_zero])
      measurableSet_Ioc
  have hint2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (bochnerAuxKernel t : ℂ)) (Ioc a_e b_e) := by
    have hsub_oi : Icc a_e b_e ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le ha_pos hx.1
    exact ((hc_prod.mono hsub_oi).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint3 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (bochnerAuxKernel t : ℂ)) (Ioi b_e) :=
    integrableOn_zero.congr_fun
      (fun t ht => by
        have ht' : b_e < t := ht
        rw [hsupp_out t (lt_trans (lt_of_lt_of_le ha_pos hab) ht') (Or.inr ht'.le),
          Complex.ofReal_zero, smul_zero])
      measurableSet_Ioi
  have hint12 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (bochnerAuxKernel t : ℂ))
      (Ioc 0 a_e ∪ Ioc a_e b_e) := hint1.union hint2
  rw [mellin, hunion, setIntegral_union hdisj2 measurableSet_Ioi hint12 hint3,
    setIntegral_union hdisj1 measurableSet_Ioc hint1 hint2]
  have hz1 : ∫ t in Ioc 0 a_e, (t : ℂ) ^ (s - 1) • (bochnerAuxKernel t : ℂ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      rw [hsupp_out t ht.1 (Or.inl ht.2), Complex.ofReal_zero, smul_zero]
  have hz3 : ∫ t in Ioi b_e, (t : ℂ) ^ (s - 1) • (bochnerAuxKernel t : ℂ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      have ht' : b_e < t := ht
      rw [hsupp_out t (lt_trans (lt_of_lt_of_le ha_pos hab) ht') (Or.inr ht'.le),
        Complex.ofReal_zero, smul_zero]
  rw [hz1, hz3, zero_add, add_zero, ← intervalIntegral.integral_of_le hab]
  simp only [smul_eq_mul]
  let G : ℂ → ℂ := fun z => z ^ (s - 1) * (bochnerAuxKernel z.re : ℂ)
  have hG_cont : ContinuousOn (fun u : ℝ => G u) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    have h1 : ContinuousWithinAt (fun x : ℝ => (x : ℂ) ^ (s - 1) * (bochnerAuxKernel x : ℂ)) (Ioi 0) u :=
      ((continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu'.ne')).continuousWithinAt).fun_mul
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hc_aux u hu))
    simpa only [G, Complex.ofReal_re] using h1
  have hsub := intervalIntegral_comp_exp_shift 0 G hG_cont
  simp only [add_zero] at hsub
  change ∫ u in Real.exp (-19 / 10)..Real.exp (19 / 10), G u = _
  rw [← hsub]
  have hcongr2 : ∫ w in (-19 / 10 : ℝ)..(19 / 10), G (Real.exp w) * ((Real.exp w : ℝ) : ℂ) =
      (1 / (bochnerNorm : ℂ)) *
        ∫ w in (-19 / 10 : ℝ)..(19 / 10), Complex.exp ((s - 1 / 2) * (w : ℂ)) * (bochnerAuto w : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    dsimp [G]
    unfold bochnerAuxKernel
    rw [if_pos (Real.exp_pos w), Real.log_exp]
    have hrp : (((Real.exp w) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = Complex.exp (-(w : ℂ) / 2) := by
      rw [← Real.exp_mul, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hew : ((Real.exp w : ℝ) : ℂ) = Complex.exp (w : ℂ) := Complex.ofReal_exp w
    rw [Complex.ofReal_div, Complex.ofReal_mul, exp_real_cpow_eq, hrp, hew]
    have hexp_prod : Complex.exp ((w : ℂ) * (s - 1)) * Complex.exp (-(w : ℂ) / 2) * Complex.exp (w : ℂ) =
        Complex.exp ((s - 1 / 2) * (w : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    calc Complex.exp ((w : ℂ) * (s - 1)) *
          (Complex.exp (-(w : ℂ) / 2) * (bochnerAuto w : ℂ) / (bochnerNorm : ℂ)) * Complex.exp (w : ℂ)
        = (1 / (bochnerNorm : ℂ)) *
            ((Complex.exp ((w : ℂ) * (s - 1)) * Complex.exp (-(w : ℂ) / 2) * Complex.exp (w : ℂ)) *
              (bochnerAuto w : ℂ)) := by ring
      _ = (1 / (bochnerNorm : ℂ)) *
            (Complex.exp ((s - 1 / 2) * (w : ℂ)) * (bochnerAuto w : ℂ)) := by rw [hexp_prod]
  rw [hcongr2, integral_exp_bochnerAuto_eq (s - 1 / 2)]
  have hsub_eq : -(s - 1 / 2) = 1 / 2 - s := by ring
  rw [hsub_eq]; ring

/-- Exact shift relation `mellinBochner s = exp ((s - 1/2) * (-39/20)) * mellinBochnerAux s`. -/
theorem mellinBochner_eq_exp_mul_aux (s : ℂ) :
    mellinBochner s = Complex.exp ((s - 1 / 2) * (-39 / 20 : ℂ)) * mellinBochnerAux s := by
  unfold mellinBochner
  rw [mellin_eq_intervalIntegral_of_admissible bochnerKernel_admissible s,
    show (1 : ℝ) - 1 / 50 = 49 / 50 by norm_num]
  let a_e : ℝ := Real.exp (-19 / 10 - 39 / 20 : ℝ)
  let b_e : ℝ := Real.exp (19 / 10 - 39 / 20 : ℝ)
  have ha_gt : 1 / 50 < a_e := by
    change (1 / 50 : ℝ) < Real.exp (-19 / 10 - 39 / 20 : ℝ)
    rw [show (-19 / 10 - 39 / 20 : ℝ) = -(77 / 20 : ℝ) by norm_num]
    exact one_fiftieth_lt_exp_neg_77_20
  have hb_lt : b_e < 49 / 50 := by
    change Real.exp (19 / 10 - 39 / 20 : ℝ) < 49 / 50
    rw [show (19 / 10 - 39 / 20 : ℝ) = -(1 / 20 : ℝ) by norm_num]
    exact exp_neg_one_twentieth_lt_49_50
  have hab : a_e ≤ b_e := Real.exp_le_exp.mpr (by norm_num)
  let G : ℂ → ℂ := fun z => z ^ (s - 1) * (bochnerKernel z.re : ℂ)
  have hG_cont : ContinuousOn (fun u : ℝ => G u) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    have h1 : ContinuousWithinAt (fun x : ℝ => (x : ℂ) ^ (s - 1) * (bochnerKernel x : ℂ)) (Ioi 0) u :=
      ((continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu'.ne')).continuousWithinAt).fun_mul
        ((Complex.continuous_ofReal.comp bochnerKernel_contDiff_two.continuous).continuousWithinAt)
    simpa only [G, Complex.ofReal_re] using h1
  have hi : ∀ c d : ℝ, 0 < c → c ≤ d → IntervalIntegrable (fun u : ℝ => G u) volume c d := by
    intro c d hc hcd
    exact (hG_cont.mono (by rw [Set.uIcc_of_le hcd]; exact fun x hx => lt_of_lt_of_le hc hx.1)).intervalIntegrable
  change ∫ u in (1 / 50 : ℝ)..(49 / 50), G u = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi (1 / 50) b_e (by norm_num) (by linarith))
      (hi b_e (49 / 50) (by linarith) hb_lt.le),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi (1 / 50) a_e (by norm_num) ha_gt.le)
      (hi a_e b_e (by linarith) hab)]
  have hz1 : ∫ u in (1 / 50 : ℝ)..a_e, G u = 0 := by
    calc ∫ u in (1 / 50 : ℝ)..a_e, G u
        = ∫ _ in (1 / 50 : ℝ)..a_e, (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le ha_gt.le] at hu
          dsimp [G]
          have hu' : u ≤ Real.exp (-(77 / 20 : ℝ)) := by
            simpa [a_e, show (-19 / 10 - 39 / 20 : ℝ) = -(77 / 20 : ℝ) by norm_num] using hu.2
          rw [bochnerKernel_supp_lo_exp hu', Complex.ofReal_zero, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hz3 : ∫ u in b_e..(49 / 50), G u = 0 := by
    calc ∫ u in b_e..(49 / 50), G u
        = ∫ _ in b_e..(49 / 50), (0 : ℂ) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hb_lt.le] at hu
          dsimp [G]
          have hu' : Real.exp (-(1 / 20 : ℝ)) ≤ u := by
            simpa [b_e, show (19 / 10 - 39 / 20 : ℝ) = -(1 / 20 : ℝ) by norm_num] using hu.1
          rw [bochnerKernel_supp_hi_exp hu', Complex.ofReal_zero, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [hz1, hz3, zero_add, add_zero]
  have hsub := intervalIntegral_comp_exp_shift (-(39 / 20 : ℝ)) G hG_cont
  have ha_eq : Real.exp (-19 / 10 + -(39 / 20 : ℝ)) = a_e := rfl
  have hb_eq : Real.exp (19 / 10 + -(39 / 20 : ℝ)) = b_e := rfl
  rw [ha_eq, hb_eq] at hsub
  rw [← hsub, mellinBochnerAux_eq_laplace]
  have hcongr : ∫ w in (-19 / 10 : ℝ)..(19 / 10),
      G (Real.exp (w + -(39 / 20 : ℝ))) * ((Real.exp (w + -(39 / 20 : ℝ)) : ℝ) : ℂ) =
      (Complex.exp ((s - 1 / 2) * (-39 / 20 : ℂ)) / (bochnerNorm : ℂ)) *
        ∫ w in (-19 / 10 : ℝ)..(19 / 10), Complex.exp ((s - 1 / 2) * (w : ℂ)) * (bochnerAuto w : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    dsimp [G]
    set y : ℝ := w + -(39 / 20 : ℝ)
    unfold bochnerKernel
    rw [if_pos (Real.exp_pos y), Real.log_exp]
    have hyw : y + 39 / 20 = w := by dsimp [y]; ring
    rw [hyw]
    have hrp : (((Real.exp y) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = Complex.exp (-(y : ℂ) / 2) := by
      rw [← Real.exp_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hey : ((Real.exp y : ℝ) : ℂ) = Complex.exp (y : ℂ) := Complex.ofReal_exp y
    rw [Complex.ofReal_div, Complex.ofReal_mul, exp_real_cpow_eq, hrp, hey]
    have hexp_prod : Complex.exp ((y : ℂ) * (s - 1)) * Complex.exp (-(y : ℂ) / 2) * Complex.exp (y : ℂ) =
        Complex.exp ((s - 1 / 2) * (-39 / 20 : ℂ)) * Complex.exp ((s - 1 / 2) * (w : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp [y]; push_cast; ring
    calc Complex.exp ((y : ℂ) * (s - 1)) *
          (Complex.exp (-(y : ℂ) / 2) * (bochnerAuto w : ℂ) / (bochnerNorm : ℂ)) * Complex.exp (y : ℂ)
        = (1 / (bochnerNorm : ℂ)) *
            ((Complex.exp ((y : ℂ) * (s - 1)) * Complex.exp (-(y : ℂ) / 2) * Complex.exp (y : ℂ)) *
              (bochnerAuto w : ℂ)) := by ring
      _ = (Complex.exp ((s - 1 / 2) * (-39 / 20 : ℂ)) / (bochnerNorm : ℂ)) *
            (Complex.exp ((s - 1 / 2) * (w : ℂ)) * (bochnerAuto w : ℂ)) := by rw [hexp_prod]; ring
  rw [hcongr, integral_exp_bochnerAuto_eq (s - 1 / 2)]
  have hsub_eq : -(s - 1 / 2) = 1 / 2 - s := by ring
  rw [hsub_eq]; ring

/-- `mellinBochner` is entire on `ℂ`. -/
theorem differentiable_mellinBochner : Differentiable ℂ mellinBochner :=
  differentiable_mellin_of_admissible bochnerKernel_admissible

/-- `mellinBochnerAux` is entire on `ℂ`. -/
theorem differentiable_mellinBochnerAux : Differentiable ℂ mellinBochnerAux := by
  have heq : mellinBochnerAux = fun s =>
      Complex.exp ((1 / 2 - s) * (-39 / 20 : ℂ)) * mellinBochner s := by
    ext s
    rw [mellinBochner_eq_exp_mul_aux, ← mul_assoc, ← Complex.exp_add]
    have hz : (1 / 2 - s) * (-39 / 20 : ℂ) + (s - 1 / 2) * (-39 / 20 : ℂ) = 0 := by ring
    rw [hz, Complex.exp_zero, one_mul]
  rw [heq]
  exact (Complex.differentiable_exp.comp
    (((differentiable_const _).sub differentiable_id).mul_const _)).mul differentiable_mellinBochner

/-- Exact functional symmetry `mellinBochnerAux (1 - s) = mellinBochnerAux s`. -/
theorem mellinBochnerAux_one_sub (s : ℂ) :
    mellinBochnerAux (1 - s) = mellinBochnerAux s := by
  rw [mellinBochnerAux_eq_laplace, mellinBochnerAux_eq_laplace]
  have h1 : (1 - s) - 1 / 2 = 1 / 2 - s := by ring
  have h2 : 1 / 2 - (1 - s) = s - 1 / 2 := by ring
  rw [h1, h2, mul_comm]

private lemma bochnerLaplace_conj (z : ℂ) :
    bochnerLaplace (starRingEnd ℂ z) = starRingEnd ℂ (bochnerLaplace z) := by
  unfold bochnerLaplace
  have hcongr : ∫ v in (-(19 / 20) : ℝ)..(19 / 20),
      Complex.exp (starRingEnd ℂ z * (v : ℂ)) * (bochnerBase v : ℂ) =
      ∫ v in (-(19 / 20) : ℝ)..(19 / 20),
        starRingEnd ℂ (Complex.exp (z * (v : ℂ)) * (bochnerBase v : ℂ)) := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [hcongr, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num)]
  exact (@RCLike.conjLIE ℂ _).toLinearIsometry.integral_comp_comm _

/-- On the critical line `s = 1/2 + γ * I`, `mellinBochnerAux s` equals
`(‖bochnerLaplace (γ * I)‖^2 / bochnerNorm : ℂ)`. -/
theorem mellinBochnerAux_crit_eq (γ : ℝ) :
    mellinBochnerAux ((1 / 2 : ℂ) + (γ : ℂ) * I) =
      (((‖bochnerLaplace ((γ : ℂ) * I)‖ ^ 2 / bochnerNorm : ℝ)) : ℂ) := by
  rw [mellinBochnerAux_eq_laplace]
  have h1 : ((1 / 2 : ℂ) + (γ : ℂ) * I) - 1 / 2 = (γ : ℂ) * I := by ring
  have h2 : (1 / 2 : ℂ) - ((1 / 2 : ℂ) + (γ : ℂ) * I) = starRingEnd ℂ ((γ : ℂ) * I) := by
    simp
  rw [h1, h2, bochnerLaplace_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

theorem mellinBochnerAux_crit_im (γ : ℝ) :
    (mellinBochnerAux ((1 / 2 : ℂ) + (γ : ℂ) * I)).im = 0 := by
  rw [mellinBochnerAux_crit_eq, Complex.ofReal_im]

theorem mellinBochnerAux_crit_re_nonneg (γ : ℝ) :
    0 ≤ (mellinBochnerAux ((1 / 2 : ℂ) + (γ : ℂ) * I)).re := by
  rw [mellinBochnerAux_crit_eq, Complex.ofReal_re]
  exact div_nonneg (sq_nonneg _) bochnerNorm_pos.le

/-- **Critical-Line Bochner Positivity Identity**: for every `ρ = 1/2 + γ * I`,
`‖mellinBochner ρ‖ = (mellinBochnerAux ρ).re`. -/
theorem norm_mellinBochner_crit_eq (γ : ℝ) :
    ‖mellinBochner ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ =
      (mellinBochnerAux ((1 / 2 : ℂ) + (γ : ℂ) * I)).re := by
  rw [mellinBochner_eq_exp_mul_aux, norm_mul]
  have hexp_re : ((((1 / 2 : ℂ) + (γ : ℂ) * I) - 1 / 2) * (-39 / 20 : ℂ)).re = 0 := by
    have h1 : (((1 / 2 : ℂ) + (γ : ℂ) * I) - 1 / 2) * (-39 / 20 : ℂ) =
        ((-(39 / 20) * γ : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1]; simp
  rw [Complex.norm_exp, hexp_re, Real.exp_zero, one_mul, mellinBochnerAux_crit_eq,
    Complex.norm_real, Complex.ofReal_re,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) bochnerNorm_pos.le)]

/-! ### Part 6: Integration-by-Parts Envelope Bounds on `bochnerLaplace` & `mellinBochnerAux` -/

private def bochnerBaseD1 (v : ℝ) : ℝ :=
  -(39 / 200) * v - 4 * v ^ 3

private def bochnerBaseD2 (v : ℝ) : ℝ :=
  -(39 / 200) - 12 * v ^ 2

private lemma hasDerivAt_bochnerBase (v : ℝ) :
    HasDerivAt bochnerBase (bochnerBaseD1 v) v := by
  have heq : bochnerBase = fun x => 361 / 400 - (39 / 400) * x ^ 2 - x ^ 4 := by
    ext x; unfold bochnerBase; ring
  rw [heq]
  have h := ((hasDerivAt_const v (361 / 400 : ℝ)).fun_sub
    ((hasDerivAt_pow 2 v).const_mul (39 / 400 : ℝ))).fun_sub (hasDerivAt_pow 4 v)
  exact h.congr_deriv (by unfold bochnerBaseD1; ring)

private lemma hasDerivAt_bochnerBaseD1 (v : ℝ) :
    HasDerivAt bochnerBaseD1 (bochnerBaseD2 v) v := by
  unfold bochnerBaseD1 bochnerBaseD2
  have h := (((hasDerivAt_id v).const_mul (-(39 / 200 : ℝ))).fun_sub
    ((hasDerivAt_pow 3 v).const_mul 4))
  exact h.congr_deriv (by simp; ring)

private lemma ibp1_bochnerLaplace {z : ℂ} (hz : z ≠ 0) :
    z * bochnerLaplace z =
      -(∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBaseD1 v : ℂ)) := by
  unfold bochnerLaplace
  let U : ℝ → ℂ := fun v => (bochnerBase v : ℂ)
  let U' : ℝ → ℂ := fun v => (bochnerBaseD1 v : ℂ)
  let V : ℝ → ℂ := fun v => Complex.exp (z * (v : ℂ)) / z
  let V' : ℝ → ℂ := fun v => Complex.exp (z * (v : ℂ))
  have hU : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20), HasDerivAt U (U' v) v :=
    fun v _ => (hasDerivAt_bochnerBase v).ofReal_comp
  have hV : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20), HasDerivAt V (V' v) v := by
    intro v _
    have hlin : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul z
    exact ((hlin.cexp).div_const z).congr_deriv (by dsimp [V']; field_simp [hz])
  have hU'_int : IntervalIntegrable U' volume (-(19 / 20)) (19 / 20) := by
    unfold U' bochnerBaseD1; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hV'_int : IntervalIntegrable V' volume (-(19 / 20)) (19 / 20) := by
    unfold V'; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomm : ∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBase v : ℂ) =
      ∫ v in (-(19 / 20) : ℝ)..(19 / 20), U v * V' v :=
    intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  rw [hcomm, intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int]
  dsimp [U, V, U']
  simp only [bochnerBase_at_edge.1, bochnerBase_at_edge.2, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
  have hpull : ∫ v in (-(19 / 20) : ℝ)..(19 / 20),
      (bochnerBaseD1 v : ℂ) * (Complex.exp (z * (v : ℂ)) / z) =
      (1 / z) * ∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBaseD1 v : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [hpull]
  field_simp [hz]

private lemma ibp2_bochnerLaplace {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * bochnerLaplace z =
      (bochnerBaseD1 (-(19 / 20)) : ℂ) * Complex.exp (z * (-(19 / 20) : ℂ)) -
        (bochnerBaseD1 (19 / 20) : ℂ) * Complex.exp (z * (19 / 20 : ℂ)) +
        ∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBaseD2 v : ℂ) := by
  have h1 := ibp1_bochnerLaplace hz
  let U : ℝ → ℂ := fun v => (bochnerBaseD1 v : ℂ)
  let U' : ℝ → ℂ := fun v => (bochnerBaseD2 v : ℂ)
  let V : ℝ → ℂ := fun v => Complex.exp (z * (v : ℂ)) / z
  let V' : ℝ → ℂ := fun v => Complex.exp (z * (v : ℂ))
  have hU : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20), HasDerivAt U (U' v) v :=
    fun v _ => (hasDerivAt_bochnerBaseD1 v).ofReal_comp
  have hV : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20), HasDerivAt V (V' v) v := by
    intro v _
    have hlin : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul z
    exact ((hlin.cexp).div_const z).congr_deriv (by dsimp [V']; field_simp [hz])
  have hU'_int : IntervalIntegrable U' volume (-(19 / 20)) (19 / 20) := by
    unfold U' bochnerBaseD2; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hV'_int : IntervalIntegrable V' volume (-(19 / 20)) (19 / 20) := by
    unfold V'; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcomm : ∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBaseD1 v : ℂ) =
      ∫ v in (-(19 / 20) : ℝ)..(19 / 20), U v * V' v :=
    intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int
  have hpull : ∫ v in (-(19 / 20) : ℝ)..(19 / 20),
      (bochnerBaseD2 v : ℂ) * (Complex.exp (z * (v : ℂ)) / z) =
      (1 / z) * ∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBaseD2 v : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  calc z ^ 2 * bochnerLaplace z = z * (z * bochnerLaplace z) := by ring
    _ = -z * ∫ v in (-(19 / 20) : ℝ)..(19 / 20), U v * V' v := by rw [h1, hcomm]; ring
    _ = -z * ((U (19 / 20) * V (19 / 20) - U (-(19 / 20)) * V (-(19 / 20))) -
          ∫ v in (-(19 / 20) : ℝ)..(19 / 20), U' v * V v) := by rw [hibp]
    _ = _ := by
        dsimp [U, V, U']
        rw [hpull]
        have hc1 : ((-(19 / 20) : ℝ) : ℂ) = (-(19 / 20) : ℂ) := by push_cast; ring
        have hc2 : ((19 / 20 : ℝ) : ℂ) = (19 / 20 : ℂ) := by push_cast; ring
        rw [hc1, hc2]
        field_simp [hz]
        ring

private lemma norm_exp_mul_ofReal_le_13_5 {z : ℂ} (hz : |z.re| ≤ 1) {v : ℝ}
    (hv1 : -(19 / 20) ≤ v) (hv2 : v ≤ 19 / 20) :
    ‖Complex.exp (z * (v : ℂ))‖ ≤ 13 / 5 := by
  rw [Complex.norm_exp]
  have hre : (z * (v : ℂ)).re = z.re * v := by simp
  rw [hre]
  have hprod : z.re * v ≤ 19 / 20 := by
    have h1 : z.re * v ≤ |z.re * v| := le_abs_self _
    rw [abs_mul] at h1
    have hv_abs : |v| ≤ 19 / 20 := abs_le.mpr ⟨hv1, hv2⟩
    calc z.re * v ≤ |z.re| * |v| := h1
      _ ≤ 1 * (19 / 20) := mul_le_mul hz hv_abs (abs_nonneg _) zero_le_one
      _ = 19 / 20 := one_mul _
  exact (Real.exp_le_exp.mpr hprod).trans exp_19_20_le

/-- Uniform 2-fold IBP bound `‖z^2 * bochnerLaplace z‖ ≤ 38` on the strip `|z.re| ≤ 1`. -/
theorem norm_sq_mul_bochnerLaplace_le {z : ℂ} (hz_re : |z.re| ≤ 1) :
    ‖z ^ 2 * bochnerLaplace z‖ ≤ 38 := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [ibp2_bochnerLaplace hz0]
    have hb1 : ‖(bochnerBaseD1 (-(19 / 20)) : ℂ) * Complex.exp (z * (-(19 / 20) : ℂ))‖ ≤
        (14459 / 4000 : ℝ) * (13 / 5) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hd1 : |bochnerBaseD1 (-(19 / 20))| = 14459 / 4000 := by unfold bochnerBaseD1; norm_num
      have he1 : ‖Complex.exp (z * (-(19 / 20) : ℂ))‖ ≤ 13 / 5 := by
        simpa [show ((-(19 / 20) : ℝ) : ℂ) = (-(19 / 20) : ℂ) by push_cast; ring] using
          norm_exp_mul_ofReal_le_13_5 hz_re le_rfl (by norm_num)
      rw [hd1]
      exact mul_le_mul_of_nonneg_left he1 (by norm_num)
    have hb2 : ‖(bochnerBaseD1 (19 / 20) : ℂ) * Complex.exp (z * (19 / 20 : ℂ))‖ ≤
        (14459 / 4000 : ℝ) * (13 / 5) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hd1 : |bochnerBaseD1 (19 / 20)| = 14459 / 4000 := by unfold bochnerBaseD1; norm_num
      have he1 : ‖Complex.exp (z * (19 / 20 : ℂ))‖ ≤ 13 / 5 := by
        simpa [show ((19 / 20 : ℝ) : ℂ) = (19 / 20 : ℂ) by push_cast; ring] using
          norm_exp_mul_ofReal_le_13_5 hz_re (by norm_num) le_rfl
      rw [hd1]
      exact mul_le_mul_of_nonneg_left he1 (by norm_num)
    have hint_bd : ‖∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBaseD2 v : ℂ)‖ ≤
        (13 / 5 : ℝ) * (14459 / 2000) := by
      have hmono : ∀ v ∈ Set.uIoc (-(19 / 20) : ℝ) (19 / 20),
          ‖Complex.exp (z * (v : ℂ)) * (bochnerBaseD2 v : ℂ)‖ ≤ (13 / 5 : ℝ) * (-bochnerBaseD2 v) := by
        intro v hv
        rw [Set.uIoc_of_le (by norm_num)] at hv
        have hd2_neg : bochnerBaseD2 v ≤ 0 := by unfold bochnerBaseD2; nlinarith [sq_nonneg v]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hd2_neg]
        exact mul_le_mul_of_nonneg_right (norm_exp_mul_ofReal_le_13_5 hz_re hv.1.le hv.2)
          (by linarith)
      have hint_r : IntervalIntegrable (fun v : ℝ => (13 / 5 : ℝ) * (-bochnerBaseD2 v))
          volume (-(19 / 20)) (19 / 20) := by
        unfold bochnerBaseD2; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun v hv => hmono v (Set.Ioc_subset_uIoc hv)) hint_r
      have hftc : ∫ v in (-(19 / 20) : ℝ)..(19 / 20), -bochnerBaseD2 v = 14459 / 2000 := by
        have hd : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20),
            HasDerivAt (fun x => -bochnerBaseD1 x) (-bochnerBaseD2 v) v :=
          fun v _ => (hasDerivAt_bochnerBaseD1 v).fun_neg
        have hi : IntervalIntegrable (fun v => -bochnerBaseD2 v) volume (-(19 / 20)) (19 / 20) := by
          unfold bochnerBaseD2; exact (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
        unfold bochnerBaseD1; norm_num
      rw [intervalIntegral.integral_const_mul, hftc] at h1
      exact h1
    have htri1 := norm_add_le
      ((bochnerBaseD1 (-(19 / 20)) : ℂ) * Complex.exp (z * (-(19 / 20) : ℂ)) -
        (bochnerBaseD1 (19 / 20) : ℂ) * Complex.exp (z * (19 / 20 : ℂ)))
      (∫ v in (-(19 / 20) : ℝ)..(19 / 20), Complex.exp (z * (v : ℂ)) * (bochnerBaseD2 v : ℂ))
    have htri2 := norm_sub_le
      ((bochnerBaseD1 (-(19 / 20)) : ℂ) * Complex.exp (z * (-(19 / 20) : ℂ)))
      ((bochnerBaseD1 (19 / 20) : ℂ) * Complex.exp (z * (19 / 20 : ℂ)))
    linarith

/-- Sharp 0-IBP bound `‖bochnerLaplace z‖ ≤ 8 / 5` on `|z.re| = 1`. -/
theorem norm_bochnerLaplace_le_of_abs_re_eq_one {z : ℂ} (hz_re : |z.re| = 1) :
    ‖bochnerLaplace z‖ ≤ 8 / 5 := by
  have hunit : ∀ w : ℂ, w.re = 1 → ‖bochnerLaplace w‖ ≤ 8 / 5 := by
    intro w hw
    unfold bochnerLaplace
    have hmono : ∀ v ∈ Set.uIoc (-(19 / 20) : ℝ) (19 / 20),
        ‖Complex.exp (w * (v : ℂ)) * (bochnerBase v : ℂ)‖ ≤ Real.exp v * bochnerBase v := by
      intro v hv
      rw [Set.uIoc_of_le (by norm_num)] at hv
      have hbase_nn : 0 ≤ bochnerBase v := by
        have h := bochnerBaseExt_nonneg v
        unfold bochnerBaseExt at h
        rwa [ite_eq_left_iff.mpr (fun hn => (hn (abs_le.mpr ⟨hv.1.le, hv.2⟩)).elim)] at h
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hbase_nn]
      have hre : (w * (v : ℂ)).re = v := by simp [hw]
      rw [hre]
    let Q1 : ℝ → ℝ := fun v =>
      Real.exp v * (-9317 / 400 + (4839 / 200) * v - (4839 / 400) * v ^ 2 + 4 * v ^ 3 - v ^ 4)
    have hQ1 : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) (19 / 20),
        HasDerivAt Q1 (Real.exp v * bochnerBase v) v := by
      intro v _
      dsimp [Q1]
      unfold bochnerBase
      have hp : HasDerivAt
          (fun x : ℝ => -9317 / 400 + (4839 / 200) * x - (4839 / 400) * x ^ 2 + 4 * x ^ 3 - x ^ 4)
          (4839 / 200 - (4839 / 200) * v + 12 * v ^ 2 - 4 * v ^ 3) v := by
        have h1 := ((((hasDerivAt_const v (-9317 / 400 : ℝ)).fun_add
          ((hasDerivAt_id v).const_mul (4839 / 200 : ℝ))).fun_sub
          ((hasDerivAt_pow 2 v).const_mul (4839 / 400 : ℝ))).fun_add
          ((hasDerivAt_pow 3 v).const_mul 4)).fun_sub (hasDerivAt_pow 4 v)
        exact h1.congr_deriv (by simp; ring)
      exact ((Real.hasDerivAt_exp v).fun_mul hp).congr_deriv (by ring)
    have hint_r : IntervalIntegrable (fun v : ℝ => Real.exp v * bochnerBase v) volume (-(19 / 20)) (19 / 20) := by
      unfold bochnerBase; exact (by fun_prop : Continuous _).intervalIntegrable _ _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun v hv => hmono v (Set.Ioc_subset_uIoc hv)) hint_r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ1 hint_r] at h1
    dsimp [Q1] at h1
    have hexp_inv : Real.exp (-(19 / 20 : ℝ)) ≤ 1000 / 2585 := by
      rw [Real.exp_neg]
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2585 / 1000) exp_19_20_ge
      simpa using h
    linarith [exp_19_20_ge, hexp_inv]
  rcases eq_or_eq_neg_of_abs_eq hz_re with h1 | h1
  · exact hunit z h1
  · rw [← bochnerLaplace_even]
    exact hunit (-z) (by simp [h1])

/-- Sharp 1-IBP bound `‖z * bochnerLaplace z‖ ≤ 3` on `|z.re| = 1`. -/
theorem norm_mul_bochnerLaplace_le_of_abs_re_eq_one {z : ℂ} (hz_re : |z.re| = 1) :
    ‖z * bochnerLaplace z‖ ≤ 3 := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_re, abs_zero] at hz_re; norm_num at hz_re
  have hunit : ∀ w : ℂ, w.re = 1 → ‖w * bochnerLaplace w‖ ≤ 3 := by
    intro w hw
    have hw0 : w ≠ 0 := by intro h; rw [h, zero_re] at hw; norm_num at hw
    rw [ibp1_bochnerLaplace hw0, norm_neg]
    have hc_int : Continuous (fun v : ℝ => Complex.exp (w * (v : ℂ)) * (bochnerBaseD1 v : ℂ)) := by
      unfold bochnerBaseD1; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_int.intervalIntegrable (-(19 / 20)) 0) (hc_int.intervalIntegrable 0 (19 / 20))]
    have hneg_part : ‖∫ v in (-(19 / 20) : ℝ)..0, Complex.exp (w * (v : ℂ)) * (bochnerBaseD1 v : ℂ)‖ ≤
        361 / 400 := by
      have hmono : ∀ v ∈ Set.uIoc (-(19 / 20) : ℝ) 0,
          ‖Complex.exp (w * (v : ℂ)) * (bochnerBaseD1 v : ℂ)‖ ≤ bochnerBaseD1 v := by
        intro v hv
        rw [Set.uIoc_of_le (by norm_num)] at hv
        have hd1_nn : 0 ≤ bochnerBaseD1 v := by
          unfold bochnerBaseD1
          have hv3 : v ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hv.2
          linarith [hv.2]
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hd1_nn]
        have hre : (w * (v : ℂ)).re = v := by simp [hw]
        rw [hre]
        exact mul_le_of_le_one_left hd1_nn (Real.exp_le_one_iff.mpr hv.2)
      have hi : IntervalIntegrable bochnerBaseD1 volume (-(19 / 20)) 0 := by
        unfold bochnerBaseD1; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun v hv => hmono v (Set.Ioc_subset_uIoc hv)) hi
      have hd : ∀ v ∈ Set.uIcc (-(19 / 20) : ℝ) 0, HasDerivAt bochnerBase (bochnerBaseD1 v) v :=
        fun v _ => hasDerivAt_bochnerBase v
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at h1
      unfold bochnerBase at h1
      linarith
    have hpos_part : ‖∫ v in (0 : ℝ)..(19 / 20), Complex.exp (w * (v : ℂ)) * (bochnerBaseD1 v : ℂ)‖ ≤
        2 := by
      have hmono : ∀ v ∈ Set.uIoc (0 : ℝ) (19 / 20),
          ‖Complex.exp (w * (v : ℂ)) * (bochnerBaseD1 v : ℂ)‖ ≤ Real.exp v * (-bochnerBaseD1 v) := by
        intro v hv
        rw [Set.uIoc_of_le (by norm_num)] at hv
        have hd1_np : bochnerBaseD1 v ≤ 0 := by
          unfold bochnerBaseD1
          have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv.1.le 3
          linarith [hv.1]
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hd1_np]
        have hre : (w * (v : ℂ)).re = v := by simp [hw]
        rw [hre]
      let Q2 : ℝ → ℝ := fun v =>
        Real.exp v * (-4839 / 200 + (4839 / 200) * v - 12 * v ^ 2 + 4 * v ^ 3)
      have hQ2 : ∀ v ∈ Set.uIcc (0 : ℝ) (19 / 20),
          HasDerivAt Q2 (Real.exp v * (-bochnerBaseD1 v)) v := by
        intro v _
        dsimp [Q2]
        unfold bochnerBaseD1
        have hp : HasDerivAt
            (fun x : ℝ => -4839 / 200 + (4839 / 200) * x - 12 * x ^ 2 + 4 * x ^ 3)
            (4839 / 200 - 24 * v + 12 * v ^ 2) v := by
          have h1 := (((hasDerivAt_const v (-4839 / 200 : ℝ)).fun_add
            ((hasDerivAt_id v).const_mul (4839 / 200 : ℝ))).fun_sub
            ((hasDerivAt_pow 2 v).const_mul 12)).fun_add ((hasDerivAt_pow 3 v).const_mul 4)
          exact h1.congr_deriv (by simp; ring)
        exact ((Real.hasDerivAt_exp v).fun_mul hp).congr_deriv (by ring)
      have hi : IntervalIntegrable (fun v : ℝ => Real.exp v * (-bochnerBaseD1 v)) volume 0 (19 / 20) := by
        unfold bochnerBaseD1; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun v hv => hmono v (Set.Ioc_subset_uIoc hv)) hi
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ2 hi] at h1
      dsimp [Q2] at h1
      rw [Real.exp_zero] at h1
      linarith [exp_19_20_ge]
    have htri := norm_add_le
      (∫ v in (-(19 / 20) : ℝ)..0, Complex.exp (w * (v : ℂ)) * (bochnerBaseD1 v : ℂ))
      (∫ v in (0 : ℝ)..(19 / 20), Complex.exp (w * (v : ℂ)) * (bochnerBaseD1 v : ℂ))
    linarith
  rcases eq_or_eq_neg_of_abs_eq hz_re with h1 | h1
  · exact hunit z h1
  · have hneg : ‖(-z) * bochnerLaplace (-z)‖ = ‖z * bochnerLaplace z‖ := by
      rw [bochnerLaplace_even, neg_mul, norm_neg]
    rw [← hneg]
    exact hunit (-z) (by simp [h1])

/-- Four-fold vertical decay of `mellinBochnerAux` across the strip `-1/2 ≤ s.re ≤ 3/2` (`s.im ≠ 0`). -/
theorem norm_mellinBochnerAux_le_div_pow_four {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 3 / 2) (hy : s.im ≠ 0) :
    ‖mellinBochnerAux s‖ ≤ 2012 / s.im ^ 4 := by
  have hy_abs : 0 < |s.im| := abs_pos.mpr hy
  have hy4 : 0 < s.im ^ 4 := Even.pow_pos (by decide) hy
  have hre1 : |(s - 1 / 2).re| ≤ 1 := by
    have he : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    rw [he, abs_le]; constructor <;> linarith
  have hre2 : |(1 / 2 - s).re| ≤ 1 := by
    have he : (1 / 2 - s).re = -(s - 1 / 2).re := by simp
    rw [he, abs_neg]; exact hre1
  have hb1 := norm_sq_mul_bochnerLaplace_le hre1
  have hb2 := norm_sq_mul_bochnerLaplace_le hre2
  have him1 : s.im ^ 2 ≤ ‖(s - 1 / 2) ^ 2‖ := by
    rw [norm_pow]
    have h := Complex.abs_im_le_norm (s - 1 / 2)
    have him : (s - 1 / 2).im = s.im := by simp
    rw [him] at h
    nlinarith [abs_nonneg s.im, sq_abs s.im]
  have him2 : s.im ^ 2 ≤ ‖(1 / 2 - s) ^ 2‖ := by
    have he : (1 / 2 - s) ^ 2 = (s - 1 / 2) ^ 2 := by ring
    rw [he]; exact him1
  rw [mellinBochnerAux_eq_laplace, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg bochnerNorm_pos.le, le_div_iff₀ hy4]
  have hmul : (‖bochnerLaplace (s - 1 / 2)‖ * ‖bochnerLaplace (1 / 2 - s)‖) * s.im ^ 4 ≤
      38 * 38 := by
    calc (‖bochnerLaplace (s - 1 / 2)‖ * ‖bochnerLaplace (1 / 2 - s)‖) * s.im ^ 4
        = (‖bochnerLaplace (s - 1 / 2)‖ * s.im ^ 2) *
            (‖bochnerLaplace (1 / 2 - s)‖ * s.im ^ 2) := by ring
      _ ≤ (‖(s - 1 / 2) ^ 2 * bochnerLaplace (s - 1 / 2)‖) *
            (‖(1 / 2 - s) ^ 2 * bochnerLaplace (1 / 2 - s)‖) := by
          have p1 : ‖bochnerLaplace (s - 1 / 2)‖ * s.im ^ 2 ≤
              ‖(s - 1 / 2) ^ 2 * bochnerLaplace (s - 1 / 2)‖ := by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right him1 (norm_nonneg _)
          have p2 : ‖bochnerLaplace (1 / 2 - s)‖ * s.im ^ 2 ≤
              ‖(1 / 2 - s) ^ 2 * bochnerLaplace (1 / 2 - s)‖ := by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right him2 (norm_nonneg _)
          exact mul_le_mul p1 p2 (by positivity) (by positivity)
      _ ≤ 38 * 38 := mul_le_mul hb1 hb2 (norm_nonneg _) (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ bochnerNorm_pos]
  linarith [bochnerNorm_ge]

/-- Three-tier vertical envelope on `mellinBochnerAux (3/2 + y * I)` (`≤ 4`, `≤ 13 / y^2`, `≤ 2012 / y^4`). -/
theorem norm_mellinBochnerAux_three_halves_bounds (y : ℝ) :
    ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 4 ∧
      (y ≠ 0 → ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 13 / y ^ 2) ∧
      (y ≠ 0 → ‖mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 2012 / y ^ 4) := by
  set s : ℂ := (3 / 2 : ℂ) + (y : ℂ) * I
  have hre1 : |(s - 1 / 2).re| = 1 := by
    have h : (s - 1 / 2).re = 1 := by simp [s]; norm_num
    rw [h]; norm_num
  have hre2 : |(1 / 2 - s).re| = 1 := by
    have h : (1 / 2 - s).re = -1 := by simp [s]; norm_num
    rw [h]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mellinBochnerAux_eq_laplace, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg bochnerNorm_pos.le, div_le_iff₀ bochnerNorm_pos]
    have b1 := norm_bochnerLaplace_le_of_abs_re_eq_one hre1
    have b2 := norm_bochnerLaplace_le_of_abs_re_eq_one hre2
    have hm : ‖bochnerLaplace (s - 1 / 2)‖ * ‖bochnerLaplace (1 / 2 - s)‖ ≤ (8 / 5) * (8 / 5) :=
      mul_le_mul b1 b2 (norm_nonneg _) (by norm_num)
    linarith [bochnerNorm_ge]
  · intro hy
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have him1 : |y| ≤ ‖s - 1 / 2‖ := by
      have h := Complex.abs_im_le_norm (s - 1 / 2)
      have him : (s - 1 / 2).im = y := by simp [s]
      rwa [him] at h
    have him2 : |y| ≤ ‖1 / 2 - s‖ := by
      have h := Complex.abs_im_le_norm (1 / 2 - s)
      have him : (1 / 2 - s).im = -y := by simp [s]
      rwa [him, abs_neg] at h
    rw [mellinBochnerAux_eq_laplace, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg bochnerNorm_pos.le, le_div_iff₀ hy2,
      div_mul_eq_mul_div, div_le_iff₀ bochnerNorm_pos]
    have b1 := norm_mul_bochnerLaplace_le_of_abs_re_eq_one hre1
    have b2 := norm_mul_bochnerLaplace_le_of_abs_re_eq_one hre2
    have p1 : ‖bochnerLaplace (s - 1 / 2)‖ * |y| ≤ 3 := by
      calc ‖bochnerLaplace (s - 1 / 2)‖ * |y|
          ≤ ‖bochnerLaplace (s - 1 / 2)‖ * ‖s - 1 / 2‖ :=
            mul_le_mul_of_nonneg_left him1 (norm_nonneg _)
        _ = ‖(s - 1 / 2) * bochnerLaplace (s - 1 / 2)‖ := by rw [mul_comm, ← norm_mul]
        _ ≤ 3 := b1
    have p2 : ‖bochnerLaplace (1 / 2 - s)‖ * |y| ≤ 3 := by
      calc ‖bochnerLaplace (1 / 2 - s)‖ * |y|
          ≤ ‖bochnerLaplace (1 / 2 - s)‖ * ‖1 / 2 - s‖ :=
            mul_le_mul_of_nonneg_left him2 (norm_nonneg _)
        _ = ‖(1 / 2 - s) * bochnerLaplace (1 / 2 - s)‖ := by rw [mul_comm, ← norm_mul]
        _ ≤ 3 := b2
    have hmul : (‖bochnerLaplace (s - 1 / 2)‖ * ‖bochnerLaplace (1 / 2 - s)‖) * y ^ 2 ≤ 9 := by
      rw [← sq_abs]
      calc (‖bochnerLaplace (s - 1 / 2)‖ * ‖bochnerLaplace (1 / 2 - s)‖) * |y| ^ 2
          = (‖bochnerLaplace (s - 1 / 2)‖ * |y|) * (‖bochnerLaplace (1 / 2 - s)‖ * |y|) := by ring
        _ ≤ 3 * 3 := mul_le_mul p1 p2 (by positivity) (by norm_num)
        _ = 9 := by norm_num
    linarith [bochnerNorm_ge]
  · intro hy
    have hs_im : s.im = y := by simp [s]
    have h := norm_mellinBochnerAux_le_div_pow_four (s := s)
      (by simp [s]; norm_num) (by simp [s]) (by rwa [hs_im])
    rwa [hs_im] at h

/-- Uniform 0-IBP bound `‖bochnerLaplace z‖ ≤ 9 / 2` on the strip `|z.re| ≤ 1`. -/
theorem norm_bochnerLaplace_le_of_abs_re_le_one {z : ℂ} (hz_re : |z.re| ≤ 1) :
    ‖bochnerLaplace z‖ ≤ 9 / 2 := by
  unfold bochnerLaplace
  have hpt : ∀ v ∈ Set.uIoc (-(19 / 20 : ℝ)) (19 / 20),
      ‖Complex.exp (z * (v : ℂ)) * (bochnerBase v : ℂ)‖ ≤ (13 / 5 : ℝ) * (361 / 400) := by
    intro v hv
    rw [Set.uIoc_of_le (by norm_num)] at hv
    have hbase_nn : 0 ≤ bochnerBase v := by
      have h := bochnerBaseExt_nonneg v
      unfold bochnerBaseExt at h
      rwa [ite_eq_left_iff.mpr (fun hn => (hn (abs_le.mpr ⟨hv.1.le, hv.2⟩)).elim)] at h
    have hbase_hi : bochnerBase v ≤ 361 / 400 := by
      have heq : bochnerBase v = 361 / 400 - (39 / 400) * v ^ 2 - v ^ 4 := by
        unfold bochnerBase; ring
      have hv4 : 0 ≤ v ^ 4 := by positivity
      nlinarith [sq_nonneg v]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbase_nn]
    exact mul_le_mul (norm_exp_mul_ofReal_le_13_5 hz_re hv.1.le hv.2) hbase_hi hbase_nn (by norm_num)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habs : |(19 / 20 : ℝ) - -(19 / 20)| = 19 / 10 := by norm_num
  rw [habs] at h1
  linarith

/-- Uniform bound `‖mellinBochnerAux s‖ ≤ 29` across `-1 / 2 ≤ s.re ≤ 3 / 2`. -/
theorem norm_mellinBochnerAux_le_strip {s : ℂ} (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 3 / 2) :
    ‖mellinBochnerAux s‖ ≤ 29 := by
  have hre1 : |(s - 1 / 2).re| ≤ 1 := by
    have he : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    rw [he, abs_le]; constructor <;> linarith
  have hre2 : |(1 / 2 - s).re| ≤ 1 := by
    have he : (1 / 2 - s).re = -(s - 1 / 2).re := by simp
    rw [he, abs_neg]; exact hre1
  rw [mellinBochnerAux_eq_laplace, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg bochnerNorm_pos.le, div_le_iff₀ bochnerNorm_pos]
  have hm := mul_le_mul (norm_bochnerLaplace_le_of_abs_re_le_one hre1)
    (norm_bochnerLaplace_le_of_abs_re_le_one hre2) (norm_nonneg _) (by norm_num)
  linarith [bochnerNorm_ge]

/-- Uniform & 4-fold vertical decay bounds for `mellinBochner s` on `1 / 4 ≤ s.re ≤ 3 / 2`. -/
theorem norm_mellinBochner_quarter_strip_bounds {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 3 / 2) :
    ‖mellinBochner s‖ ≤ 87 ∧ (s.im ≠ 0 → ‖mellinBochner s‖ ≤ 6036 / s.im ^ 4) := by
  have hexp_le : ‖Complex.exp ((s - 1 / 2) * (-39 / 20 : ℂ))‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have hre : ((s - 1 / 2) * (-39 / 20 : ℂ)).re ≤ 39 / 40 := by
      have he : ((s - 1 / 2) * (-39 / 20 : ℂ)).re = (s.re - 1 / 2) * (-39 / 20) := by
        simp
      rw [he]; linarith
    exact ((Real.exp_le_exp.mpr hre).trans exp_39_40_le).trans (by norm_num)
  constructor
  · rw [mellinBochner_eq_exp_mul_aux, norm_mul]
    have hm := mul_le_mul hexp_le (norm_mellinBochnerAux_le_strip (by linarith) hhi)
      (norm_nonneg _) (by norm_num)
    linarith
  · intro hy
    rw [mellinBochner_eq_exp_mul_aux, norm_mul]
    have hm := mul_le_mul hexp_le (norm_mellinBochnerAux_le_div_pow_four (by linarith) hhi hy)
      (norm_nonneg _) (by norm_num)
    have h6036 : (3 : ℝ) * (2012 / s.im ^ 4) = 6036 / s.im ^ 4 := by ring
    linarith

/-- Vertical `L¹` integrability of `mellinBochnerAux` on `Re(s) = 3/2`. -/
theorem integrable_mellinBochnerAux_three_halves :
    Integrable (fun y : ℝ => mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  have hc : Continuous (fun y : ℝ => mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)) :=
    differentiable_mellinBochnerAux.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  let g : ℝ → ℝ := fun y => if |y| ≤ 1 then 4 else 13 * |y| ^ (-2 : ℝ)
  have hg_int : Integrable g := by
    have h1 : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Icc (-1) 1) :=
      continuousOn_const.integrableOn_Icc
    have h2 : IntegrableOn (fun y : ℝ => 13 * y ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 13
    have h3 : IntegrableOn (fun y : ℝ => 13 * (-y) ^ (-2 : ℝ)) (Iio (-1 : ℝ)) := by
      have hcomp := h2.comp_neg
      simpa using hcomp
    have hunion : (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 := by
      ext y; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      rcases lt_or_ge y (-1) with hlo | hlo
      · exact Or.inl (Or.inl hlo)
      · rcases le_or_gt y 1 with hhi | hhi
        · exact Or.inl (Or.inr ⟨hlo, hhi⟩)
        · exact Or.inr hhi
    rw [← integrableOn_univ, hunion]
    refine IntegrableOn.union (IntegrableOn.union ?_ ?_) ?_
    · refine h3.congr_fun (fun y hy => ?_) measurableSet_Iio
      have hy' : y < -1 := hy
      have habs : ¬ |y| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h => (habs h).elim), abs_of_neg (by linarith)]
    · refine h1.congr_fun (fun y hy => ?_) measurableSet_Icc
      dsimp only [g]
      rw [ite_eq_left_iff.mpr (fun hn => (hn (abs_le.mpr hy)).elim)]
    · refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
      have hy' : 1 < y := hy
      have habs : ¬ |y| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h => (habs h).elim), abs_of_pos (by linarith)]
  refine hg_int.mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  dsimp [g]
  split_ifs with h
  · exact (norm_mellinBochnerAux_three_halves_bounds y).1
  · push Not at h
    have hy_ne : y ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; linarith
    have hy_pos : 0 < |y| := lt_trans zero_lt_one h
    have hrp : 13 / y ^ 2 = 13 * |y| ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hy_pos.le, Real.rpow_two, sq_abs]; ring
    rw [← hrp]
    exact (norm_mellinBochnerAux_three_halves_bounds y).2.1 hy_ne

/-- Exact Mellin inversion identity `(1 / (2π)) ∫ y, mellinBochnerAux (3/2 + y I) dy = bochnerAuxKernel 1`. -/
theorem integral_mellinBochnerAux_three_halves :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ y : ℝ, mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)) =
      (bochnerAuxKernel 1 : ℂ) := by
  let fC : ℝ → ℂ := fun t => (bochnerAuxKernel t : ℂ)
  have hloc : LocallyIntegrableOn fC (Ioi 0) := by
    have hc : ContinuousOn fC (Ioi 0) := by
      intro t ht
      have ht' : 0 < t := ht
      have hev : fC =ᶠ[𝓝 t]
          fun x => ((x ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log x) / bochnerNorm : ℝ) : ℂ) := by
        filter_upwards [Ioi_mem_nhds ht'] with x hx
        have hx' : 0 < x := hx
        simp [fC, bochnerAuxKernel, hx']
      have hc_pt : ContinuousAt
          (fun x : ℝ => ((x ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log x) / bochnerNorm : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          (((Real.continuousAt_rpow_const t _ (Or.inl ht'.ne')).mul
            (contDiff_two_bochnerAuto.continuous.continuousAt.comp
              (Real.continuousAt_log ht'.ne'))).div_const _)
      exact (hc_pt.congr hev.symm).continuousWithinAt
    exact hc.locallyIntegrableOn measurableSet_Ioi
  have ho_top : fC =O[atTop] (fun t : ℝ => t ^ (-(5 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.exp (19 / 10 : ℝ))] with t ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos _) ht
    have hlog : 19 / 10 < Real.log t := (Real.lt_log_iff_exp_lt ht_pos).mpr ht
    have habs : ¬ |Real.log t| ≤ 19 / 10 := by rw [abs_of_pos (by linarith)]; linarith
    simp [fC, bochnerAuxKernel, ht_pos, bochnerAuto_eq_ite, habs]
  have ho_zero : fC =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-19 / 10 : ℝ))] with t ht
    have ht_pos : 0 < t := ht.1
    have hlog : Real.log t < -19 / 10 := (Real.log_lt_iff_lt_exp ht_pos).mpr ht.2
    have habs : ¬ |Real.log t| ≤ 19 / 10 := by rw [abs_of_neg (by linarith)]; linarith
    simp [fC, bochnerAuxKernel, ht_pos, bochnerAuto_eq_ite, habs]
  have hconv : MellinConvergent fC ((3 / 2 : ℝ) : ℂ) :=
    mellinConvergent_of_isBigO_rpow hloc ho_top (by simp; norm_num) ho_zero (by simp; norm_num)
  have hvi : Integrable (fun y : ℝ => mellin fC (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    simpa [mellinBochnerAux, fC] using integrable_mellinBochnerAux_three_halves
  have hc1 : ContinuousAt fC 1 := by
    have hev : fC =ᶠ[𝓝 (1 : ℝ)]
        fun x => ((x ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log x) / bochnerNorm : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
      have hx' : 0 < x := hx
      simp [fC, bochnerAuxKernel, hx']
    have hc_pt : ContinuousAt
        (fun x : ℝ => ((x ^ (-(1 / 2 : ℝ)) * bochnerAuto (Real.log x) / bochnerNorm : ℝ) : ℂ)) 1 :=
      Complex.continuous_ofReal.continuousAt.comp
        (((Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).mul
          (contDiff_two_bochnerAuto.continuous.continuousAt.comp
            (Real.continuousAt_log one_ne_zero))).div_const _)
    exact hc_pt.congr hev.symm
  have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) fC zero_lt_one hconv hvi hc1
  rw [mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hinv
  change (1 / (2 * (Real.pi : ℂ))) *
      (∫ y : ℝ, mellinBochnerAux ((3 / 2 : ℂ) + (y : ℂ) * I)) = fC 1
  rw [← hinv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp [mellinBochnerAux, fC]
  simp

end
end GoldbachBelowTwo.K2.SmoothExplicitFormula
