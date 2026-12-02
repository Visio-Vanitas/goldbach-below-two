import GoldbachBelowTwo.External.Spectral.R1b.Psi1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R1b: explicit Gevrey derivative bound `BumpDerivBound ψ₁`

We prove `bumpDerivBound_ψ₁ : BumpDerivBound ψ₁`, i.e., for all `j : ℕ` and `x : ℝ`,
`|iteratedDeriv j ψ₁ x| ≤ 4 ^ j * j! * (j + 1)!`.

The proof reduces by symmetry (`ψ₁(3 - x) = ψ₁(x)` and `s(1 - t) = 1 - s(t)`) and continuity to
proving `|iteratedDeriv j Real.smoothTransition t| ≤ 2 ^ j * j! * (j + 1)!` for `j ≥ 1` and
`t ∈ (0, 1 / 2]`. On the open disk `D(1/2, 1/2) ⊂ ℂ`, the analytic continuation
`S(z) = (1 + exp(1/z - 1/(1-z)))⁻¹` of `Real.smoothTransition` is holomorphic, and Cauchy's
derivative estimate (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) yields the
bound uniformly in `j` and `t` (with direct 1st/2nd derivative checks on `[11/50, 1/2]`).
-/

open Complex Metric Set
open scoped ContDiff Real

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-! ### Complex analytic extension of `Real.smoothTransition` -/

private noncomputable def gC (z : ℂ) : ℂ := z⁻¹ - (1 - z)⁻¹

private noncomputable def SC (z : ℂ) : ℂ := (1 + Complex.exp (gC z))⁻¹

private lemma gC_re (z : ℂ) :
    (gC z).re = z.re / Complex.normSq z - (1 - z.re) / Complex.normSq (1 - z) := by
  simp [gC, Complex.inv_re]

private lemma gC_im (z : ℂ) :
    (gC z).im = -z.im * (1 / Complex.normSq z + 1 / Complex.normSq (1 - z)) := by
  simp only [gC, Complex.sub_im, Complex.inv_im, Complex.one_im, zero_sub]
  ring

private lemma normSq_eq_re_sq_add_im_sq (z : ℂ) :
    Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]; ring

private lemma normSq_one_sub_eq (z : ℂ) :
    Complex.normSq (1 - z) = (1 - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  ring

private lemma gC_re_formula (z : ℂ) (hz0 : z ≠ 0) (hz1 : 1 - z ≠ 0) :
    (gC z).re = (1 - 2 * z.re) * (1 / 4 - Complex.normSq (z - (1 / 2 : ℂ))) /
      (Complex.normSq z * Complex.normSq (1 - z)) := by
  have h1 : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz0).ne'
  have h2 : Complex.normSq (1 - z) ≠ 0 := (Complex.normSq_pos.mpr hz1).ne'
  rw [gC_re]
  have hns : Complex.normSq (z - (1 / 2 : ℂ)) = (z.re - 1 / 2) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero]
    ring
  rw [hns, normSq_eq_re_sq_add_im_sq, normSq_one_sub_eq]
  rw [normSq_eq_re_sq_add_im_sq] at h1
  rw [normSq_one_sub_eq] at h2
  field_simp
  ring

private lemma abs_gC_im_le {z : ℂ} (hx0 : 0 < z.re) (hx1 : z.re < 1) :
    |(gC z).im| ≤ 1 / (2 * z.re * (1 - z.re)) := by
  rw [gC_im, abs_mul, abs_neg]
  have h1 : 0 < Complex.normSq z := by
    rw [normSq_eq_re_sq_add_im_sq]; positivity
  have h2 : 0 < Complex.normSq (1 - z) := by
    rw [normSq_one_sub_eq]; have : 0 < 1 - z.re := by linarith
    positivity
  rw [abs_of_pos (add_pos (one_div_pos.mpr h1) (one_div_pos.mpr h2))]
  have ha : |z.im| / Complex.normSq z ≤ 1 / (2 * z.re) := by
    rw [div_le_div_iff₀ h1 (by positivity), normSq_eq_re_sq_add_im_sq]
    have hsq : 0 ≤ (z.re - |z.im|) ^ 2 := sq_nonneg _
    have him : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith only [hsq, him]
  have hb : |z.im| / Complex.normSq (1 - z) ≤ 1 / (2 * (1 - z.re)) := by
    have h1x : 0 < 1 - z.re := by linarith
    rw [div_le_div_iff₀ h2 (by positivity), normSq_one_sub_eq]
    have hsq : 0 ≤ ((1 - z.re) - |z.im|) ^ 2 := sq_nonneg _
    have him : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith only [hsq, him]
  have hsum : 1 / (2 * z.re) + 1 / (2 * (1 - z.re)) = 1 / (2 * z.re * (1 - z.re)) := by
    have h1x : 1 - z.re ≠ 0 := by linarith
    have hx0' : z.re ≠ 0 := hx0.ne'
    field_simp; ring
  calc |z.im| * (1 / Complex.normSq z + 1 / Complex.normSq (1 - z))
      = |z.im| / Complex.normSq z + |z.im| / Complex.normSq (1 - z) := by ring
    _ ≤ 1 / (2 * z.re) + 1 / (2 * (1 - z.re)) := add_le_add ha hb
    _ = 1 / (2 * z.re * (1 - z.re)) := hsum

/-! ### Lower bounds on `‖1 + Complex.exp w‖` -/

private lemma norm_one_add_exp_ge_exp_sub_one (w : ℂ) :
    Real.exp w.re - 1 ≤ ‖1 + Complex.exp w‖ := by
  have h := norm_sub_norm_le (Complex.exp w) (-1 : ℂ)
  rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, Complex.norm_exp] at h
  exact h

private lemma norm_one_add_exp_ge_one_sub_exp (w : ℂ) :
    1 - Real.exp w.re ≤ ‖1 + Complex.exp w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-Complex.exp w)
  rw [sub_neg_eq_add, norm_one, norm_neg, Complex.norm_exp] at h
  exact h

private lemma norm_one_add_exp_sq (w : ℂ) :
    ‖1 + Complex.exp w‖ ^ 2 = (Real.exp w.re + Real.cos w.im) ^ 2 + (Real.sin w.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.exp_re, Complex.add_im, Complex.one_im,
    Complex.exp_im, zero_add]
  have hcs := Real.cos_sq_add_sin_sq w.im
  calc (1 + Real.exp w.re * Real.cos w.im) * (1 + Real.exp w.re * Real.cos w.im) +
        Real.exp w.re * Real.sin w.im * (Real.exp w.re * Real.sin w.im)
      = 1 + 2 * Real.exp w.re * Real.cos w.im +
          (Real.exp w.re) ^ 2 * (Real.cos w.im ^ 2 + Real.sin w.im ^ 2) := by ring
    _ = 1 + 2 * Real.exp w.re * Real.cos w.im + (Real.exp w.re) ^ 2 * 1 := by rw [hcs]
    _ = (Real.exp w.re) ^ 2 + 2 * Real.exp w.re * Real.cos w.im +
          (Real.cos w.im ^ 2 + Real.sin w.im ^ 2) := by rw [hcs]; ring
    _ = (Real.exp w.re + Real.cos w.im) ^ 2 + Real.sin w.im ^ 2 := by ring

private lemma norm_one_add_exp_ge_sin_of_abs_im_le {w : ℂ} {v₀ : ℝ}
    (hv₀_lt : v₀ < Real.pi) (hw : |w.im| ≤ v₀) :
    Real.sin v₀ ≤ ‖1 + Complex.exp w‖ := by
  by_cases hpi2 : |w.im| ≤ Real.pi / 2
  · have hcos : 0 ≤ Real.cos w.im := Real.cos_nonneg_of_mem_Icc (abs_le.mp hpi2)
    have hsq : 1 ≤ ‖1 + Complex.exp w‖ ^ 2 := by
      rw [norm_one_add_exp_sq]
      have hcs := Real.cos_sq_add_sin_sq w.im
      have hexp := Real.exp_pos w.re
      nlinarith only [hcos, hcs, hexp]
    have h1 : 1 ≤ ‖1 + Complex.exp w‖ := by nlinarith only [hsq, norm_nonneg (1 + Complex.exp w)]
    exact (Real.sin_le_one v₀).trans h1
  · push Not at hpi2
    have hsin_le : Real.sin v₀ ≤ |Real.sin w.im| := by
      have h1 : Real.sin v₀ ≤ Real.sin |w.im| := by
        rw [← Real.sin_pi_sub v₀, ← Real.sin_pi_sub |w.im|]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have h2 : Real.sin |w.im| = |Real.sin w.im| := by
        rcases le_or_gt 0 w.im with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0])
        · rw [abs_of_neg h0, Real.sin_neg]
          have hpos : 0 ≤ Real.sin (-w.im) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h0])
          rw [Real.sin_neg] at hpos
          rw [abs_of_nonpos (by linarith)]
      linarith
    have hsq : (Real.sin w.im) ^ 2 ≤ ‖1 + Complex.exp w‖ ^ 2 := by
      rw [norm_one_add_exp_sq]; nlinarith only [sq_nonneg (Real.exp w.re + Real.cos w.im)]
    have h2 : |Real.sin w.im| ≤ ‖1 + Complex.exp w‖ := by
      nlinarith only [hsq, sq_abs (Real.sin w.im), abs_nonneg (Real.sin w.im),
        norm_nonneg (1 + Complex.exp w)]
    exact hsin_le.trans h2

/-! ### Holomorphicity of `SC` on `ball (1/2 : ℂ) (1/2)` -/

private lemma one_add_exp_gC_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (1 / 2 : ℂ) (1 / 2)) :
    z ≠ 0 ∧ 1 - z ≠ 0 ∧ 1 + Complex.exp (gC z) ≠ 0 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hns : Complex.normSq (z - (1 / 2 : ℂ)) < 1 / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [hz, norm_nonneg (z - (1 / 2 : ℂ))]
  have hre : |z.re - 1 / 2| < 1 / 2 := by
    have h1 : |z.re - 1 / 2| = |(z - (1 / 2 : ℂ)).re| := by
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans_lt hz
  have hx0 : 0 < z.re := by linarith [(abs_lt.mp hre).1]
  have hx1 : z.re < 1 := by linarith [(abs_lt.mp hre).2]
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hx0; linarith
  have hz1 : 1 - z ≠ 0 := fun h => by
    have : (1 - z).re = 0 := by rw [h]; simp
    simp only [Complex.sub_re, Complex.one_re] at this; linarith
  refine ⟨hz0, hz1, ?_⟩
  rcases lt_trichotomy z.re (1 / 2) with hlt | heq | hgt
  · have hgre : 0 < (gC z).re := by
      rw [gC_re_formula z hz0 hz1]
      have hnum : 0 < (1 - 2 * z.re) * (1 / 4 - Complex.normSq (z - (1 / 2 : ℂ))) :=
        mul_pos (by linarith) (by linarith)
      have hden : 0 < Complex.normSq z * Complex.normSq (1 - z) :=
        mul_pos (Complex.normSq_pos.mpr hz0) (Complex.normSq_pos.mpr hz1)
      exact div_pos hnum hden
    have hlb : 0 < ‖1 + Complex.exp (gC z)‖ := by
      have := norm_one_add_exp_ge_exp_sub_one (gC z)
      have := Real.one_lt_exp_iff.mpr hgre
      linarith
    exact norm_pos_iff.mp hlb
  · have him : |(gC z).im| ≤ 2 := by
      have := abs_gC_im_le hx0 hx1
      rw [heq] at this; norm_num at this; exact this
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hsin : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) hpi
    have hlb : Real.sin 2 ≤ ‖1 + Complex.exp (gC z)‖ :=
      norm_one_add_exp_ge_sin_of_abs_im_le hpi him
    exact norm_pos_iff.mp (hsin.trans_le hlb)
  · have hgre : (gC z).re < 0 := by
      rw [gC_re_formula z hz0 hz1]
      have hnum : (1 - 2 * z.re) * (1 / 4 - Complex.normSq (z - (1 / 2 : ℂ))) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have hden : 0 < Complex.normSq z * Complex.normSq (1 - z) :=
        mul_pos (Complex.normSq_pos.mpr hz0) (Complex.normSq_pos.mpr hz1)
      exact div_neg_of_neg_of_pos hnum hden
    have hlb : 0 < ‖1 + Complex.exp (gC z)‖ := by
      have := norm_one_add_exp_ge_one_sub_exp (gC z)
      have := Real.exp_lt_one_iff.mpr hgre
      linarith
    exact norm_pos_iff.mp hlb

private lemma differentiableOn_SC : DifferentiableOn ℂ SC (ball (1 / 2 : ℂ) (1 / 2)) := by
  intro z hz
  obtain ⟨hz0, hz1, hd⟩ := one_add_exp_gC_ne_zero_of_mem_ball hz
  have hg : DifferentiableAt ℂ gC z := by
    unfold gC
    exact (differentiableAt_id.inv hz0).sub
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hz1)
  have hS : DifferentiableAt ℂ SC z := by
    unfold SC
    exact ((differentiableAt_const (1 : ℂ)).add (hg.cexp)).inv hd
  exact hS.differentiableWithinAt

private lemma smoothTransition_eq_inv_one_add_exp {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.smoothTransition t = (1 + Real.exp (t⁻¹ - (1 - t)⁻¹))⁻¹ := by
  unfold Real.smoothTransition
  have h1 : expNegInvGlue t = Real.exp (-t⁻¹) := by simp [expNegInvGlue, not_le.mpr ht0]
  have h2 : expNegInvGlue (1 - t) = Real.exp (-(1 - t)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr (by linarith : 0 < 1 - t)]
  rw [h1, h2]
  have he1 : Real.exp (-t⁻¹) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp (-t⁻¹) * Real.exp (t⁻¹ - (1 - t)⁻¹) = Real.exp (-(1 - t)⁻¹) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : 1 + Real.exp (t⁻¹ - (1 - t)⁻¹) ≠ 0 := by positivity
  have hden2 : Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹) ≠ 0 := by positivity
  rw [eq_comm, inv_eq_iff_eq_inv, inv_div, eq_div_iff he1]
  linarith [mul_add (Real.exp (-t⁻¹)) 1 (Real.exp (t⁻¹ - (1 - t)⁻¹)), hmul]

private lemma SC_ofReal_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    SC (t : ℂ) = ((Real.smoothTransition t : ℝ) : ℂ) := by
  rw [smoothTransition_eq_inv_one_add_exp ht0 ht1]
  unfold SC gC
  push_cast
  rfl

private lemma iteratedDeriv_SC_ofReal (n : ℕ) :
    ∀ t : ℝ, 0 < t → t < 1 →
      iteratedDeriv n SC (t : ℂ) = ((iteratedDeriv n Real.smoothTransition t : ℝ) : ℂ) := by
  have hCD : ContDiffOn ℂ ⊤ SC (ball (1 / 2 : ℂ) (1 / 2)) :=
    differentiableOn_SC.contDiffOn isOpen_ball
  induction n with
  | zero =>
    intro t ht0 ht1
    simp [iteratedDeriv_zero, SC_ofReal_eq ht0 ht1]
  | succ n ih =>
    intro t ht0 ht1
    have htmem : (t : ℂ) ∈ ball (1 / 2 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm,
        show (t : ℂ) - (1 / 2 : ℂ) = ((t - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hdiff_within : DifferentiableAt ℂ (iteratedDerivWithin n SC (ball (1 / 2 : ℂ) (1 / 2))) (t : ℂ) :=
      (hCD.differentiableOn_iteratedDerivWithin (m := n) (by simp) isOpen_ball.uniqueDiffOn).differentiableAt
        (isOpen_ball.mem_nhds htmem)
    have hev_eq : iteratedDerivWithin n SC (ball (1 / 2 : ℂ) (1 / 2)) =ᶠ[nhds (t : ℂ)] iteratedDeriv n SC := by
      filter_upwards [isOpen_ball.mem_nhds htmem] with z hz
      exact iteratedDerivWithin_of_isOpen isOpen_ball hz
    have hdiff : DifferentiableAt ℂ (iteratedDeriv n SC) (t : ℂ) :=
      hdiff_within.congr_of_eventuallyEq hev_eq.symm
    have hdC : HasDerivAt (fun y : ℝ => iteratedDeriv n SC (y : ℂ))
        (iteratedDeriv (n + 1) SC (t : ℂ)) t := by
      rw [iteratedDeriv_succ]
      exact hdiff.hasDerivAt.comp_ofReal
    have hev : (fun y : ℝ => iteratedDeriv n SC (y : ℂ)) =ᶠ[nhds t]
        fun y : ℝ => ((iteratedDeriv n Real.smoothTransition y : ℝ) : ℂ) := by
      have hIoo : Ioo (0 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds ht0 ht1
      filter_upwards [hIoo] with y hy
      exact ih y hy.1 hy.2
    have hdC' : HasDerivAt (fun y : ℝ => ((iteratedDeriv n Real.smoothTransition y : ℝ) : ℂ))
        (iteratedDeriv (n + 1) SC (t : ℂ)) t := hdC.congr_of_eventuallyEq hev.symm
    have hs_diff : DifferentiableAt ℝ (iteratedDeriv n Real.smoothTransition) t :=
      (Real.smoothTransition.contDiff.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n))).differentiableAt
    have hdR : HasDerivAt (fun y : ℝ => ((iteratedDeriv n Real.smoothTransition y : ℝ) : ℂ))
        ((iteratedDeriv (n + 1) Real.smoothTransition t : ℝ) : ℂ) t := by
      rw [iteratedDeriv_succ]
      exact hs_diff.hasDerivAt.ofReal_comp
    exact hdC'.unique hdR

private lemma cauchy_smoothTransition_bound {t r M : ℝ} (j : ℕ)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (hr : 0 < r) (hrt : r < t)
    (hM : ∀ z ∈ sphere (t : ℂ) r, ‖SC z‖ ≤ M) :
    |iteratedDeriv j Real.smoothTransition t| ≤ (j.factorial : ℝ) * M / r ^ j := by
  have hsub : closedBall (t : ℂ) r ⊆ ball (1 / 2 : ℂ) (1 / 2) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have htr : ‖(t : ℂ) - (1 / 2 : ℂ)‖ = 1 / 2 - t := by
      rw [show (t : ℂ) - (1 / 2 : ℂ) = ((t - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    calc ‖z - (1 / 2 : ℂ)‖ = ‖(z - (t : ℂ)) + ((t : ℂ) - (1 / 2 : ℂ))‖ := by ring_nf
      _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ) - (1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ r + (1 / 2 - t) := by rw [htr]; linarith
      _ < 1 / 2 := by linarith
  have hdiff : DiffContOnCl ℂ SC (ball (t : ℂ) r) := by
    have hcl : closure (ball (t : ℂ) r) ⊆ ball (1 / 2 : ℂ) (1 / 2) :=
      (closure_ball_subset_closedBall).trans hsub
    exact ⟨differentiableOn_SC.mono (ball_subset_closedBall.trans hsub),
      differentiableOn_SC.continuousOn.mono hcl⟩
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hdiff hM
  rw [iteratedDeriv_SC_ofReal j t ht0 (by linarith), Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

/-! ### Elementary geometric bounds on `gC` on a disk `closedBall (t : ℂ) r` -/

private lemma re_inv_ge_of_mem_closedBall {t r : ℝ} {z : ℂ}
    (hr : 0 < r) (hrt : r < t) (hz : z ∈ closedBall (t : ℂ) r) :
    1 / (t + r) ≤ (z⁻¹).re := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hsq : (z.re - t) ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
    have h1 : Complex.normSq (z - (t : ℂ)) = (z.re - t) ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    rw [← h1, Complex.normSq_eq_norm_sq]
    nlinarith only [hz, norm_nonneg (z - (t : ℂ)), hr]
  have hre_le : z.re ≤ t + r := by
    have : (z.re - t) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg z.im]
    nlinarith only [this, hr]
  have hre_pos : 0 < z.re := by
    have : (z.re - t) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg z.im]
    nlinarith only [this, hr, hrt]
  have hns_pos : 0 < Complex.normSq z := by
    rw [normSq_eq_re_sq_add_im_sq]; positivity
  rw [Complex.inv_re, div_le_div_iff₀ (by linarith : 0 < t + r) hns_pos, normSq_eq_re_sq_add_im_sq]
  nlinarith only [hsq, hre_le, hrt]

private lemma re_inv_one_sub_le_of_re_le {x₀ : ℝ} {z : ℂ}
    (hx₀ : x₀ < 1) (hx : z.re ≤ x₀) :
    ((1 - z)⁻¹).re ≤ 1 / (1 - x₀) := by
  have h1x : 0 < 1 - z.re := by linarith
  have hns : 0 < Complex.normSq (1 - z) := by rw [normSq_one_sub_eq]; positivity
  rw [Complex.inv_re, Complex.sub_re, Complex.one_re, div_le_div_iff₀ hns (by linarith),
    normSq_one_sub_eq]
  nlinarith only [hx, h1x, sq_nonneg z.im]

private lemma gC_re_ge_of_mem_closedBall {t r : ℝ} {z : ℂ}
    (hr : 0 < r) (hrt : r < t) (htr1 : t + r < 1) (hz : z ∈ closedBall (t : ℂ) r) :
    1 / (t + r) - 1 / (1 - (t + r)) ≤ (gC z).re := by
  have hre_le : z.re ≤ t + r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have : z.re - t ≤ ‖z - (t : ℂ)‖ := by
      have := Complex.re_le_norm (z - (t : ℂ))
      simpa using this
    linarith
  have h1 := re_inv_ge_of_mem_closedBall hr hrt hz
  have h2 := re_inv_one_sub_le_of_re_le htr1 hre_le
  rw [gC_re]
  have h1' : 1 / (t + r) ≤ z.re / Complex.normSq z := by simpa [Complex.inv_re] using h1
  have h2' : (1 - z.re) / Complex.normSq (1 - z) ≤ 1 / (1 - (t + r)) := by
    simpa [Complex.inv_re] using h2
  linarith

/-! ### Elementary numerical & factorial lemmas -/

private lemma exp_ge_of_sum {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    ∑ i ∈ Finset.range n, u ^ i / (i.factorial : ℝ) ≤ Real.exp u :=
  Real.sum_le_exp_of_nonneg hu n

private lemma pow_mul_exp_neg_le (j : ℕ) (hj : 1 ≤ j) {u : ℝ} (hu : 0 ≤ u) :
    u ^ j * Real.exp (-u) ≤ ((j : ℝ) / Real.exp 1) ^ j := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : u / j ≤ Real.exp (u / j - 1) := by
    have := Real.add_one_le_exp (u / j - 1); linarith
  have hpow : (u / j) ^ j ≤ (Real.exp (u / j - 1)) ^ j :=
    pow_le_pow_left₀ (by positivity) h1 j
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (j : ℝ) * (u / j - 1) = u - j := by field_simp
  rw [hmul, Real.exp_sub] at hpow
  have hej : Real.exp (j : ℝ) = (Real.exp 1) ^ j := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hej, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hpow
  have hdiv : u ^ j * Real.exp (-u) * (Real.exp 1) ^ j ≤ (j : ℝ) ^ j := by
    rw [Real.exp_neg]
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [mul_assoc, mul_comm (Real.exp u)⁻¹, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hexp]
    linarith
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact hdiv

private lemma four_mul_div_exp_pow_le_factorial :
    ∀ j : ℕ, 3 ≤ j → 4 * ((j : ℝ) / Real.exp 1) ^ j ≤ (j.factorial : ℝ) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have he : (65 / 24 : ℝ) ≤ Real.exp 1 := by
      have h := exp_ge_of_sum (u := 1) zero_le_one 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have he3 : (18 : ℝ) ≤ (Real.exp 1) ^ 3 := by
      calc (18 : ℝ) ≤ (65 / 24 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
    simp only [Nat.cast_ofNat, Nat.factorial]
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    push_cast; linarith
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hstep : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hkpos.ne']
    have hpow : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
        ((k : ℝ) / Real.exp 1) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (k : ℝ)) ^ k := by
      rw [pow_succ, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) by
        push_cast; field_simp]
      rw [mul_div_right_comm, mul_pow]
      ring
    rw [hpow, Nat.factorial_succ, Nat.cast_mul]
    calc 4 * (((k : ℝ) / Real.exp 1) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (k : ℝ)) ^ k)
        = (4 * ((k : ℝ) / Real.exp 1) ^ k) * ((((k + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (k : ℝ)) ^ k) := by ring
      _ ≤ (k.factorial : ℝ) * ((((k + 1 : ℕ) : ℝ) / Real.exp 1) * Real.exp 1) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne']; ring

private lemma one_add_inv_two_mul_pow_le (j : ℕ) (hj : 1 ≤ j) :
    (1 + 1 / (2 * (j : ℝ))) ^ j ≤ Real.exp (1 / 2) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : 1 + 1 / (2 * (j : ℝ)) ≤ Real.exp (1 / (2 * (j : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (2 * (j : ℝ)))]
  calc (1 + 1 / (2 * (j : ℝ))) ^ j ≤ (Real.exp (1 / (2 * (j : ℝ)))) ^ j :=
        pow_le_pow_left₀ (by positivity) h1 j
    _ = Real.exp ((j : ℝ) * (1 / (2 * (j : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (1 / 2) := by congr 1; field_simp

/-! ### Region A: `t ∈ (0, 1/5]` -/

private lemma regionA_small_j {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5)
    {j : ℕ} (hj : j = 1 ∨ j = 2) :
    |iteratedDeriv j Real.smoothTransition t| ≤ 2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
  set r : ℝ := t / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrt : r < t := by linarith [hr_def]
  have htr : t + r = 3 * t / 2 := by rw [hr_def]; ring
  have htr_le : t + r ≤ 3 / 10 := by linarith
  have hexp_10_7 : Real.exp (10 / 7) ≤ 21 / 5 := by
    have h7 : (Real.exp (10 / 7)) ^ 7 ≤ (21 / 5 : ℝ) ^ 7 := by
      rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (10 / 7) = ((10 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc (Real.exp 1) ^ 10 ≤ (2.72 : ℝ) ^ 10 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 10
        _ ≤ (21 / 5 : ℝ) ^ 7 := by norm_num
    exact (pow_le_pow_iff_left₀ (Real.exp_pos (10 / 7)).le (by norm_num : (0 : ℝ) ≤ 21 / 5)
      (by norm_num : 7 ≠ 0)).mp h7
  have hexp_40_21 : (6 : ℝ) ≤ Real.exp (40 / 21) := by
    have h := exp_ge_of_sum (u := 40 / 21) (by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hM : ∀ z ∈ sphere (t : ℂ) r, ‖SC z‖ ≤ (126 / 25 : ℝ) * Real.exp (-(2 / (3 * t))) := by
    intro z hz
    have hzcl : z ∈ closedBall (t : ℂ) r := sphere_subset_closedBall hz
    have hgre : 2 / (3 * t) - 10 / 7 ≤ (gC z).re := by
      have h1 := gC_re_ge_of_mem_closedBall hr hrt (by linarith) hzcl
      have h2 : 1 / (1 - (t + r)) ≤ 10 / 7 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h3 : 1 / (t + r) = 2 / (3 * t) := by rw [htr]; field_simp
      linarith
    have hgre_ge : (40 / 21 : ℝ) ≤ (gC z).re := by
      have : (10 / 3 : ℝ) ≤ 2 / (3 * t) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hden_ge : (5 / 6 : ℝ) * Real.exp (gC z).re ≤ ‖1 + Complex.exp (gC z)‖ := by
      have h1 := norm_one_add_exp_ge_exp_sub_one (gC z)
      have h2 : (6 : ℝ) ≤ Real.exp (gC z).re := hexp_40_21.trans (Real.exp_le_exp.mpr hgre_ge)
      linarith
    have hden_ge2 : (25 / 126 : ℝ) * Real.exp (2 / (3 * t)) ≤ ‖1 + Complex.exp (gC z)‖ := by
      have he : Real.exp (2 / (3 * t) - 10 / 7) ≤ Real.exp (gC z).re := Real.exp_le_exp.mpr hgre
      rw [Real.exp_sub] at he
      have hprod : (5 / 6 : ℝ) * (Real.exp (2 / (3 * t)) / (21 / 5)) ≤
          (5 / 6 : ℝ) * Real.exp (gC z).re := by
        gcongr
        exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hexp_10_7).trans he
      linarith
    rw [SC, norm_inv]
    have hpos : (0 : ℝ) < (25 / 126 : ℝ) * Real.exp (2 / (3 * t)) := by positivity
    calc ‖1 + Complex.exp (gC z)‖⁻¹
        ≤ ((25 / 126 : ℝ) * Real.exp (2 / (3 * t)))⁻¹ := inv_anti₀ hpos hden_ge2
      _ = (126 / 25 : ℝ) * Real.exp (-(2 / (3 * t))) := by
          rw [mul_inv, Real.exp_neg]; ring
  have hc := cauchy_smoothTransition_bound j ht0 (by linarith) hr hrt hM
  set u : ℝ := 2 / (3 * t) with hu_def
  have hu : (10 / 3 : ℝ) ≤ u := by
    rw [hu_def, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hexp_10_3 : (24 : ℝ) ≤ Real.exp (10 / 3) := by
    have h := exp_ge_of_sum (u := 10 / 3) (by norm_num) 6
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hdec : ∀ (k : ℕ), k = 1 ∨ k = 2 → u ^ k * Real.exp (-u) ≤ (10 / 3 : ℝ) ^ k / 24 := by
    intro k hk
    have hd : 0 ≤ u - 10 / 3 := by linarith
    have hsum := exp_ge_of_sum hd 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpoly : u ^ k ≤ (10 / 3 : ℝ) ^ k * Real.exp (u - 10 / 3) := by
      rcases hk with rfl | rfl
      · nlinarith only [hsum, hd]
      · nlinarith only [hsum, hd]
    rw [Real.exp_sub] at hpoly
    have hmul : u ^ k * Real.exp (-u) ≤ (10 / 3 : ℝ) ^ k / Real.exp (10 / 3) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (Real.exp_pos _)]
      rw [mul_div_assoc', le_div_iff₀ (Real.exp_pos _)] at hpoly
      linarith
    exact hmul.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hexp_10_3)
  have hr_eq : r⁻¹ = 3 * u := by
    rw [hr_def, hu_def]
    have htne : t ≠ 0 := ht0.ne'
    field_simp
  have hbound : (126 / 25 : ℝ) * Real.exp (-u) / r ^ j =
      (126 / 25 : ℝ) * 3 ^ j * (u ^ j * Real.exp (-u)) := by
    rw [div_eq_mul_inv, ← inv_pow, hr_eq, mul_pow]; ring
  rw [mul_div_assoc, hbound] at hc
  rcases hj with rfl | rfl
  · have h1 := hdec 1 (Or.inl rfl)
    simp only [Nat.factorial, pow_one] at hc ⊢
    norm_num at hc ⊢
    nlinarith only [hc, h1]
  · have h2 := hdec 2 (Or.inr rfl)
    simp only [Nat.factorial] at hc ⊢
    norm_num at hc ⊢
    nlinarith only [hc, h2]

private lemma regionA_large_j {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5)
    {j : ℕ} (hj : 3 ≤ j) :
    |iteratedDeriv j Real.smoothTransition t| ≤ 2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
  set r : ℝ := ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) * t with hr_def
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hr : 0 < r := by positivity
  have hrt : r < t := by
    have hlt : (j : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hj1pos]; push_cast; linarith
    nlinarith only [hlt, ht0, hr_def]
  have htr_le : t + r ≤ 2 / 5 := by linarith
  have hexp_5_3 : Real.exp (5 / 3) ≤ 16 / 3 := by
    have h3 : (Real.exp (5 / 3)) ^ 3 ≤ (16 / 3 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (5 / 3) = ((5 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc (Real.exp 1) ^ 5 ≤ (2.72 : ℝ) ^ 5 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 5
        _ ≤ (16 / 3 : ℝ) ^ 3 := by norm_num
    exact (pow_le_pow_iff_left₀ (Real.exp_pos (5 / 3)).le (by norm_num : (0 : ℝ) ≤ 16 / 3)
      (by norm_num : 3 ≠ 0)).mp h3
  have hexp_5_6 : (229 / 100 : ℝ) ≤ Real.exp (5 / 6) := by
    have h := exp_ge_of_sum (u := 5 / 6) (by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hM : ∀ z ∈ sphere (t : ℂ) r, ‖SC z‖ ≤ (400 / 42 : ℝ) * Real.exp (-(1 / (t + r))) := by
    intro z hz
    have hzcl : z ∈ closedBall (t : ℂ) r := sphere_subset_closedBall hz
    have hgre : 1 / (t + r) - 5 / 3 ≤ (gC z).re := by
      have h1 := gC_re_ge_of_mem_closedBall hr hrt (by linarith) hzcl
      have h2 : 1 / (1 - (t + r)) ≤ 5 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hgre_ge : (5 / 6 : ℝ) ≤ (gC z).re := by
      have : (5 / 2 : ℝ) ≤ 1 / (t + r) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hden_ge : (56 / 100 : ℝ) * Real.exp (gC z).re ≤ ‖1 + Complex.exp (gC z)‖ := by
      have h1 := norm_one_add_exp_ge_exp_sub_one (gC z)
      have h2 : (229 / 100 : ℝ) ≤ Real.exp (gC z).re := hexp_5_6.trans (Real.exp_le_exp.mpr hgre_ge)
      linarith
    have hden_ge2 : (42 / 400 : ℝ) * Real.exp (1 / (t + r)) ≤ ‖1 + Complex.exp (gC z)‖ := by
      have he : Real.exp (1 / (t + r) - 5 / 3) ≤ Real.exp (gC z).re := Real.exp_le_exp.mpr hgre
      rw [Real.exp_sub] at he
      have hprod : (56 / 100 : ℝ) * (Real.exp (1 / (t + r)) / (16 / 3)) ≤
          (56 / 100 : ℝ) * Real.exp (gC z).re := by
        gcongr
        exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hexp_5_3).trans he
      linarith
    rw [SC, norm_inv]
    have hpos : (0 : ℝ) < (42 / 400 : ℝ) * Real.exp (1 / (t + r)) := by positivity
    calc ‖1 + Complex.exp (gC z)‖⁻¹
        ≤ ((42 / 400 : ℝ) * Real.exp (1 / (t + r)))⁻¹ := inv_anti₀ hpos hden_ge2
      _ = (400 / 42 : ℝ) * Real.exp (-(1 / (t + r))) := by
          rw [mul_inv, Real.exp_neg]; ring
  have hc := cauchy_smoothTransition_bound j ht0 (by linarith) hr hrt hM
  set u : ℝ := 1 / (t + r) with hu_def
  have hu : 0 ≤ u := by positivity
  have hrat : (t + r) / r = 2 * (1 + 1 / (2 * (j : ℝ))) := by
    rw [hr_def]
    push_cast
    field_simp
    ring
  have h1 : Real.exp (-u) / r ^ j = ((t + r) / r) ^ j * (u ^ j * Real.exp (-u)) := by
    have htr_pos : t + r ≠ 0 := by positivity
    have hr_ne : r ≠ 0 := hr.ne'
    rw [hu_def, div_pow, one_div, inv_pow]
    field_simp
  have h2 : ((t + r) / r) ^ j ≤ 2 ^ j * Real.exp (1 / 2) := by
    rw [hrat, mul_pow]
    gcongr
    exact one_add_inv_two_mul_pow_le j (by omega)
  have h3 : u ^ j * Real.exp (-u) ≤ (j.factorial : ℝ) / 4 := by
    have ha := pow_mul_exp_neg_le j (by omega) hu
    have hb := four_mul_div_exp_pow_le_factorial j hj
    linarith
  have hexp_half : Real.exp (1 / 2) ≤ 33 / 20 := by
    have h2' : (Real.exp (1 / 2)) ^ 2 ≤ (33 / 20 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hj4 : (4 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ j + 1)
  have hconst : (400 / 42 : ℝ) * Real.exp (1 / 2) / 4 ≤ ((j + 1 : ℕ) : ℝ) := by
    nlinarith only [hexp_half, hj4]
  calc |iteratedDeriv j Real.smoothTransition t|
      ≤ (j.factorial : ℝ) * ((400 / 42 : ℝ) * Real.exp (-u)) / r ^ j := hc
    _ = (j.factorial : ℝ) * (400 / 42 : ℝ) * (Real.exp (-u) / r ^ j) := by ring
    _ = (j.factorial : ℝ) * (400 / 42 : ℝ) * (((t + r) / r) ^ j * (u ^ j * Real.exp (-u))) := by rw [h1]
    _ ≤ (j.factorial : ℝ) * (400 / 42 : ℝ) * ((2 ^ j * Real.exp (1 / 2)) * ((j.factorial : ℝ) / 4)) := by
        gcongr
    _ = ((400 / 42 : ℝ) * Real.exp (1 / 2) / 4) * (2 ^ j * (j.factorial : ℝ) * (j.factorial : ℝ)) := by ring
    _ ≤ ((j + 1 : ℕ) : ℝ) * (2 ^ j * (j.factorial : ℝ) * (j.factorial : ℝ)) := by gcongr
    _ = 2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring

/-! ### Region B: `t ∈ [1/5, 11/50]` -/

private lemma regionB_bound {t : ℝ} (ht_lo : 1 / 5 ≤ t) (ht_hi : t ≤ 11 / 50)
    {j : ℕ} (hj : 1 ≤ j) :
    |iteratedDeriv j Real.smoothTransition t| ≤ 2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
  let r : ℝ := 17 / 100
  have hr : 0 < r := by norm_num [r]
  have hrt : r < t := by dsimp only [r]; linarith
  have hexp_92 : (5 / 2 : ℝ) ≤ Real.exp (92 / 100) := by
    have h := exp_ge_of_sum (u := 92 / 100) (by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hM : ∀ z ∈ sphere (t : ℂ) r, ‖SC z‖ ≤ 2 / 3 := by
    intro z hz
    have hzcl : z ∈ closedBall (t : ℂ) r := sphere_subset_closedBall hz
    have htr_le : t + r ≤ 39 / 100 := by dsimp only [r]; linarith
    have hgre : (92 / 100 : ℝ) ≤ (gC z).re := by
      have h1 := gC_re_ge_of_mem_closedBall hr hrt (by linarith) hzcl
      have h2 : (100 / 39 : ℝ) ≤ 1 / (t + r) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        dsimp only [r] at htr_le ⊢
        linarith
      have h3 : 1 / (1 - (t + r)) ≤ 100 / 61 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        dsimp only [r] at htr_le ⊢
        linarith
      linarith
    have hden : (3 / 2 : ℝ) ≤ ‖1 + Complex.exp (gC z)‖ := by
      have h1 := norm_one_add_exp_ge_exp_sub_one (gC z)
      have h2 : (5 / 2 : ℝ) ≤ Real.exp (gC z).re := hexp_92.trans (Real.exp_le_exp.mpr hgre)
      linarith
    rw [SC, norm_inv]
    calc ‖1 + Complex.exp (gC z)‖⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
      _ = 2 / 3 := by norm_num
  have hc := cauchy_smoothTransition_bound j (by linarith) (by linarith) hr hrt hM
  have hind : ∀ k : ℕ, 1 ≤ k → (2 / 3 : ℝ) / r ^ k ≤ 2 ^ k * ((k + 1).factorial : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num [r, Nat.factorial]
    | succ m hm ih =>
      have hm_step : (1 / r) ≤ 2 * ((m + 2 : ℕ) : ℝ) := by
        have : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 2)
        have hr_inv : 1 / r = 100 / 17 := by norm_num [r]
        linarith
      calc (2 / 3 : ℝ) / r ^ (m + 1) = ((2 / 3 : ℝ) / r ^ m) * (1 / r) := by rw [pow_succ]; ring
        _ ≤ (2 ^ m * ((m + 1).factorial : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ)) := by gcongr
        _ = 2 ^ (m + 1) * ((m + 2).factorial : ℝ) := by
            rw [pow_succ, Nat.factorial_succ (m + 1), Nat.cast_mul]; ring
  calc |iteratedDeriv j Real.smoothTransition t|
      ≤ (j.factorial : ℝ) * (2 / 3 : ℝ) / r ^ j := hc
    _ = (j.factorial : ℝ) * ((2 / 3 : ℝ) / r ^ j) := by ring
    _ ≤ (j.factorial : ℝ) * (2 ^ j * ((j + 1).factorial : ℝ)) := by gcongr; exact hind j hj
    _ = 2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by ring

/-! ### Region C: `t ∈ [11/50, 1/2]` -/

private lemma regionC_large_j {t : ℝ} (ht_lo : 11 / 50 ≤ t) (ht_hi : t ≤ 1 / 2)
    {j : ℕ} (hj : 3 ≤ j) :
    |iteratedDeriv j Real.smoothTransition t| ≤ 2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
  let r : ℝ := 21 / 100
  have hr : 0 < r := by norm_num [r]
  have hrt : r < t := by dsimp only [r]; linarith
  have hsin_lb : (5 / 8 : ℝ) ≤ Real.sin (243 / 100) := by
    have hpi := Real.pi_gt_d4
    have hsub : (71 / 100 : ℝ) < Real.pi - 243 / 100 := by linarith
    have h1 : (5 / 8 : ℝ) < Real.sin (71 / 100) := by
      have hs := Real.sin_gt_sub_cube (x := 71 / 100) (by norm_num)
      linarith
    have h2 : Real.sin (71 / 100) ≤ Real.sin (Real.pi - 243 / 100) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_lt_four]) hsub.le
    rw [Real.sin_pi_sub] at h2
    linarith
  have hM : ∀ z ∈ sphere (t : ℂ) r, ‖SC z‖ ≤ 8 / 5 := by
    intro z hz
    have hzcl : z ∈ closedBall (t : ℂ) r := sphere_subset_closedBall hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hzcl
    have hsq : (z.re - t) ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
      have h1 : Complex.normSq (z - (t : ℂ)) = (z.re - t) ^ 2 + z.im ^ 2 := by
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        ring
      rw [← h1, Complex.normSq_eq_norm_sq]
      nlinarith only [hzcl, norm_nonneg (z - (t : ℂ)), hr]
    have hre_hi : z.re ≤ 71 / 100 := by
      have h1 : (z.re - t) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg z.im]
      have h2 : z.re - t ≤ r := by nlinarith only [h1, hr]
      dsimp only [r] at h2; linarith
    have hre_lo : 0 < z.re := by
      have : (z.re - t) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg z.im]
      nlinarith only [this, hr, hrt]
    have hden : (5 / 8 : ℝ) ≤ ‖1 + Complex.exp (gC z)‖ := by
      by_cases hx : 29 / 100 ≤ z.re
      · have him : |(gC z).im| ≤ 243 / 100 := by
          have h1 := abs_gC_im_le hre_lo (by linarith)
          have hprod : (29 / 100 : ℝ) * (71 / 100) ≤ z.re * (1 - z.re) := by
            nlinarith only [hx, hre_hi]
          have h2 : 1 / (2 * z.re * (1 - z.re)) ≤ 243 / 100 := by
            rw [div_le_div_iff₀ (by nlinarith only [hprod]) (by norm_num)]
            nlinarith only [hprod]
          exact h1.trans h2
        exact hsin_lb.trans (norm_one_add_exp_ge_sin_of_abs_im_le
          (by linarith [Real.pi_gt_d4]) him)
      · push Not at hx
        have hns_pos : 0 < Complex.normSq z := by rw [normSq_eq_re_sq_add_im_sq]; positivity
        have hns_le : Complex.normSq z ≤ 2 * t * z.re - t ^ 2 + r ^ 2 := by
          rw [normSq_eq_re_sq_add_im_sq]; linarith
        have hre1 : (2900 / 1282 : ℝ) ≤ (z⁻¹).re := by
          rw [Complex.inv_re, div_le_div_iff₀ (by norm_num) hns_pos]
          have htr_pos : 0 < t ^ 2 - r ^ 2 := by
            have ht2 : (484 / 10000 : ℝ) ≤ t ^ 2 := by nlinarith only [ht_lo]
            dsimp only [r]
            linarith
          have hquad : 2 * t * (29 / 100 : ℝ) - t ^ 2 ≤ (29 / 100 : ℝ) ^ 2 := by
            nlinarith only [sq_nonneg (t - 29 / 100)]
          have hlin : (29 / 100 : ℝ) * (2 * t * z.re - t ^ 2 + r ^ 2) ≤
              z.re * (2 * t * (29 / 100 : ℝ) - t ^ 2 + r ^ 2) := by
            have hdiff : z.re * (2 * t * (29 / 100 : ℝ) - t ^ 2 + r ^ 2) -
                (29 / 100 : ℝ) * (2 * t * z.re - t ^ 2 + r ^ 2) =
                (29 / 100 - z.re) * (t ^ 2 - r ^ 2) := by ring
            have hnn : 0 ≤ (29 / 100 - z.re) * (t ^ 2 - r ^ 2) :=
              mul_nonneg (by linarith) htr_pos.le
            linarith
          have hnum : (2 * t * (29 / 100 : ℝ) - t ^ 2 + r ^ 2) ≤ 1282 / 10000 := by
            have hr2 : r ^ 2 = 441 / 10000 := by norm_num [r]
            linarith
          have hstep1 : (29 / 100 : ℝ) * Complex.normSq z ≤ z.re * (1282 / 10000) := by
            have ha : (29 / 100 : ℝ) * Complex.normSq z ≤
                (29 / 100 : ℝ) * (2 * t * z.re - t ^ 2 + r ^ 2) :=
              mul_le_mul_of_nonneg_left hns_le (by norm_num)
            have hb : z.re * (2 * t * (29 / 100 : ℝ) - t ^ 2 + r ^ 2) ≤
                z.re * (1282 / 10000) := mul_le_mul_of_nonneg_left hnum hre_lo.le
            linarith
          linarith
        have hre2 : (1 - z.re) / Complex.normSq (1 - z) ≤ 100 / 71 := by
          have h := re_inv_one_sub_le_of_re_le (x₀ := 29 / 100) (by norm_num) hx.le
          simpa [Complex.inv_re] using h.trans (by norm_num)
        have hgre : (5 / 8 : ℝ) ≤ (gC z).re := by
          rw [gC_re]
          have hre1' : (2900 / 1282 : ℝ) ≤ z.re / Complex.normSq z := by simpa [Complex.inv_re] using hre1
          linarith
        have h1 := norm_one_add_exp_ge_exp_sub_one (gC z)
        have h2 := Real.add_one_le_exp (gC z).re
        linarith
    rw [SC, norm_inv]
    calc ‖1 + Complex.exp (gC z)‖⁻¹ ≤ (5 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
      _ = 8 / 5 := by norm_num
  have hc := cauchy_smoothTransition_bound j (by linarith) ht_hi hr hrt hM
  have hind : ∀ k : ℕ, 3 ≤ k → (8 / 5 : ℝ) / r ^ k ≤ 2 ^ k * ((k + 1).factorial : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num [r, Nat.factorial]
    | succ m hm ih =>
      have hm_step : (1 / r) ≤ 2 * ((m + 2 : ℕ) : ℝ) := by
        have : (5 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m + 2)
        have hr_inv : 1 / r = 100 / 21 := by norm_num [r]
        linarith
      calc (8 / 5 : ℝ) / r ^ (m + 1) = ((8 / 5 : ℝ) / r ^ m) * (1 / r) := by rw [pow_succ]; ring
        _ ≤ (2 ^ m * ((m + 1).factorial : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ)) := by gcongr
        _ = 2 ^ (m + 1) * ((m + 2).factorial : ℝ) := by
            rw [pow_succ, Nat.factorial_succ (m + 1), Nat.cast_mul]; ring
  calc |iteratedDeriv j Real.smoothTransition t|
      ≤ (j.factorial : ℝ) * (8 / 5 : ℝ) / r ^ j := hc
    _ = (j.factorial : ℝ) * ((8 / 5 : ℝ) / r ^ j) := by ring
    _ ≤ (j.factorial : ℝ) * (2 ^ j * ((j + 1).factorial : ℝ)) := by gcongr; exact hind j hj
    _ = 2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by ring

/-! ### Direct real derivative bounds for `j = 1, 2` on `[11/50, 1/2]` -/

private lemma hasDerivAt_inv_one_sub {t : ℝ} (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => (1 - x)⁻¹) (((1 - t) ^ 2)⁻¹) t := by
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hinv := (hasDerivAt_inv (by linarith : (1 - t) ≠ 0)).comp t hsub
  simpa [Function.comp_def] using hinv

private lemma hasDerivAt_smoothTransition_on {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt Real.smoothTransition
      (Real.smoothTransition t * (1 - Real.smoothTransition t) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2)) t := by
  have hev : Real.smoothTransition =ᶠ[nhds t] fun x => (1 + Real.exp (x⁻¹ - (1 - x)⁻¹))⁻¹ := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
    exact smoothTransition_eq_inv_one_add_exp hx.1 hx.2
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹ - (1 - x)⁻¹) (-(t ^ 2)⁻¹ - ((1 - t) ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht0.ne').fun_sub (hasDerivAt_inv_one_sub ht1)
  have h2 : HasDerivAt (fun x : ℝ => 1 + Real.exp (x⁻¹ - (1 - x)⁻¹))
      (Real.exp (t⁻¹ - (1 - t)⁻¹) * (-(t ^ 2)⁻¹ - ((1 - t) ^ 2)⁻¹)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (h1.exp)
  have hden : 1 + Real.exp (t⁻¹ - (1 - t)⁻¹) ≠ 0 := by positivity
  have h3 := (h2.inv hden).congr_of_eventuallyEq hev
  convert h3 using 1
  rw [smoothTransition_eq_inv_one_add_exp ht0 ht1]
  have htne : t ≠ 0 := ht0.ne'
  have h1tne : 1 - t ≠ 0 := by linarith
  field_simp
  ring

private lemma deriv_smoothTransition_on {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    deriv Real.smoothTransition t =
      Real.smoothTransition t * (1 - Real.smoothTransition t) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) :=
  (hasDerivAt_smoothTransition_on ht0 ht1).deriv

private lemma smoothTransition_le_inv {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu : u ≤ t⁻¹ - (1 - t)⁻¹) :
    Real.smoothTransition t ≤ (1 + Real.exp u)⁻¹ := by
  rw [smoothTransition_eq_inv_one_add_exp ht0 ht1]
  exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr hu])

private lemma regionC_j1 {t : ℝ} (ht_lo : 11 / 50 ≤ t) (ht_hi : t ≤ 1 / 2) :
    |iteratedDeriv 1 Real.smoothTransition t| ≤ 2 ^ 1 * ((1 : ℕ).factorial : ℝ) * (((1 + 1 : ℕ)).factorial : ℝ) := by
  rw [iteratedDeriv_one, deriv_smoothTransition_on (by linarith) (by linarith)]
  have hs0 := Real.smoothTransition.nonneg t
  have hs1 := Real.smoothTransition.le_one t
  have hpos : 0 ≤ Real.smoothTransition t * (1 - Real.smoothTransition t) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) := by
    have : 0 ≤ 1 - Real.smoothTransition t := by linarith
    positivity
  rw [abs_of_nonneg hpos]
  have hrhs : (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ) * (((1 + 1 : ℕ)).factorial : ℝ) = 4 := by
    norm_num [Nat.factorial]
  rw [hrhs]
  by_cases h30 : 3 / 10 ≤ t
  · have hprod : Real.smoothTransition t * (1 - Real.smoothTransition t) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (Real.smoothTransition t - 1 / 2)]
    have hinv1 : t⁻¹ ≤ 10 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hinv2 : (1 - t)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsum : t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2 ≤ 16 := by
      nlinarith only [hinv1, hinv2, inv_nonneg.mpr (by linarith : 0 ≤ t),
        inv_nonneg.mpr (by linarith : 0 ≤ 1 - t)]
    have hfac : 0 ≤ Real.smoothTransition t * (1 - Real.smoothTransition t) :=
      mul_nonneg hs0 (by linarith)
    nlinarith only [hprod, hsum, hfac]
  · push Not at h30
    have hexp : (5 : ℝ) ≤ Real.exp (19 / 10) := by
      have h := exp_ge_of_sum (u := 19 / 10) (by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hg : (19 / 10 : ℝ) ≤ t⁻¹ - (1 - t)⁻¹ := by
      have h1 : (10 / 3 : ℝ) ≤ t⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
      have h2 : (1 - t)⁻¹ ≤ 10 / 7 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hs_le : Real.smoothTransition t ≤ 1 / 6 :=
      (smoothTransition_le_inv (by linarith) (by linarith) hg).trans
        (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith)
    have hinv1 : t⁻¹ ≤ 50 / 11 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hinv2 : (1 - t)⁻¹ ≤ 10 / 7 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsum : t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2 ≤ 24 := by
      nlinarith only [hinv1, hinv2, inv_nonneg.mpr (by linarith : 0 ≤ t),
        inv_nonneg.mpr (by linarith : 0 ≤ 1 - t)]
    have hprod : Real.smoothTransition t * (1 - Real.smoothTransition t) ≤ 1 / 6 := by
      nlinarith only [hs0, hs1, hs_le]
    have hfac : 0 ≤ Real.smoothTransition t * (1 - Real.smoothTransition t) :=
      mul_nonneg hs0 (by linarith)
    nlinarith only [hprod, hsum, hfac]

private lemma deriv2_smoothTransition_on {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    iteratedDeriv 2 Real.smoothTransition t =
      Real.smoothTransition t * (1 - Real.smoothTransition t) *
        ((1 - 2 * Real.smoothTransition t) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2 +
          2 * ((1 - t)⁻¹ ^ 3 - t⁻¹ ^ 3)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv Real.smoothTransition =ᶠ[nhds t] fun x =>
      Real.smoothTransition x * (1 - Real.smoothTransition x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
    exact deriv_smoothTransition_on hx.1 hx.2
  have hs := hasDerivAt_smoothTransition_on ht0 ht1
  have hprod : HasDerivAt (fun x => Real.smoothTransition x * (1 - Real.smoothTransition x))
      ((1 - 2 * Real.smoothTransition t) *
        (Real.smoothTransition t * (1 - Real.smoothTransition t) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2))) t := by
    have h1 := hs.fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub hs)
    convert h1 using 1; ring
  have hinv_sum : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)
      (2 * ((1 - t)⁻¹ ^ 3 - t⁻¹ ^ 3)) t := by
    have ha : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (2 * t⁻¹ ^ 1 * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht0.ne').pow 2
    have hb : HasDerivAt (fun x : ℝ => (1 - x)⁻¹ ^ 2)
        (2 * (1 - t)⁻¹ ^ 1 * ((1 - t) ^ 2)⁻¹) t := (hasDerivAt_inv_one_sub ht1).pow 2
    convert ha.fun_add hb using 1
    have htne : t ≠ 0 := ht0.ne'
    have h1tne : 1 - t ≠ 0 := by linarith
    field_simp; ring
  have hfull := (hprod.fun_mul hinv_sum).congr_of_eventuallyEq hev
  rw [hfull.deriv]
  ring

private lemma regionC_j2 {t : ℝ} (ht_lo : 11 / 50 ≤ t) (ht_hi : t ≤ 1 / 2) :
    |iteratedDeriv 2 Real.smoothTransition t| ≤ 2 ^ 2 * ((2 : ℕ).factorial : ℝ) * (((2 + 1 : ℕ)).factorial : ℝ) := by
  rw [deriv2_smoothTransition_on (by linarith) (by linarith)]
  have hrhs : (2 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) * (((2 + 1 : ℕ)).factorial : ℝ) = 48 := by
    norm_num [Nat.factorial]
  rw [hrhs]
  have hs0 := Real.smoothTransition.nonneg t
  have hs1 := Real.smoothTransition.le_one t
  have hs_half : Real.smoothTransition t ≤ 1 / 2 := by
    have hg : (0 : ℝ) ≤ t⁻¹ - (1 - t)⁻¹ := by
      have : (1 - t)⁻¹ ≤ t⁻¹ := inv_anti₀ (by linarith) (by linarith)
      linarith
    have h := smoothTransition_le_inv (by linarith) (by linarith) hg
    rw [Real.exp_zero] at h
    norm_num at h
    exact h
  set A : ℝ := (1 - 2 * Real.smoothTransition t) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2
  set B : ℝ := 2 * (t⁻¹ ^ 3 - (1 - t)⁻¹ ^ 3)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (sq_nonneg _)
  have hB0 : 0 ≤ B := by
    have h1 : (1 - t)⁻¹ ≤ t⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h1nn : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (by linarith)
    have h2 : (1 - t)⁻¹ ^ 3 ≤ t⁻¹ ^ 3 := pow_le_pow_left₀ h1nn h1 3
    linarith
  have hAB : |A + 2 * ((1 - t)⁻¹ ^ 3 - t⁻¹ ^ 3)| ≤ max A B := by
    rw [show A + 2 * ((1 - t)⁻¹ ^ 3 - t⁻¹ ^ 3) = A - B by simp only [B]; ring]
    rw [abs_le]
    constructor
    · linarith [le_max_right A B]
    · linarith [le_max_left A B]
  have hA_le : A ≤ (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2 := by
    have : 1 - 2 * Real.smoothTransition t ≤ 1 := by linarith
    nlinarith only [this, sq_nonneg (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2)]
  have hB_le : B ≤ 2 * t⁻¹ ^ 3 := by
    have : 0 ≤ (1 - t)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr (by linarith)) 3
    linarith
  have hfactor : 0 ≤ Real.smoothTransition t * (1 - Real.smoothTransition t) :=
    mul_nonneg hs0 (by linarith)
  rw [abs_mul, abs_of_nonneg hfactor]
  have hmain : Real.smoothTransition t * (1 - Real.smoothTransition t) *
      max ((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2) (2 * t⁻¹ ^ 3) ≤ 48 := by
    by_cases h33 : 1 / 3 ≤ t
    · have hprod : Real.smoothTransition t * (1 - Real.smoothTransition t) ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (Real.smoothTransition t - 1 / 2)]
      have hinv1 : t⁻¹ ≤ 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hinv2 : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h1 : (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2 ≤ 169 := by
        have : t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2 ≤ 13 := by
          nlinarith only [hinv1, hinv2, inv_nonneg.mpr (by linarith : 0 ≤ t),
            inv_nonneg.mpr (by linarith : 0 ≤ 1 - t)]
        nlinarith only [this, sq_nonneg t⁻¹, sq_nonneg (1 - t)⁻¹]
      have h2 : 2 * t⁻¹ ^ 3 ≤ 54 := by
        have : t⁻¹ ^ 3 ≤ 27 := by
          calc t⁻¹ ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hinv1 3
            _ = 27 := by norm_num
        linarith
      have hmax : max ((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2) (2 * t⁻¹ ^ 3) ≤ 169 :=
        max_le h1 (by linarith)
      nlinarith only [hprod, hmax, hfactor]
    · push Not at h33
      by_cases h27 : 27 / 100 ≤ t
      · have hexp : (439 / 100 : ℝ) ≤ Real.exp (3 / 2) := by
          have h := exp_ge_of_sum (u := 3 / 2) (by norm_num) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have hg : (3 / 2 : ℝ) ≤ t⁻¹ - (1 - t)⁻¹ := by
          have h1 : (3 : ℝ) ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
          have h2 : (1 - t)⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hs_le : Real.smoothTransition t ≤ 100 / 539 :=
          (smoothTransition_le_inv (by linarith) (by linarith) hg).trans
            (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith)
        have hprod : Real.smoothTransition t * (1 - Real.smoothTransition t) ≤ 100 / 539 := by
          nlinarith only [hs0, hs1, hs_le]
        have hinv1 : t⁻¹ ≤ 100 / 27 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hinv2 : (1 - t)⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have h1 : (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2 ≤ 256 := by
          have : t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2 ≤ 16 := by
            nlinarith only [hinv1, hinv2, inv_nonneg.mpr (by linarith : 0 ≤ t),
              inv_nonneg.mpr (by linarith : 0 ≤ 1 - t)]
          nlinarith only [this, sq_nonneg t⁻¹, sq_nonneg (1 - t)⁻¹]
        have h2 : 2 * t⁻¹ ^ 3 ≤ 102 := by
          have : t⁻¹ ^ 3 ≤ (100 / 27 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hinv1 3
          linarith [show (100 / 27 : ℝ) ^ 3 ≤ 51 by norm_num]
        have hmax : max ((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2) (2 * t⁻¹ ^ 3) ≤ 256 :=
          max_le h1 (by linarith)
        nlinarith only [hprod, hmax, hfactor]
      · push Not at h27
        have hexp : (995 / 100 : ℝ) ≤ Real.exp (233 / 100) := by
          have h := exp_ge_of_sum (u := 233 / 100) (by norm_num) 6
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have hg : (233 / 100 : ℝ) ≤ t⁻¹ - (1 - t)⁻¹ := by
          have h1 : (100 / 27 : ℝ) ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
          have h2 : (1 - t)⁻¹ ≤ 100 / 73 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hs_le : Real.smoothTransition t ≤ 100 / 1095 :=
          (smoothTransition_le_inv (by linarith) (by linarith) hg).trans
            (by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith)
        have hprod : Real.smoothTransition t * (1 - Real.smoothTransition t) ≤ 100 / 1095 := by
          nlinarith only [hs0, hs1, hs_le]
        have hinv1 : t⁻¹ ≤ 50 / 11 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hinv2 : (1 - t)⁻¹ ≤ 100 / 73 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have h1 : (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2 ≤ 512 := by
          have : t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2 ≤ 226 / 10 := by
            nlinarith only [hinv1, hinv2, inv_nonneg.mpr (by linarith : 0 ≤ t),
              inv_nonneg.mpr (by linarith : 0 ≤ 1 - t)]
          nlinarith only [this, sq_nonneg t⁻¹, sq_nonneg (1 - t)⁻¹]
        have h2 : 2 * t⁻¹ ^ 3 ≤ 188 := by
          have : t⁻¹ ^ 3 ≤ (50 / 11 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hinv1 3
          linarith [show (50 / 11 : ℝ) ^ 3 ≤ 94 by norm_num]
        have hmax : max ((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2) (2 * t⁻¹ ^ 3) ≤ 512 :=
          max_le h1 (by linarith)
        nlinarith only [hprod, hmax, hfactor]
  calc Real.smoothTransition t * (1 - Real.smoothTransition t) *
        |A + 2 * ((1 - t)⁻¹ ^ 3 - t⁻¹ ^ 3)|
      ≤ Real.smoothTransition t * (1 - Real.smoothTransition t) * max A B :=
        mul_le_mul_of_nonneg_left hAB hfactor
    _ ≤ Real.smoothTransition t * (1 - Real.smoothTransition t) *
        max ((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) ^ 2) (2 * t⁻¹ ^ 3) :=
        mul_le_mul_of_nonneg_left (max_le_max hA_le hB_le) hfactor
    _ ≤ 48 := hmain

/-! ### Combine regions on `(0, 1/2]`, extend by symmetry to `(0, 1)`, and lift to `ψ₁` -/

private lemma smoothTransition_deriv_bound_half {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    |iteratedDeriv j Real.smoothTransition t| ≤
      2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
  by_cases hA : t ≤ 1 / 5
  · by_cases hj3 : 3 ≤ j
    · exact regionA_large_j ht0 hA hj3
    · exact regionA_small_j ht0 hA (by omega)
  · push Not at hA
    by_cases hB : t ≤ 11 / 50
    · exact regionB_bound hA.le hB hj
    · push Not at hB
      by_cases hj3 : 3 ≤ j
      · exact regionC_large_j hB.le ht1 hj3
      · have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with rfl | rfl
        · exact regionC_j1 hB.le ht1
        · exact regionC_j2 hB.le ht1

private lemma iteratedDeriv_comp_sub_const {f : ℝ → ℝ} (c : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y => f (y - c)) x = iteratedDeriv j f (x - c) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun y => f (y - c)) = fun y => iteratedDeriv j f (y - c) := by
      funext y; exact ih y
    rw [hfun]
    simpa [sub_eq_add_neg] using deriv_comp_add_const (iteratedDeriv j f) (-c) x

private lemma iteratedDeriv_comp_const_sub {f : ℝ → ℝ} (c : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y => f (c - y)) x = (-1 : ℝ) ^ j * iteratedDeriv j f (c - x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun y => f (c - y)) =
        fun y => (-1 : ℝ) ^ j * iteratedDeriv j f (c - y) := by
      funext y; exact ih y
    rw [hfun, deriv_const_mul_field]
    have hsub : deriv (fun y => iteratedDeriv j f (c - y)) x =
        -deriv (iteratedDeriv j f) (c - x) := by
      have h1 := deriv_comp_const_sub (iteratedDeriv j f) c x
      simpa using h1
    rw [hsub, pow_succ]; ring

private lemma iteratedDeriv_const_of_pos {j : ℕ} (hj : 1 ≤ j) (c x : ℝ) :
    iteratedDeriv j (fun _ : ℝ => c) x = 0 := by
  cases j with
  | zero => omega
  | succ k => simp [iteratedDeriv_succ']

private lemma smoothTransition_deriv_bound_open {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    |iteratedDeriv j Real.smoothTransition t| ≤
      2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
  rcases le_or_gt t (1 / 2) with hle | hgt
  · exact smoothTransition_deriv_bound_half hj ht0 hle
  · have hsym : Real.smoothTransition = fun y => 1 - Real.smoothTransition (1 - y) :=
      funext fun y => by linarith [smoothTransition_add_one_sub y]
    have hder : iteratedDeriv j Real.smoothTransition t =
        -((-1 : ℝ) ^ j * iteratedDeriv j Real.smoothTransition (1 - t)) := by
      conv_lhs => rw [hsym]
      have hcd1 : ContDiffAt ℝ j (fun _ : ℝ => (1 : ℝ)) t := contDiffAt_const
      have hcd2 : ContDiffAt ℝ j (fun y : ℝ => Real.smoothTransition (1 - y)) t :=
        (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedDeriv_fun_sub hcd1 hcd2, iteratedDeriv_const_of_pos hj, zero_sub,
        iteratedDeriv_comp_const_sub]
    rw [hder, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact smoothTransition_deriv_bound_half hj (by linarith) (by linarith)

private lemma ψ₁_symm (x : ℝ) : ψ₁ (3 - x) = ψ₁ x := by
  unfold ψ₁
  rw [show 2 * (3 - x) - 1 = 5 - 2 * x by ring, show 5 - 2 * (3 - x) = 2 * x - 1 by ring, mul_comm]

private lemma ψ₁_deriv_bound_generic {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx1 : x ≠ 1 / 2) (hx2 : x ≠ 1) (hx3 : x ≠ 2) (hx4 : x ≠ 5 / 2) :
    |iteratedDeriv j ψ₁ x| ≤ 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
  have hB : 0 ≤ 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by positivity
  by_cases hlt1 : x < 1 / 2
  · have hev : ψ₁ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt1] with y hy
      by_contra h0
      linarith [(ψ₁_supp y h0).1, mem_Iio.mp hy]
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_of_pos hj, abs_zero]
    exact hB
  · by_cases hlt2 : x < 1
    · have hx_gt : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hlt1) hx1.symm
      have hev : ψ₁ =ᶠ[nhds x] fun y => Real.smoothTransition (2 * y - 1) := by
        filter_upwards [Ioo_mem_nhds hx_gt hlt2] with y hy
        unfold ψ₁
        rw [Real.smoothTransition.one_of_one_le (by linarith [hy.2] : 1 ≤ 5 - 2 * y), mul_one]
      rw [hev.iteratedDeriv_eq j]
      have haff : (fun y : ℝ => Real.smoothTransition (2 * y - 1)) =
          fun y => (fun z => Real.smoothTransition (z - 1)) (2 * y) := rfl
      rw [haff]
      have hcd : ContDiff ℝ j (fun z => Real.smoothTransition (z - 1)) :=
        (Real.smoothTransition.contDiff.comp (by fun_prop)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hmul := congrFun (iteratedDeriv_comp_const_mul hcd 2) x
      rw [hmul, iteratedDeriv_comp_sub_const, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hst := smoothTransition_deriv_bound_open hj (by linarith : 0 < 2 * x - 1) (by linarith : 2 * x - 1 < 1)
      calc (2 : ℝ) ^ j * |iteratedDeriv j Real.smoothTransition (2 * x - 1)|
          ≤ (2 : ℝ) ^ j * (2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by gcongr
        _ = 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    · by_cases hlt3 : x < 2
      · have hx_gt : 1 < x := lt_of_le_of_ne (not_lt.mp hlt2) hx2.symm
        have hev : ψ₁ =ᶠ[nhds x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hx_gt hlt3] with y hy
          exact ψ₁_one_on y hy.1.le hy.2.le
        rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_of_pos hj, abs_zero]
        exact hB
      · by_cases hlt4 : x < 5 / 2
        · have hx_gt : 2 < x := lt_of_le_of_ne (not_lt.mp hlt3) hx3.symm
          have hsym_eq : ψ₁ = fun y => ψ₁ (3 - y) := funext fun y => (ψ₁_symm y).symm
          have hder : iteratedDeriv j ψ₁ x = (-1 : ℝ) ^ j * iteratedDeriv j ψ₁ (3 - x) := by
            conv_lhs => rw [hsym_eq]
            exact iteratedDeriv_comp_const_sub 3 j x
          rw [hder, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h3x_lo : 1 / 2 < 3 - x := by linarith
          have h3x_hi : 3 - x < 1 := by linarith
          have hev : ψ₁ =ᶠ[nhds (3 - x)] fun y => Real.smoothTransition (2 * y - 1) := by
            filter_upwards [Ioo_mem_nhds h3x_lo h3x_hi] with y hy
            unfold ψ₁
            rw [Real.smoothTransition.one_of_one_le (by linarith [hy.2] : 1 ≤ 5 - 2 * y), mul_one]
          rw [hev.iteratedDeriv_eq j]
          have haff : (fun y : ℝ => Real.smoothTransition (2 * y - 1)) =
              fun y => (fun z => Real.smoothTransition (z - 1)) (2 * y) := rfl
          rw [haff]
          have hcd : ContDiff ℝ j (fun z => Real.smoothTransition (z - 1)) :=
            (Real.smoothTransition.contDiff.comp (by fun_prop)).of_le (WithTop.coe_le_coe.mpr le_top)
          have hmul := congrFun (iteratedDeriv_comp_const_mul hcd 2) (3 - x)
          rw [hmul, iteratedDeriv_comp_sub_const, abs_mul, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hst := smoothTransition_deriv_bound_open hj
            (by linarith : 0 < 2 * (3 - x) - 1) (by linarith : 2 * (3 - x) - 1 < 1)
          calc (2 : ℝ) ^ j * |iteratedDeriv j Real.smoothTransition (2 * (3 - x) - 1)|
              ≤ (2 : ℝ) ^ j * (2 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by gcongr
            _ = 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
        · have hx_gt : 5 / 2 < x := lt_of_le_of_ne (not_lt.mp hlt4) hx4.symm
          have hev : ψ₁ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hx_gt] with y hy
            by_contra h0
            linarith [(ψ₁_supp y h0).2, mem_Ioi.mp hy]
          rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_of_pos hj, abs_zero]
          exact hB

/-- **`BumpDerivBound ψ₁`** (proved, no premises):
`|iteratedDeriv j ψ₁ x| ≤ 4 ^ j * j! * (j + 1)!` for all `j : ℕ` and `x : ℝ`. -/
theorem bumpDerivBound_ψ₁ : BumpDerivBound ψ₁ := by
  intro j x
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [iteratedDeriv_zero, abs_of_nonneg (ψ₁_nonneg x)]
    simpa using ψ₁_le_one x
  · set B : ℝ := 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)
    set g : ℝ → ℝ := fun y => |iteratedDeriv j ψ₁ y|
    have hcont : Continuous g := (ψ₁_smooth.continuous_iteratedDeriv j (by simp)).abs
    have ht : Filter.Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds x) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := x)).add h0
    have hlim : Filter.Tendsto (fun n : ℕ => g (x + 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (g x)) :=
      hcont.continuousAt.tendsto.comp ht
    have hev : ∀ᶠ n : ℕ in Filter.atTop, g (x + 1 / ((n : ℝ) + 1)) ≤ B := by
      have hne : ∀ c : ℝ, ∀ᶠ n : ℕ in Filter.atTop, x + 1 / ((n : ℝ) + 1) ≠ c := by
        intro c
        by_cases hxc : x = c
        · refine Filter.Eventually.of_forall fun n => ?_
          subst hxc
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        · exact ht.eventually_ne hxc
      filter_upwards [hne (1 / 2), hne 1, hne 2, hne (5 / 2)] with n h1 h2 h3 h4
      exact ψ₁_deriv_bound_generic hj h1 h2 h3 h4
    exact le_of_tendsto hlim hev

end GoldbachBelowTwo.Spectral.R1b
