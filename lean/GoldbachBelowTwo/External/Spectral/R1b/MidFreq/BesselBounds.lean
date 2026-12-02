import GoldbachBelowTwo.External.Spectral.R1.Split

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, step 1: Euler derivatives, proved `K`-Bessel bounds, and isolated Bessel transform bounds

* `eulerDeriv j φ`: the `j`-th Euler derivative `(y ∂_y)^j φ`, together with
  `iteratedDeriv_comp_exp`: `(d/dt)^j (φ ∘ exp) = (eulerDeriv j φ) ∘ exp`.
* `EulerBound φ a b V`: `KuzTest φ`, support in `[a, b] ⊂ (0, ∞)`, and `‖(y ∂_y)^j φ‖_∞ ≤ V`
  for `0 ≤ j ≤ 4`.
* **Proved here from `besselK`:**
  - `besselK_lower_bound`: the exact `K`-Bessel lower bound required by `SpectralData.distExceptional`
    (`∫_{1/8}^{1/4} K_ν(2πs/X) ds/s ≥ (log 2) e^{-πe/2} X^ν / 2`).
  - `minusTransform_exc_bound`: the exceptional-spectrum bound for `minusTransform`
    (`‖minusTransform φ (I * ν)‖ / 4 ≤ 2·10⁴ log(b/a) V E (1 + b)(1 + a^{-2|ν|})`).
* **Isolated narrow analytic premises:**
  - `BesselTransformBounds`: the 4 remaining Bessel transform bounds (`holoTransform`,
    `plusTransform` regular/exceptional, `minusTransform` regular), corresponding to
    `lit-dist.md` / Pascadi (3.18), (3.25)–(3.27).
  - `KlInfOnePoissonEq`: the cusp-pair Kloosterman identity
    `klInfOne z m n c = e(n/z) * poissonKl n z c m` (Drappeau Lemma 4.3, `r = 1, s = z`;
    isolates the `m * z` vs `m * z̄` typo in `Kloosterman.lean` line 68).
  - `MidFreqAnalyticHyp`: bundles `BesselTransformBounds`, `KlInfOnePoissonEq`, and local `L²`
    integrability of `ρE` on compact intervals `[-T, T]`.
-/

open Complex MeasureTheory Finset
open scoped ContDiff

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-! ### Euler derivatives `(y ∂_y)^j` -/

/-- The `j`-th Euler derivative `(y ∂_y)^j φ`. -/
noncomputable def eulerDeriv : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, φ => φ
  | j + 1, φ => fun y => (y : ℂ) * deriv (eulerDeriv j φ) y

theorem contDiff_eulerDeriv {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ j : ℕ, ContDiff ℝ ∞ (eulerDeriv j φ)
  | 0 => hφ
  | j + 1 => by
      change ContDiff ℝ ∞ (fun y : ℝ => (y : ℂ) * deriv (eulerDeriv j φ) y)
      exact Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.1 (contDiff_eulerDeriv hφ j)).2

theorem iteratedDeriv_comp_exp {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun u => φ (Real.exp u)) t = eulerDeriv j φ (Real.exp t)
  | 0, _ => rfl
  | j + 1, t => by
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv j (fun u => φ (Real.exp u)) =
          fun u => eulerDeriv j φ (Real.exp u) :=
        funext (iteratedDeriv_comp_exp hφ j)
      rw [hfun]
      have hdiff : DifferentiableAt ℝ (eulerDeriv j φ) (Real.exp t) :=
        (contDiff_eulerDeriv hφ j).differentiable (by simp) (Real.exp t)
      have hcomp : HasDerivAt (fun u => eulerDeriv j φ (Real.exp u))
          (Real.exp t • deriv (eulerDeriv j φ) (Real.exp t)) t := by
        simpa [Function.comp_def] using
          HasDerivAt.scomp t hdiff.hasDerivAt (Real.hasDerivAt_exp t)
      rw [hcomp.deriv, Complex.real_smul, eulerDeriv]

/-- A Kuznetsov test function supported in `[a, b] ⊂ (0, ∞)` with Euler derivatives up to order 4
bounded by `V`. -/
def EulerBound (φ : ℝ → ℂ) (a b V : ℝ) : Prop :=
  KuzTest φ ∧ 0 < a ∧ a < b ∧ 0 ≤ V ∧
  (∀ x, φ x ≠ 0 → a ≤ x ∧ x ≤ b) ∧
  (∀ j ≤ 4, ∀ x, 0 < x → ‖eulerDeriv j φ x‖ ≤ V)

/-! ### Real `K`-Bessel integral and proved bounds -/

/-- Real-valued `K_ν(x) = ∫₀^∞ e^{-x cosh u} cosh(νu) du` for real `ν, x`. -/
noncomputable def besselKReal (ν x : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) * Real.cosh (ν * u)

theorem besselK_ofReal (ν x : ℝ) : besselK (ν : ℂ) x = (besselKReal ν x : ℂ) := by
  unfold besselK besselKReal
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [show ((ν : ℂ) * (u : ℂ)) = ((ν * u : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cosh, Complex.ofReal_mul]

private theorem exp_neg_mul_cosh_mul_cosh_le (ν x u : ℝ) (hx : 0 < x) (hu : 0 ≤ u) :
    Real.exp (-x * Real.cosh u) * Real.cosh (ν * u) ≤
      Real.exp ((|ν| + 1) ^ 2 / x) * Real.exp (-u) := by
  have hcosh_lo : Real.exp u / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-u)]
  have hcosh_hi : Real.cosh (ν * u) ≤ Real.exp (|ν| * u) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (ν * u) ≤ Real.exp (|ν| * u) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self ν) hu)
    have h2 : Real.exp (-(ν * u)) ≤ Real.exp (|ν| * u) :=
      Real.exp_le_exp.2 (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs ν) hu)
    linarith
  have hsq : u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hquad : -x * Real.cosh u + |ν| * u ≤ (|ν| + 1) ^ 2 / x - u := by
    have h1 : x * (u ^ 2 / 4) ≤ x * Real.cosh u := by
      have : u ^ 2 / 4 ≤ Real.cosh u := by linarith
      exact mul_le_mul_of_nonneg_left this hx.le
    have h2 : 0 ≤ (x * u - 2 * (|ν| + 1)) ^ 2 / (4 * x) := by positivity
    have h3 : (|ν| + 1) * u - x * (u ^ 2 / 4) ≤ (|ν| + 1) ^ 2 / x := by
      have hid : (|ν| + 1) ^ 2 / x - ((|ν| + 1) * u - x * (u ^ 2 / 4)) =
          (x * u - 2 * (|ν| + 1)) ^ 2 / (4 * x) := by
        field_simp; ring
      linarith
    linarith
  calc Real.exp (-x * Real.cosh u) * Real.cosh (ν * u)
      ≤ Real.exp (-x * Real.cosh u) * Real.exp (|ν| * u) :=
        mul_le_mul_of_nonneg_left hcosh_hi (Real.exp_pos _).le
    _ = Real.exp (-x * Real.cosh u + |ν| * u) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((|ν| + 1) ^ 2 / x - u) := Real.exp_le_exp.2 hquad
    _ = Real.exp ((|ν| + 1) ^ 2 / x) * Real.exp (-u) := by rw [sub_eq_add_neg, Real.exp_add]

theorem integrableOn_besselKReal (ν x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun u => Real.exp (-x * Real.cosh u) * Real.cosh (ν * u)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun u => Real.exp ((|ν| + 1) ^ 2 / x) * Real.exp (-u)) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
      (Real.exp ((|ν| + 1) ^ 2 / x))).congr (Filter.Eventually.of_forall fun u => by simp)
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnn : 0 ≤ Real.exp (-x * Real.cosh u) * Real.cosh (ν * u) :=
      mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact exp_neg_mul_cosh_mul_cosh_le ν x u hx (le_of_lt hu)

theorem besselKReal_nonneg (ν x : ℝ) : 0 ≤ besselKReal ν x :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

theorem besselKReal_antitone (ν : ℝ) : AntitoneOn (besselKReal ν) (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  refine setIntegral_mono_on (integrableOn_besselKReal ν x₂ hx₂)
    (integrableOn_besselKReal ν x₁ hx₁) measurableSet_Ioi fun u _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.cosh_pos _).le
  exact Real.exp_le_exp.2 (by nlinarith [Real.cosh_pos u])

theorem besselKReal_lower {X ν x : ℝ} (hX : 1 ≤ X) (hν : 0 ≤ ν)
    (hx0 : 0 < x) (hx : x ≤ Real.pi / (2 * X)) :
    Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν / 2 ≤ besselKReal ν x := by
  have hXpos : 0 < X := by linarith
  have hsub : Set.Ioc (Real.log X) (Real.log X + 1) ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
    exact lt_of_le_of_lt hlog hu.1
  have hint_sub : IntegrableOn (fun u => Real.exp (-x * Real.cosh u) * Real.cosh (ν * u))
      (Set.Ioc (Real.log X) (Real.log X + 1)) :=
    (integrableOn_besselKReal ν x hx0).mono_set hsub
  have hstep1 : ∫ u in Set.Ioc (Real.log X) (Real.log X + 1),
      Real.exp (-x * Real.cosh u) * Real.cosh (ν * u) ≤ besselKReal ν x :=
    setIntegral_mono_set (integrableOn_besselKReal ν x hx0)
      (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
      (Filter.Eventually.of_forall hsub)
  have hpt : ∀ u ∈ Set.Ioc (Real.log X) (Real.log X + 1),
      Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν / 2 ≤
        Real.exp (-x * Real.cosh u) * Real.cosh (ν * u) := by
    intro u hu
    have hu_nn : 0 ≤ u := le_of_lt (hsub hu)
    have hcosh_u : Real.cosh u ≤ X * Real.exp 1 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp u ≤ Real.exp (Real.log X + 1) := Real.exp_le_exp.2 hu.2
      rw [Real.exp_add, Real.exp_log hXpos] at h2
      linarith
    have hxcosh : x * Real.cosh u ≤ Real.pi * Real.exp 1 / 2 := by
      calc x * Real.cosh u ≤ (Real.pi / (2 * X)) * (X * Real.exp 1) :=
            mul_le_mul hx hcosh_u (Real.cosh_pos u).le (by positivity)
        _ = Real.pi * Real.exp 1 / 2 := by field_simp
    have h1 : Real.exp (-(Real.pi * Real.exp 1 / 2)) ≤ Real.exp (-x * Real.cosh u) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : X ^ ν / 2 ≤ Real.cosh (ν * u) := by
      rw [Real.cosh_eq, Real.rpow_def_of_pos hXpos]
      have : Real.exp (Real.log X * ν) ≤ Real.exp (ν * u) :=
        Real.exp_le_exp.2 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu.1.le hν)
      linarith [Real.exp_pos (-(ν * u))]
    have hmul := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    linarith
  have hconst : ∫ _ in Set.Ioc (Real.log X) (Real.log X + 1),
      (Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν / 2) =
      Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν / 2 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
    simp
  rw [← hconst]
  exact le_trans (setIntegral_mono_on (integrableOn_const (by simp)) hint_sub
    measurableSet_Ioc hpt) hstep1

/-- **Proved `K`-Bessel lower bound** discharging the `hK` hypothesis of
`SpectralData.distExceptional` (`Kuznetsov.lean`). -/
theorem besselK_lower_bound {X ν : ℝ} (hX : 1 ≤ X) (hν : 0 ≤ ν) :
    Real.log 2 * Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν / 2 ≤
      ‖∫ s in (1 / 8 : ℝ)..(1 / 4), besselK (ν : ℂ) (2 * Real.pi * s / X) / (s : ℂ)‖ := by
  have hXpos : 0 < X := by linarith
  have hEq : (∫ s in (1 / 8 : ℝ)..(1 / 4), besselK (ν : ℂ) (2 * Real.pi * s / X) / (s : ℂ)) =
      ((∫ s in (1 / 8 : ℝ)..(1 / 4), besselKReal ν (2 * Real.pi * s / X) / s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [besselK_ofReal, Complex.ofReal_div]
  rw [hEq, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  set c : ℝ := Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν / 2
  have hant : AntitoneOn (fun s => besselKReal ν (2 * Real.pi * s / X) / s)
      (Set.Icc (1 / 8 : ℝ) (1 / 4)) := by
    intro s₁ hs₁ s₂ hs₂ hle
    have hs1p : 0 < s₁ := by linarith [hs₁.1]
    have hs2p : 0 < s₂ := by linarith [hs₂.1]
    have hx1 : 0 < 2 * Real.pi * s₁ / X := by positivity
    have hx2 : 0 < 2 * Real.pi * s₂ / X := by positivity
    have hxle : 2 * Real.pi * s₁ / X ≤ 2 * Real.pi * s₂ / X := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hXpos.le
    have hKle := besselKReal_antitone ν hx1 hx2 hxle
    calc besselKReal ν (2 * Real.pi * s₂ / X) / s₂
        ≤ besselKReal ν (2 * Real.pi * s₁ / X) / s₂ :=
          div_le_div_of_nonneg_right hKle hs2p.le
      _ ≤ besselKReal ν (2 * Real.pi * s₁ / X) / s₁ :=
          div_le_div_of_nonneg_left (besselKReal_nonneg _ _) hs1p hle
  have hint_rhs : IntervalIntegrable (fun s => besselKReal ν (2 * Real.pi * s / X) / s)
      volume (1 / 8 : ℝ) (1 / 4) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact hant.integrableOn_isCompact isCompact_Icc
  have hint_lhs : IntervalIntegrable (fun s : ℝ => c * s⁻¹) volume (1 / 8 : ℝ) (1 / 4) :=
    (intervalIntegral.intervalIntegrable_inv (fun s hs => by
      rw [Set.uIcc_of_le (by norm_num)] at hs; simp only [id_eq]; linarith [hs.1]) continuousOn_id).const_mul c
  have hlog : ∫ s in (1 / 8 : ℝ)..(1 / 4), c * s⁻¹ = Real.log 2 * c := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num)]
    have hdiv : ((1 / 4 : ℝ) / (1 / 8 : ℝ)) = 2 := by norm_num
    rw [hdiv, mul_comm]
  have hcalc : Real.log 2 * Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν / 2 =
      Real.log 2 * c := by simp only [c]; ring
  rw [hcalc, ← hlog]
  refine intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs fun s hs => ?_
  have hs_pos : 0 < s := by linarith [hs.1]
  have hx0 : 0 < 2 * Real.pi * s / X := by positivity
  have hx : 2 * Real.pi * s / X ≤ Real.pi / (2 * X) := by
    have h1 : 2 * Real.pi * s ≤ Real.pi / 2 := by nlinarith [hs.2, Real.pi_pos]
    calc 2 * Real.pi * s / X ≤ (Real.pi / 2) / X :=
          div_le_div_of_nonneg_right h1 hXpos.le
      _ = Real.pi / (2 * X) := by ring
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (besselKReal_lower hX hν hx0 hx) (inv_nonneg.2 hs_pos.le)

/-- Elementary upper bound on `K_μ(x)` for `0 ≤ μ ≤ 1/4` and `x > 0` (`lit-dist.md`, line 92). -/
theorem besselKReal_upper {μ x : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 4) (hx : 0 < x) :
    besselKReal μ x ≤ (1 + max 0 (Real.log (2 / x))) * max 1 ((2 / x) ^ μ) := by
  set u₀ : ℝ := max 0 (Real.log (2 / x))
  have hu₀_nn : 0 ≤ u₀ := le_max_left _ _
  have h2x_pos : 0 < 2 / x := by positivity
  have hexp_u₀ : Real.exp (μ * u₀) = max 1 ((2 / x) ^ μ) := by
    by_cases h : 0 ≤ Real.log (2 / x)
    · have hu : u₀ = Real.log (2 / x) := max_eq_right h
      rw [hu, mul_comm, ← Real.rpow_def_of_pos h2x_pos]
      have h1 : (1 : ℝ) ≤ (2 / x) ^ μ :=
        Real.one_le_rpow (by rw [← Real.log_nonneg_iff h2x_pos]; exact h) hμ0
      exact (max_eq_right h1).symm
    · push Not at h
      have hu : u₀ = 0 := max_eq_left h.le
      rw [hu, mul_zero, Real.exp_zero]
      have hlt : 2 / x < 1 := by
        by_contra hge; push Not at hge; linarith [Real.log_nonneg hge]
      have h1 : (2 / x) ^ μ ≤ 1 := Real.rpow_le_one h2x_pos.le hlt.le hμ0
      exact (max_eq_left h1).symm
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 u₀ ∪ Set.Ioi u₀ :=
    (Set.Ioc_union_Ioi_eq_Ioi hu₀_nn).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) u₀) (Set.Ioi u₀) := Set.Ioc_disjoint_Ioi_same
  have hint : IntegrableOn (fun u => Real.exp (-x * Real.cosh u) * Real.cosh (μ * u)) (Set.Ioi 0) :=
    integrableOn_besselKReal μ x hx
  have hint1 : IntegrableOn (fun u => Real.exp (-x * Real.cosh u) * Real.cosh (μ * u))
      (Set.Ioc 0 u₀) := hint.mono_set (by rw [hsplit]; exact Set.subset_union_left)
  have hint2 : IntegrableOn (fun u => Real.exp (-x * Real.cosh u) * Real.cosh (μ * u))
      (Set.Ioi u₀) := hint.mono_set (by rw [hsplit]; exact Set.subset_union_right)
  have hunion : besselKReal μ x =
      (∫ u in Set.Ioc 0 u₀, Real.exp (-x * Real.cosh u) * Real.cosh (μ * u)) +
      (∫ u in Set.Ioi u₀, Real.exp (-x * Real.cosh u) * Real.cosh (μ * u)) := by
    unfold besselKReal
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  -- Part 1: integral on `(0, u₀]`
  have hpart1 : ∫ u in Set.Ioc 0 u₀, Real.exp (-x * Real.cosh u) * Real.cosh (μ * u) ≤
      u₀ * Real.exp (μ * u₀) := by
    have hc : ∫ _ in Set.Ioc 0 u₀, Real.exp (μ * u₀) = u₀ * Real.exp (μ * u₀) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hu₀_nn, sub_zero, smul_eq_mul]
    rw [← hc]
    refine setIntegral_mono_on hint1 (integrableOn_const (by simp)) measurableSet_Ioc fun u hu => ?_
    have h1 : Real.exp (-x * Real.cosh u) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.cosh_pos u]
    have h2 : Real.cosh (μ * u) ≤ Real.exp (μ * u₀) := by
      rw [Real.cosh_eq]
      have hμu : 0 ≤ μ * u := mul_nonneg hμ0 hu.1.le
      have ha : Real.exp (μ * u) ≤ Real.exp (μ * u₀) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hμ0)
      have hb : Real.exp (-(μ * u)) ≤ Real.exp (μ * u₀) :=
        Real.exp_le_exp.2 (by linarith [mul_nonneg hμ0 hu₀_nn])
      linarith
    calc Real.exp (-x * Real.cosh u) * Real.cosh (μ * u)
        ≤ 1 * Real.exp (μ * u₀) := mul_le_mul h1 h2 (Real.cosh_pos _).le zero_le_one
      _ = Real.exp (μ * u₀) := one_mul _
  -- Part 2: integral on `(u₀, ∞)`
  have hpart2 : ∫ u in Set.Ioi u₀, Real.exp (-x * Real.cosh u) * Real.cosh (μ * u) ≤
      Real.exp (μ * u₀) := by
    have hexp_rewrite : ∀ u : ℝ,
        Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀)) =
          (Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (3 / 4 * u₀)) *
            Real.exp (-(3 / 4) * u) := by
      intro u
      rw [show -(3 / 4) * (u - u₀) = 3 / 4 * u₀ + -(3 / 4) * u by ring, Real.exp_add]
      ring
    have hdom_int : IntegrableOn
        (fun u => Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀)))
        (Set.Ioi u₀) := by
      have h0 : IntegrableOn (fun u => Real.exp (-(3 / 4) * u)) (Set.Ioi u₀) :=
        integrableOn_exp_mul_Ioi (by norm_num) u₀
      rw [show (fun u => Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀))) =
          fun u => (Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (3 / 4 * u₀)) *
            Real.exp (-(3 / 4) * u) from funext hexp_rewrite]
      exact h0.const_mul _
    have hdom_val : ∫ u in Set.Ioi u₀,
        Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀)) =
        Real.exp (-1) * (4 / 3) * Real.exp (μ * u₀) := by
      rw [show (fun u => Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀))) =
          fun u => (Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (3 / 4 * u₀)) *
            Real.exp (-(3 / 4) * u) from funext hexp_rewrite,
        integral_const_mul, integral_exp_mul_Ioi (by norm_num) u₀]
      have hcancel : Real.exp (3 / 4 * u₀) * Real.exp (-(3 / 4) * u₀) = 1 := by
        rw [← Real.exp_add, show 3 / 4 * u₀ + -(3 / 4) * u₀ = 0 by ring, Real.exp_zero]
      calc Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (3 / 4 * u₀) *
            (-Real.exp (-(3 / 4) * u₀) / (-(3 / 4)))
          = Real.exp (-1) * (4 / 3) * Real.exp (μ * u₀) *
              (Real.exp (3 / 4 * u₀) * Real.exp (-(3 / 4) * u₀)) := by ring
        _ = Real.exp (-1) * (4 / 3) * Real.exp (μ * u₀) := by rw [hcancel, mul_one]
    have hpt2 : ∀ u ∈ Set.Ioi u₀,
        Real.exp (-x * Real.cosh u) * Real.cosh (μ * u) ≤
          Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀)) := by
      intro u hu
      have hu_ge : 0 ≤ u - u₀ := by linarith [hu.out]
      have h1 : 1 + (u - u₀) ≤ x * Real.cosh u := by
        have hcosh : Real.exp u / 2 ≤ Real.cosh u := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
        have hlu : Real.log (2 / x) ≤ u₀ := le_max_right _ _
        have hexp1 : 1 + (u - u₀) ≤ Real.exp (u - u₀) := by linarith [Real.add_one_le_exp (u - u₀)]
        have hexp2 : Real.exp (u - u₀) ≤ Real.exp (u - Real.log (2 / x)) :=
          Real.exp_le_exp.2 (by linarith)
        have hexp3 : Real.exp (u - Real.log (2 / x)) = (x / 2) * Real.exp u := by
          rw [Real.exp_sub, Real.exp_log h2x_pos]; field_simp
        nlinarith
      have h2 : Real.cosh (μ * u) ≤ Real.exp (μ * u₀) * Real.exp ((1 / 4) * (u - u₀)) := by
        have hμu : 0 ≤ μ * u := mul_nonneg hμ0 (by linarith [hu.out])
        have hle1 : Real.cosh (μ * u) ≤ Real.exp (μ * u) := by
          rw [Real.cosh_eq]
          have : Real.exp (-(μ * u)) ≤ Real.exp (μ * u) := Real.exp_le_exp.2 (by linarith)
          linarith
        have hle2 : μ * u ≤ μ * u₀ + (1 / 4) * (u - u₀) := by
          have : μ * (u - u₀) ≤ (1 / 4) * (u - u₀) := mul_le_mul_of_nonneg_right hμ1 hu_ge
          linarith
        calc Real.cosh (μ * u) ≤ Real.exp (μ * u) := hle1
          _ ≤ Real.exp (μ * u₀ + (1 / 4) * (u - u₀)) := Real.exp_le_exp.2 hle2
          _ = Real.exp (μ * u₀) * Real.exp ((1 / 4) * (u - u₀)) := Real.exp_add _ _
      have h3 : Real.exp (-x * Real.cosh u) ≤ Real.exp (-1) * Real.exp (-(u - u₀)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hexp_comb : Real.exp (-(u - u₀)) * Real.exp ((1 / 4) * (u - u₀)) =
          Real.exp (-(3 / 4) * (u - u₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-x * Real.cosh u) * Real.cosh (μ * u)
          ≤ (Real.exp (-1) * Real.exp (-(u - u₀))) *
              (Real.exp (μ * u₀) * Real.exp ((1 / 4) * (u - u₀))) :=
            mul_le_mul h3 h2 (Real.cosh_pos _).le (by positivity)
        _ = Real.exp (-1) * Real.exp (μ * u₀) *
              (Real.exp (-(u - u₀)) * Real.exp ((1 / 4) * (u - u₀))) := by ring
        _ = Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀)) := by
            rw [hexp_comb]
    have he43 : Real.exp (-1) * (4 / 3 : ℝ) ≤ 1 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg]
      have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he
      linarith
    calc ∫ u in Set.Ioi u₀, Real.exp (-x * Real.cosh u) * Real.cosh (μ * u)
        ≤ ∫ u in Set.Ioi u₀,
            Real.exp (-1) * Real.exp (μ * u₀) * Real.exp (-(3 / 4) * (u - u₀)) :=
          setIntegral_mono_on hint2 hdom_int measurableSet_Ioi hpt2
      _ = Real.exp (-1) * (4 / 3) * Real.exp (μ * u₀) := hdom_val
      _ ≤ 1 * Real.exp (μ * u₀) := mul_le_mul_of_nonneg_right he43 (Real.exp_pos _).le
      _ = Real.exp (μ * u₀) := one_mul _
  rw [hunion, ← hexp_u₀]
  linarith

private theorem besselK_two_I_mul_I (ν x : ℝ) :
    besselK (2 * I * (I * (ν : ℂ))) x = (besselKReal (2 * |ν|) x : ℂ) := by
  have harg : 2 * I * (I * (ν : ℂ)) = ((-2 * ν : ℝ) : ℂ) := by
    push_cast; rw [mul_assoc, ← mul_assoc I I, Complex.I_mul_I]; ring
  rw [harg, besselK_ofReal]
  apply congrArg Complex.ofReal
  unfold besselKReal
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  apply congrArg (Real.exp (-x * Real.cosh u) * ·)
  rcases le_or_gt 0 ν with h | h
  · rw [abs_of_nonneg h, show -2 * ν * u = -(2 * ν * u) by ring, Real.cosh_neg]
  · rw [abs_of_neg h, show -2 * ν * u = 2 * -ν * u by ring]

/-- **Proved exceptional `minusTransform` bound** (`lit-dist.md`, line 89–92; `kernel.md`, line 55–57):
for `t = I * ν` with `0 < |ν| ≤ 7/64`,
`‖minusTransform φ (I * ν)‖ / 4 ≤ 2·10⁴ log(b/a) V E (1 + b) (1 + a^{-2|ν|})`. -/
theorem minusTransform_exc_bound {φ : ℝ → ℂ} {a b V ν : ℝ}
    (hE : EulerBound φ a b V) (hν : |ν| ≤ 7 / 64) :
    ‖minusTransform φ (I * (ν : ℂ))‖ / 4 ≤
      2 * 10 ^ 4 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b|) * (1 + b) * (1 + a ^ (-2 * |ν|)) := by
  obtain ⟨hKuz, ha, hab, hV, hsupp, hderiv⟩ := hE
  set E : ℝ := 1 + max |Real.log a| |Real.log b|
  set μ : ℝ := 2 * |ν|
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 / 4 := by simp only [μ]; linarith
  have hb : 0 < b := lt_trans ha hab
  -- Rewrite `minusTransform φ (I * ν) / 4`
  have hcosh : ‖Complex.cosh (Real.pi * (I * (ν : ℂ)))‖ ≤ 1 := by
    have h1 : (Real.pi : ℂ) * (I * (ν : ℂ)) = ((Real.pi * ν : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [h1, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hKeq : ∀ x : ℝ, besselK (2 * I * (I * (ν : ℂ))) x = (besselKReal μ x : ℂ) :=
    besselK_two_I_mul_I ν
  -- Reduce the integral over `Ioi 0` to `Icc a b`
  have hint_eq : (∫ x in Set.Ioi (0 : ℝ), besselK (2 * I * (I * (ν : ℂ))) x * φ x / (x : ℂ)) =
      ∫ x in Set.Icc a b, (besselKReal μ x : ℂ) * φ x / (x : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => by rw [hKeq x]),
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
    congr 1; funext x
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem (lt_of_lt_of_le ha hx.1), Set.indicator_of_mem hx]
    · have h0 : φ x = 0 := by
        by_contra hne; exact hx (hsupp x hne)
      rw [Set.indicator_of_notMem hx]
      by_cases hx' : x ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx']; simp [h0]
      · rw [Set.indicator_of_notMem hx']
  -- Pointwise bound on `[a, b]`
  set M : ℝ := 4 * E * (1 + a ^ (-μ)) * V
  have hM_nn : 0 ≤ M := by
    have hE_nn : 0 ≤ E := by positivity
    positivity
  have hpt : ∀ x ∈ Set.Icc a b, ‖(besselKReal μ x : ℂ) * φ x / (x : ℂ)‖ ≤ M * x⁻¹ := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (besselKReal_nonneg _ _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx_pos.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hx_pos.le)
    have hφx : ‖φ x‖ ≤ V := hderiv 0 (by omega) x hx_pos
    have hKx := besselKReal_upper hμ0 hμ1 hx_pos
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog_fac : 1 + max 0 (Real.log (2 / x)) ≤ 2 * E := by
      have h1 : Real.log (2 / x) ≤ 1 + |Real.log a| := by
        rw [Real.log_div (by norm_num) hx_pos.ne']
        have : Real.log a ≤ Real.log x := Real.log_le_log ha hx.1
        linarith [neg_le_abs (Real.log a)]
      have h2 : max 0 (Real.log (2 / x)) ≤ 1 + |Real.log a| := max_le (by positivity) h1
      have h3 : |Real.log a| ≤ max |Real.log a| |Real.log b| := le_max_left _ _
      have h4 : 0 ≤ |Real.log a| := abs_nonneg _
      simp only [E]; linarith
    have hpow_fac : max 1 ((2 / x) ^ μ) ≤ 2 * (1 + a ^ (-μ)) := by
      have h2μ : (2 : ℝ) ^ μ ≤ 2 := by
        calc (2 : ℝ) ^ μ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have hax : (2 / x) ^ μ ≤ 2 * a ^ (-μ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.2 hx_pos.le),
          Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le]
        have hxa : x ^ (-μ) ≤ a ^ (-μ) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg ha.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ha μ) (Real.rpow_le_rpow ha.le hx.1 hμ0)
        exact mul_le_mul h2μ hxa (Real.rpow_nonneg hx_pos.le _) (by norm_num)
      refine max_le ?_ ?_
      · linarith [Real.rpow_pos_of_pos ha (-μ)]
      · linarith
    calc besselKReal μ x * ‖φ x‖
        ≤ ((1 + max 0 (Real.log (2 / x))) * max 1 ((2 / x) ^ μ)) * V :=
          mul_le_mul hKx hφx (norm_nonneg _) (by positivity)
      _ ≤ ((2 * E) * (2 * (1 + a ^ (-μ)))) * V := by
          refine mul_le_mul_of_nonneg_right ?_ hV
          exact mul_le_mul hlog_fac hpow_fac (by positivity) (by positivity)
      _ = M := by simp only [M]; ring
  -- Bound the integral over `Icc a b`
  have hint_dom : IntegrableOn (fun x : ℝ => M * x⁻¹) (Set.Icc a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact (intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [Set.uIcc_of_le hab.le] at hx; simp only [id_eq]; linarith [hx.1]) continuousOn_id).const_mul M
  have hK_aem : AEStronglyMeasurable (fun x => (besselKReal μ x : ℂ)) (volume.restrict (Set.Icc a b)) := by
    have hant : AntitoneOn (besselKReal μ) (Set.Icc a b) :=
      (besselKReal_antitone μ).mono fun x hx => lt_of_lt_of_le ha hx.1
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hant.integrableOn_isCompact isCompact_Icc).aestronglyMeasurable
  have hprod_aem : AEStronglyMeasurable (fun x => (besselKReal μ x : ℂ) * φ x / (x : ℂ))
      (volume.restrict (Set.Icc a b)) := by
    simp only [div_eq_mul_inv]
    exact (hK_aem.mul hKuz.smooth.continuous.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.measurable.inv).aestronglyMeasurable
  have hint_norm : IntegrableOn (fun x => ‖(besselKReal μ x : ℂ) * φ x / (x : ℂ)‖) (Set.Icc a b) :=
    (hint_dom.mono' hprod_aem (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hpt x hx)).norm
  have hint_bound : ‖∫ x in Set.Icc a b, (besselKReal μ x : ℂ) * φ x / (x : ℂ)‖ ≤
      M * Real.log (b / a) := by
    have hlog : ∫ x in Set.Icc a b, M * x⁻¹ = M * Real.log (b / a) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]
    calc ‖∫ x in Set.Icc a b, (besselKReal μ x : ℂ) * φ x / (x : ℂ)‖
        ≤ ∫ x in Set.Icc a b, ‖(besselKReal μ x : ℂ) * φ x / (x : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Icc a b, M * x⁻¹ :=
          setIntegral_mono_on hint_norm hint_dom measurableSet_Icc hpt
      _ = M * Real.log (b / a) := hlog
  -- Combine with `minusTransform`
  unfold minusTransform
  rw [norm_mul, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num, hint_eq]
  have h8 : 8 * ‖Complex.cosh (Real.pi * (I * (ν : ℂ)))‖ *
      ‖∫ x in Set.Icc a b, (besselKReal μ x : ℂ) * φ x / (x : ℂ)‖ / 4 ≤ 2 * (M * Real.log (b / a)) := by
    have h1 : 8 * ‖Complex.cosh (Real.pi * (I * (ν : ℂ)))‖ *
        ‖∫ x in Set.Icc a b, (besselKReal μ x : ℂ) * φ x / (x : ℂ)‖ ≤
        8 * 1 * (M * Real.log (b / a)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hcosh (by norm_num)) hint_bound
        (norm_nonneg _) (by positivity)
    linarith
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  have hE_nn : 0 ≤ E := by positivity
  have hpow_nn : 0 ≤ 1 + a ^ (-μ) := by positivity
  have h1b : (1 : ℝ) ≤ 1 + b := by linarith
  have hfinal : 2 * (M * Real.log (b / a)) ≤
      2 * 10 ^ 4 * Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |ν|)) := by
    have hEqM : 2 * (M * Real.log (b / a)) =
        8 * Real.log (b / a) * V * E * 1 * (1 + a ^ (-2 * |ν|)) := by
      simp only [M, μ]; ring
    rw [hEqM]
    have hprod_nn : 0 ≤ Real.log (b / a) * V * E := by positivity
    have hstep1 : 8 * Real.log (b / a) * V * E * 1 * (1 + a ^ (-2 * |ν|)) ≤
        8 * Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |ν|)) := by
      have : 8 * Real.log (b / a) * V * E * 1 ≤ 8 * Real.log (b / a) * V * E * (1 + b) :=
        mul_le_mul_of_nonneg_left h1b (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hstep2 : 8 * Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |ν|)) ≤
        2 * 10 ^ 4 * Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |ν|)) := by
      have hc : (8 : ℝ) ≤ 2 * 10 ^ 4 := by norm_num
      have hfac_nn : 0 ≤ Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |ν|)) := by positivity
      nlinarith only [hc, hfac_nn]
    exact le_trans hstep1 hstep2
  exact le_trans h8 hfinal

/-! ### Narrow isolated analytic hypotheses -/

/-- The 4 remaining Bessel transform bounds (`lit-dist.md`, lines 56–92; `kernel.md`, line 57;
Pascadi (3.18), (3.25)–(3.27)). Notice `minusTransform` on the exceptional spectrum is already
proved above (`minusTransform_exc_bound`). -/
structure BesselTransformBounds : Prop where
  holo_bound : ∀ {φ : ℝ → ℂ} {a b V : ℝ} {k : ℕ},
    EulerBound φ a b V → 0 < k → Even k →
    ‖holoTransform φ k‖ / 2 ≤
      2000 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b| + Real.log (2 + ((k : ℝ) - 1))) *
        min 1 (10 * (1 + b) ^ 4 / ((k : ℝ) - 1) ^ 4)
  plus_reg_bound : ∀ {φ : ℝ → ℂ} {a b V r : ℝ},
    EulerBound φ a b V →
    ‖plusTransform φ (r : ℂ)‖ / 4 ≤
      2000 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b| + Real.log (2 + |r|)) *
        (if r = 0 then 1 else min 1 (10 * (1 + b) ^ 4 / |r| ^ 4))
  minus_reg_bound : ∀ {φ : ℝ → ℂ} {a b V r : ℝ},
    EulerBound φ a b V →
    ‖minusTransform φ (r : ℂ)‖ / 4 ≤
      2000 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b| + Real.log (2 + |r|)) *
        (if r = 0 then 1 else min 1 (10 * (1 + b) ^ 4 / |r| ^ 4))
  plus_exc_bound : ∀ {φ : ℝ → ℂ} {a b V ν : ℝ},
    EulerBound φ a b V → 0 < |ν| → |ν| ≤ 7 / 64 →
    ‖plusTransform φ (I * (ν : ℂ))‖ / 4 ≤
      2 * 10 ^ 4 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b|) * (1 + b) * (1 + a ^ (-2 * |ν|))

/-- Cusp-pair Kloosterman identity `S_{∞,1}(m, n; c√z) = e(n/z) S(m z̄, n; c)` for `(c, z) = 1`
(Drappeau Lemma 4.3 at cusp `1 = 1/1`, `r = 1, s = z`).
NOTE: `Kloosterman.lean` line 68 currently writes `kloosterman (m * z) n c` instead of
`S(m z̄, n; c) = poissonKl n z c m`; once that line is fixed, `KlInfOnePoissonEq` holds
unconditionally. -/
def KlInfOnePoissonEq : Prop :=
  ∀ (z c : ℕ) (m n : ℤ), 0 < c → c.Coprime z →
    klInfOne z m n c = e ((n : ℝ) / z) * poissonKl n z c m

/-- Local `L²` membership (`MemLp _ 2`) of Eisenstein Fourier coefficients on compact intervals
`[-T, T]` (omitted from `SpectralData` in `Kuznetsov.lean`, required by Mathlib's Bochner integral
to apply Cauchy–Schwarz and monotonicity on dyadic shells for finite linear combinations). -/
def EisLocalL2 : Prop :=
  ∀ (z : ℕ) (D : SpectralData z) (d : Fin D.nE) (𝔠 : Cusp) (m : ℤ) (T : ℝ),
    0 ≤ T → MemLp (D.ρE d 𝔠 m) 2 (volume.restrict (Set.Icc (-T) T))

/-- Properly parenthesized Kuznetsov identities (`Kuznetsov.lean` lines 140 & 150 currently
write `∑ d, ∫ s, Ed d s + ∑' j, M j` without parentheses around `∑ d, ∫ s, Ed d s`, which Lean 4
parses as `∑ d, ∫ s, (Ed d s + ∑' j, M j)` because `∫` has lower precedence than `+`).
Once those two parentheses are added to `Kuznetsov.lean`, `KuznetsovParens` holds by `D.kuznetsov_same`
and `D.kuznetsov_opp`. -/
def KuznetsovParens : Prop :=
  ∀ (z : ℕ) (D : SpectralData z) (φ : ℝ → ℂ), KuzTest φ → ∀ m n : ℕ, 0 < m → 0 < n →
    let w : ℂ := (Real.sqrt ((m : ℝ) * n) : ℂ)
    let Ms := fun j => plusTransform φ (D.t j) * w / Complex.cosh (Real.pi * D.t j) *
      (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one n
    let Hk := fun k : ℕ => if 0 < k ∧ Even k then
      ∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) * w *
        (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one n else 0
    let Eds := fun (d : Fin D.nE) (s : ℝ) => (1 / (4 * Real.pi) : ℝ) *
      (plusTransform φ s * w / Complex.cosh (Real.pi * s) *
        (starRingEnd ℂ) (D.ρE d Cusp.inf m s) * D.ρE d Cusp.one n s)
    let Mo := fun j => minusTransform φ (D.t j) * w / Complex.cosh (Real.pi * D.t j) *
      (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one (-(n : ℤ))
    let Edo := fun (d : Fin D.nE) (s : ℝ) => (1 / (4 * Real.pi) : ℝ) *
      (minusTransform φ s * w / Complex.cosh (Real.pi * s) *
        (starRingEnd ℂ) (D.ρE d Cusp.inf m s) * D.ρE d Cusp.one (-(n : ℤ)) s)
    (Summable Ms ∧ Summable Hk ∧ (∀ d, Integrable (Eds d)) ∧
      HasSum (kuzGeomTerm z φ m n) ((∑' k, Hk k) + (∑ d, ∫ s, Eds d s) + (∑' j, Ms j))) ∧
    (Summable Mo ∧ (∀ d, Integrable (Edo d)) ∧
      HasSum (kuzGeomTerm z φ m (-(n : ℤ))) ((∑ d, ∫ s, Edo d s) + (∑' j, Mo j)))

/-- Complete bundle of narrow analytic hypotheses isolated from the MidFreq reduction. -/
structure MidFreqAnalyticHyp : Prop where
  bessel : BesselTransformBounds
  klEq : KlInfOnePoissonEq
  eisL2 : EisLocalL2
  kuzParens : KuznetsovParens

end GoldbachBelowTwo.Spectral.R1b.MidFreq
