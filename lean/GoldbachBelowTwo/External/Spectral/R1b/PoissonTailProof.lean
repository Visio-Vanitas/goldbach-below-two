import GoldbachBelowTwo.External.Spectral.R1.PoissonAP
import GoldbachBelowTwo.External.Spectral.R1b.TailPerC
import GoldbachBelowTwo.External.Spectral.R1b.DerivBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R1b: per-modulus Poisson summation and Fourier tail `PoissonTailPerC ψ₁`

We prove `poissonTailPerC_ψ₁ : PoissonTailPerC ψ₁`:
for `a ≠ 0`, `exp 1 ≤ x`, `1 ≤ J`, `1/2 ≤ C`, `1/2 ≤ D`, `u ≠ 0`, `1 ≤ c ≤ 5C/2`, `(c, z) = 1`,
```
‖bSum ψ₁ a u z c D - dualSum ψ₁ (a*u) z c D {0} - dualSum ψ₁ (a*u) z c D (midFreqs H)‖
  ≤ 1536 * c * x ^ (-J),
```
where `H = freqCut x J C D = ⌊(5C / (2D)) * (8 J log x)²⌋₊`.

The proof proceeds in three stages:
1. From `bumpDerivBound_ψ₁` and `Real.fourier_iteratedDeriv`, we establish the explicit
   sub-exponential Fourier decay `‖psiHat ψ₁ ξ‖ ≤ exp (-√|ξ| / 2)` for `|ξ| ≥ 64`,
   as well as quadratic decay `O(|ξ|⁻²)` for summability.
2. Splitting `bSum` by residue classes `x = b % c` with `(x, c) = 1` and applying `poisson_ap`
   (`R1/PoissonAP.lean`) yields the exact Poisson identity
   `bSum ψ₁ a u z c D = ∑' h : ℤ, (D/c) * psiHat ψ₁ (h * D / c) * poissonKl (a*u) z c h`.
3. Splitting off `Icc (-H) H = {0} ∪ midFreqs H`, bounding `‖poissonKl‖ ≤ c` (`norm_poissonKl_le`),
   factoring `exp (-√y / 2) = exp (-√y / 4) * exp (-√y / 4) ≤ x ^ (-J) * (6144 / y²)`, and summing
   `∑' n, 1 / (H + 1 + n)² ≤ 2 / (H + 1)` yields `≤ 384 * c * x ^ (-J) ≤ 1536 * c * x ^ (-J)`.
-/

open Complex Finset MeasureTheory
open scoped ContDiff FourierTransform Real

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-! ### Stage 1: Compact support, derivatives, and Fourier decay of `ψ₁` -/

private noncomputable def ψ₁C (t : ℝ) : ℂ := (ψ₁ t : ℂ)

private lemma ψ₁C_smooth : ContDiff ℝ ∞ ψ₁C :=
  Complex.ofRealCLM.contDiff.comp ψ₁_smooth

private lemma ψ₁C_hasCompactSupport : HasCompactSupport ψ₁C := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 5 / 2)) ?_
  intro x hx
  have hne : ψ₁ x ≠ 0 := by
    intro h0
    apply hx
    simp [ψ₁C, h0]
  exact ψ₁_supp x hne

private lemma iteratedDeriv_ψ₁C (j : ℕ) (t : ℝ) :
    iteratedDeriv j ψ₁C t = ((iteratedDeriv j ψ₁ t : ℝ) : ℂ) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j ψ₁C = fun y => ((iteratedDeriv j ψ₁ y : ℝ) : ℂ) :=
      funext ih
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j ψ₁) t :=
      (ψ₁_smooth.differentiable_iteratedDeriv j
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))).differentiableAt
    exact hdiff.hasDerivAt.ofReal_comp.deriv

private lemma iteratedDeriv_ψ₁_supp (j : ℕ) (t : ℝ) (h : iteratedDeriv j ψ₁ t ≠ 0) :
    1 / 2 ≤ t ∧ t ≤ 5 / 2 := by
  constructor
  · by_contra hlt
    push Not at hlt
    have hev : ψ₁ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      by_contra h0
      linarith [(ψ₁_supp y h0).1, Set.mem_Iio.mp hy]
    apply h
    rw [hev.iteratedDeriv_eq j]
    cases j with
    | zero => simp
    | succ k => simp
  · by_contra hgt
    push Not at hgt
    have hev : ψ₁ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      by_contra h0
      linarith [(ψ₁_supp y h0).2, Set.mem_Ioi.mp hy]
    apply h
    rw [hev.iteratedDeriv_eq j]
    cases j with
    | zero => simp
    | succ k => simp

private lemma integrable_iteratedDeriv_ψ₁C (j : ℕ) : Integrable (iteratedDeriv j ψ₁C) := by
  have hcont : Continuous (iteratedDeriv j ψ₁C) :=
    ψ₁C_smooth.continuous_iteratedDeriv j (by simp)
  have hcs : HasCompactSupport (iteratedDeriv j ψ₁C) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 5 / 2)) ?_
    intro t ht
    have hne : iteratedDeriv j ψ₁ t ≠ 0 := by
      intro h0
      apply ht
      simp [iteratedDeriv_ψ₁C, h0]
    exact iteratedDeriv_ψ₁_supp j t hne
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma norm_psiHat_ψ₁_le_ibp (j : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖psiHat ψ₁ ξ‖ ≤
      2 * (4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)) / (2 * π * |ξ|) ^ j := by
  have hfour := congrFun (Real.fourier_iteratedDeriv (f := ψ₁C) (N := (⊤ : ℕ∞)) (n := j)
    ψ₁C_smooth (fun n _ => integrable_iteratedDeriv_ψ₁C n) le_top) ξ
  have hnorm_lhs : ‖𝓕 (iteratedDeriv j ψ₁C) ξ‖ = (2 * π * |ξ|) ^ j * ‖psiHat ψ₁ ξ‖ := by
    rw [hfour, smul_eq_mul, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rfl
  set B : ℝ := 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)
  have hBnn : 0 ≤ B := by positivity
  have hle : ∀ t : ℝ, ‖iteratedDeriv j ψ₁C t‖ ≤ (Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (fun _ => B) t := by
    intro t
    rw [iteratedDeriv_ψ₁C, Complex.norm_real, Real.norm_eq_abs]
    by_cases h0 : iteratedDeriv j ψ₁ t = 0
    · rw [h0, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => hBnn) t
    · rw [Set.indicator_of_mem (iteratedDeriv_ψ₁_supp j t h0)]
      exact bumpDerivBound_ψ₁ j t
  have hint : Integrable ((Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (fun _ => B)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hint_le : ‖𝓕 (iteratedDeriv j ψ₁C) ξ‖ ≤ 2 * B := by
    refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
    calc ∫ t, ‖iteratedDeriv j ψ₁C t‖
        ≤ ∫ t, (Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (fun _ => B) t :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
            (Filter.Eventually.of_forall hle)
      _ = 2 * B := by
          rw [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul,
            measureReal_restrict_apply_univ, Real.volume_real_Icc]
          norm_num
  have hpos : 0 < (2 * π * |ξ|) ^ j := by
    have : 0 < |ξ| := abs_pos.mpr hξ
    positivity
  rw [le_div_iff₀ hpos, mul_comm, ← hnorm_lhs]
  exact hint_le

private lemma factorial_le_pow (j : ℕ) : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have h1 : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by push_cast; linarith) k
    have h2 : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ k := ih.trans h1
    gcongr

private lemma two_mul_succ_div_two_pi_pow_le_exp_neg (j : ℕ) (hj : 4 ≤ j) :
    2 * ((j + 1 : ℕ) : ℝ) / (2 * π) ^ j ≤ Real.exp (-((j + 1 : ℕ) : ℝ)) := by
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hmain : ∀ k : ℕ, 4 ≤ k → 2 * ((k + 1 : ℕ) : ℝ) * Real.exp ((k + 1 : ℕ) : ℝ) ≤ (2 * π) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have he : Real.exp 1 ≤ 272 / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have he5 : Real.exp ((4 + 1 : ℕ) : ℝ) ≤ (272 / 100 : ℝ) ^ 5 := by
        rw [show ((4 + 1 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he 5
      have hpi : (6283 / 1000 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_d4]
      have hpi4 : (6283 / 1000 : ℝ) ^ 4 ≤ (2 * π) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hpi 4
      calc 2 * ((4 + 1 : ℕ) : ℝ) * Real.exp ((4 + 1 : ℕ) : ℝ)
          ≤ 2 * 5 * (272 / 100 : ℝ) ^ 5 := by
            have h5 : ((4 + 1 : ℕ) : ℝ) = 5 := by norm_num
            rw [h5] at he5 ⊢
            gcongr
        _ ≤ (6283 / 1000 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 * π) ^ 4 := hpi4
    | succ m hm ih =>
      have he : Real.exp 1 ≤ 272 / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hpi : (6283 / 1000 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_d4]
      have hm5 : (5 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ m + 1)
      have hrat : ((m + 2 : ℕ) : ℝ) * Real.exp 1 ≤ ((m + 1 : ℕ) : ℝ) * (2 * π) := by
        have hstep : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hstep]
        nlinarith only [he, hpi, hm5]
      have hexp_succ : Real.exp ((m + 2 : ℕ) : ℝ) = Real.exp ((m + 1 : ℕ) : ℝ) * Real.exp 1 := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [pow_succ, hexp_succ]
      calc 2 * ((m + 2 : ℕ) : ℝ) * (Real.exp ((m + 1 : ℕ) : ℝ) * Real.exp 1)
          = 2 * Real.exp ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * Real.exp 1) := by ring
        _ ≤ 2 * Real.exp ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (2 * π)) := by gcongr
        _ = (2 * ((m + 1 : ℕ) : ℝ) * Real.exp ((m + 1 : ℕ) : ℝ)) * (2 * π) := by ring
        _ ≤ (2 * π) ^ m * (2 * π) := by gcongr
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (pow_pos h2pi_pos j) (Real.exp_pos _), one_mul]
  exact hmain j hj

private lemma norm_psiHat_ψ₁_le_exp_neg_half_sqrt {ξ : ℝ} (hξ : 64 ≤ |ξ|) :
    ‖psiHat ψ₁ ξ‖ ≤ Real.exp (-Real.sqrt |ξ| / 2) := by
  have hξ_ne : ξ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hξ; linarith
  set j : ℕ := ⌊Real.sqrt |ξ| / 2⌋₊ with hj_def
  have hsqrt : 8 ≤ Real.sqrt |ξ| := by
    have : Real.sqrt 64 ≤ Real.sqrt |ξ| := Real.sqrt_le_sqrt hξ
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  have hj4 : 4 ≤ j := by
    rw [hj_def]
    exact Nat.le_floor (by linarith)
  have hj_le : (j : ℝ) ≤ Real.sqrt |ξ| / 2 := Nat.floor_le (by positivity)
  have h4j2 : 4 * (j : ℝ) ^ 2 ≤ |ξ| := by
    have hsq : (j : ℝ) ^ 2 ≤ (Real.sqrt |ξ| / 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2
    rw [div_pow, Real.sq_sqrt (abs_nonneg ξ)] at hsq
    linarith
  have hfac : (j.factorial : ℝ) * ((j + 1).factorial : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((j : ℝ) ^ 2) ^ j := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hf := factorial_le_pow j
    have hsq : (j.factorial : ℝ) * (j.factorial : ℝ) ≤ ((j : ℝ) ^ 2) ^ j := by
      calc (j.factorial : ℝ) * (j.factorial : ℝ) ≤ (j : ℝ) ^ j * (j : ℝ) ^ j :=
            mul_le_mul hf hf (Nat.cast_nonneg _) (by positivity)
        _ = ((j : ℝ) * (j : ℝ)) ^ j := (mul_pow _ _ _).symm
        _ = ((j : ℝ) ^ 2) ^ j := by rw [sq]
    calc (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ))
        = ((j + 1 : ℕ) : ℝ) * ((j.factorial : ℝ) * (j.factorial : ℝ)) := by ring
      _ ≤ ((j + 1 : ℕ) : ℝ) * ((j : ℝ) ^ 2) ^ j := by gcongr
  have hibp := norm_psiHat_ψ₁_le_ibp j hξ_ne
  have hrat_le : (4 * (j : ℝ) ^ 2 / |ξ|) ^ j ≤ 1 := by
    have h1 : 4 * (j : ℝ) ^ 2 / |ξ| ≤ 1 := (div_le_one (by linarith)).mpr h4j2
    exact pow_le_one₀ (by positivity) h1
  have hstep : 2 * (4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)) / (2 * π * |ξ|) ^ j ≤
      2 * ((j + 1 : ℕ) : ℝ) / (2 * π) ^ j := by
    calc 2 * (4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)) / (2 * π * |ξ|) ^ j
        = 2 * 4 ^ j * ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) / ((2 * π) ^ j * |ξ| ^ j) := by
          rw [mul_pow]; ring
      _ ≤ 2 * 4 ^ j * (((j + 1 : ℕ) : ℝ) * ((j : ℝ) ^ 2) ^ j) / ((2 * π) ^ j * |ξ| ^ j) := by
          gcongr
      _ = (2 * ((j + 1 : ℕ) : ℝ) / (2 * π) ^ j) * (4 * (j : ℝ) ^ 2 / |ξ|) ^ j := by
          rw [div_pow, mul_pow]; ring
      _ ≤ (2 * ((j + 1 : ℕ) : ℝ) / (2 * π) ^ j) * 1 := by gcongr
      _ = 2 * ((j + 1 : ℕ) : ℝ) / (2 * π) ^ j := mul_one _
  have hlt : Real.sqrt |ξ| / 2 < ((j + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  calc ‖psiHat ψ₁ ξ‖
      ≤ 2 * ((j + 1 : ℕ) : ℝ) / (2 * π) ^ j := hibp.trans hstep
    _ ≤ Real.exp (-((j + 1 : ℕ) : ℝ)) := two_mul_succ_div_two_pi_pow_le_exp_neg j hj4
    _ ≤ Real.exp (-Real.sqrt |ξ| / 2) := Real.exp_le_exp.mpr (by linarith)

private lemma summable_norm_psiHat_ψ₁_mul {a : ℝ} (ha : 0 < a) :
    Summable (fun h : ℤ => ‖psiHat ψ₁ ((h : ℝ) * a)‖) := by
  set C₀ : ℝ := 2 * (4 ^ 2 * ((2 : ℕ).factorial : ℝ) * ((3 : ℕ).factorial : ℝ)) / (2 * π * a) ^ 2
  have hC₀ : 0 ≤ C₀ := by positivity
  have hsum_nat : Summable (fun n : ℕ => C₀ / ((n : ℝ) ^ 2)) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left C₀
  have hsum_zero : Summable (fun n : ℕ => if n = 0 then ‖psiHat ψ₁ 0‖ else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by
      have hne : n ≠ 0 := by simpa using hn
      simp [hne])
  have hsum_int : Summable (fun h : ℤ => if h = 0 then ‖psiHat ψ₁ 0‖ else C₀ / ((h : ℝ) ^ 2)) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => ?_) (hsum_zero.add hsum_nat)
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    · refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => ?_) (hsum_zero.add hsum_nat)
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hsum_int
  by_cases hh : h = 0
  · subst hh; simp
  · simp only [hh, ↓reduceIte]
    have hne : (h : ℝ) * a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hh) ha.ne'
    have hibp := norm_psiHat_ψ₁_le_ibp 2 hne
    refine hibp.trans_eq ?_
    rw [abs_mul, abs_of_pos ha]
    have hsq : |(h : ℝ)| ^ 2 = (h : ℝ) ^ 2 := sq_abs _
    simp only [C₀]
    rw [show 2 * π * (|(h : ℝ)| * a) = (2 * π * a) * |(h : ℝ)| by ring, mul_pow, hsq]
    ring

/-! ### Stage 2: `ePhase` algebra and per-modulus Poisson identity -/

private lemma exp_two_pi_I_mul_div_eq_ePhase {c : ℕ} (hc : 1 ≤ c) (m : ℤ) :
    Complex.exp (2 * π * I * (((m : ℝ) / (c : ℝ) : ℝ) : ℂ)) = ePhase c (m : ZMod c) := by
  have : NeZero c := ⟨by omega⟩
  unfold ePhase
  have hdvd : (c : ℤ) ∣ (m - ((m : ZMod c).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  obtain ⟨q, hq⟩ := hdvd
  have hre : ((m : ℝ) / (c : ℝ)) = (((m : ZMod c).val : ℝ) / (c : ℝ)) + (q : ℝ) := by
    have hcne : (c : ℝ) ≠ 0 := by positivity
    have hqR : (m : ℝ) - ((m : ZMod c).val : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [div_eq_iff hcne, add_mul, div_mul_cancel₀ _ hcne]
    linarith
  rw [hre]
  push_cast
  rw [mul_add, Complex.exp_add]
  have hq1 : Complex.exp (2 * π * I * (q : ℂ)) = 1 := by
    rw [mul_comm (2 * π * I) (q : ℂ)]
    exact Complex.exp_int_mul_two_pi_mul_I q
  rw [hq1, mul_one]

private lemma ePhase_add {c : ℕ} (hc : 1 ≤ c) (k₁ k₂ : ZMod c) :
    ePhase c (k₁ + k₂) = ePhase c k₁ * ePhase c k₂ := by
  have : NeZero c := ⟨by omega⟩
  have h1 := exp_two_pi_I_mul_div_eq_ePhase hc (k₁.val : ℤ)
  have h2 := exp_two_pi_I_mul_div_eq_ePhase hc (k₂.val : ℤ)
  have h12 := exp_two_pi_I_mul_div_eq_ePhase hc ((k₁.val : ℤ) + (k₂.val : ℤ))
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h1 h2
  have hcast : (((k₁.val : ℤ) + (k₂.val : ℤ) : ℤ) : ZMod c) = k₁ + k₂ := by
    push_cast; simp
  rw [hcast] at h12
  rw [← h12, ← h1, ← h2, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bSum_eq_sum_mod (a u : ℤ) (z c : ℕ) (D : ℝ) (hc : 1 ≤ c) (hD : 1 / 2 ≤ D) :
    bSum ψ₁ a u z c D =
      ∑ x ∈ (range c).filter (fun x => x.Coprime c),
        ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) *
          ∑' n : ℤ, ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D) := by
  set M : ℕ := ⌊5 * D / 2⌋₊
  have hDpos : 0 < D := by linarith
  have hcpos : 0 < c := by omega
  have htsum_eq : ∀ x ∈ range c,
      (∑' n : ℤ, ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D)) =
        ∑ n ∈ range (M + 1), ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D) := by
    intro x hx
    have hxc : x < c := mem_range.mp hx
    set S : Finset ℤ := (range (M + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
    have hsupp : ∀ n : ℤ, n ∉ S → ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D) = 0 := by
      intro n hn
      by_contra hne
      have hψne : ψ₁ (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D) ≠ 0 := by
        intro h0; apply hne; simp [ψ₁C, h0]
      have hsp := ψ₁_supp _ hψne
      have hlo : D / 2 ≤ (x : ℝ) + (c : ℝ) * (n : ℝ) := by
        have := (le_div_iff₀ hDpos).mp hsp.1; linarith
      have hhi : (x : ℝ) + (c : ℝ) * (n : ℝ) ≤ 5 * D / 2 := by
        have := (div_le_iff₀ hDpos).mp hsp.2; linarith
      have hn0 : 0 ≤ n := by
        by_contra hneg
        push Not at hneg
        have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        have hxcR : (x : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ c)
        have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
        nlinarith only [hlo, hn1, hxcR, hcR, hD]
      have hnat_le : n.toNat ≤ M := by
        have hle1 : (n.toNat : ℝ) ≤ (x : ℝ) + (c : ℝ) * (n : ℝ) := by
          have h1 : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
          have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
          have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
          have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
          nlinarith only [h1, hc1, hx0, hnR]
        exact Nat.le_floor (hle1.trans hhi)
      apply hn
      rw [Finset.mem_map]
      exact ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hn0⟩
    rw [tsum_eq_sum hsupp, Finset.sum_map]
    rfl
  -- Match the finite double sum with `bSum` via `b ↔ (b % c, b / c)`
  have hLHS : bSum ψ₁ a u z c D =
      ∑ b ∈ (Icc 1 M).filter (fun b => c.Coprime b),
        ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * (b % c) : ℕ) : ZMod c)⁻¹) *
          ψ₁C ((b : ℝ) / D) := by
    unfold bSum
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hbz : ((b * z : ℕ) : ZMod c) = ((z * (b % c) : ℕ) : ZMod c) := by
      rw [mul_comm b z]
      push_cast
      congr 1
      exact (ZMod.natCast_mod b c).symm
    rw [hbz, mul_comm]; rfl
  have hRHS_filt :
      (∑ p ∈ ((range c).filter (fun x => x.Coprime c) ×ˢ range (M + 1)),
        ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * p.1 : ℕ) : ZMod c)⁻¹) *
          ψ₁C (((p.1 : ℝ) + (c : ℝ) * (p.2 : ℝ)) / D)) =
      ∑ p ∈ (((range c).filter (fun x => x.Coprime c) ×ˢ range (M + 1)).filter
          (fun p => 1 ≤ p.1 + c * p.2 ∧ p.1 + c * p.2 ≤ M)),
        ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * p.1 : ℕ) : ZMod c)⁻¹) *
          ψ₁C (((p.1 : ℝ) + (c : ℝ) * (p.2 : ℝ)) / D) := by
    symm
    refine Finset.sum_filter_of_ne fun p _ hne => ?_
    have hψne : ψ₁ (((p.1 : ℝ) + (c : ℝ) * (p.2 : ℝ)) / D) ≠ 0 := by
      intro h0; apply hne; simp [ψ₁C, h0]
    have hsp := ψ₁_supp _ hψne
    have hlo : D / 2 ≤ ((p.1 + c * p.2 : ℕ) : ℝ) := by
      have := (le_div_iff₀ hDpos).mp hsp.1
      push_cast; linarith
    have hhi : ((p.1 + c * p.2 : ℕ) : ℝ) ≤ 5 * D / 2 := by
      have := (div_le_iff₀ hDpos).mp hsp.2
      push_cast; linarith
    constructor
    · by_contra h0
      have h0' : p.1 + c * p.2 = 0 := by omega
      rw [h0', Nat.cast_zero] at hlo
      linarith
    · exact Nat.le_floor hhi
  have hbij :
      (∑ p ∈ (((range c).filter (fun x => x.Coprime c) ×ˢ range (M + 1)).filter
          (fun p => 1 ≤ p.1 + c * p.2 ∧ p.1 + c * p.2 ≤ M)),
        ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * p.1 : ℕ) : ZMod c)⁻¹) *
          ψ₁C (((p.1 : ℝ) + (c : ℝ) * (p.2 : ℝ)) / D)) =
      ∑ b ∈ (Icc 1 M).filter (fun b => c.Coprime b),
        ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * (b % c) : ℕ) : ZMod c)⁻¹) *
          ψ₁C ((b : ℝ) / D) := by
    refine Finset.sum_nbij' (fun p => p.1 + c * p.2) (fun b => (b % c, b / c)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_range, mem_Icc] at hp ⊢
      refine ⟨hp.2, ?_⟩
      rw [add_comm, mul_comm c p.2]
      exact (Nat.coprime_mul_right_add_right c p.1 p.2).mpr hp.1.1.2.symm
    · intro b hb
      simp only [mem_filter, mem_Icc, mem_product, mem_range] at hb ⊢
      have hmod_div : b % c + c * (b / c) = b := by
        have := Nat.div_add_mod b c; omega
      refine ⟨⟨⟨Nat.mod_lt b hcpos, ?_⟩, ?_⟩, ?_⟩
      · rw [Nat.Coprime, ← Nat.gcd_rec]
        exact hb.2
      · have : b / c ≤ b := Nat.div_le_self b c
        omega
      · rw [hmod_div]; exact hb.1
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      have hxc : p.1 < c := hp.1.1.1
      ext
      · dsimp only
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxc]
      · dsimp only
        rw [Nat.add_mul_div_left _ _ hcpos, Nat.div_eq_of_lt hxc, zero_add]
    · intro b _
      dsimp only
      have := Nat.div_add_mod b c; omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      have hxc : p.1 < c := hp.1.1.1
      have hmod : (p.1 + c * p.2) % c = p.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxc]
      rw [hmod]
      push_cast
      rfl
  calc bSum ψ₁ a u z c D
      = ∑ b ∈ (Icc 1 M).filter (fun b => c.Coprime b),
          ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * (b % c) : ℕ) : ZMod c)⁻¹) *
            ψ₁C ((b : ℝ) / D) := hLHS
    _ = ∑ p ∈ ((range c).filter (fun x => x.Coprime c) ×ˢ range (M + 1)),
          ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * p.1 : ℕ) : ZMod c)⁻¹) *
            ψ₁C (((p.1 : ℝ) + (c : ℝ) * (p.2 : ℝ)) / D) := hbij.symm.trans hRHS_filt.symm
    _ = ∑ x ∈ (range c).filter (fun x => x.Coprime c),
          ∑ n ∈ range (M + 1),
            ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) *
              ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D) :=
        Finset.sum_product' (s := (range c).filter (fun x => x.Coprime c)) (t := range (M + 1))
          (f := fun x n => ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) *
            ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D))
    _ = ∑ x ∈ (range c).filter (fun x => x.Coprime c),
          ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) *
            ∑' n : ℤ, ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.mul_sum, ← htsum_eq x (Finset.mem_filter.mp hx).1]

private lemma bSum_eq_tsum_dual (a u : ℤ) (z c : ℕ) (D : ℝ) (hc : 1 ≤ c) (hD : 1 / 2 ≤ D) :
    bSum ψ₁ a u z c D =
      ∑' h : ℤ, ((D / c : ℝ) : ℂ) * psiHat ψ₁ ((h : ℝ) * D / c) * poissonKl (a * u) z c h := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hDpos : 0 < D := by linarith
  have ha_pos : 0 < D / (c : ℝ) := div_pos hDpos hcR
  have hsum_norm : Summable (fun h : ℤ => ‖psiHat ψ₁ ((h : ℝ) * (D / c))‖) :=
    summable_norm_psiHat_ψ₁_mul ha_pos
  have hterm_sum : ∀ x : ℕ, Summable (fun h : ℤ =>
      ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) *
        (((D / c : ℝ) : ℂ) * psiHat ψ₁ ((h : ℝ) * D / c) *
          Complex.exp (2 * π * I * ((h : ℂ) * (x : ℂ) / (c : ℂ))))) := by
    intro x
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_)
      (hsum_norm.mul_left (D / c))
    rw [norm_mul, norm_mul, norm_mul, norm_ePhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha_pos]
    have hexp1 : ‖Complex.exp (2 * π * I * ((h : ℂ) * (x : ℂ) / (c : ℂ)))‖ = 1 := by
      rw [show (2 * (π : ℂ) * I * ((h : ℂ) * (x : ℂ) / (c : ℂ))) =
          ((2 * π * ((h : ℝ) * (x : ℝ) / (c : ℝ)) : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, mul_one, mul_div_assoc]
  rw [bSum_eq_sum_mod a u z c D hc hD]
  have hstep1 : ∀ x ∈ (range c).filter (fun x => x.Coprime c),
      ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) *
          (∑' n : ℤ, ψ₁C (((x : ℝ) + (c : ℝ) * (n : ℝ)) / D)) =
        ∑' h : ℤ,
          ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) *
            (((D / c : ℝ) : ℂ) * psiHat ψ₁ ((h : ℝ) * D / c) *
              Complex.exp (2 * π * I * ((h : ℂ) * (x : ℂ) / (c : ℂ)))) := by
    intro x _
    rw [poisson_ap ψ₁C ψ₁C_smooth ψ₁C_hasCompactSupport hcR hDpos (x : ℝ), ← tsum_mul_left]
    rfl
  rw [Finset.sum_congr rfl hstep1, ← Summable.tsum_finsetSum (fun x _ => hterm_sum x)]
  congr 1; funext h
  unfold poissonKl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hexp_eq : Complex.exp (2 * π * I * ((h : ℂ) * (x : ℂ) / (c : ℂ))) =
      ePhase c ((h : ZMod c) * (x : ZMod c)) := by
    have h1 := exp_two_pi_I_mul_div_eq_ePhase hc (h * (x : ℤ))
    have hcast : ((h * (x : ℤ) : ℤ) : ZMod c) = (h : ZMod c) * (x : ZMod c) := by push_cast; rfl
    rw [hcast] at h1
    rw [← h1]
    congr 1
    push_cast
    ring
  rw [hexp_eq]
  have hadd : ePhase c ((h : ZMod c) * (x : ZMod c) + ((a * u : ℤ) : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) =
      ePhase c ((h : ZMod c) * (x : ZMod c)) *
        ePhase c ((a : ZMod c) * (u : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹) := by
    rw [← ePhase_add hc]; push_cast; rfl
  rw [hadd]
  ring

/-! ### Stage 3: Split off `Icc (-H) H` and bound the tail via telescoping sum -/

private lemma tsum_int_sub_Icc {f : ℤ → ℂ} (hf : Summable f) (H : ℕ) :
    (∑' h : ℤ, f h) - (∑ h ∈ Icc (-(H : ℤ)) H, f h) =
      (∑' n : ℕ, f ((H + 1 + n : ℕ) : ℤ)) + (∑' n : ℕ, f (-((H + 1 + n : ℕ) : ℤ))) := by
  set S : Finset ℤ := Icc (-(H : ℤ)) H
  set g₀ : ℤ → ℂ := fun h => if h ∈ S then f h else 0
  set gPos : ℤ → ℂ := fun h => if (H : ℤ) < h then f h else 0
  set gNeg : ℤ → ℂ := fun h => if h < -(H : ℤ) then f h else 0
  have h0 : HasSum g₀ (∑ h ∈ S, f h) := by
    have hsum_eq : ∑ h ∈ S, g₀ h = ∑ h ∈ S, f h :=
      Finset.sum_congr rfl fun h hh => by simp [g₀, hh]
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero (s := S) (f := g₀) fun h hh => by simp [g₀, hh]
  have hinj_pos : Function.Injective (fun n : ℕ => ((H + 1 + n : ℕ) : ℤ)) := fun m n h => by
    dsimp only at h; omega
  have hpos_sum : Summable (fun n : ℕ => f ((H + 1 + n : ℕ) : ℤ)) :=
    hf.comp_injective hinj_pos
  have hpos : HasSum gPos (∑' n : ℕ, f ((H + 1 + n : ℕ) : ℤ)) := by
    refine (hinj_pos.hasSum_iff (f := gPos) ?_).mp ?_
    · intro h hh
      simp only [gPos]
      refine ite_eq_right_iff.mpr fun hlt => False.elim (hh ?_)
      refine ⟨(h - (H : ℤ) - 1).toNat, ?_⟩
      dsimp only
      omega
    · have heq : (gPos ∘ fun n : ℕ => ((H + 1 + n : ℕ) : ℤ)) = fun n : ℕ => f ((H + 1 + n : ℕ) : ℤ) := by
        funext n
        simp only [Function.comp_apply, gPos]
        exact ite_eq_left_iff.mpr fun h => False.elim (h (by omega))
      rw [heq]
      exact hpos_sum.hasSum
  have hinj_neg : Function.Injective (fun n : ℕ => -((H + 1 + n : ℕ) : ℤ)) := fun m n h => by
    dsimp only at h; omega
  have hneg_sum : Summable (fun n : ℕ => f (-((H + 1 + n : ℕ) : ℤ))) :=
    hf.comp_injective hinj_neg
  have hneg : HasSum gNeg (∑' n : ℕ, f (-((H + 1 + n : ℕ) : ℤ))) := by
    refine (hinj_neg.hasSum_iff (f := gNeg) ?_).mp ?_
    · intro h hh
      simp only [gNeg]
      refine ite_eq_right_iff.mpr fun hlt => False.elim (hh ?_)
      refine ⟨(-(H : ℤ) - h - 1).toNat, ?_⟩
      dsimp only
      omega
    · have heq : (gNeg ∘ fun n : ℕ => -((H + 1 + n : ℕ) : ℤ)) = fun n : ℕ => f (-((H + 1 + n : ℕ) : ℤ)) := by
        funext n
        simp only [Function.comp_apply, gNeg]
        exact ite_eq_left_iff.mpr fun h => False.elim (h (by omega))
      rw [heq]
      exact hneg_sum.hasSum
  have hsplit : ∀ h : ℤ, g₀ h + (gPos h + gNeg h) = f h := by
    intro h
    simp only [g₀, gPos, gNeg, S, mem_Icc]
    by_cases h1 : (H : ℤ) < h
    · have h2 : ¬(-(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) := by omega
      have h3 : ¬(h < -(H : ℤ)) := by omega
      simp [h1, h2, h3]
    · by_cases h3 : h < -(H : ℤ)
      · have h2 : ¬(-(H : ℤ) ≤ h ∧ h ≤ (H : ℤ)) := by omega
        simp [h1, h2, h3]
      · have h2 : -(H : ℤ) ≤ h ∧ h ≤ (H : ℤ) := by omega
        simp [h1, h2, h3]
  have htotal : HasSum f ((∑ h ∈ S, f h) +
      ((∑' n : ℕ, f ((H + 1 + n : ℕ) : ℤ)) + (∑' n : ℕ, f (-((H + 1 + n : ℕ) : ℤ))))) :=
    (h0.add (hpos.add hneg)).congr_fun fun h => (hsplit h).symm
  rw [htotal.tsum_eq]
  ring

private lemma tsum_inv_sq_shift_le (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∑' n : ℕ, (1 : ℝ) / ((h₀ + n : ℕ) : ℝ) ^ 2 ≤ 2 / (h₀ : ℝ) := by
  have hh₀R : (1 : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast hh₀
  have htele_part : ∀ N : ℕ,
      (∑ k ∈ range N, ((1 : ℝ) / ((h₀ + k : ℕ) : ℝ) - 1 / ((h₀ + k + 1 : ℕ) : ℝ))) =
        1 / (h₀ : ℝ) - 1 / ((h₀ + N : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show h₀ + (N + 1) = h₀ + N + 1 by omega]
      exact sub_add_sub_cancel _ _ _
  have htele_nn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) - 1 / ((h₀ + k + 1 : ℕ) : ℝ) := by
    intro k
    have h1 : (0 : ℝ) < ((h₀ + k : ℕ) : ℝ) := by positivity
    have h2 : ((h₀ + k : ℕ) : ℝ) ≤ ((h₀ + k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := one_div_le_one_div_of_le h1 h2
    linarith
  have htele : HasSum (fun k : ℕ => (1 : ℝ) / ((h₀ + k : ℕ) : ℝ) - 1 / ((h₀ + k + 1 : ℕ) : ℝ))
      (1 / (h₀ : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg htele_nn]
    simp_rw [htele_part]
    have hlim0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((h₀ + N : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp (Filter.tendsto_add_atTop_nat (h₀ - 1))
      refine h2.congr fun N => ?_
      dsimp only [Function.comp_apply]
      congr 1
      have : h₀ + N = N + (h₀ - 1) + 1 := by omega
      rw [this]; push_cast; ring
    simpa using (tendsto_const_nhds (x := 1 / (h₀ : ℝ))).sub hlim0
  have hsq_le : ∀ k : ℕ,
      (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ) ^ 2 ≤
        1 / ((h₀ + k : ℕ) : ℝ) - 1 / ((h₀ + k + 1 : ℕ) : ℝ) := by
    intro k
    have h1 : (0 : ℝ) < ((h₀ + k : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((h₀ + k + 1 : ℕ) : ℝ) := by positivity
    rw [show h₀ + (k + 1) = h₀ + k + 1 by omega]
    rw [div_sub_div 1 1 h1.ne' h2.ne', one_mul, mul_one,
      div_le_div_iff₀ (pow_pos h2 2) (mul_pos h1 h2)]
    have hdiff : ((h₀ + k + 1 : ℕ) : ℝ) - ((h₀ + k : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff]
    have hle : ((h₀ + k : ℕ) : ℝ) ≤ ((h₀ + k + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith only [hle, h1, h2]
  have hsum_shift : Summable (fun n : ℕ => (1 : ℝ) / ((h₀ + n : ℕ) : ℝ) ^ 2) := by
    have hinj : Function.Injective (fun n : ℕ => h₀ + n) := fun _ _ h => add_left_cancel h
    have hbase : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) := by
      simp [one_div]
    exact hbase.comp_injective hinj
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hsum_shift
  have htail_le : ∑' k : ℕ, (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (h₀ : ℝ) := by
    rw [← htele.tsum_eq]
    exact hsum_tail.tsum_le_tsum hsq_le htele.summable
  have h0_le : (1 : ℝ) / (h₀ : ℝ) ^ 2 ≤ 1 / (h₀ : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hh₀R]
  rw [hsum_shift.tsum_eq_zero_add]
  simp only [add_zero]
  calc (1 : ℝ) / (h₀ : ℝ) ^ 2 + ∑' k : ℕ, (1 : ℝ) / ((h₀ + (k + 1) : ℕ) : ℝ) ^ 2
      ≤ 1 / (h₀ : ℝ) + 1 / (h₀ : ℝ) := add_le_add h0_le htail_le
    _ = 2 / (h₀ : ℝ) := by ring

/-- **`PoissonTailPerC ψ₁`** (proved, no premises):
the per-modulus Poisson summation and Fourier tail estimate for `ψ₁`. -/
theorem poissonTailPerC_ψ₁ : PoissonTailPerC ψ₁ := by
  intro a x J C D u z c _ha hx hJ hC hD _hu hc hcc _hz
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hDpos : 0 < D := by linarith
  have hCpos : 0 < C := by linarith
  have ha_pos : 0 < D / (c : ℝ) := div_pos hDpos hcR
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  set H : ℕ := freqCut x J C D
  set T : ℝ := (8 * J * Real.log x) ^ 2
  have hT64 : 64 ≤ T := by
    have h8 : 8 ≤ 8 * J * Real.log x := by nlinarith only [hJ, hlogx]
    nlinarith only [h8]
  set f : ℤ → ℂ := fun h =>
    ((D / c : ℝ) : ℂ) * psiHat ψ₁ ((h : ℝ) * D / c) * poissonKl (a * u) z c h
  have hf_sum : Summable f := by
    refine Summable.of_norm ?_
    have hsn := summable_norm_psiHat_ψ₁_mul ha_pos
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) (hsn.mul_left D)
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
    have hK := norm_poissonKl_le (a * u) z c h
    rw [mul_div_assoc]
    calc (D / (c : ℝ)) * ‖psiHat ψ₁ ((h : ℝ) * (D / (c : ℝ)))‖ * ‖poissonKl (a * u) z c h‖
        ≤ (D / (c : ℝ)) * ‖psiHat ψ₁ ((h : ℝ) * (D / (c : ℝ)))‖ * (c : ℝ) := by gcongr
      _ = D * ‖psiHat ψ₁ ((h : ℝ) * (D / (c : ℝ)))‖ := by field_simp
  -- Combine dualSum {0} and dualSum (midFreqs H) into dualSum (Icc (-H) H)
  have hdual_comb : dualSum ψ₁ (a * u) z c D {0} + dualSum ψ₁ (a * u) z c D (midFreqs H) =
      ∑ h ∈ Icc (-(H : ℤ)) H, f h := by
    unfold dualSum midFreqs
    have h0mem : (0 : ℤ) ∈ Icc (-(H : ℤ)) H := by simp
    rw [Finset.sum_singleton]
    exact Finset.add_sum_erase (Icc (-(H : ℤ)) H) f h0mem
  have hsub_eq : bSum ψ₁ a u z c D - dualSum ψ₁ (a * u) z c D {0} -
      dualSum ψ₁ (a * u) z c D (midFreqs H) =
      (∑' n : ℕ, f ((H + 1 + n : ℕ) : ℤ)) + (∑' n : ℕ, f (-((H + 1 + n : ℕ) : ℤ))) := by
    rw [sub_sub, hdual_comb, bSum_eq_tsum_dual a u z c D hc hD]
    exact tsum_int_sub_Icc hf_sum H
  -- Lower bound on (D / c) * (H + 1)
  set h₀ : ℕ := H + 1
  have hh₀ : 1 ≤ h₀ := by omega
  have hcut : T ≤ (D / (c : ℝ)) * (h₀ : ℝ) := by
    have hfl : 5 * C / (2 * D) * T < (h₀ : ℝ) := by
      simp only [h₀, H, freqCut]
      push_cast
      exact Nat.lt_floor_add_one _
    have hdc : 2 * D / (5 * C) ≤ D / (c : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hcR]
      nlinarith only [hcc, hDpos]
    have hmul : (2 * D / (5 * C)) * (5 * C / (2 * D) * T) ≤ (D / (c : ℝ)) * (h₀ : ℝ) :=
      mul_le_mul hdc hfl.le (by positivity) ha_pos.le
    have hcancel : (2 * D / (5 * C)) * (5 * C / (2 * D) * T) = T := by
      field_simp
    linarith
  -- Pointwise bound on ‖f (± (h₀ + n))‖
  have hpoint : ∀ (s : ℤ), (s = 1 ∨ s = -1) → ∀ n : ℕ,
      ‖f (s * ((h₀ + n : ℕ) : ℤ))‖ ≤
        (6144 * (c : ℝ) * x ^ (-J) / (D / (c : ℝ))) * (1 / ((h₀ + n : ℕ) : ℝ) ^ 2) := by
    intro s hs n
    set y : ℝ := (D / (c : ℝ)) * ((h₀ + n : ℕ) : ℝ)
    have hy_ge_T : T ≤ y := by
      have hn0 : (h₀ : ℝ) ≤ ((h₀ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : h₀ ≤ h₀ + n)
      calc T ≤ (D / (c : ℝ)) * (h₀ : ℝ) := hcut
        _ ≤ (D / (c : ℝ)) * ((h₀ + n : ℕ) : ℝ) := by gcongr
    have hy64 : 64 ≤ y := hT64.trans hy_ge_T
    have hypos : 0 < y := by linarith
    have habs_arg : |((s * ((h₀ + n : ℕ) : ℤ) : ℤ) : ℝ) * D / (c : ℝ)| = y := by
      have hsabs : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
      push_cast
      rw [mul_div_assoc, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos ha_pos,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h₀ : ℝ) + (n : ℝ))]
      simp only [y]
      push_cast
      ring
    have hhat : ‖psiHat ψ₁ (((s * ((h₀ + n : ℕ) : ℤ) : ℤ) : ℝ) * D / (c : ℝ))‖ ≤
        Real.exp (-Real.sqrt y / 2) := by
      have h := norm_psiHat_ψ₁_le_exp_neg_half_sqrt
        (ξ := ((s * ((h₀ + n : ℕ) : ℤ) : ℤ) : ℝ) * D / (c : ℝ))
        (by rw [habs_arg]; exact hy64)
      rwa [habs_arg] at h
    have hexp_split : Real.exp (-Real.sqrt y / 2) =
        Real.exp (-Real.sqrt y / 4) * Real.exp (-Real.sqrt y / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hfac1 : Real.exp (-Real.sqrt y / 4) ≤ x ^ (-J) := by
      have hsqrt_ge : 8 * J * Real.log x ≤ Real.sqrt y := by
        have h1 := Real.sqrt_le_sqrt hy_ge_T
        rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 * J * Real.log x)] at h1
      have hrpow : x ^ (-J) = Real.exp (-J * Real.log x) := by
        rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
      rw [hrpow]
      apply Real.exp_le_exp.mpr
      have hJlog : 0 ≤ J * Real.log x := by positivity
      linarith
    have hfac2 : Real.exp (-Real.sqrt y / 4) ≤ 6144 / y ^ 2 := by
      have hu : 0 ≤ Real.sqrt y / 4 := by positivity
      have hpow := Real.pow_div_factorial_le_exp (Real.sqrt y / 4) hu 4
      have hpow_eq : (Real.sqrt y / 4) ^ 4 / ((4 : ℕ).factorial : ℝ) = y ^ 2 / 6144 := by
        rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hypos.le]
        norm_num [Nat.factorial]
        ring
      rw [hpow_eq] at hpow
      rw [show -Real.sqrt y / 4 = -(Real.sqrt y / 4) by ring, Real.exp_neg, ← one_div,
        div_le_div_iff₀ (Real.exp_pos _) (pow_pos hypos 2), one_mul]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6144)] at hpow
      linarith
    have hf_le : ‖f (s * ((h₀ + n : ℕ) : ℤ))‖ ≤ D * Real.exp (-Real.sqrt y / 2) := by
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
      have hK := norm_poissonKl_le (a * u) z c (s * ((h₀ + n : ℕ) : ℤ))
      calc (D / (c : ℝ)) * ‖psiHat ψ₁ (((s * ((h₀ + n : ℕ) : ℤ) : ℤ) : ℝ) * D / (c : ℝ))‖ *
            ‖poissonKl (a * u) z c (s * ((h₀ + n : ℕ) : ℤ))‖
          ≤ (D / (c : ℝ)) * Real.exp (-Real.sqrt y / 2) * (c : ℝ) := by
            gcongr
        _ = D * Real.exp (-Real.sqrt y / 2) := by field_simp
    have hprod : Real.exp (-Real.sqrt y / 2) ≤ x ^ (-J) * (6144 / y ^ 2) := by
      rw [hexp_split]
      exact mul_le_mul hfac1 hfac2 (Real.exp_pos _).le (Real.rpow_nonneg hxpos.le _)
    have hident : D * (x ^ (-J) * (6144 / y ^ 2)) =
        (6144 * (c : ℝ) * x ^ (-J) / (D / (c : ℝ))) * (1 / ((h₀ + n : ℕ) : ℝ) ^ 2) := by
      simp only [y]
      have hhn : ((h₀ + n : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    calc ‖f (s * ((h₀ + n : ℕ) : ℤ))‖
        ≤ D * Real.exp (-Real.sqrt y / 2) := hf_le
      _ ≤ D * (x ^ (-J) * (6144 / y ^ 2)) := mul_le_mul_of_nonneg_left hprod hDpos.le
      _ = (6144 * (c : ℝ) * x ^ (-J) / (D / (c : ℝ))) * (1 / ((h₀ + n : ℕ) : ℝ) ^ 2) := hident
  have hsum_inv : Summable (fun n : ℕ => (1 : ℝ) / ((h₀ + n : ℕ) : ℝ) ^ 2) := by
    have hinj : Function.Injective (fun n : ℕ => h₀ + n) := fun _ _ h => add_left_cancel h
    have hbase : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) := by
      simp [one_div]
    exact hbase.comp_injective hinj
  set K : ℝ := 6144 * (c : ℝ) * x ^ (-J) / (D / (c : ℝ))
  have hKnn : 0 ≤ K := by
    have : 0 ≤ x ^ (-J) := Real.rpow_nonneg hxpos.le _
    positivity
  have hbranch : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
      ‖∑' n : ℕ, f (s * ((h₀ + n : ℕ) : ℤ))‖ ≤ K * (2 / (h₀ : ℝ)) := by
    intro s hs
    have hsn : Summable (fun n : ℕ => ‖f (s * ((h₀ + n : ℕ) : ℤ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hpoint s hs) (hsum_inv.mul_left K)
    calc ‖∑' n : ℕ, f (s * ((h₀ + n : ℕ) : ℤ))‖
        ≤ ∑' n : ℕ, ‖f (s * ((h₀ + n : ℕ) : ℤ))‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℕ, K * (1 / ((h₀ + n : ℕ) : ℝ) ^ 2) :=
          hsn.tsum_le_tsum (hpoint s hs) (hsum_inv.mul_left K)
      _ = K * ∑' n : ℕ, (1 : ℝ) / ((h₀ + n : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ K * (2 / (h₀ : ℝ)) := mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le h₀ hh₀) hKnn
  have hpos_b : ‖∑' n : ℕ, f ((H + 1 + n : ℕ) : ℤ)‖ ≤ K * (2 / (h₀ : ℝ)) := by
    simpa [h₀] using hbranch 1 (Or.inl rfl)
  have hneg_b : ‖∑' n : ℕ, f (-((H + 1 + n : ℕ) : ℤ))‖ ≤ K * (2 / (h₀ : ℝ)) := by
    simpa [h₀] using hbranch (-1) (Or.inr rfl)
  rw [hsub_eq]
  have hfinal_const : 2 * (K * (2 / (h₀ : ℝ))) ≤ 1536 * (c : ℝ) * x ^ (-J) := by
    have h64 : (64 : ℝ) ≤ (D / (c : ℝ)) * (h₀ : ℝ) := hT64.trans hcut
    have hdiv : 24576 / ((D / (c : ℝ)) * (h₀ : ℝ)) ≤ 384 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrew : 2 * (K * (2 / (h₀ : ℝ))) =
        (24576 / ((D / (c : ℝ)) * (h₀ : ℝ))) * ((c : ℝ) * x ^ (-J)) := by
      simp only [K]
      have hh₀ne : (h₀ : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hrew]
    have hcx : 0 ≤ (c : ℝ) * x ^ (-J) := mul_nonneg hcR.le (Real.rpow_nonneg hxpos.le _)
    calc (24576 / ((D / (c : ℝ)) * (h₀ : ℝ))) * ((c : ℝ) * x ^ (-J))
        ≤ 384 * ((c : ℝ) * x ^ (-J)) := mul_le_mul_of_nonneg_right hdiv hcx
      _ ≤ 1536 * (c : ℝ) * x ^ (-J) := by nlinarith only [hcx]
  calc ‖(∑' n : ℕ, f ((H + 1 + n : ℕ) : ℤ)) + (∑' n : ℕ, f (-((H + 1 + n : ℕ) : ℤ)))‖
      ≤ ‖∑' n : ℕ, f ((H + 1 + n : ℕ) : ℤ)‖ + ‖∑' n : ℕ, f (-((H + 1 + n : ℕ) : ℤ))‖ :=
        norm_add_le _ _
    _ ≤ K * (2 / (h₀ : ℝ)) + K * (2 / (h₀ : ℝ)) := add_le_add hpos_b hneg_b
    _ = 2 * (K * (2 / (h₀ : ℝ))) := by ring
    _ ≤ 1536 * (c : ℝ) * x ^ (-J) := hfinal_const

end GoldbachBelowTwo.Spectral.R1b
