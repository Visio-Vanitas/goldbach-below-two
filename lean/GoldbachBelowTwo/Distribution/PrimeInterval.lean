import GoldbachBelowTwo.Distribution.RoughSW
import GoldbachBelowTwo.External.SmoothExplicitFormula.CesaroExplicitFormula

/-!
# The §3.1 interval estimate for actual primes, from the zero theorem (WP-1)

Paper (`distribution.tex`, after Lemma `dist-rough-sw`): *"For a short sequence of actual
primes, we use the sharper interval estimate of Bordignon–Starichkova, Lemma 3. For
`3 ≤ j ≤ √U` its application … costs at most `8√(2U) log(2U)`. Deleting primes dividing `k`
adds at most `2τ(k)`. … We use this bound only when the dividing point `(log x)^{2b+8}` is at
most `√U`. Above that dividing point the same integer count as in Lemma `dist-rough-sw`
applies."*

## What is proved here (no premise besides `DirichletZeroTheorem`)

The input is the ported k2 theorem `cesaroKernel_smoothExplicitFormula`
(`External/SmoothExplicitFormula/CesaroExplicitFormula.lean`): under GRH, for `x ≥ 10^20`,
`1 ≤ d ≤ √x`, `(a,d)=1`,
`|∑_{p ≤ x, p ≡ a (d)} log p · (1 - p/x) - x/(2φ(d))| ≤ (32 log d + 708) √x`.
Here the Cesàro kernel `(1-u)_+` is the smoothing; the monotone difference quotient of the
integrated sum `Θ₁(x) = ∑ log p (x - p)` is the majorant/minorant (step `h = U^{3/4}`).

* `abs_cesaroThetaAP_sub_le` : the k2 formula, rescaled: `|Θ₁(x;d,a) - x²/(2φ(d))| ≤ E x√x`.
* `abs_thetaAP_sub_le` : pointwise Chebyshev in progressions,
  `|θ(x;d,a) - x/φ(d)| ≤ 23 (32 log d + 708) U^{3/4}` for `x ∈ [U/2, 4U]`, `2d ≤ √U`.
* `abs_sum_mul_antitone_le` : discrete Abel summation.
* `abs_classCount_sub_le` : two reduced classes have prime counts in `[A,B) ⊂ [U,2U]`
  differing by at most `2900 U^{3/4}`.
* **`abs_apDisc_primes_le`** (the §3.1 interval estimate): for `1 ≤ j ≤ √U`, `(h,j)=1`,
  `k ≥ 1`, `U ≥ 4·10^20`, `[A,B) ⊂ [U,2U]`:
  `|apDisc (Ico A B) primeInd j h k| ≤ 2900 U^{3/4} + τ(k)`.
* **`primeAux_of_zeroTheorem`** : `DirichletZeroTheorem → PrimeAuxStatement`, i.e. the actual
  prime sequence on `[A,B) ⊂ [U,2U]` satisfies (`dist-aux`) at exponent `b`, for **all** moduli,
  whenever `U ≤ x` and `(log x)^{2b+8} ≤ √U` (the paper's dividing-point hypothesis).

## Note: does the weaker bound suffice? (the check requested in WP-1)

* **§3.1 use (dist-aux for actual primes): yes.** The paper only needs
  `|disc| ≤ U τ(k) (log x)^{-b}`, and only when `(log x)^{2b+8} ≤ √U`. Then
  `(log x)^{b} U^{3/4} ≤ U/(log x)^4`, and `2900 U^{3/4} + τ(k) ≤ U τ(k)(log x)^{-b}` because
  `(log x)^4 ≥ 46^4 > 2901`. Above the dividing point the integer count `4U/√j + 1` is used
  exactly as in the paper. So `8√(2U) log(2U)` can be replaced by `2900 U^{3/4}`; this is
  `primeAux_of_zeroTheorem`, and it makes `BSLemma3Premise` unnecessary for §3.1.
* **`transfer.tex` use (single-class estimates in Lemma `transfer-pp`): no.** There the
  Bordignon–Starichkova bound is applied to single classes at moduli up to the classical level
  `d ≤ N^{(1-10^{-44})/2}` and summed over `d`; a pointwise error `x^{3/4}` summed over
  `d ≤ N^{1/2}` is `≥ N^{5/4}`, far above the required `N^{1-5·10^{-45}}`. That use needs
  square-root quality `√x log x` pointwise, which the smoothed explicit formula does not give
  after unsmoothing (unsmoothing a fixed-shape kernel at scale `h` costs `x^{3/2}/h + h`). So
  `BSLemma3Premise` (Statements.lean) is **not** discharged; it remains the premise for the
  `transfer-pp` single-class steps.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution

open GoldbachBelowTwo.K2

/-! ### Objects -/

/-- The indicator of the primes (the "short sequence of actual primes"). -/
noncomputable def primeInd (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem abs_primeInd_le (n : ℕ) : |primeInd n| ≤ 1 := by
  unfold primeInd; split_ifs <;> simp

/-- `log n · 1_{n prime, n ≡ a (d)}`. -/
noncomputable def logPrimeAP (d a n : ℕ) : ℝ :=
  if n.Prime ∧ n ≡ a [MOD d] then Real.log n else 0

theorem logPrimeAP_nonneg (d a n : ℕ) : 0 ≤ logPrimeAP d a n := by
  unfold logPrimeAP
  split_ifs
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

/-- Partial sums `∑_{n ≤ y} w n`. -/
noncomputable def wSum (w : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ range (⌊y⌋₊ + 1), w n

/-- Cesàro (integrated) partial sums `∑_{n ≤ y} w n (y - n)`. -/
noncomputable def wCes (w : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ range (⌊y⌋₊ + 1), w n * (y - n)

/-- `θ(x; d, a) = ∑_{p ≤ x, p ≡ a (d)} log p`. -/
noncomputable def thetaAP (x : ℝ) (d a : ℕ) : ℝ := wSum (logPrimeAP d a) x

/-! ### Monotone difference-quotient sandwich -/

theorem wCes_sub_le (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {x h : ℝ} (hh : 0 ≤ h) :
    wCes w x - wCes w (x - h) ≤ h * wSum w x := by
  unfold wCes wSum
  have hCA : range (⌊x - h⌋₊ + 1) ⊆ range (⌊x⌋₊ + 1) := by
    refine range_subset_range.2 ?_
    have := Nat.floor_mono (show x - h ≤ x by linarith)
    omega
  have e1 := sum_sdiff hCA (f := fun n => w n * (x - n))
  have e2 := sum_sdiff hCA (f := fun n => w n)
  have h1 : ∑ n ∈ range (⌊x⌋₊ + 1) \ range (⌊x - h⌋₊ + 1), w n * (x - n) ≤
      ∑ n ∈ range (⌊x⌋₊ + 1) \ range (⌊x - h⌋₊ + 1), h * w n := by
    refine sum_le_sum fun n hn => ?_
    have hn' : ¬ n < ⌊x - h⌋₊ + 1 := fun h' => (mem_sdiff.1 hn).2 (mem_range.2 h')
    have hlt : x - h < n := by
      have h3 := Nat.lt_floor_add_one (x - h)
      have h4 : ((⌊x - h⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (not_lt.1 hn')
      push_cast at h4
      linarith
    nlinarith [hw n]
  have h2 : ∑ n ∈ range (⌊x - h⌋₊ + 1), w n * (x - n) -
      ∑ n ∈ range (⌊x - h⌋₊ + 1), w n * (x - h - n)
      = ∑ n ∈ range (⌊x - h⌋₊ + 1), h * w n := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
  have h3 : h * ∑ n ∈ range (⌊x⌋₊ + 1), w n =
      ∑ n ∈ range (⌊x⌋₊ + 1) \ range (⌊x - h⌋₊ + 1), h * w n +
        ∑ n ∈ range (⌊x - h⌋₊ + 1), h * w n := by
    rw [← e2, mul_add, mul_sum, mul_sum]
  linarith

theorem le_wCes_sub (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * wSum w x ≤ wCes w (x + h) - wCes w x := by
  unfold wCes wSum
  have hAB : range (⌊x⌋₊ + 1) ⊆ range (⌊x + h⌋₊ + 1) := by
    refine range_subset_range.2 ?_
    have := Nat.floor_mono (show x ≤ x + h by linarith)
    omega
  have h1 : ∑ n ∈ range (⌊x⌋₊ + 1), w n * (x + h - n) ≤
      ∑ n ∈ range (⌊x + h⌋₊ + 1), w n * (x + h - n) := by
    refine sum_le_sum_of_subset_of_nonneg hAB fun n hn _ => ?_
    have hn1 : n ≤ ⌊x + h⌋₊ := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have hn2 : (n : ℝ) ≤ x + h := by
      have hpos : 0 ≤ x + h := by linarith
      exact le_trans (by exact_mod_cast hn1) (Nat.floor_le hpos)
    exact mul_nonneg (hw n) (by linarith)
  have h2 : ∑ n ∈ range (⌊x⌋₊ + 1), w n * (x + h - n) -
      ∑ n ∈ range (⌊x⌋₊ + 1), w n * (x - n) = h * ∑ n ∈ range (⌊x⌋₊ + 1), w n := by
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun n _ => by ring
  linarith

/-! ### The k2 Cesàro explicit formula, rescaled -/

/-- The error coefficient `E(d) = 32 log d + 708` of `cesaroKernel_smoothExplicitFormula`. -/
noncomputable def cesE (d : ℕ) : ℝ := 32 * Real.log d + 708

theorem cesE_ge (d : ℕ) : 708 ≤ cesE d := by
  unfold cesE
  have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  linarith

/-- `x · θ_Φ(x; d, a) = Θ₁(x; d, a)` for the Cesàro kernel `Φ(u) = (1-u)_+`. -/
theorem wCes_eq_mul_smoothedThetaAP {x : ℝ} (hx : 0 < x) (d a : ℕ) :
    wCes (logPrimeAP d a) x =
      x * External.smoothedThetaAP SmoothExplicitFormula.cesaroKernel x d a := by
  unfold wCes External.smoothedThetaAP logPrimeAP
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn1 : n ≤ ⌊x⌋₊ := Nat.lt_succ_iff.1 (mem_range.1 hn)
  have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn1) (Nat.floor_le hx.le)
  split_ifs with h
  · have hk : SmoothExplicitFormula.cesaroKernel ((n : ℝ) / x) = 1 - (n : ℝ) / x := by
      unfold SmoothExplicitFormula.cesaroKernel
      split_ifs with hc
      · rfl
      · exact absurd ⟨by positivity, (div_le_one hx).2 hnx⟩ hc
    rw [hk]
    field_simp
  · simp

/-- **The k2 smoothed explicit formula (Cesàro kernel), rescaled.** Under the zero theorem,
for `x ≥ 10^20`, `1 ≤ d ≤ √x`, `(a,d) = 1`:
`|Θ₁(x;d,a) - x² q/2| ≤ E(d) x √x`, with `q = 1/φ(d)`. -/
theorem abs_cesaroThetaAP_sub_le (hZ : DirichletZeroTheorem) {x : ℝ}
    (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) {d a : ℕ} (hd : 1 ≤ d) (hdx : (d : ℝ) ≤ Real.sqrt x)
    (hcop : a.Coprime d) :
    |wCes (logPrimeAP d a) x - x ^ 2 * (Nat.totient d : ℝ)⁻¹ / 2| ≤ cesE d * (x * Real.sqrt x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 := SmoothExplicitFormula.cesaroKernel_smoothExplicitFormula hZ x hx d a hd hdx hcop
  unfold External.smoothedRemAP at h1
  rw [SmoothExplicitFormula.integral_cesaroKernel] at h1
  rw [wCes_eq_mul_smoothedThetaAP hx0]
  have heq : x * External.smoothedThetaAP SmoothExplicitFormula.cesaroKernel x d a -
      x ^ 2 * (Nat.totient d : ℝ)⁻¹ / 2 =
      x * (External.smoothedThetaAP SmoothExplicitFormula.cesaroKernel x d a -
        1 / 2 * x / (Nat.totient d : ℝ)) := by
    rw [div_eq_mul_inv _ (Nat.totient d : ℝ)]; ring
  rw [heq, abs_mul, abs_of_pos hx0]
  unfold cesE
  calc x * |External.smoothedThetaAP SmoothExplicitFormula.cesaroKernel x d a -
        1 / 2 * x / (Nat.totient d : ℝ)|
      ≤ x * ((32 * Real.log d + 708) * Real.sqrt x) := mul_le_mul_of_nonneg_left h1 hx0.le
    _ = (32 * Real.log d + 708) * (x * Real.sqrt x) := by ring

/-! ### Pointwise Chebyshev bound in progressions (`x^{3/4}` quality) -/

/-- Upper half of the unsmoothing (step `h`, evaluated at `x` and `x + h`). -/
theorem thetaAP_upper (hZ : DirichletZeroTheorem) {x h : ℝ} (hh : 0 < h)
    (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) {d a : ℕ} (hd : 1 ≤ d) (hdx : (d : ℝ) ≤ Real.sqrt x)
    (hcop : a.Coprime d) :
    h * (thetaAP x d a - x * (Nat.totient d : ℝ)⁻¹ - h * (Nat.totient d : ℝ)⁻¹ / 2) ≤
      cesE d * ((x + h) * Real.sqrt (x + h) + x * Real.sqrt x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hS := le_wCes_sub (logPrimeAP d a) (logPrimeAP_nonneg d a) hx0.le hh.le
  have h1 := abs_cesaroThetaAP_sub_le hZ hx hd hdx hcop
  have h2 := abs_cesaroThetaAP_sub_le hZ (x := x + h) (by linarith) hd
    (le_trans hdx (Real.sqrt_le_sqrt (by linarith))) hcop
  rw [abs_le] at h1 h2
  unfold thetaAP
  set q := (Nat.totient d : ℝ)⁻¹
  nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Lower half of the unsmoothing (evaluated at `x - h` and `x`). -/
theorem thetaAP_lower (hZ : DirichletZeroTheorem) {x h : ℝ} (hh : 0 < h)
    (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x - h) {d a : ℕ} (hd : 1 ≤ d)
    (hdx : (d : ℝ) ≤ Real.sqrt (x - h)) (hcop : a.Coprime d) :
    -(cesE d * (x * Real.sqrt x + (x - h) * Real.sqrt (x - h))) ≤
      h * (thetaAP x d a - x * (Nat.totient d : ℝ)⁻¹ + h * (Nat.totient d : ℝ)⁻¹ / 2) := by
  have hS := wCes_sub_le (logPrimeAP d a) (logPrimeAP_nonneg d a) (x := x) hh.le
  have h1 := abs_cesaroThetaAP_sub_le hZ (x := x) (by linarith) hd
    (le_trans hdx (Real.sqrt_le_sqrt (by linarith))) hcop
  have h2 := abs_cesaroThetaAP_sub_le hZ hx hd hdx hcop
  rw [abs_le] at h1 h2
  unfold thetaAP
  set q := (Nat.totient d : ℝ)⁻¹
  nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **Pointwise GRH Chebyshev bound in progressions** (with `U = r⁴`): for `r ≥ 4`,
`r⁴ ≥ 4·10^20`, `x ∈ [r⁴/2, 4r⁴]`, `1 ≤ d`, `2d ≤ r²`, `(a,d) = 1`:
`|θ(x;d,a) - x/φ(d)| ≤ 23 E(d) r³`. -/
theorem abs_thetaAP_sub_le (hZ : DirichletZeroTheorem) {r x : ℝ} (hr : 4 ≤ r)
    (hr4 : 4 * (10 : ℝ) ^ (20 : ℕ) ≤ r ^ 4) (hx1 : r ^ 4 / 2 ≤ x) (hx2 : x ≤ 4 * r ^ 4)
    {d a : ℕ} (hd : 1 ≤ d) (hdr : 2 * (d : ℝ) ≤ r ^ 2) (hcop : a.Coprime d) :
    |thetaAP x d a - x * (Nat.totient d : ℝ)⁻¹| ≤ 23 * cesE d * r ^ 3 := by
  have hr0 : 0 < r := by linarith
  have hh : 0 < r ^ 3 := by positivity
  have hr3 : r ^ 3 ≤ r ^ 4 / 4 := by
    have : r ^ 4 = r * r ^ 3 := by ring
    rw [this]; nlinarith
  have hxh : r ^ 4 / 4 ≤ x - r ^ 3 := by linarith
  have hx20 : (10 : ℝ) ^ (20 : ℕ) ≤ x - r ^ 3 := by linarith
  have hsq4 : Real.sqrt (r ^ 4 / 4) = r ^ 2 / 2 := by
    rw [show r ^ 4 / 4 = (r ^ 2 / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hdxh : (d : ℝ) ≤ Real.sqrt (x - r ^ 3) := by
    calc (d : ℝ) ≤ r ^ 2 / 2 := by linarith
      _ = Real.sqrt (r ^ 4 / 4) := hsq4.symm
      _ ≤ Real.sqrt (x - r ^ 3) := Real.sqrt_le_sqrt hxh
  have hdx : (d : ℝ) ≤ Real.sqrt x := le_trans hdxh (Real.sqrt_le_sqrt (by linarith))
  have hE := cesE_ge d
  have hφ1 : (1 : ℝ) ≤ Nat.totient d := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set q := (Nat.totient d : ℝ)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hφ1
  -- `y √y ≤ (45/4) r⁶` on `[0, 5 r⁴]`
  have hbig : ∀ y : ℝ, 0 ≤ y → y ≤ 5 * r ^ 4 → y * Real.sqrt y ≤ 45 / 4 * r ^ 6 := by
    intro y hy0 hy
    have hs : Real.sqrt y ≤ 9 / 4 * r ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [pow_pos hr0 4]
    have := mul_le_mul hy hs (Real.sqrt_nonneg y) (by positivity)
    calc y * Real.sqrt y ≤ 5 * r ^ 4 * (9 / 4 * r ^ 2) := this
      _ = 45 / 4 * r ^ 6 := by ring
  have hb1 := hbig (x + r ^ 3) (by linarith) (by nlinarith)
  have hb2 := hbig x (by linarith) (by nlinarith)
  have hb3 := hbig (x - r ^ 3) (by linarith) (by nlinarith)
  have hU := thetaAP_upper hZ hh (by linarith) hd hdx hcop (a := a)
  have hL := thetaAP_lower hZ hh hx20 hd hdxh hcop (a := a)
  rw [← hq] at hU hL
  set θ := thetaAP x d a
  have hr6 : r ^ 6 = r ^ 3 * r ^ 3 := by ring
  rw [abs_le]
  constructor
  · -- lower
    have hkey : -(cesE d * (45 / 2 * r ^ 6)) ≤ r ^ 3 * (θ - x * q + r ^ 3 * q / 2) := by
      have : cesE d * (x * Real.sqrt x + (x - r ^ 3) * Real.sqrt (x - r ^ 3)) ≤
          cesE d * (45 / 2 * r ^ 6) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    rw [hr6] at hkey
    have : -(cesE d * (45 / 2 * r ^ 3)) ≤ θ - x * q + r ^ 3 * q / 2 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hh
      nlinarith
    nlinarith
  · -- upper
    have hkey : r ^ 3 * (θ - x * q - r ^ 3 * q / 2) ≤ cesE d * (45 / 2 * r ^ 6) := by
      have : cesE d * ((x + r ^ 3) * Real.sqrt (x + r ^ 3) + x * Real.sqrt x) ≤
          cesE d * (45 / 2 * r ^ 6) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    rw [hr6] at hkey
    have : θ - x * q - r ^ 3 * q / 2 ≤ cesE d * (45 / 2 * r ^ 3) := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hh
      nlinarith
    nlinarith

/-! ### Discrete Abel summation -/

/-- If all partial sums `∑_{A ≤ n < m} g n` (`A ≤ m ≤ B`) are bounded by `M`, and `f ≥ 0` is
non-increasing on `[A, B]`, then `|∑_{A ≤ n < B} g n f n| ≤ M f(A)`. -/
theorem abs_sum_mul_antitone_le (g f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) {M : ℝ}
    (hS : ∀ m, A ≤ m → m ≤ B → |∑ n ∈ Ico A m, g n| ≤ M)
    (hf : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) (hf0 : 0 ≤ f B) :
    |∑ n ∈ Ico A B, g n * f n| ≤ M * f A := by
  -- inductive claim: `|∑_{[A,m)} g f - S(m) f(m)| ≤ M (f A - f m)`
  have claim : ∀ m, A ≤ m → m ≤ B →
      |∑ n ∈ Ico A m, g n * f n - (∑ n ∈ Ico A m, g n) * f m| ≤ M * (f A - f m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hAm ih =>
      intro hmB
      have ih' := ih (by omega)
      rw [Finset.sum_Ico_succ_top hAm, Finset.sum_Ico_succ_top hAm]
      have hSm := hS (m + 1) (by omega) hmB
      rw [Finset.sum_Ico_succ_top hAm] at hSm
      have hfm := hf m hAm (by omega)
      have heq : ∑ n ∈ Ico A m, g n * f n + g m * f m - (∑ n ∈ Ico A m, g n + g m) * f (m + 1) =
          (∑ n ∈ Ico A m, g n * f n - (∑ n ∈ Ico A m, g n) * f m) +
            (∑ n ∈ Ico A m, g n + g m) * (f m - f (m + 1)) := by ring
      rw [heq]
      calc |(∑ n ∈ Ico A m, g n * f n - (∑ n ∈ Ico A m, g n) * f m) +
            (∑ n ∈ Ico A m, g n + g m) * (f m - f (m + 1))|
          ≤ |∑ n ∈ Ico A m, g n * f n - (∑ n ∈ Ico A m, g n) * f m| +
            |(∑ n ∈ Ico A m, g n + g m) * (f m - f (m + 1))| := abs_add_le _ _
        _ ≤ M * (f A - f m) + M * (f m - f (m + 1)) := by
          refine add_le_add ih' ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hfm : 0 ≤ f m - f (m + 1))]
          exact mul_le_mul_of_nonneg_right hSm (by linarith)
        _ = M * (f A - f (m + 1)) := by ring
  have h1 := claim B hAB le_rfl
  have h2 := hS B hAB le_rfl
  have h3 : |(∑ n ∈ Ico A B, g n) * f B| ≤ M * f B := by
    rw [abs_mul, abs_of_nonneg hf0]; exact mul_le_mul_of_nonneg_right h2 hf0
  calc |∑ n ∈ Ico A B, g n * f n|
      = |(∑ n ∈ Ico A B, g n * f n - (∑ n ∈ Ico A B, g n) * f B) +
          (∑ n ∈ Ico A B, g n) * f B| := by ring_nf
    _ ≤ M * (f A - f B) + M * f B := le_trans (abs_add_le _ _) (add_le_add h1 h3)
    _ = M * f A := by ring

/-! ### Two reduced classes -/

/-- Number of primes `n ∈ s` with `n ≡ a (mod j)`. -/
noncomputable def classCount (s : Finset ℕ) (j a : ℕ) : ℝ :=
  ∑ n ∈ s.filter (fun n => n ≡ a [MOD j]), primeInd n

theorem sum_logPrimeAP_div_log (s : Finset ℕ) (j a : ℕ) :
    ∑ n ∈ s, logPrimeAP j a n * (1 / Real.log n) = classCount s j a := by
  unfold classCount
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  unfold logPrimeAP primeInd
  by_cases hp : n.Prime
  · have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
    by_cases hm : n ≡ a [MOD j]
    · simp only [hp, hm, and_self, ite_true]
      field_simp
    · simp [hm]
  · simp [hp]

/-- `∑_{n < m} w n = θ(m - 1)`. -/
theorem sum_range_eq_wSum (w : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ range m, w n = wSum w ((m : ℝ) - 1) := by
  unfold wSum
  have : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm]; simp
  rw [this, Nat.floor_natCast, Nat.sub_add_cancel hm]

/-- `log 4·10^20 ≥ 46`. -/
theorem log_ge_46 {U : ℝ} (hU : 4 * (10 : ℝ) ^ (20 : ℕ) ≤ U) : 46 ≤ Real.log U := by
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  rw [Real.le_log_iff_exp_le hU0]
  have h1 : Real.exp 46 = Real.exp 1 ^ (46 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ (46 : ℕ) ≤ (2.7182818286 : ℝ) ^ (46 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 46
  have h3 : (2.7182818286 : ℝ) ^ (46 : ℕ) ≤ 4 * (10 : ℝ) ^ (20 : ℕ) := by norm_num
  linarith

/-- **Two reduced classes** (with `U = r⁴`): for `[A, B) ⊂ [U, 2U]`, `U ≥ 4·10^20`,
`1 ≤ j`, `2j ≤ √U`, `(a,j) = (a',j) = 1`, the prime counts differ by at most `2900 U^{3/4}`. -/
theorem abs_classCount_sub_le (hZ : DirichletZeroTheorem) {r : ℝ} (hr : 4 ≤ r)
    (hr4 : 4 * (10 : ℝ) ^ (20 : ℕ) ≤ r ^ 4) {A B : ℕ} (hA : r ^ 4 ≤ A)
    (hB : (B : ℝ) ≤ 2 * r ^ 4 + 1) {j a a' : ℕ} (hj : 1 ≤ j) (hjr : 2 * (j : ℝ) ≤ r ^ 2)
    (ha : a.Coprime j) (ha' : a'.Coprime j) :
    |classCount (Ico A B) j a - classCount (Ico A B) j a'| ≤ 2900 * r ^ 3 := by
  have hr0 : 0 < r := by linarith
  have hU0 : 0 < r ^ 4 := by positivity
  have hA1 : (2 : ℝ) ≤ A := by nlinarith
  have hA1' : 1 ≤ A := by exact_mod_cast (show (1 : ℝ) ≤ A by linarith)
  by_cases hAB : A ≤ B
  swap
  · have : Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this]
    simp [classCount]
    positivity
  set K := 23 * cesE j * r ^ 3 with hK
  set q := (Nat.totient j : ℝ)⁻¹
  -- θ bound at the integer points `m - 1`, `A ≤ m ≤ B`
  have hθ : ∀ b : ℕ, b.Coprime j → ∀ m, A ≤ m → m ≤ B →
      |∑ n ∈ range m, logPrimeAP j b n - ((m : ℝ) - 1) * q| ≤ K := by
    intro b hb m hAm hmB
    have hm1 : 1 ≤ m := le_trans hA1' hAm
    rw [sum_range_eq_wSum _ hm1]
    have hmA : (A : ℝ) ≤ m := by exact_mod_cast hAm
    have hmB' : (m : ℝ) ≤ B := by exact_mod_cast hmB
    exact abs_thetaAP_sub_le hZ hr hr4 (by linarith) (by linarith) hj hjr hb
  have hS : ∀ m, A ≤ m → m ≤ B →
      |∑ n ∈ Ico A m, (logPrimeAP j a n - logPrimeAP j a' n)| ≤ 4 * K := by
    intro m hAm hmB
    rw [Finset.sum_sub_distrib, Finset.sum_Ico_eq_sub _ hAm, Finset.sum_Ico_eq_sub _ hAm]
    have e1 := hθ a ha m hAm hmB
    have e2 := hθ a ha A le_rfl hAB
    have e3 := hθ a' ha' m hAm hmB
    have e4 := hθ a' ha' A le_rfl hAB
    rw [abs_le] at e1 e2 e3 e4 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  have hf : ∀ n, A ≤ n → n < B → (1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
    intro n hAn _
    have hn : (2 : ℝ) ≤ n := le_trans hA1 (by exact_mod_cast hAn)
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    apply one_div_le_one_div_of_le hl
    exact Real.log_le_log (by linarith) (by push_cast; linarith)
  have hf0 : 0 ≤ 1 / Real.log (B : ℝ) := by
    have : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
    positivity
  have hAbel := abs_sum_mul_antitone_le (fun n => logPrimeAP j a n - logPrimeAP j a' n)
    (fun n => 1 / Real.log (n : ℝ)) hAB hS hf hf0
  have hsplit : ∑ n ∈ Ico A B, (logPrimeAP j a n - logPrimeAP j a' n) * (1 / Real.log (n : ℝ)) =
      classCount (Ico A B) j a - classCount (Ico A B) j a' := by
    rw [← sum_logPrimeAP_div_log, ← sum_logPrimeAP_div_log, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hAbel' : |classCount (Ico A B) j a - classCount (Ico A B) j a'| ≤
      4 * K * (1 / Real.log (A : ℝ)) := by
    rw [← hsplit]; exact hAbel
  -- `4K / log A ≤ 2900 r³`
  have hlogU : 46 ≤ Real.log (r ^ 4) := log_ge_46 hr4
  have hlogA : Real.log (r ^ 4) ≤ Real.log A := Real.log_le_log hU0 hA
  have hlogd : 4 * Real.log j ≤ 2 * Real.log (r ^ 4) := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : Real.log ((j : ℝ) ^ 2) ≤ Real.log (r ^ 4) := by
      apply Real.log_le_log (by positivity)
      have : (j : ℝ) ≤ r ^ 2 := by linarith
      nlinarith
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlA0 : 0 < Real.log A := by linarith
  have hr3 : 0 < r ^ 3 := by positivity
  have hfin : 4 * K * (1 / Real.log A) ≤ 2900 * r ^ 3 := by
    rw [hK]
    unfold cesE
    rw [mul_one_div, div_le_iff₀ hlA0]
    have : 4 * (23 * (32 * Real.log j + 708)) ≤ 2900 * Real.log A := by nlinarith
    nlinarith
  linarith

/-! ### Deleting the primes dividing `k`, and the reduced-class average -/

/-- The class sum with `(n,k) = 1` differs from the plain class count by a quantity in
`[0, τ(k)]` (only primes dividing `k` are deleted). -/
theorem classCount_sub_apSum_mem (s : Finset ℕ) (j a : ℕ) {k : ℕ} (hk : 0 < k) :
    0 ≤ classCount s j a - apSum s primeInd j a k ∧
      classCount s j a - apSum s primeInd j a k ≤ tau k := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s.filter (fun n => n ≡ a [MOD j]))
    (fun n => n.Coprime k) primeInd
  rw [Finset.filter_filter] at hsplit
  have hD : classCount s j a - apSum s primeInd j a k =
      ∑ n ∈ (s.filter (fun n => n ≡ a [MOD j])).filter (fun n => ¬ n.Coprime k), primeInd n := by
    unfold classCount apSum; linarith
  rw [hD]
  set t := (s.filter (fun n => n ≡ a [MOD j])).filter (fun n => ¬ n.Coprime k)
  have hnn : ∀ n, 0 ≤ primeInd n := fun n => by unfold primeInd; split_ifs <;> norm_num
  refine ⟨sum_nonneg fun n _ => hnn n, ?_⟩
  have h1 : ∑ n ∈ t, primeInd n = ((t.filter Nat.Prime).card : ℝ) := by
    unfold primeInd
    rw [← Finset.sum_filter]
    simp
  have h2 : t.filter Nat.Prime ⊆ k.divisors := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hnk : ¬ n.Coprime k := (Finset.mem_filter.1 hn.1).2
    have hdvd : n ∣ k := by
      by_contra hc
      exact hnk ((Nat.Prime.coprime_iff_not_dvd hn.2).2 hc)
    exact Nat.mem_divisors.2 ⟨hdvd, hk.ne'⟩
  rw [h1]
  unfold tau
  exact_mod_cast Finset.card_le_card h2

/-- `apDisc` is the average over reduced classes `a'` of `apSum(h) - apSum(a')`; hence it is
bounded by any uniform bound on these differences. -/
theorem abs_apDisc_le_of_pairs (s : Finset ℕ) (α : ℕ → ℝ) {j h k : ℕ} (hj : 0 < j) {M : ℝ}
    (hM : ∀ a' ∈ reduced j, |apSum s α j h k - apSum s α j a' k| ≤ M) :
    |apDisc s α j h k| ≤ M := by
  have hφ : (0 : ℝ) < Nat.totient j := by exact_mod_cast Nat.totient_pos.2 hj
  have hsum : ∑ a' ∈ reduced j, (apSum s α j h k - apSum s α j a' k) =
      (Nat.totient j : ℝ) * apDisc s α j h k := by
    rw [Finset.sum_sub_distrib, sum_reduced_apSum s α hj k, Finset.sum_const, card_reduced,
      nsmul_eq_mul]
    unfold apDisc
    field_simp
  have hle : |∑ a' ∈ reduced j, (apSum s α j h k - apSum s α j a' k)| ≤
      (Nat.totient j : ℝ) * M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hM) ?_
    rw [Finset.sum_const, card_reduced, nsmul_eq_mul]
  rw [hsum, abs_mul, abs_of_pos hφ] at hle
  exact le_of_mul_le_mul_left hle hφ

/-- The interval estimate with `U = r⁴` and `2j ≤ √U`. -/
theorem abs_apDisc_primes_le_of_small (hZ : DirichletZeroTheorem) {r : ℝ} (hr : 4 ≤ r)
    (hr4 : 4 * (10 : ℝ) ^ (20 : ℕ) ≤ r ^ 4) {A B : ℕ} (hA : r ^ 4 ≤ A)
    (hB : (B : ℝ) ≤ 2 * r ^ 4 + 1) {j h k : ℕ} (hj : 1 ≤ j) (hjr : 2 * (j : ℝ) ≤ r ^ 2)
    (hh : h.Coprime j) (hk : 0 < k) :
    |apDisc (Ico A B) primeInd j h k| ≤ 2900 * r ^ 3 + tau k := by
  refine abs_apDisc_le_of_pairs _ _ (by omega) fun a' ha' => ?_
  have ha'c : a'.Coprime j := (Finset.mem_filter.1 ha').2
  have hc := abs_classCount_sub_le hZ hr hr4 hA hB hj hjr hh ha'c
  have e1 := classCount_sub_apSum_mem (Ico A B) j h hk
  have e2 := classCount_sub_apSum_mem (Ico A B) j a' hk
  rw [abs_le] at hc ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hc.1, hc.2]

/-! ### Main statements -/

/-- **The §3.1 interval estimate for actual primes (from the zero theorem).** For
`U ≥ 4·10^20`, an interval `[A, B) ⊂ [U, 2U]`, `1 ≤ j ≤ √U`, `(h, j) = 1` and `k ≥ 1`:
`|∑_{p ∈ [A,B), p ≡ h (j), (p,k)=1} 1 - φ(j)⁻¹ ∑_{p ∈ [A,B), (p,kj)=1} 1| ≤ 2900 U^{3/4} + τ(k)`.
(The paper's `8√(2U) log(2U) + 2τ(k)` is replaced by this weaker bound; see the module note.) -/
theorem abs_apDisc_primes_le (hZ : DirichletZeroTheorem) {U : ℝ}
    (hU : 4 * (10 : ℝ) ^ (20 : ℕ) ≤ U) {A B : ℕ} (hA : U ≤ A) (hB : (B : ℝ) ≤ 2 * U + 1)
    {j h k : ℕ} (hj : 0 < j) (hjU : (j : ℝ) ≤ Real.sqrt U) (hh : h.Coprime j) (hk : 0 < k) :
    |apDisc (Ico A B) primeInd j h k| ≤ 2900 * U ^ (3 / 4 : ℝ) + tau k := by
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  set r := U ^ (1 / 4 : ℝ) with hrdef
  have hr0 : 0 ≤ r := Real.rpow_nonneg hU0 _
  have hr4 : r ^ 4 = U := by
    rw [hrdef, ← Real.rpow_mul_natCast hU0]; norm_num
  have hr3 : r ^ 3 = U ^ (3 / 4 : ℝ) := by
    rw [hrdef, ← Real.rpow_mul_natCast hU0]; norm_num
  have hr2 : r ^ 2 = Real.sqrt U := by
    rw [hrdef, ← Real.rpow_mul_natCast hU0, Real.sqrt_eq_rpow]; norm_num
  have hr : 4 ≤ r := by
    by_contra hc
    push Not at hc
    have := pow_lt_pow_left₀ hc hr0 (n := 4) (by norm_num)
    rw [hr4] at this
    norm_num at this
    linarith
  rw [← hr4] at hU hA hB
  rw [← hr3]
  have hτ := one_le_tau hk
  by_cases hsmall : 2 * (j : ℝ) ≤ r ^ 2
  · exact abs_apDisc_primes_le_of_small hZ hr hU hA hB hj hsmall hh hk
  · push Not at hsmall
    have hU1 : 1 ≤ r ^ 4 := by nlinarith
    have hcount := abs_apDisc_le_count (α := primeInd) abs_primeInd_le hU1 hA hB (h := h)
      (k := k) hj
    have hrpos : 0 < r := by linarith
    have hsj : 2 * r / 3 ≤ Real.sqrt j := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    have hsjpos : 0 < Real.sqrt j := lt_of_lt_of_le (by positivity) hsj
    have h1 : 4 * r ^ 4 / Real.sqrt j ≤ 6 * r ^ 3 := by
      rw [div_le_iff₀ hsjpos]
      have : 6 * r ^ 3 * (2 * r / 3) = 4 * r ^ 4 := by ring
      nlinarith [pow_pos hrpos 3]
    have : 0 ≤ r ^ 3 := by positivity
    linarith

/-- (`dist-aux`) for the actual prime sequence on `[A, B) ⊂ [U, 2U]`, at exponent `b`, for all
moduli, under the paper's dividing-point hypothesis `(log x)^{2b+8} ≤ √U` and `U ≤ x`. This is
the role played by Bordignon–Starichkova, Lemma 3 in §3.1. -/
def PrimeAuxStatement : Prop :=
  ∀ (b x U : ℝ) (A B : ℕ), 0 ≤ b → 4 * (10 : ℝ) ^ (20 : ℕ) ≤ U → U ≤ x → U ≤ A →
    (B : ℝ) ≤ 2 * U + 1 → Real.log x ^ (2 * b + 8) ≤ Real.sqrt U →
      AuxBound (Finset.Ico A B) primeInd U x b (fun _ => True)

/-- **WP-1 main theorem.** The zero theorem implies (`dist-aux`) for the actual primes
(§3.1, "a short sequence of actual primes"), with no further premise. -/
theorem primeAux_of_zeroTheorem (hZ : DirichletZeroTheorem) : PrimeAuxStatement := by
  intro b x U A B hb hU hUx hA hB hdiv j h k hj hk hh _
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  set r := U ^ (1 / 4 : ℝ) with hrdef
  have hr0 : 0 ≤ r := Real.rpow_nonneg hU0.le _
  have hr4 : r ^ 4 = U := by
    rw [hrdef, ← Real.rpow_mul_natCast hU0.le]; norm_num
  have hr3 : r ^ 3 = U ^ (3 / 4 : ℝ) := by
    rw [hrdef, ← Real.rpow_mul_natCast hU0.le]; norm_num
  have hr2 : r ^ 2 = Real.sqrt U := by
    rw [hrdef, ← Real.rpow_mul_natCast hU0.le, Real.sqrt_eq_rpow]; norm_num
  have hr1 : 1 ≤ r := by
    by_contra hc
    push Not at hc
    have := pow_lt_pow_left₀ hc hr0 (n := 4) (by norm_num)
    rw [hr4] at this
    norm_num at this
    linarith
  -- `L = log x ≥ 46`
  set L := Real.log x with hLdef
  have hL46 : 46 ≤ L := le_trans (log_ge_46 hU) (Real.log_le_log hU0 hUx)
  have hL0 : 0 < L := by linarith
  set P := L ^ b with hPdef
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 b
  -- `P L⁴ ≤ r`
  have hPL : P * L ^ 4 ≤ r := by
    have h1 : L ^ (2 * b + 8) = (L ^ (b + 4)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hL0.le]; ring_nf
    have h2 : L ^ (b + 4) = P * L ^ 4 := by
      rw [Real.rpow_add hL0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2, ← hr2] at hdiv
    exact le_of_pow_le_pow_left₀ (by norm_num) hr0 hdiv
  -- the target `U τ(k) L^{-b} = r⁴ τ / P`
  have hτ := one_le_tau hk
  have htarget : U * tau k * L ^ (-b) = r ^ 4 * tau k / P := by
    rw [Real.rpow_neg hL0.le, ← hr4, ← hPdef]; ring
  rw [htarget]
  -- it suffices to have `|apDisc| ≤ 2900 r³ + τ`
  have hsuff : 2900 * r ^ 3 + tau k ≤ r ^ 4 * tau k / P := by
    rw [le_div_iff₀ hP0]
    have hL4 : (46 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL46 4
    have hr3pos : 1 ≤ r ^ 3 := one_le_pow₀ hr1
    have key : r ^ 3 * (P * L ^ 4) ≤ r ^ 3 * r := mul_le_mul_of_nonneg_left hPL (by positivity)
    have hP1 : (2900 * r ^ 3 + tau k) * P ≤ tau k * r ^ 3 * P * L ^ 4 := by
      have : 2900 * r ^ 3 + tau k ≤ tau k * r ^ 3 * L ^ 4 := by
        have a1 : tau k * r ^ 3 * 46 ^ 4 ≤ tau k * r ^ 3 * L ^ 4 :=
          mul_le_mul_of_nonneg_left hL4 (by positivity)
        have a2 : r ^ 3 ≤ tau k * r ^ 3 := by nlinarith
        have a3 : tau k ≤ tau k * r ^ 3 := by nlinarith
        norm_num at a1
        linarith
      nlinarith
    nlinarith
  refine le_trans ?_ hsuff
  by_cases hjU : (j : ℝ) ≤ Real.sqrt U
  · have := abs_apDisc_primes_le hZ hU hA hB hj hjU hh hk
    rwa [← hr3] at this
  · push Not at hjU
    have hU1 : 1 ≤ U := by linarith
    have hcount := abs_apDisc_le_count (α := primeInd) abs_primeInd_le hU1 hA hB (h := h)
      (k := k) hj
    have hrpos : 0 < r := by linarith
    have hsj : r ≤ Real.sqrt j := by
      rw [Real.le_sqrt hr0 (by positivity), hr2]; exact hjU.le
    have hsjpos : 0 < Real.sqrt j := lt_of_lt_of_le hrpos hsj
    have h1 : 4 * U / Real.sqrt j ≤ 4 * r ^ 3 := by
      rw [div_le_iff₀ hsjpos, ← hr4]
      have : 4 * r ^ 3 * r = 4 * r ^ 4 := by ring
      nlinarith [pow_pos hrpos 3]
    have : 0 ≤ r ^ 3 := by positivity
    linarith

end GoldbachBelowTwo.Distribution
