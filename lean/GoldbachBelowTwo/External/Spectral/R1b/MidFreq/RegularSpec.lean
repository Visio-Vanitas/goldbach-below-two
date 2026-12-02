import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.Separation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, step 4: Regular spectrum bound (real Maaß + holomorphic + continuous Eisenstein)

Given `D : SpectralData z` (`0 < z`), `hBessel : BesselTransformBounds`, `hEis : EisLocalL2`,
a Kuznetsov test function `φ` with `EulerBound φ a b V`, dyadic index blocks
`Ms ⊆ (P, 2P]` and `Ns ⊆ (L, 2L]` (`P, L ≥ 1/2`), a Hecke multiplier `M ≥ 1` with
`(M, z) = 1` and `(M, n) = 1` for all `n ∈ Ns`, and coefficients `α, β : ℕ → ℂ`,
this module bounds the regular spectral contributions (real Maaß `t_j ∈ ℝ`, holomorphic even
weights `k ≥ 2`, and continuous Eisenstein `s ∈ ℝ`) arising from summing `kuznetsov_same` or
`kuznetsov_opp` over `(m, n) ∈ Ms × Ns` with Fricke phase `e(∓ M n / z)`.

The total bound over all three regular components is
`10^6 * Real.log (b / a) * V * (1 + b)^2 * (1 + max |log a| |log b| + log (3 + b)) *`
`  (4 * 10^8) * tauR M * M^(7/64) * √((1 + P/z) * (1 + L/z)) * √(∑ ‖α‖^2) * √(∑ ‖β‖^2)`.
-/

open Complex MeasureTheory Finset Filter
open scoped Topology

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-! ### Elementary Cauchy–Schwarz, phase, and geometric-series helpers -/

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem quad_disc_le {A B C : ℝ} (hA : 0 ≤ A)
    (hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C) :
    B ≤ Real.sqrt A * Real.sqrt C := by
  have hC : 0 ≤ C := by simpa using hq 0
  rw [← Real.sqrt_mul hA]
  by_cases hA0 : A = 0
  · subst hA0
    rw [zero_mul, Real.sqrt_zero]
    by_contra hB
    push Not at hB
    have h := hq ((C + 1) / (2 * B))
    have h2B : 2 * B ≠ 0 := by linarith
    have hsimp : 0 * ((C + 1) / (2 * B)) ^ 2 - 2 * B * ((C + 1) / (2 * B)) + C = -1 := by
      field_simp; ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h := hq (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp; ring
    rw [hsimp] at h
    have hB2 : B ^ 2 ≤ A * C := by
      have h1 : B ^ 2 / A ≤ C := by linarith
      exact (div_le_iff₀ hApos).1 h1 |> (by simpa [mul_comm] using ·)
    exact Real.le_sqrt_of_sq_le hB2

theorem cs_finset_sum {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    ∑ i ∈ s, u i * v i ≤ Real.sqrt (∑ i ∈ s, u i ^ 2) * Real.sqrt (∑ i ∈ s, v i ^ 2) := by
  refine quad_disc_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun t => ?_
  have h : 0 ≤ ∑ i ∈ s, (t * u i - v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, (t * u i - v i) ^ 2 =
      (∑ i ∈ s, u i ^ 2) * t ^ 2 - 2 * (∑ i ∈ s, u i * v i) * t + ∑ i ∈ s, v i ^ 2 := by
    have hpt : ∀ i ∈ s, (t * u i - v i) ^ 2 =
        t ^ 2 * u i ^ 2 - (2 * t) * (u i * v i) + v i ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  linarith

theorem cs_weighted_finset_sum {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * u i * v i ≤
      Real.sqrt (∑ i ∈ s, w i * u i ^ 2) * Real.sqrt (∑ i ∈ s, w i * v i ^ 2) := by
  have h1 : ∑ i ∈ s, w i * u i * v i = ∑ i ∈ s, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    calc w i * u i * v i = (Real.sqrt (w i) * Real.sqrt (w i)) * u i * v i := by rw [hsq]
      _ = (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i) := by ring
  have h2 : ∑ i ∈ s, (Real.sqrt (w i) * u i) ^ 2 = ∑ i ∈ s, w i * u i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have h3 : ∑ i ∈ s, (Real.sqrt (w i) * v i) ^ 2 = ∑ i ∈ s, w i * v i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h1, ← h2, ← h3]
  exact cs_finset_sum s _ _

theorem cs_setIntegral {S : Set ℝ} {f g : ℝ → ℝ}
    (hf2 : IntegrableOn (fun s => f s ^ 2) S)
    (hg2 : IntegrableOn (fun s => g s ^ 2) S)
    (hfg : IntegrableOn (fun s => f s * g s) S) :
    ∫ s in S, f s * g s ≤
      Real.sqrt (∫ s in S, f s ^ 2) * Real.sqrt (∫ s in S, g s ^ 2) := by
  refine quad_disc_le (integral_nonneg fun _ => sq_nonneg _) fun t => ?_
  have hnn : 0 ≤ ∫ s in S, (t * f s - g s) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hpt : (fun s => (t * f s - g s) ^ 2) =
      fun s => (t ^ 2 * f s ^ 2 - (2 * t) * (f s * g s)) + g s ^ 2 := by
    funext s; ring
  have hsub : IntegrableOn (fun s => t ^ 2 * f s ^ 2 - (2 * t) * (f s * g s)) S :=
    (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
  rw [hpt, integral_add hsub hg2, integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
    integral_const_mul, integral_const_mul] at hnn
  linarith

theorem sum_range_inv_four_pow_le (N : ℕ) :
    ∑ q ∈ range N, ((1 / 4 : ℝ) ^ q) ≤ 4 / 3 := by
  have hgeom : ∑ q ∈ range N, ((1 / 4 : ℝ) ^ q) = ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) :=
    geom_sum_eq (x := (1 / 4 : ℝ)) (by norm_num) N
  rw [hgeom]
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
  have hrew : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by ring
  rw [hrew]; linarith

theorem sum_range_succ_mul_inv_four_pow_le (N : ℕ) :
    ∑ q ∈ range N, ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) ≤ 16 / 9 := by
  have htele : ∀ n : ℕ,
      ∑ q ∈ range n, ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q - (q + 2 : ℝ) * (1 / 4 : ℝ) ^ (q + 1)) =
        1 - (n + 1 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hsplit : ∑ q ∈ range N, ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) =
      (4 / 3 : ℝ) *
        ((∑ q ∈ range N, ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q - (q + 2 : ℝ) * (1 / 4 : ℝ) ^ (q + 1))) +
          (1 / 4 : ℝ) * ∑ q ∈ range N, (1 / 4 : ℝ) ^ q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pow_succ]; ring
  rw [hsplit, htele N]
  have h1 : (0 : ℝ) ≤ (N + 1 : ℝ) * (1 / 4 : ℝ) ^ N := by positivity
  have h2 := sum_range_inv_four_pow_le N
  linarith

theorem log_two_add_pow_mul_le {H : ℝ} (hH : 1 ≤ H) (q : ℕ) :
    Real.log (2 + 2 ^ (q + 1) * H) ≤ Real.log (2 + H) + (q + 1 : ℝ) * Real.log 2 := by
  have hpow : (1 : ℝ) ≤ 2 ^ (q + 1) := one_le_pow₀ (by norm_num)
  have hle : 2 + 2 ^ (q + 1) * H ≤ 2 ^ (q + 1) * (2 + H) := by nlinarith
  calc Real.log (2 + 2 ^ (q + 1) * H)
      ≤ Real.log (2 ^ (q + 1) * (2 + H)) := Real.log_le_log (by positivity) hle
    _ = Real.log ((2 : ℝ) ^ (q + 1)) + Real.log (2 + H) :=
        Real.log_mul (by positivity) (by positivity)
    _ = Real.log (2 + H) + (q + 1 : ℝ) * Real.log 2 := by
        rw [Real.log_pow]; push_cast; ring

theorem norm_cosh_pi_ofReal_ge_one (r : ℝ) : 1 ≤ ‖Complex.cosh ((Real.pi : ℂ) * (r : ℂ))‖ := by
  rw [show (Real.pi : ℂ) * (r : ℂ) = ((Real.pi * r : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _)]
  exact Real.one_le_cosh _

theorem tsum_norm_le_of_finset_le {f : ℕ → ℂ} {B : ℝ}
    (hfin : ∀ J : Finset ℕ, ∑ j ∈ J, ‖f j‖ ≤ B) :
    Summable f ∧ ‖∑' j, f j‖ ≤ B := by
  have hsn : Summable (fun j => ‖f j‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) (fun N => hfin (range N))
  have hsum : Summable f := Summable.of_norm hsn
  have htsum_norm : ∑' j, ‖f j‖ ≤ B := by
    have ht := (hasSum_iff_tendsto_nat_of_nonneg (fun _ => norm_nonneg _) _).1 hsn.hasSum
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun N => hfin (range N))
  exact ⟨hsum, (norm_tsum_le_tsum_norm hsn).trans htsum_norm⟩

private theorem sqrt_ls_prod {T P L z A2 B2 : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hz : 0 ≤ z) (hA2 : 0 ≤ A2) :
    Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + P / z) * A2) *
      Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + L / z) * B2) =
    (4 * 10 ^ 8 : ℝ) * T ^ 2 * Real.sqrt ((1 + P / z) * (1 + L / z)) *
      Real.sqrt A2 * Real.sqrt B2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have h : (4 * 10 ^ 8 * T ^ 2 * (1 + P / z) * A2) * (4 * 10 ^ 8 * T ^ 2 * (1 + L / z) * B2) =
      ((4 * 10 ^ 8 * T ^ 2) ^ 2) * ((1 + P / z) * (1 + L / z)) * (A2 * B2) := by ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_mul hA2]; ring

private theorem shell_pow_alg (H : ℝ) (q : ℕ) :
    (10 / ((2 : ℝ) ^ q) ^ 4) * (2 ^ (q + 1) * H) ^ 2 = 40 * H ^ 2 * (1 / 4 : ℝ) ^ q := by
  have h2q : (2 : ℝ) ^ q ≠ 0 := by positivity
  have h4 : (1 / 4 : ℝ) ^ q = 1 / ((2 : ℝ) ^ q) ^ 2 := by
    rw [one_div, inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 q, pow_mul, one_div]
  rw [h4, mul_pow, pow_succ 2 q, mul_pow]
  field_simp; ring

theorem integrable_sum_of {ι E : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    {μ : Measure ℝ} (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem integral_sum_of {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    {μ : Measure ℝ} (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (mem_insert_self _ _))
      (integrable_sum_of s f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

theorem memLp_sum_of {ι : Type*} [DecidableEq ι] {μ : Measure ℝ}
    (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

/-! ### Extracted single-cusp column bounds from `regular_large_sieve` -/

/-- Positive integer block `Ms` cast to `Finset ℤ`. -/
def posIntBlock (Ms : Finset ℕ) : Finset ℤ := Ms.image (fun m : ℕ => (m : ℤ))

/-- Negative integer block `-Ns` cast to `Finset ℤ`. -/
def negIntBlock (Ns : Finset ℕ) : Finset ℤ := Ns.image (fun n : ℕ => -(n : ℤ))

/-- Signed integer block (`posIntBlock` if `same = true`, `negIntBlock` if `same = false`). -/
def sgnIntBlock (same : Bool) (Ns : Finset ℕ) : Finset ℤ :=
  if same then posIntBlock Ns else negIntBlock Ns

theorem mem_posIntBlock {Ms : Finset ℕ} {x : ℤ} :
    x ∈ posIntBlock Ms ↔ ∃ m ∈ Ms, (m : ℤ) = x := by
  simp [posIntBlock]

theorem mem_negIntBlock {Ns : Finset ℕ} {x : ℤ} :
    x ∈ negIntBlock Ns ↔ ∃ n ∈ Ns, -(n : ℤ) = x := by
  simp [negIntBlock]

theorem sgnIntBlock_props {Ns : Finset ℕ} {L : ℝ} (hL : 1 / 2 ≤ L)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L) (same : Bool) :
    (∀ x ∈ sgnIntBlock same Ns, L < |(x : ℝ)| ∧ |(x : ℝ)| ≤ 2 * L) ∧
    ((∀ x ∈ sgnIntBlock same Ns, 0 < x) ∨ (∀ x ∈ sgnIntBlock same Ns, x < 0)) := by
  cases same
  · simp only [sgnIntBlock, Bool.false_eq_true, ↓reduceIte, mem_negIntBlock]
    refine ⟨?_, Or.inr ?_⟩
    · rintro x ⟨n, hn, rfl⟩
      have h := hNs n hn
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
      exact h
    · rintro x ⟨n, hn, rfl⟩
      have h : (0 : ℝ) < (n : ℝ) := by linarith [(hNs n hn).1]
      have hn0 : 0 < n := by exact_mod_cast h
      omega
  · simp only [sgnIntBlock, ↓reduceIte, mem_posIntBlock]
    refine ⟨?_, Or.inl ?_⟩
    · rintro x ⟨n, hn, rfl⟩
      have h := hNs n hn
      simp only [Int.cast_natCast, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
      exact h
    · rintro x ⟨n, hn, rfl⟩
      have h : (0 : ℝ) < (n : ℝ) := by linarith [(hNs n hn).1]
      have hn0 : 0 < n := by exact_mod_cast h
      omega

theorem sum_sgnIntBlock_eq {α : Type*} [AddCommMonoid α] (same : Bool) (Ns : Finset ℕ)
    (f : ℤ → α) :
    ∑ x ∈ sgnIntBlock same Ns, f x =
      ∑ n ∈ Ns, f (if same then (n : ℤ) else -(n : ℤ)) := by
  cases same
  · simp only [sgnIntBlock, Bool.false_eq_true, ↓reduceIte, negIntBlock]
    exact Finset.sum_image fun _ _ _ _ h => by omega
  · simp only [sgnIntBlock, ↓reduceIte, posIntBlock]
    exact Finset.sum_image fun _ _ _ _ h => by omega

/-- Nonnegativity of each of the three pieces in `regular_large_sieve`. -/
private theorem regular_large_sieve_parts {z : ℕ} (D : SpectralData z) (hEis : EisLocalL2)
    (𝔠 : Cusp) {T M : ℝ} (bs : Finset ℤ) (b : ℤ → ℂ) (J : Finset ℕ)
    (hT : 1 ≤ T) (hM : 1 / 2 ≤ M)
    (hbs : ∀ m ∈ bs, M < |(m : ℝ)| ∧ |(m : ℝ)| ≤ 2 * M)
    (hsign : (∀ m ∈ bs, 0 < m) ∨ (∀ m ∈ bs, m < 0))
    (hJ : ∀ j ∈ J, (D.t j).im = 0 ∧ |(D.t j).re| ≤ T) :
    (∑ j ∈ J, 4 / ‖Complex.cosh (Real.pi * D.t j)‖ *
        ‖∑ m ∈ bs, b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j 𝔠 m‖ ^ 2
      ≤ 4 * 10 ^ 8 * T ^ 2 * (1 + M / z) * ∑ m ∈ bs, ‖b m‖ ^ 2) ∧
    (∑ k ∈ (Finset.range (⌊T⌋₊ + 2)).filter (fun k => 0 < k ∧ Even k),
        2 * Real.Gamma k * ∑ f : Fin (D.dimH k),
          ‖∑ m ∈ bs.filter (fun m => 0 < m),
            b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f 𝔠 m.natAbs‖ ^ 2
      ≤ 4 * 10 ^ 8 * T ^ 2 * (1 + M / z) * ∑ m ∈ bs, ‖b m‖ ^ 2) ∧
    (∑ d : Fin D.nE, ∫ s in (-T)..T, 4 / Real.pi *
        ‖∑ m ∈ bs, b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d 𝔠 m s‖ ^ 2
      ≤ 4 * 10 ^ 8 * T ^ 2 * (1 + M / z) * ∑ m ∈ bs, ‖b m‖ ^ 2) := by
  have hls := D.regular_large_sieve 𝔠 T M bs b J hT hM hbs hsign hJ
  have h1 : 0 ≤ ∑ j ∈ J, 4 / ‖Complex.cosh (Real.pi * D.t j)‖ *
      ‖∑ m ∈ bs, b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j 𝔠 m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ k ∈ (Finset.range (⌊T⌋₊ + 2)).filter (fun k => 0 < k ∧ Even k),
      2 * Real.Gamma k * ∑ f : Fin (D.dimH k),
        ‖∑ m ∈ bs.filter (fun m => 0 < m),
          b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f 𝔠 m.natAbs‖ ^ 2 := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_filter.1 hk).2.1
    have hG : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hkpos
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ ∑ d : Fin D.nE, ∫ s in (-T)..T, 4 / Real.pi *
      ‖∑ m ∈ bs, b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d 𝔠 m s‖ ^ 2 := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have _ := hEis
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Part 1: Real Maaß spectrum bound -/

/-- Exact factored form of the summed Maaß term at index `j` after Hecke extraction. -/
theorem maass_term_factor {z : ℕ} (D : SpectralData z) (same : Bool)
    (φ : ℝ → ℂ) (Ms Ns : Finset ℕ) (M : ℕ) (α β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, 0 < m) (hNs : ∀ n ∈ Ns, 0 < n)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n) (j : ℕ) :
    let tr := if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)
    let aInf : ℤ → ℂ := fun m => (starRingEnd ℂ) (α m.natAbs)
    let bOne : ℤ → ℂ := fun k => β k.natAbs * e (-(k : ℝ) / z)
    (∑ m ∈ Ms, ∑ n ∈ Ns,
      α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
        (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * D.t j) *
          (starRingEnd ℂ) (D.ρ j Cusp.inf m) *
          D.ρ j Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)))) =
    (tr / 4) * (4 / Complex.cosh (Real.pi * D.t j)) * D.lam j M *
      (starRingEnd ℂ) (∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m) *
      (∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k) := by
  intro tr aInf bOne
  have _ := hMs
  have hS1 : (starRingEnd ℂ) (∑ m ∈ posIntBlock Ms,
      aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m) =
      ∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρ j Cusp.inf m) := by
    rw [show posIntBlock Ms = sgnIntBlock true Ms from rfl, sum_sgnIntBlock_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [↓reduceIte, aInf, Int.natAbs_natCast, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]
  have hS2 : D.lam j M *
      (∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k) =
      ∑ n ∈ Ns, β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
        (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
        D.ρ j Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) := by
    rw [sum_sgnIntBlock_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos := hNs n hn
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte, bOne, Int.natAbs_neg, Int.natAbs_natCast,
        Int.cast_neg, Int.cast_natCast, neg_neg, Nat.cast_mul]
      have hhk := D.hecke_maass j M (-(n : ℤ)) hM_pos hMz (by simpa using hMNs n hn) (by omega)
      simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast,
        mul_neg, neg_neg] at hhk
      have hl : e ((M : ℝ) * (n : ℝ) / z) * (Real.sqrt ((M : ℝ) * (n : ℝ)) : ℂ) *
          D.ρ j Cusp.one (-((M : ℤ) * (n : ℤ))) =
          D.lam j M * (e ((n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * D.ρ j Cusp.one (-(n : ℤ))) := by
        simpa [neg_mul, neg_neg] using hhk
      calc D.lam j M * (β n * e ((n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * D.ρ j Cusp.one (-(n : ℤ)))
          = β n * (D.lam j M * (e ((n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * D.ρ j Cusp.one (-(n : ℤ)))) := by ring
        _ = β n * (e ((M : ℝ) * (n : ℝ) / z) * (Real.sqrt ((M : ℝ) * (n : ℝ)) : ℂ) *
            D.ρ j Cusp.one (-((M : ℤ) * (n : ℤ)))) := by rw [hl]
        _ = _ := by ring
    · simp only [↓reduceIte, bOne, Int.natAbs_natCast, Int.cast_natCast, Nat.cast_mul]
      have hhk := D.hecke_maass j M (n : ℤ) hM_pos hMz (by simpa using hMNs n hn) (by omega)
      simp only [Int.cast_natCast, Int.natAbs_natCast] at hhk
      calc D.lam j M * (β n * e (-(n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * D.ρ j Cusp.one (n : ℤ))
          = β n * (D.lam j M * (e (-(n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * D.ρ j Cusp.one (n : ℤ))) := by ring
        _ = β n * (e (-((M : ℝ) * (n : ℝ)) / z) * (Real.sqrt ((M : ℝ) * (n : ℝ)) : ℂ) *
            D.ρ j Cusp.one ((M : ℤ) * (n : ℤ))) := by rw [← hhk]
        _ = _ := by ring
  rw [hS1, show (tr / 4) * (4 / Complex.cosh (Real.pi * D.t j)) * D.lam j M *
      (∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρ j Cusp.inf m)) *
      (∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k) =
      (tr / Complex.cosh (Real.pi * D.t j)) *
      ((∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρ j Cusp.inf m)) *
      (D.lam j M * ∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k)) by ring,
    hS2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsqrt : (Real.sqrt ((m : ℝ) * ((M * n : ℕ) : ℝ)) : ℂ) =
      (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
  rw [hsqrt]; ring

/-- Bound on the regular (real `t_j`) Maaß spectrum sum over any finite index set `J`. -/
theorem maass_regular_bound {z : ℕ} (D : SpectralData z) (hBessel : BesselTransformBounds)
    (hEis : EisLocalL2) (same : Bool) {φ : ℝ → ℂ} {a b V P L : ℝ}
    (hE : EulerBound φ a b V) (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L)
    (Ms Ns : Finset ℕ) (M : ℕ) (α β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n) :
    let H := 1 + b
    let E := 1 + max |Real.log a| |Real.log b|
    let term : ℕ → ℂ := fun j =>
      if (D.t j).im = 0 then
        let tr := if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)
        ∑ m ∈ Ms, ∑ n ∈ Ns,
          α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
            (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * D.t j) *
              (starRingEnd ℂ) (D.ρ j Cusp.inf m) *
              D.ρ j Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)))
      else 0
    Summable term ∧
    ‖∑' j, term j‖ ≤
      260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) *
        (4 * 10 ^ 8) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (∑ m ∈ Ms, ‖α m‖ ^ 2) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
  intro H E term
  have ha : 0 < a := hE.2.1
  have hab : a < b := hE.2.2.1
  have hV : 0 ≤ V := hE.2.2.2.1
  have hb : 0 < b := lt_trans ha hab
  have hH : 1 ≤ H := by simp only [H]; linarith
  have hlogba : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  have hE1 : 1 ≤ E := by
    simp only [E]
    linarith [le_trans (abs_nonneg (Real.log a)) (le_max_left |Real.log a| |Real.log b|)]
  have hlog2H : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMs_pos : ∀ m ∈ Ms, 0 < m := fun m hm => by
    have : (0 : ℝ) < (m : ℝ) := by linarith [(hMs m hm).1]
    exact_mod_cast this
  have hNs_pos : ∀ n ∈ Ns, 0 < n := fun n hn => by
    have : (0 : ℝ) < (n : ℝ) := by linarith [(hNs n hn).1]
    exact_mod_cast this
  let aInf : ℤ → ℂ := fun m => (starRingEnd ℂ) (α m.natAbs)
  let bOne : ℤ → ℂ := fun k => β k.natAbs * e (-(k : ℝ) / z)
  have hA2 : ∑ m ∈ posIntBlock Ms, ‖aInf m‖ ^ 2 = ∑ m ∈ Ms, ‖α m‖ ^ 2 := by
    rw [show posIntBlock Ms = sgnIntBlock true Ms from rfl, sum_sgnIntBlock_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [aInf]
  have hB2 : ∑ k ∈ sgnIntBlock same Ns, ‖bOne k‖ ^ 2 = ∑ n ∈ Ns, ‖β n‖ ^ 2 := by
    rw [sum_sgnIntBlock_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    cases same <;> simp [bOne, norm_e]
  have hMblk := sgnIntBlock_props hP hMs true
  have hNblk := sgnIntBlock_props hL hNs same
  set A2 := ∑ m ∈ Ms, ‖α m‖ ^ 2
  set B2 := ∑ n ∈ Ns, ‖β n‖ ^ 2
  set ΛM := tauR M * (M : ℝ) ^ (7 / 64 : ℝ)
  set S_ls := (4 * 10 ^ 8 : ℝ) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
    Real.sqrt A2 * Real.sqrt B2
  have hΛM_nn : 0 ≤ ΛM := by unfold ΛM tauR; positivity
  have hSls_nn : 0 ≤ S_ls := by unfold S_ls; positivity
  -- Helper: bound `∑ j ∈ Js, ‖term j‖` for a finite shell `Js` with `t_j ∈ ℝ`, `|t_j| ≤ T`,
  -- and uniform transform bound `‖tr_j‖ / 4 ≤ W`.
  have hshell : ∀ (Js : Finset ℕ) (T W : ℝ), 1 ≤ T → 0 ≤ W →
      (∀ j ∈ Js, (D.t j).im = 0 ∧ |(D.t j).re| ≤ T) →
      (∀ j ∈ Js, ‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4 ≤ W) →
      ∑ j ∈ Js, ‖term j‖ ≤ W * T ^ 2 * S_ls := by
    intro Js T W hT hW hJs htrW
    have hpt : ∀ j ∈ Js, ‖term j‖ ≤ W * ΛM *
        ((4 / ‖Complex.cosh (Real.pi * D.t j)‖) *
          ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
          ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖) := by
      intro j hj
      have him : (D.t j).im = 0 := (hJs j hj).1
      dsimp only [term]
      rw [ite_eq_left_iff.2 (fun h => absurd him h)]
      rw [maass_term_factor D same φ Ms Ns M α β hMs_pos hNs_pos hM_pos hMz hMNs j]
      simp only [norm_mul, norm_div, Complex.norm_ofNat, starRingEnd_apply, norm_star]
      have h1 : ‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4 ≤ W := htrW j hj
      have h2 : ‖D.lam j M‖ ≤ ΛM := D.kimSarnak_hecke j M hM_pos hMz
      have hfac_nn : 0 ≤ (4 / ‖Complex.cosh (Real.pi * D.t j)‖) *
          ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
          ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖ := by
        positivity
      calc (‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4) *
              (4 / ‖Complex.cosh (Real.pi * D.t j)‖) * ‖D.lam j M‖ *
              ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
              ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖
          = ((‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4) * ‖D.lam j M‖) *
              ((4 / ‖Complex.cosh (Real.pi * D.t j)‖) *
                ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
                ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖) := by
            ring
        _ ≤ (W * ΛM) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) hW) hfac_nn
    have hcs := cs_weighted_finset_sum Js
      (fun j => 4 / ‖Complex.cosh (Real.pi * D.t j)‖)
      (fun j => ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖)
      (fun j => ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖)
      (fun _ _ => by positivity)
    have hls_m := (regular_large_sieve_parts D hEis Cusp.inf (posIntBlock Ms) aInf Js
      hT hP hMblk.1 hMblk.2 hJs).1
    have hls_n := (regular_large_sieve_parts D hEis Cusp.one (sgnIntBlock same Ns) bOne Js
      hT hL hNblk.1 hNblk.2 hJs).1
    rw [hA2] at hls_m
    rw [hB2] at hls_n
    have hsqrt_prod := sqrt_ls_prod (T := T) (P := P) (L := L) (z := (z : ℝ)) (A2 := A2) (B2 := B2)
      (by linarith) (by linarith) (Nat.cast_nonneg z)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc ∑ j ∈ Js, ‖term j‖
        ≤ ∑ j ∈ Js, W * ΛM * ((4 / ‖Complex.cosh (Real.pi * D.t j)‖) *
            ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
            ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖) :=
          Finset.sum_le_sum hpt
      _ = W * ΛM * ∑ j ∈ Js, (4 / ‖Complex.cosh (Real.pi * D.t j)‖) *
            ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
            ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖ := by
          rw [Finset.mul_sum]
      _ ≤ W * ΛM * (Real.sqrt (∑ j ∈ Js, 4 / ‖Complex.cosh (Real.pi * D.t j)‖ *
            ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ ^ 2) *
          Real.sqrt (∑ j ∈ Js, 4 / ‖Complex.cosh (Real.pi * D.t j)‖ *
            ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hW hΛM_nn)
      _ ≤ W * ΛM * (Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + P / z) * A2) *
          Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + L / z) * B2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hW hΛM_nn)
          exact mul_le_mul (Real.sqrt_le_sqrt hls_m) (Real.sqrt_le_sqrt hls_n)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = W * T ^ 2 * S_ls := by rw [hsqrt_prod]; simp only [S_ls]; ring
  -- Now bound `∑ j ∈ J, ‖term j‖` for ANY finite `J : Finset ℕ` by dyadic shell decomposition!
  refine tsum_norm_le_of_finset_le fun J => ?_
  set Jreal := J.filter (fun j => (D.t j).im = 0)
  have hJ_eq : ∑ j ∈ J, ‖term j‖ = ∑ j ∈ Jreal, ‖term j‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (D.t j).im = 0
    · simp [h]
    · simp [term, h]
  rw [hJ_eq]
  -- Pick `N : ℕ` so that `∀ j ∈ Jreal, |(D.t j).re| ≤ 2^N * H`
  have hexN : ∃ N : ℕ, ∀ j ∈ Jreal, |(D.t j).re| ≤ 2 ^ N * H := by
    let Bmax : ℝ := ∑ j ∈ Jreal, |(D.t j).re|
    obtain ⟨N, hN⟩ := exists_nat_gt (Bmax / H)
    refine ⟨N, fun j hj => ?_⟩
    have h1 : |(D.t j).re| ≤ Bmax :=
      Finset.single_le_sum (f := fun j => |(D.t j).re|) (fun _ _ => abs_nonneg _) hj
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      have : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    have h3 : Bmax < (N : ℝ) * H := (div_lt_iff₀ (by linarith : 0 < H)).1 hN
    nlinarith
  obtain ⟨N, hN⟩ := hexN
  let Jbase := Jreal.filter (fun j => |(D.t j).re| ≤ H)
  let Jq : ℕ → Finset ℕ := fun q =>
    Jreal.filter (fun j => 2 ^ q * H < |(D.t j).re| ∧ |(D.t j).re| ≤ 2 ^ (q + 1) * H)
  have hpart : ∑ j ∈ Jreal, ‖term j‖ =
      ∑ j ∈ Jbase, ‖term j‖ + ∑ q ∈ range N, ∑ j ∈ Jq q, ‖term j‖ := by
    have hdisj_q : (range N : Set ℕ).PairwiseDisjoint Jq := by
      intro q₁ _ q₂ _ hne
      change Disjoint (Jq q₁) (Jq q₂)
      rw [Finset.disjoint_left]
      intro j h1 h2
      have ha1 := (mem_filter.1 h1).2
      have ha2 := (mem_filter.1 h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : q₁ + 1 ≤ q₂ := hlt
        have hp : (2 : ℝ) ^ (q₁ + 1) ≤ (2 : ℝ) ^ q₂ := pow_le_pow_right₀ (by norm_num) hle
        nlinarith
      · have hle : q₂ + 1 ≤ q₁ := hgt
        have hp : (2 : ℝ) ^ (q₂ + 1) ≤ (2 : ℝ) ^ q₁ := pow_le_pow_right₀ (by norm_num) hle
        nlinarith
    have hdisj_base : Disjoint Jbase ((range N).biUnion Jq) := by
      rw [Finset.disjoint_left]
      intro j hb hu
      rw [Finset.mem_biUnion] at hu
      obtain ⟨q, _, hq⟩ := hu
      have h1 : |(D.t j).re| ≤ H := (mem_filter.1 hb).2
      have h2 : 2 ^ q * H < |(D.t j).re| := (mem_filter.1 hq).2.1
      have hp : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      nlinarith
    have hunion : Jreal = Jbase ∪ (range N).biUnion Jq := by
      ext j
      simp only [mem_union, mem_biUnion, mem_range, Jbase, Jq, mem_filter]
      constructor
      · intro hj
        by_cases hle : |(D.t j).re| ≤ H
        · exact Or.inl ⟨hj, hle⟩
        · push Not at hle
          right
          have hbound : |(D.t j).re| ≤ 2 ^ N * H := hN j hj
          have hex : ∃ q < N, 2 ^ q * H < |(D.t j).re| ∧ |(D.t j).re| ≤ 2 ^ (q + 1) * H := by
            have hstep : ∀ k : ℕ, |(D.t j).re| ≤ 2 ^ k * H →
                ∃ q < k, 2 ^ q * H < |(D.t j).re| ∧ |(D.t j).re| ≤ 2 ^ (q + 1) * H := by
              intro k
              induction k with
              | zero => intro hk; simp at hk; linarith
              | succ k ih =>
                intro hk
                by_cases hlt : 2 ^ k * H < |(D.t j).re|
                · exact ⟨k, Nat.lt_succ_self k, hlt, hk⟩
                · push Not at hlt
                  obtain ⟨q, hq, hq1, hq2⟩ := ih hlt
                  exact ⟨q, Nat.lt_succ_of_lt hq, hq1, hq2⟩
            exact hstep N hbound
          obtain ⟨q, hqN, hq1, hq2⟩ := hex
          exact ⟨q, hqN, hj, hq1, hq2⟩
      · rintro (⟨hj, _⟩ | ⟨_, _, hj, _, _⟩) <;> exact hj
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj_base, Finset.sum_biUnion hdisj_q]
  -- Bound base shell `Jbase`
  have htr_real : ∀ j : ℕ, (D.t j).im = 0 →
      ‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4 ≤
        2000 * Real.log (b / a) * V * (E + Real.log (2 + |(D.t j).re|)) *
          (if (D.t j).re = 0 then 1 else min 1 (10 * H ^ 4 / |(D.t j).re| ^ 4)) := by
    intro j him
    have ht_eq : D.t j = ((D.t j).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [ht_eq]
    cases same
    · simpa [H, E] using hBessel.minus_reg_bound (r := (D.t j).re) hE
    · simpa [H, E] using hBessel.plus_reg_bound (r := (D.t j).re) hE
  have hbase_bd : ∑ j ∈ Jbase, ‖term j‖ ≤
      (2000 * Real.log (b / a) * V * (E + Real.log (2 + H))) * H ^ 2 * S_ls := by
    refine hshell Jbase H (2000 * Real.log (b / a) * V * (E + Real.log (2 + H))) hH (by positivity)
      (fun j hj => ⟨(mem_filter.1 (mem_filter.1 hj).1).2, (mem_filter.1 hj).2⟩) fun j hj => ?_
    have him : (D.t j).im = 0 := (mem_filter.1 (mem_filter.1 hj).1).2
    have hle : |(D.t j).re| ≤ H := (mem_filter.1 hj).2
    have h1 := htr_real j him
    have hfac1 : (if (D.t j).re = 0 then (1 : ℝ) else min 1 (10 * H ^ 4 / |(D.t j).re| ^ 4)) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hlog_le : Real.log (2 + |(D.t j).re|) ≤ Real.log (2 + H) :=
      Real.log_le_log (by positivity) (by linarith)
    calc ‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4
        ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + |(D.t j).re|)) *
            (if (D.t j).re = 0 then 1 else min 1 (10 * H ^ 4 / |(D.t j).re| ^ 4)) := h1
      _ ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + H)) * 1 := by
            have hE_nn : 0 ≤ E + Real.log (2 + |(D.t j).re|) := by
              have : 0 ≤ Real.log (2 + |(D.t j).re|) := Real.log_nonneg (by linarith [abs_nonneg (D.t j).re])
              linarith
            have hpref : 0 ≤ 2000 * Real.log (b / a) * V := by positivity
            have hif_nn : 0 ≤ (if (D.t j).re = 0 then (1 : ℝ) else min 1 (10 * H ^ 4 / |(D.t j).re| ^ 4)) := by
              split_ifs
              · norm_num
              · exact le_min zero_le_one (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hpref) hfac1 hif_nn (by positivity)
      _ = 2000 * Real.log (b / a) * V * (E + Real.log (2 + H)) := mul_one _
  -- Bound high shell `Jq q`
  have hq_bd : ∀ q ∈ range N, ∑ j ∈ Jq q, ‖term j‖ ≤
      80000 * Real.log (b / a) * V * H ^ 2 * S_ls *
        ((E + Real.log (2 + H)) * (1 / 4 : ℝ) ^ q + Real.log 2 * ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q)) := by
    intro q _
    set Tq := 2 ^ (q + 1) * H
    have hTq : 1 ≤ Tq := by
      have hp : (1 : ℝ) ≤ 2 ^ (q + 1) := one_le_pow₀ (by norm_num)
      nlinarith only [hp, hH]
    have hETq_nn : 0 ≤ E + Real.log (2 + Tq) := by
      have : 0 ≤ Real.log (2 + Tq) := Real.log_nonneg (by linarith)
      linarith
    set Wq := 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) * (10 / ((2 : ℝ) ^ q) ^ 4)
    have hsh := hshell (Jq q) Tq Wq hTq (by positivity)
      (fun j hj => ⟨(mem_filter.1 (mem_filter.1 hj).1).2, (mem_filter.1 hj).2.2⟩) (fun j hj => ?_)
    · have hlog := log_two_add_pow_mul_le hH q
      have hpow_alg : (10 / ((2 : ℝ) ^ q) ^ 4) * Tq ^ 2 = 40 * H ^ 2 * (1 / 4 : ℝ) ^ q :=
        shell_pow_alg H q
      have hW_eq : Wq * Tq ^ 2 * S_ls =
          80000 * Real.log (b / a) * V * H ^ 2 * S_ls * ((E + Real.log (2 + Tq)) * (1 / 4 : ℝ) ^ q) := by
        calc Wq * Tq ^ 2 * S_ls
            = 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) *
                ((10 / ((2 : ℝ) ^ q) ^ 4) * Tq ^ 2) * S_ls := by simp only [Wq]; ring
          _ = 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) *
                (40 * H ^ 2 * (1 / 4 : ℝ) ^ q) * S_ls := by rw [hpow_alg]
          _ = _ := by ring
      rw [hW_eq] at hsh
      refine hsh.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : E + Real.log (2 + Tq) ≤ (E + Real.log (2 + H)) + (q + 1 : ℝ) * Real.log 2 := by
        simp only [Tq]; linarith
      calc (E + Real.log (2 + Tq)) * (1 / 4 : ℝ) ^ q
          ≤ ((E + Real.log (2 + H)) + (q + 1 : ℝ) * Real.log 2) * (1 / 4 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (E + Real.log (2 + H)) * (1 / 4 : ℝ) ^ q + Real.log 2 * ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) := by
            ring
    · have him : (D.t j).im = 0 := (mem_filter.1 (mem_filter.1 hj).1).2
      have hlo : 2 ^ q * H < |(D.t j).re| := (mem_filter.1 hj).2.1
      have hhi : |(D.t j).re| ≤ Tq := (mem_filter.1 hj).2.2
      have hre_ne : (D.t j).re ≠ 0 := by
        intro h0
        have hpos : (0 : ℝ) < 2 ^ q * H := by positivity
        rw [h0, abs_zero] at hlo
        linarith
      have h1 := htr_real j him
      rw [ite_eq_right_iff.2 (fun h => absurd h hre_ne)] at h1
      have hlog_le : Real.log (2 + |(D.t j).re|) ≤ Real.log (2 + Tq) :=
        Real.log_le_log (by positivity) (by linarith)
      have hpow_le : 10 * H ^ 4 / |(D.t j).re| ^ 4 ≤ 10 / ((2 : ℝ) ^ q) ^ 4 := by
        have h4 : (2 ^ q * H) ^ 4 ≤ |(D.t j).re| ^ 4 :=
          pow_le_pow_left₀ (by positivity) hlo.le 4
        calc 10 * H ^ 4 / |(D.t j).re| ^ 4
            ≤ 10 * H ^ 4 / (2 ^ q * H) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h4
          _ = 10 / ((2 : ℝ) ^ q) ^ 4 := by rw [mul_pow]; field_simp
      have hmin : min 1 (10 * H ^ 4 / |(D.t j).re| ^ 4) ≤ 10 / ((2 : ℝ) ^ q) ^ 4 :=
        (min_le_right _ _).trans hpow_le
      have hE_nn : 0 ≤ E + Real.log (2 + |(D.t j).re|) := by
        have : 0 ≤ Real.log (2 + |(D.t j).re|) := Real.log_nonneg (by linarith [abs_nonneg (D.t j).re])
        linarith
      exact h1.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        hmin (le_min zero_le_one (by positivity)) (by positivity))
  -- Combine base + high shells
  rw [hpart]
  have hsum_q : ∑ q ∈ range N, ∑ j ∈ Jq q, ‖term j‖ ≤
      250000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by
    have h1 := Finset.sum_le_sum hq_bd
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hs1 := sum_range_inv_four_pow_le N
    have hs2 := sum_range_succ_mul_inv_four_pow_le N
    have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hcomb : (E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) +
        Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) ≤
        (25 / 8 : ℝ) * (E + Real.log (2 + H)) := by
      have ha' : (E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) ≤
          (E + Real.log (2 + H)) * (4 / 3) :=
        mul_le_mul_of_nonneg_left hs1 (by linarith)
      have hb' : Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) ≤ 1 * (16 / 9) :=
        mul_le_mul hlog2_lt hs2 (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
      linarith
    calc ∑ q ∈ range N, ∑ j ∈ Jq q, ‖term j‖
        ≤ 80000 * Real.log (b / a) * V * H ^ 2 * S_ls *
            ((E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) +
              Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q)) := h1
      _ ≤ 80000 * Real.log (b / a) * V * H ^ 2 * S_ls * ((25 / 8 : ℝ) * (E + Real.log (2 + H))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 250000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by ring
  have htot : ∑ j ∈ Jbase, ‖term j‖ + ∑ q ∈ range N, ∑ j ∈ Jq q, ‖term j‖ ≤
      260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by
    have hnn : 0 ≤ Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by positivity
    linarith
  refine htot.trans_eq ?_
  simp only [S_ls, ΛM, A2, B2]; ring

/-! ### Part 2: Holomorphic spectrum bound (same sign) -/

private theorem holo_term_factor {z : ℕ} (D : SpectralData z)
    (φ : ℝ → ℂ) (Ms Ns : Finset ℕ) (M : ℕ) (α β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, 0 < m) (hNs : ∀ n ∈ Ns, 0 < n)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n)
    (k : ℕ) :
    let aInf : ℤ → ℂ := fun m => (starRingEnd ℂ) (α m.natAbs)
    let bOne : ℤ → ℂ := fun n => β n.natAbs * e (-(n : ℝ) / z)
    (∑ m ∈ Ms, ∑ n ∈ Ns,
      α m * β n * e (-((M * n : ℕ) : ℝ) / z) *
        (∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) *
          (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) *
          (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one (M * n))) =
    (holoTransform φ k / 2) * (2 * (Real.Gamma k : ℂ)) *
      ∑ f : Fin (D.dimH k), D.lamH k f M *
        ((starRingEnd ℂ) (∑ m ∈ (posIntBlock Ms).filter (fun m => 0 < m),
          aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs)) *
        (∑ n ∈ (posIntBlock Ns).filter (fun n => 0 < n),
          bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs) := by
  intro aInf bOne
  have hfiltM : (posIntBlock Ms).filter (fun m => 0 < m) = posIntBlock Ms := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := mem_posIntBlock.1 hx
    exact_mod_cast hMs m hm
  have hfiltN : (posIntBlock Ns).filter (fun n => 0 < n) = posIntBlock Ns := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := mem_posIntBlock.1 hx
    exact_mod_cast hNs n hn
  rw [hfiltM, hfiltN]
  -- Swap `∑ f` to the outside on the LHS
  have hswap : (∑ m ∈ Ms, ∑ n ∈ Ns,
      α m * β n * e (-((M * n : ℕ) : ℝ) / z) *
        (∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) *
          (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) *
          (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one (M * n))) =
      (holoTransform φ k / 2) * (2 * (Real.Gamma k : ℂ)) *
        ∑ f : Fin (D.dimH k),
          (∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρH k f Cusp.inf m)) *
          (∑ n ∈ Ns, β n * e (-((M * n : ℕ) : ℝ) / z) * (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
            D.ρH k f Cusp.one (M * n)) := by
    rw [Finset.mul_sum]
    have hinner : ∀ m ∈ Ms, ∑ n ∈ Ns,
        α m * β n * e (-((M * n : ℕ) : ℝ) / z) *
          (∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) *
            (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) *
            (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one (M * n)) =
        ∑ f : Fin (D.dimH k), ∑ n ∈ Ns,
          (holoTransform φ k / 2) * (2 * (Real.Gamma k : ℂ)) *
            (α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρH k f Cusp.inf m)) *
            (β n * e (-((M * n : ℕ) : ℝ) / z) * (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
              D.ρH k f Cusp.one (M * n)) := by
      intro m _
      trans ∑ n ∈ Ns, ∑ f : Fin (D.dimH k),
          (holoTransform φ k / 2) * (2 * (Real.Gamma k : ℂ)) *
            (α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρH k f Cusp.inf m)) *
            (β n * e (-((M * n : ℕ) : ℝ) / z) * (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
              D.ρH k f Cusp.one (M * n))
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hsqrt : (Real.sqrt ((m : ℝ) * ((M * n : ℕ) : ℝ)) : ℂ) =
            (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
        rw [hsqrt]; ring
      · rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  have hS1 : (starRingEnd ℂ) (∑ m ∈ posIntBlock Ms,
      aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs) =
      ∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρH k f Cusp.inf m) := by
    rw [show posIntBlock Ms = sgnIntBlock true Ms from rfl, sum_sgnIntBlock_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [↓reduceIte, aInf, Int.natAbs_natCast, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]
  have hS2 : D.lamH k f M *
      (∑ n ∈ posIntBlock Ns, bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs) =
      ∑ n ∈ Ns, β n * e (-((M * n : ℕ) : ℝ) / z) * (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
        D.ρH k f Cusp.one (M * n) := by
    rw [show posIntBlock Ns = sgnIntBlock true Ns from rfl, sum_sgnIntBlock_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [↓reduceIte, bOne, Int.natAbs_natCast, Int.cast_natCast]
    have hhk := D.hecke_holo k f M n hM_pos (hNs n hn) hMz (hMNs n hn)
    simp only [Nat.cast_mul] at hhk ⊢
    calc D.lamH k f M * (β n * e (-(n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * D.ρH k f Cusp.one n)
        = β n * (D.lamH k f M * (e (-(n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * D.ρH k f Cusp.one n)) := by ring
      _ = β n * (e (-((M : ℝ) * (n : ℝ)) / z) * (Real.sqrt ((M : ℝ) * (n : ℝ)) : ℂ) *
          D.ρH k f Cusp.one (M * n)) := by rw [← hhk]
      _ = _ := by ring
  rw [hS1, ← hS2]; ring

/-- Bound on the holomorphic spectrum sum `∑' k, Hk_total k` (same sign). -/
theorem holo_regular_bound {z : ℕ} (D : SpectralData z) (hBessel : BesselTransformBounds)
    (hEis : EisLocalL2) {φ : ℝ → ℂ} {a b V P L : ℝ}
    (hE : EulerBound φ a b V) (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L)
    (Ms Ns : Finset ℕ) (M : ℕ) (α β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n) :
    let H := 1 + b
    let E := 1 + max |Real.log a| |Real.log b|
    let term : ℕ → ℂ := fun k =>
      if 0 < k ∧ Even k then
        ∑ m ∈ Ms, ∑ n ∈ Ns,
          α m * β n * e (-((M * n : ℕ) : ℝ) / z) *
            (∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) *
              (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) *
              (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one (M * n))
      else 0
    Summable term ∧
    ‖∑' k, term k‖ ≤
      260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) *
        (4 * 10 ^ 8) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (∑ m ∈ Ms, ‖α m‖ ^ 2) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
  intro H E term
  have ha : 0 < a := hE.2.1
  have hab : a < b := hE.2.2.1
  have hV : 0 ≤ V := hE.2.2.2.1
  have hb : 0 < b := lt_trans ha hab
  have hH : 1 ≤ H := by simp only [H]; linarith
  have hlogba : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  have hE1 : 1 ≤ E := by
    simp only [E]
    linarith [le_trans (abs_nonneg (Real.log a)) (le_max_left |Real.log a| |Real.log b|)]
  have hlog2H : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMs_pos : ∀ m ∈ Ms, 0 < m := fun m hm => by
    have : (0 : ℝ) < (m : ℝ) := by linarith [(hMs m hm).1]
    exact_mod_cast this
  have hNs_pos : ∀ n ∈ Ns, 0 < n := fun n hn => by
    have : (0 : ℝ) < (n : ℝ) := by linarith [(hNs n hn).1]
    exact_mod_cast this
  let aInf : ℤ → ℂ := fun m => (starRingEnd ℂ) (α m.natAbs)
  let bOne : ℤ → ℂ := fun k => β k.natAbs * e (-(k : ℝ) / z)
  have hA2 : ∑ m ∈ posIntBlock Ms, ‖aInf m‖ ^ 2 = ∑ m ∈ Ms, ‖α m‖ ^ 2 := by
    rw [show posIntBlock Ms = sgnIntBlock true Ms from rfl, sum_sgnIntBlock_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [aInf]
  have hB2 : ∑ k ∈ posIntBlock Ns, ‖bOne k‖ ^ 2 = ∑ n ∈ Ns, ‖β n‖ ^ 2 := by
    rw [show posIntBlock Ns = sgnIntBlock true Ns from rfl, sum_sgnIntBlock_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [bOne, norm_e]
  have hMblk := sgnIntBlock_props hP hMs true
  have hNblk := sgnIntBlock_props hL hNs true
  set A2 := ∑ m ∈ Ms, ‖α m‖ ^ 2
  set B2 := ∑ n ∈ Ns, ‖β n‖ ^ 2
  set ΛM := tauR M * (M : ℝ) ^ (7 / 64 : ℝ)
  have htau_le_ΛM : tauR M ≤ ΛM := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hrpow : (1 : ℝ) ≤ (M : ℝ) ^ (7 / 64 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have htau_nn : 0 ≤ tauR M := Nat.cast_nonneg _
    calc tauR M = tauR M * 1 := (mul_one _).symm
      _ ≤ tauR M * (M : ℝ) ^ (7 / 64 : ℝ) := mul_le_mul_of_nonneg_left hrpow htau_nn
  set S_ls := (4 * 10 ^ 8 : ℝ) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
    Real.sqrt A2 * Real.sqrt B2
  have hΛM_nn : 0 ≤ ΛM := by unfold ΛM tauR; positivity
  have hSls_nn : 0 ≤ S_ls := by unfold S_ls; positivity
  -- Shell helper for holomorphic weights `Ks ⊆ {k : 0 < k ∧ Even k ∧ (k : ℝ) - 1 ≤ T}`
  have hshell : ∀ (Ks : Finset ℕ) (T W : ℝ), 1 ≤ T → 0 ≤ W →
      (∀ k ∈ Ks, 0 < k ∧ Even k ∧ (k : ℝ) - 1 ≤ T) →
      (∀ k ∈ Ks, ‖holoTransform φ k‖ / 2 ≤ W) →
      ∑ k ∈ Ks, ‖term k‖ ≤ W * T ^ 2 * S_ls := by
    intro Ks T W hT hW hKs htrW
    -- For each `k ∈ Ks`, apply Cauchy–Schwarz in `f : Fin (D.dimH k)` then in `k ∈ Ks`
    let uH : ℕ → ℝ := fun k =>
      Real.sqrt (∑ f : Fin (D.dimH k),
        ‖∑ m ∈ (posIntBlock Ms).filter (fun m => 0 < m),
          aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs‖ ^ 2)
    let vH : ℕ → ℝ := fun k =>
      Real.sqrt (∑ f : Fin (D.dimH k),
        ‖∑ n ∈ (posIntBlock Ns).filter (fun n => 0 < n),
          bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs‖ ^ 2)
    have hpt : ∀ k ∈ Ks, ‖term k‖ ≤ W * ΛM * ((2 * Real.Gamma k) * uH k * vH k) := by
      intro k hk
      have hk_ev : 0 < k ∧ Even k := ⟨(hKs k hk).1, (hKs k hk).2.1⟩
      dsimp only [term]
      rw [ite_eq_left_iff.2 (fun h => absurd hk_ev h)]
      rw [holo_term_factor D φ Ms Ns M α β hMs_pos hNs_pos hM_pos hMz hMNs k]
      have hGpos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast hk_ev.1)
      rw [norm_mul, norm_mul, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hGpos]
      have hsum_f : ‖∑ f : Fin (D.dimH k), D.lamH k f M *
          ((starRingEnd ℂ) (∑ m ∈ (posIntBlock Ms).filter (fun m => 0 < m),
            aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs)) *
          (∑ n ∈ (posIntBlock Ns).filter (fun n => 0 < n),
            bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs)‖ ≤
          ΛM * (uH k * vH k) := by
        calc ‖∑ f : Fin (D.dimH k), _‖
            ≤ ∑ f : Fin (D.dimH k), ‖D.lamH k f M‖ *
                ‖∑ m ∈ (posIntBlock Ms).filter (fun m => 0 < m),
                  aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs‖ *
                ‖∑ n ∈ (posIntBlock Ns).filter (fun n => 0 < n),
                  bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
              simp only [norm_mul, starRingEnd_apply, norm_star, le_rfl]
          _ ≤ ∑ f : Fin (D.dimH k), ΛM *
                (‖∑ m ∈ (posIntBlock Ms).filter (fun m => 0 < m),
                  aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs‖ *
                ‖∑ n ∈ (posIntBlock Ns).filter (fun n => 0 < n),
                  bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs‖) := by
              refine Finset.sum_le_sum fun f _ => ?_
              have hdel : ‖D.lamH k f M‖ ≤ ΛM := (D.deligne_holo k f M hM_pos hMz).trans htau_le_ΛM
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hdel (by positivity)
          _ = ΛM * ∑ f : Fin (D.dimH k),
                ‖∑ m ∈ (posIntBlock Ms).filter (fun m => 0 < m),
                  aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs‖ *
                ‖∑ n ∈ (posIntBlock Ns).filter (fun n => 0 < n),
                  bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs‖ := by
              rw [Finset.mul_sum]
          _ ≤ ΛM * (uH k * vH k) :=
              mul_le_mul_of_nonneg_left (cs_finset_sum Finset.univ _ _) hΛM_nn
      calc (‖holoTransform φ k‖ / 2) * (2 * Real.Gamma (k : ℝ)) * ‖∑ f : Fin (D.dimH k), _‖
          ≤ W * (2 * Real.Gamma (k : ℝ)) * (ΛM * (uH k * vH k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (htrW k hk) (by positivity)) hsum_f
              (norm_nonneg _) (by positivity)
        _ = W * ΛM * ((2 * Real.Gamma (k : ℝ)) * uH k * vH k) := by ring
    have hcs := cs_weighted_finset_sum Ks (fun k => 2 * Real.Gamma (k : ℝ)) uH vH
      (fun k hk => by
        have : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast (hKs k hk).1)
        positivity)
    -- `Ks ⊆ (range (⌊T⌋₊ + 2)).filter (0 < k ∧ Even k)`
    have hsub : Ks ⊆ (Finset.range (⌊T⌋₊ + 2)).filter (fun k => 0 < k ∧ Even k) := by
      intro k hk
      refine mem_filter.2 ⟨mem_range.2 ?_, (hKs k hk).1, (hKs k hk).2.1⟩
      have hkle : (k : ℝ) ≤ T + 1 := by linarith [(hKs k hk).2.2]
      have hlt : (k : ℝ) < (⌊T⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one T]
      exact_mod_cast hlt
    have hls_m_full := (regular_large_sieve_parts D hEis Cusp.inf (posIntBlock Ms) aInf ∅
      hT hP hMblk.1 hMblk.2 (by simp)).2.1
    have hls_n_full := (regular_large_sieve_parts D hEis Cusp.one (posIntBlock Ns) bOne ∅
      hT hL hNblk.1 hNblk.2 (by simp)).2.1
    rw [hA2] at hls_m_full
    rw [hB2] at hls_n_full
    have huH_sq : ∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * uH k ^ 2 ≤
        4 * 10 ^ 8 * T ^ 2 * (1 + P / z) * A2 := by
      have heq : ∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * uH k ^ 2 =
          ∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * ∑ f : Fin (D.dimH k),
            ‖∑ m ∈ (posIntBlock Ms).filter (fun m => 0 < m),
              aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.inf m.natAbs‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
        have : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast (mem_filter.1 hk).2.1)
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hls_m_full
    have hvH_sq : ∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * vH k ^ 2 ≤
        4 * 10 ^ 8 * T ^ 2 * (1 + L / z) * B2 := by
      have heq : ∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * vH k ^ 2 =
          ∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * ∑ f : Fin (D.dimH k),
            ‖∑ n ∈ (posIntBlock Ns).filter (fun n => 0 < n),
              bOne n * (Real.sqrt (n.natAbs : ℝ) : ℂ) * D.ρH k f Cusp.one n.natAbs‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
        have : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast (mem_filter.1 hk).2.1)
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hls_n_full
    have hsqrt_prod := sqrt_ls_prod (T := T) (P := P) (L := L) (z := (z : ℝ)) (A2 := A2) (B2 := B2)
      (by linarith) (by linarith) (Nat.cast_nonneg z)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc ∑ k ∈ Ks, ‖term k‖
        ≤ ∑ k ∈ Ks, W * ΛM * ((2 * Real.Gamma (k : ℝ)) * uH k * vH k) := Finset.sum_le_sum hpt
      _ = W * ΛM * ∑ k ∈ Ks, (2 * Real.Gamma (k : ℝ)) * uH k * vH k := by rw [Finset.mul_sum]
      _ ≤ W * ΛM * (Real.sqrt (∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * uH k ^ 2) *
          Real.sqrt (∑ k ∈ Ks, 2 * Real.Gamma (k : ℝ) * vH k ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hW hΛM_nn)
      _ ≤ W * ΛM * (Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + P / z) * A2) *
          Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + L / z) * B2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt huH_sq)
            (Real.sqrt_le_sqrt hvH_sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg hW hΛM_nn)
      _ = W * T ^ 2 * S_ls := by rw [hsqrt_prod]; simp only [S_ls]; ring
  -- Dyadic shell decomposition over any finite `K : Finset ℕ`
  refine tsum_norm_le_of_finset_le fun K => ?_
  set Kev := K.filter (fun k => 0 < k ∧ Even k)
  have hK_eq : ∑ k ∈ K, ‖term k‖ = ∑ k ∈ Kev, ‖term k‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : 0 < k ∧ Even k
    · simp [h]
    · simp [term, h]
  rw [hK_eq]
  have hexN : ∃ N : ℕ, ∀ k ∈ Kev, (k : ℝ) - 1 ≤ 2 ^ N * H := by
    let Bmax : ℝ := ∑ k ∈ Kev, (k : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (Bmax / H)
    refine ⟨N, fun k hk => ?_⟩
    have h1 : (k : ℝ) ≤ Bmax :=
      Finset.single_le_sum (f := fun k : ℕ => (k : ℝ)) (fun _ _ => Nat.cast_nonneg _) hk
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have h3 : Bmax < (N : ℝ) * H := (div_lt_iff₀ (by linarith : 0 < H)).1 hN
    nlinarith
  obtain ⟨N, hN⟩ := hexN
  let Kbase := Kev.filter (fun k : ℕ => (k : ℝ) - 1 ≤ H)
  let Kq : ℕ → Finset ℕ := fun q =>
    Kev.filter (fun k : ℕ => 2 ^ q * H < (k : ℝ) - 1 ∧ (k : ℝ) - 1 ≤ 2 ^ (q + 1) * H)
  have hpart : ∑ k ∈ Kev, ‖term k‖ =
      ∑ k ∈ Kbase, ‖term k‖ + ∑ q ∈ range N, ∑ k ∈ Kq q, ‖term k‖ := by
    have hdisj_q : (range N : Set ℕ).PairwiseDisjoint Kq := by
      intro q₁ _ q₂ _ hne
      change Disjoint (Kq q₁) (Kq q₂)
      rw [Finset.disjoint_left]
      intro k h1 h2
      have ha1 := (mem_filter.1 h1).2
      have ha2 := (mem_filter.1 h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (2 : ℝ) ^ (q₁ + 1) ≤ (2 : ℝ) ^ q₂ := pow_le_pow_right₀ (by norm_num) hlt
        nlinarith
      · have hp : (2 : ℝ) ^ (q₂ + 1) ≤ (2 : ℝ) ^ q₁ := pow_le_pow_right₀ (by norm_num) hgt
        nlinarith
    have hdisj_base : Disjoint Kbase ((range N).biUnion Kq) := by
      rw [Finset.disjoint_left]
      intro k hb hu
      rw [Finset.mem_biUnion] at hu
      obtain ⟨q, _, hq⟩ := hu
      have h1 : (k : ℝ) - 1 ≤ H := (mem_filter.1 hb).2
      have h2 : 2 ^ q * H < (k : ℝ) - 1 := (mem_filter.1 hq).2.1
      have hp : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      nlinarith
    have hunion : Kev = Kbase ∪ (range N).biUnion Kq := by
      ext k
      simp only [mem_union, mem_biUnion, mem_range, Kbase, Kq, mem_filter]
      constructor
      · intro hk
        by_cases hle : (k : ℝ) - 1 ≤ H
        · exact Or.inl ⟨hk, hle⟩
        · push Not at hle
          right
          have hstep : ∀ n : ℕ, (k : ℝ) - 1 ≤ 2 ^ n * H →
              ∃ q < n, 2 ^ q * H < (k : ℝ) - 1 ∧ (k : ℝ) - 1 ≤ 2 ^ (q + 1) * H := by
            intro n
            induction n with
            | zero => intro hn; simp at hn; linarith
            | succ n ih =>
              intro hn
              by_cases hlt : 2 ^ n * H < (k : ℝ) - 1
              · exact ⟨n, Nat.lt_succ_self n, hlt, hn⟩
              · push Not at hlt
                obtain ⟨q, hq, hq1, hq2⟩ := ih hlt
                exact ⟨q, Nat.lt_succ_of_lt hq, hq1, hq2⟩
          obtain ⟨q, hqN, hq1, hq2⟩ := hstep N (hN k hk)
          exact ⟨q, hqN, hk, hq1, hq2⟩
      · rintro (⟨hk, _⟩ | ⟨_, _, hk, _, _⟩) <;> exact hk
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj_base, Finset.sum_biUnion hdisj_q]
  have hbase_bd : ∑ k ∈ Kbase, ‖term k‖ ≤
      (2000 * Real.log (b / a) * V * (E + Real.log (2 + H))) * H ^ 2 * S_ls := by
    refine hshell Kbase H (2000 * Real.log (b / a) * V * (E + Real.log (2 + H))) hH (by positivity)
      (fun k hk => ⟨(mem_filter.1 (mem_filter.1 hk).1).2.1,
        (mem_filter.1 (mem_filter.1 hk).1).2.2, (mem_filter.1 hk).2⟩) fun k hk => ?_
    have hk_ev := (mem_filter.1 (mem_filter.1 hk).1).2
    have hle : (k : ℝ) - 1 ≤ H := (mem_filter.1 hk).2
    have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : 2 ≤ k := by obtain ⟨r, hr⟩ := hk_ev.2; omega
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have h1 := hBessel.holo_bound hE hk_ev.1 hk_ev.2
    have hlog_le : Real.log (2 + ((k : ℝ) - 1)) ≤ Real.log (2 + H) :=
      Real.log_le_log (by linarith) (by linarith)
    have hE_nn : 0 ≤ E + Real.log (2 + ((k : ℝ) - 1)) := by
      have : 0 ≤ Real.log (2 + ((k : ℝ) - 1)) := Real.log_nonneg (by linarith)
      linarith
    calc ‖holoTransform φ k‖ / 2
        ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + ((k : ℝ) - 1))) *
            min 1 (10 * H ^ 4 / ((k : ℝ) - 1) ^ 4) := by simpa [H, E] using h1
      _ ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + H)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (min_le_left _ _) (le_min zero_le_one (by positivity)) (by positivity)
      _ = 2000 * Real.log (b / a) * V * (E + Real.log (2 + H)) := mul_one _
  have hq_bd : ∀ q ∈ range N, ∑ k ∈ Kq q, ‖term k‖ ≤
      80000 * Real.log (b / a) * V * H ^ 2 * S_ls *
        ((E + Real.log (2 + H)) * (1 / 4 : ℝ) ^ q + Real.log 2 * ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q)) := by
    intro q _
    set Tq := 2 ^ (q + 1) * H
    have hTq : 1 ≤ Tq := by
      have hp : (1 : ℝ) ≤ 2 ^ (q + 1) := one_le_pow₀ (by norm_num)
      nlinarith only [hp, hH]
    have hETq_nn : 0 ≤ E + Real.log (2 + Tq) := by
      have : 0 ≤ Real.log (2 + Tq) := Real.log_nonneg (by linarith)
      linarith
    set Wq := 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) * (10 / ((2 : ℝ) ^ q) ^ 4)
    have hsh := hshell (Kq q) Tq Wq hTq (by positivity)
      (fun k hk => ⟨(mem_filter.1 (mem_filter.1 hk).1).2.1,
        (mem_filter.1 (mem_filter.1 hk).1).2.2, (mem_filter.1 hk).2.2⟩) (fun k hk => ?_)
    · have hlog := log_two_add_pow_mul_le hH q
      have hpow_alg : (10 / ((2 : ℝ) ^ q) ^ 4) * Tq ^ 2 = 40 * H ^ 2 * (1 / 4 : ℝ) ^ q :=
        shell_pow_alg H q
      have hW_eq : Wq * Tq ^ 2 * S_ls =
          80000 * Real.log (b / a) * V * H ^ 2 * S_ls * ((E + Real.log (2 + Tq)) * (1 / 4 : ℝ) ^ q) := by
        calc Wq * Tq ^ 2 * S_ls
            = 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) *
                ((10 / ((2 : ℝ) ^ q) ^ 4) * Tq ^ 2) * S_ls := by simp only [Wq]; ring
          _ = 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) *
                (40 * H ^ 2 * (1 / 4 : ℝ) ^ q) * S_ls := by rw [hpow_alg]
          _ = _ := by ring
      rw [hW_eq] at hsh
      refine hsh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hle : E + Real.log (2 + Tq) ≤ (E + Real.log (2 + H)) + (q + 1 : ℝ) * Real.log 2 := by
        simp only [Tq]; linarith
      calc (E + Real.log (2 + Tq)) * (1 / 4 : ℝ) ^ q
          ≤ ((E + Real.log (2 + H)) + (q + 1 : ℝ) * Real.log 2) * (1 / 4 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (E + Real.log (2 + H)) * (1 / 4 : ℝ) ^ q + Real.log 2 * ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) := by
            ring
    · have hk_ev := (mem_filter.1 (mem_filter.1 hk).1).2
      have hlo : 2 ^ q * H < (k : ℝ) - 1 := (mem_filter.1 hk).2.1
      have hhi : (k : ℝ) - 1 ≤ Tq := (mem_filter.1 hk).2.2
      have h1 := hBessel.holo_bound hE hk_ev.1 hk_ev.2
      have hlog_le : Real.log (2 + ((k : ℝ) - 1)) ≤ Real.log (2 + Tq) :=
        Real.log_le_log (by linarith [show (0 : ℝ) < 2 ^ q * H by positivity]) (by linarith)
      have hpow_le : 10 * H ^ 4 / ((k : ℝ) - 1) ^ 4 ≤ 10 / ((2 : ℝ) ^ q) ^ 4 := by
        have h4 : (2 ^ q * H) ^ 4 ≤ ((k : ℝ) - 1) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hlo.le 4
        calc 10 * H ^ 4 / ((k : ℝ) - 1) ^ 4
            ≤ 10 * H ^ 4 / (2 ^ q * H) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h4
          _ = 10 / ((2 : ℝ) ^ q) ^ 4 := by rw [mul_pow]; field_simp
      have hE_nn : 0 ≤ E + Real.log (2 + ((k : ℝ) - 1)) := by
        have : 0 ≤ Real.log (2 + ((k : ℝ) - 1)) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) < 2 ^ q * H by positivity])
        linarith
      calc ‖holoTransform φ k‖ / 2
          ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + ((k : ℝ) - 1))) *
              min 1 (10 * H ^ 4 / ((k : ℝ) - 1) ^ 4) := by simpa [H, E] using h1
        _ ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) * (10 / ((2 : ℝ) ^ q) ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              ((min_le_right _ _).trans hpow_le) (le_min zero_le_one (by positivity)) (by positivity)
  rw [hpart]
  have hsum_q : ∑ q ∈ range N, ∑ k ∈ Kq q, ‖term k‖ ≤
      250000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by
    have h1 := Finset.sum_le_sum hq_bd
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hs1 := sum_range_inv_four_pow_le N
    have hs2 := sum_range_succ_mul_inv_four_pow_le N
    have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hcomb : (E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) +
        Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) ≤
        (25 / 8 : ℝ) * (E + Real.log (2 + H)) := by
      have ha' : (E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) ≤
          (E + Real.log (2 + H)) * (4 / 3) :=
        mul_le_mul_of_nonneg_left hs1 (by linarith)
      have hb' : Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) ≤ 1 * (16 / 9) :=
        mul_le_mul hlog2_lt hs2 (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
      linarith
    calc ∑ q ∈ range N, ∑ k ∈ Kq q, ‖term k‖
        ≤ 80000 * Real.log (b / a) * V * H ^ 2 * S_ls *
            ((E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) +
              Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q)) := h1
      _ ≤ 80000 * Real.log (b / a) * V * H ^ 2 * S_ls * ((25 / 8 : ℝ) * (E + Real.log (2 + H))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 250000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by ring
  have htot : ∑ k ∈ Kbase, ‖term k‖ + ∑ q ∈ range N, ∑ k ∈ Kq q, ‖term k‖ ≤
      260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by
    have hnn : 0 ≤ Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by positivity
    linarith
  refine htot.trans_eq ?_
  simp only [S_ls, ΛM, A2, B2]; ring

/-! ### Part 3: Continuous Eisenstein spectrum bound -/

/-- Pointwise bound on `‖∑ d, Ed_total d s‖` via `hecke_eis` and finite Cauchy–Schwarz in `d`. -/
private theorem eis_pointwise_bound {z : ℕ} (D : SpectralData z) (same : Bool)
    (φ : ℝ → ℂ) (Ms Ns : Finset ℕ) (M : ℕ) (α β : ℕ → ℂ)
    (hNs : ∀ n ∈ Ns, 0 < n) (hM_pos : 0 < M) (hMz : M.Coprime z)
    (hMNs : ∀ n ∈ Ns, M.Coprime n) (s : ℝ) :
    let tr := if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)
    let aInf : ℤ → ℂ := fun m => (starRingEnd ℂ) (α m.natAbs)
    let bOne : ℤ → ℂ := fun k => β k.natAbs * e (-(k : ℝ) / z)
    let vInf : Fin D.nE → ℂ := fun d =>
      ∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d Cusp.inf m s
    let vOne : Fin D.nE → ℂ := fun d =>
      ∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρE d Cusp.one k s
    ‖∑ d : Fin D.nE, ∑ m ∈ Ms, ∑ n ∈ Ns,
        α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s))‖ ≤
      (‖tr‖ / 4) * tauR M *
        Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vInf d‖ ^ 2) *
        Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vOne d‖ ^ 2) := by
  intro tr aInf bOne vInf vOne
  obtain ⟨Λ, hΛop, hΛrel⟩ := D.hecke_eis M s hM_pos hMz
  -- Rewrite the inner `(m, n)` sum for each `d` as `(1/(4π)) * (tr / cosh(πs)) * conj(vInf d) * (∑ d', Λ d d' * vOne d')`
  have hfac : ∀ d : Fin D.nE,
      (∑ m ∈ Ms, ∑ n ∈ Ns,
        α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s))) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (tr / Complex.cosh (Real.pi * (s : ℂ))) *
        (starRingEnd ℂ) (vInf d) * (∑ d' : Fin D.nE, Λ d d' * vOne d') := by
    intro d
    have hS1 : (starRingEnd ℂ) (vInf d) =
        ∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρE d Cusp.inf m s) := by
      dsimp only [vInf]
      rw [show posIntBlock Ms = sgnIntBlock true Ms from rfl, sum_sgnIntBlock_eq, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [↓reduceIte, aInf, Int.natAbs_natCast, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal]
    have hS2 : ∑ d' : Fin D.nE, Λ d d' * vOne d' =
        ∑ n ∈ Ns, β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
          D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s := by
      have hswap : ∑ d' : Fin D.nE, Λ d d' * vOne d' =
          ∑ n ∈ Ns, β n * ∑ d' : Fin D.nE,
            Λ d d' * (e (-(if same then (n : ℤ) else -(n : ℤ) : ℝ) / z) *
              (Real.sqrt (n : ℝ) : ℂ) *
              D.ρE d' Cusp.one (if same then (n : ℤ) else -(n : ℤ)) s) := by
        dsimp only [vOne]
        trans ∑ d' : Fin D.nE, ∑ n ∈ Ns,
            Λ d d' * (β n * e (-(if same then (n : ℤ) else -(n : ℤ) : ℝ) / z) *
              (Real.sqrt (n : ℝ) : ℂ) *
              D.ρE d' Cusp.one (if same then (n : ℤ) else -(n : ℤ)) s)
        · refine Finset.sum_congr rfl fun d' _ => ?_
          rw [sum_sgnIntBlock_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          cases same <;> simp [bOne]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d' _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos := hNs n hn
      cases same
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, neg_neg, Nat.cast_mul]
        have hrel := hΛrel (-(n : ℤ)) (by omega) (by simpa using hMNs n hn) d
        simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast,
          mul_neg, neg_neg] at hrel
        have hl : e ((M : ℝ) * (n : ℝ) / z) * (Real.sqrt ((M : ℝ) * (n : ℝ)) : ℂ) *
            D.ρE d Cusp.one (-((M : ℤ) * (n : ℤ))) s =
            ∑ d' : Fin D.nE, Λ d d' * (e ((n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) *
              D.ρE d' Cusp.one (-(n : ℤ)) s) := by
          simpa [neg_mul, neg_neg] using hrel
        rw [← hl]; ring
      · simp only [↓reduceIte, Int.cast_natCast, Nat.cast_mul]
        have hrel := hΛrel (n : ℤ) (by omega) (by simpa using hMNs n hn) d
        simp only [Int.cast_natCast, Int.natAbs_natCast] at hrel
        rw [← hrel]; ring
    rw [hS1, hS2, show ((1 / (4 * Real.pi) : ℝ) : ℂ) * (tr / Complex.cosh (Real.pi * (s : ℂ))) *
        (∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρE d Cusp.inf m s)) *
        (∑ n ∈ Ns, β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
          D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s) =
        (((1 / (4 * Real.pi) : ℝ) : ℂ) * (tr / Complex.cosh (Real.pi * (s : ℂ)))) *
        ((∑ m ∈ Ms, α m * (Real.sqrt (m : ℝ) : ℂ) * (starRingEnd ℂ) (D.ρE d Cusp.inf m s)) *
        (∑ n ∈ Ns, β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) *
          D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s)) by ring,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hsqrt : (Real.sqrt ((m : ℝ) * ((M * n : ℕ) : ℝ)) : ℂ) =
        (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt ((M * n : ℕ) : ℝ) : ℂ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
    rw [hsqrt]; ring
  have hfac' : ∀ d : Fin D.nE,
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (tr / Complex.cosh (Real.pi * (s : ℂ))) *
        (starRingEnd ℂ) (vInf d) * (∑ d' : Fin D.nE, Λ d d' * vOne d') =
      (((1 / (4 * Real.pi) : ℝ) : ℂ) * (tr / Complex.cosh (Real.pi * (s : ℂ)))) *
        ((starRingEnd ℂ) (vInf d) * (∑ d' : Fin D.nE, Λ d d' * vOne d')) := fun _ => by ring
  rw [Finset.sum_congr rfl fun d _ => (hfac d).trans (hfac' d), ← Finset.mul_sum]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi)), norm_div]
  have hcosh : 1 ≤ ‖Complex.cosh ((Real.pi : ℂ) * (s : ℂ))‖ := norm_cosh_pi_ofReal_ge_one s
  have hsum_d : ‖∑ d : Fin D.nE, (starRingEnd ℂ) (vInf d) * (∑ d', Λ d d' * vOne d')‖ ≤
      tauR M * Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
        Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2) := by
    have hcs := cs_finset_sum Finset.univ
      (fun d : Fin D.nE => ‖vInf d‖)
      (fun d : Fin D.nE => ‖∑ d', Λ d d' * vOne d'‖)
    have hop := Real.sqrt_le_sqrt (hΛop vOne)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by unfold tauR; positivity)] at hop
    calc ‖∑ d : Fin D.nE, (starRingEnd ℂ) (vInf d) * (∑ d', Λ d d' * vOne d')‖
        ≤ ∑ d : Fin D.nE, ‖vInf d‖ * ‖∑ d', Λ d d' * vOne d'‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          simp only [norm_mul, starRingEnd_apply, norm_star, le_rfl]
      _ ≤ Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
            Real.sqrt (∑ d : Fin D.nE, ‖∑ d', Λ d d' * vOne d'‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
            (tauR M * Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
      _ = tauR M * Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
            Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2) := by ring
  have hscale : Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vInf d‖ ^ 2) *
      Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vOne d‖ ^ 2) =
      (4 / Real.pi) * Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
        Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
    calc Real.sqrt (4 / Real.pi) * Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
            (Real.sqrt (4 / Real.pi) * Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2))
        = (Real.sqrt (4 / Real.pi) * Real.sqrt (4 / Real.pi)) *
            Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) * Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2) := by ring
      _ = _ := by rw [hsq]
  rw [show ‖tr‖ / 4 * tauR M * Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vInf d‖ ^ 2) *
      Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vOne d‖ ^ 2) =
      (‖tr‖ / 4 * tauR M) * (Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vInf d‖ ^ 2) *
      Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) * ‖vOne d‖ ^ 2)) by ring, hscale]
  have hpi_fac : (1 / (4 * Real.pi)) * (‖tr‖ / ‖Complex.cosh ((Real.pi : ℂ) * (s : ℂ))‖) ≤
      (‖tr‖ / 4) * (4 / Real.pi) := by
    have h1 : ‖tr‖ / ‖Complex.cosh ((Real.pi : ℂ) * (s : ℂ))‖ ≤ ‖tr‖ :=
      div_le_self (norm_nonneg _) hcosh
    calc (1 / (4 * Real.pi)) * (‖tr‖ / ‖Complex.cosh ((Real.pi : ℂ) * (s : ℂ))‖)
        ≤ (1 / (4 * Real.pi)) * ‖tr‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (‖tr‖ / 4) * (4 / Real.pi) := by
          have hnn : 0 ≤ ‖tr‖ / Real.pi := by positivity
          have h1' : (1 / (4 * Real.pi)) * ‖tr‖ = (1 / 4) * (‖tr‖ / Real.pi) := by ring
          have h2' : (‖tr‖ / 4) * (4 / Real.pi) = 1 * (‖tr‖ / Real.pi) := by ring
          linarith
  have htau_nn : 0 ≤ tauR M := Nat.cast_nonneg _
  calc (1 / (4 * Real.pi)) * (‖tr‖ / ‖Complex.cosh ((Real.pi : ℂ) * (s : ℂ))‖) *
          ‖∑ d : Fin D.nE, (starRingEnd ℂ) (vInf d) * (∑ d', Λ d d' * vOne d')‖
      ≤ ((‖tr‖ / 4) * (4 / Real.pi)) *
          (tauR M * Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
            Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2)) :=
        mul_le_mul hpi_fac hsum_d (norm_nonneg _) (by positivity)
    _ = (‖tr‖ / 4) * tauR M * ((4 / Real.pi) * Real.sqrt (∑ d : Fin D.nE, ‖vInf d‖ ^ 2) *
          Real.sqrt (∑ d : Fin D.nE, ‖vOne d‖ ^ 2)) := by ring

/-- Bound on the continuous Eisenstein spectrum `∑ d, ∫ s, Ed_total d s`. -/
theorem eis_regular_bound {z : ℕ} (D : SpectralData z) (hBessel : BesselTransformBounds)
    (hEis : EisLocalL2) (same : Bool) {φ : ℝ → ℂ} {a b V P L : ℝ}
    (hE : EulerBound φ a b V) (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L)
    (Ms Ns : Finset ℕ) (M : ℕ) (α β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n)
    (hInt : ∀ d : Fin D.nE, Integrable (fun s : ℝ =>
      let tr := if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s)))) :
    let H := 1 + b
    let E := 1 + max |Real.log a| |Real.log b|
    ‖∑ d : Fin D.nE, ∫ s : ℝ,
      let tr := if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s))‖ ≤
      260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) *
        (4 * 10 ^ 8) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (∑ m ∈ Ms, ‖α m‖ ^ 2) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
  intro H E
  have ha : 0 < a := hE.2.1
  have hab : a < b := hE.2.2.1
  have hV : 0 ≤ V := hE.2.2.2.1
  have hb : 0 < b := lt_trans ha hab
  have hH : 1 ≤ H := by simp only [H]; linarith
  have hlogba : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  have hE1 : 1 ≤ E := by
    simp only [E]
    linarith [le_trans (abs_nonneg (Real.log a)) (le_max_left |Real.log a| |Real.log b|)]
  have hlog2H : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hNs_pos : ∀ n ∈ Ns, 0 < n := fun n hn => by
    have : (0 : ℝ) < (n : ℝ) := by linarith [(hNs n hn).1]
    exact_mod_cast this
  let aInf : ℤ → ℂ := fun m => (starRingEnd ℂ) (α m.natAbs)
  let bOne : ℤ → ℂ := fun k => β k.natAbs * e (-(k : ℝ) / z)
  have hA2 : ∑ m ∈ posIntBlock Ms, ‖aInf m‖ ^ 2 = ∑ m ∈ Ms, ‖α m‖ ^ 2 := by
    rw [show posIntBlock Ms = sgnIntBlock true Ms from rfl, sum_sgnIntBlock_eq]
    refine Finset.sum_congr rfl fun m _ => ?_; simp [aInf]
  have hB2 : ∑ k ∈ sgnIntBlock same Ns, ‖bOne k‖ ^ 2 = ∑ n ∈ Ns, ‖β n‖ ^ 2 := by
    rw [sum_sgnIntBlock_eq]
    refine Finset.sum_congr rfl fun n _ => ?_; cases same <;> simp [bOne, norm_e]
  have hMblk := sgnIntBlock_props hP hMs true
  have hNblk := sgnIntBlock_props hL hNs same
  set A2 := ∑ m ∈ Ms, ‖α m‖ ^ 2
  set B2 := ∑ n ∈ Ns, ‖β n‖ ^ 2
  set ΛM := tauR M * (M : ℝ) ^ (7 / 64 : ℝ)
  have htau_le_ΛM : tauR M ≤ ΛM := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hrpow : (1 : ℝ) ≤ (M : ℝ) ^ (7 / 64 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have htau_nn : 0 ≤ tauR M := Nat.cast_nonneg _
    calc tauR M = tauR M * 1 := (mul_one _).symm
      _ ≤ tauR M * (M : ℝ) ^ (7 / 64 : ℝ) := mul_le_mul_of_nonneg_left hrpow htau_nn
  set S_ls := (4 * 10 ^ 8 : ℝ) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
    Real.sqrt A2 * Real.sqrt B2
  have hΛM_nn : 0 ≤ ΛM := by unfold ΛM tauR; positivity
  have hSls_nn : 0 ≤ S_ls := by unfold S_ls; positivity
  let G : ℝ → ℂ := fun s =>
    ∑ d : Fin D.nE, ∑ m ∈ Ms, ∑ n ∈ Ns,
      α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
        ((1 / (4 * Real.pi) : ℝ) *
          ((if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)) *
            (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * (s : ℂ)) *
            (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
            D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s))
  have hG_int : Integrable G := integrable_sum_of Finset.univ _ fun d _ => hInt d
  have hsum_eq : (∑ d : Fin D.nE, ∫ s : ℝ,
      let tr := if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) s))) =
      ∫ s : ℝ, G s := (integral_sum_of Finset.univ _ fun d _ => hInt d).symm
  rw [hsum_eq]
  -- Shell bound for any measurable `S ⊆ Set.Icc (-T) T` with `1 ≤ T` and `∀ s ∈ S, ‖tr s‖ / 4 ≤ W`
  let fInf : ℝ → ℝ := fun s =>
    Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) *
      ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d Cusp.inf m s‖ ^ 2)
  let fOne : ℝ → ℝ := fun s =>
    Real.sqrt (∑ d : Fin D.nE, (4 / Real.pi) *
      ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρE d Cusp.one k s‖ ^ 2)
  have hmemLp_sum : ∀ (𝔠 : Cusp) (bs : Finset ℤ) (b : ℤ → ℂ) (d : Fin D.nE) (T : ℝ), 0 ≤ T →
      MemLp (fun s => ∑ m ∈ bs, b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d 𝔠 m s) 2
        (volume.restrict (Set.Icc (-T) T)) := by
    intro 𝔠 bs b d T hT0
    exact memLp_sum_of bs (fun m s => (b m * (Real.sqrt (m.natAbs : ℝ) : ℂ)) * D.ρE d 𝔠 m s)
      fun m _ => (hEis z D d 𝔠 m T hT0).const_mul _
  have hshell : ∀ (S : Set ℝ) (T W : ℝ), MeasurableSet S → S ⊆ Set.Icc (-T) T → 1 ≤ T → 0 ≤ W →
      (∀ s ∈ S, ‖if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)‖ / 4 ≤ W) →
      ∫ s in S, ‖G s‖ ≤ W * T ^ 2 * S_ls := by
    intro S T W hSm hSsub hT hW htrW
    have hT0 : 0 ≤ T := by linarith
    have hfInf_sq_Icc : IntegrableOn (fun s => fInf s ^ 2) (Set.Icc (-T) T) := by
      have heq : (fun s => fInf s ^ 2) = fun s => ∑ d : Fin D.nE, (4 / Real.pi) *
          ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d Cusp.inf m s‖ ^ 2 := by
        funext s; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
      rw [heq]
      exact integrable_sum_of Finset.univ _ fun d _ =>
        (MemLp.integrable_sq (hmemLp_sum Cusp.inf (posIntBlock Ms) aInf d T hT0).norm).const_mul (4 / Real.pi)
    have hfOne_sq_Icc : IntegrableOn (fun s => fOne s ^ 2) (Set.Icc (-T) T) := by
      have heq : (fun s => fOne s ^ 2) = fun s => ∑ d : Fin D.nE, (4 / Real.pi) *
          ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρE d Cusp.one k s‖ ^ 2 := by
        funext s; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
      rw [heq]
      exact integrable_sum_of Finset.univ _ fun d _ =>
        (MemLp.integrable_sq (hmemLp_sum Cusp.one (sgnIntBlock same Ns) bOne d T hT0).norm).const_mul (4 / Real.pi)
    have hfInf_sq_S : IntegrableOn (fun s => fInf s ^ 2) S := hfInf_sq_Icc.mono_set hSsub
    have hfOne_sq_S : IntegrableOn (fun s => fOne s ^ 2) S := hfOne_sq_Icc.mono_set hSsub
    have hfInf_aem : AEStronglyMeasurable fInf (volume.restrict S) := by
      have hsq_aem : AEStronglyMeasurable (fun s => fInf s ^ 2) (volume.restrict S) :=
        hfInf_sq_S.aestronglyMeasurable
      have hrew : fInf = fun s => Real.sqrt (fInf s ^ 2) := by
        funext s; exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      rw [hrew]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq_aem
    have hfOne_aem : AEStronglyMeasurable fOne (volume.restrict S) := by
      have hsq_aem : AEStronglyMeasurable (fun s => fOne s ^ 2) (volume.restrict S) :=
        hfOne_sq_S.aestronglyMeasurable
      have hrew : fOne = fun s => Real.sqrt (fOne s ^ 2) := by
        funext s; exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      rw [hrew]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq_aem
    have hfg_int : IntegrableOn (fun s => fInf s * fOne s) S := by
      refine ((hfInf_sq_S.add hfOne_sq_S).div_const 2).mono' (hfInf_aem.mul hfOne_aem) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      change fInf s * fOne s ≤ (fInf s ^ 2 + fOne s ^ 2) / 2
      have hsq : 0 ≤ (fInf s - fOne s) ^ 2 := sq_nonneg _
      nlinarith only [hsq]
    have hpt_le : ∀ s ∈ S, ‖G s‖ ≤ (W * ΛM) * (fInf s * fOne s) := by
      intro s hs
      have hp := eis_pointwise_bound D same φ Ms Ns M α β hNs_pos hM_pos hMz hMNs s
      have htr := htrW s hs
      have hprod_nn : 0 ≤ fInf s * fOne s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have htau_nn : 0 ≤ tauR M := Nat.cast_nonneg _
      calc ‖G s‖
          ≤ (‖if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)‖ / 4) *
              tauR M * fInf s * fOne s := hp
        _ = ((‖if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)‖ / 4) * tauR M) *
              (fInf s * fOne s) := by ring
        _ ≤ (W * ΛM) * (fInf s * fOne s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul htr htau_le_ΛM htau_nn hW) hprod_nn
    have hmono_inf : ∫ s in S, fInf s ^ 2 ≤ 4 * 10 ^ 8 * T ^ 2 * (1 + P / z) * A2 := by
      have h1 : ∫ s in S, fInf s ^ 2 ≤ ∫ s in Set.Icc (-T) T, fInf s ^ 2 :=
        setIntegral_mono_set hfInf_sq_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hSsub)
      have h2 : ∫ s in Set.Icc (-T) T, fInf s ^ 2 =
          ∑ d : Fin D.nE, ∫ s in (-T)..T, (4 / Real.pi) *
            ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d Cusp.inf m s‖ ^ 2 := by
        have heq : (fun s => fInf s ^ 2) = fun s => ∑ d : Fin D.nE, (4 / Real.pi) *
            ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρE d Cusp.inf m s‖ ^ 2 := by
          funext s; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
        rw [heq, integral_sum_of Finset.univ _ fun d _ =>
          (MemLp.integrable_sq (hmemLp_sum Cusp.inf (posIntBlock Ms) aInf d T hT0).norm).const_mul (4 / Real.pi)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hls := (regular_large_sieve_parts D hEis Cusp.inf (posIntBlock Ms) aInf ∅
        hT hP hMblk.1 hMblk.2 (by simp)).2.2
      rw [hA2] at hls
      exact (h1.trans_eq h2).trans hls
    have hmono_one : ∫ s in S, fOne s ^ 2 ≤ 4 * 10 ^ 8 * T ^ 2 * (1 + L / z) * B2 := by
      have h1 : ∫ s in S, fOne s ^ 2 ≤ ∫ s in Set.Icc (-T) T, fOne s ^ 2 :=
        setIntegral_mono_set hfOne_sq_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hSsub)
      have h2 : ∫ s in Set.Icc (-T) T, fOne s ^ 2 =
          ∑ d : Fin D.nE, ∫ s in (-T)..T, (4 / Real.pi) *
            ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρE d Cusp.one k s‖ ^ 2 := by
        have heq : (fun s => fOne s ^ 2) = fun s => ∑ d : Fin D.nE, (4 / Real.pi) *
            ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρE d Cusp.one k s‖ ^ 2 := by
          funext s; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
        rw [heq, integral_sum_of Finset.univ _ fun d _ =>
          (MemLp.integrable_sq (hmemLp_sum Cusp.one (sgnIntBlock same Ns) bOne d T hT0).norm).const_mul (4 / Real.pi)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hls := (regular_large_sieve_parts D hEis Cusp.one (sgnIntBlock same Ns) bOne ∅
        hT hL hNblk.1 hNblk.2 (by simp)).2.2
      rw [hB2] at hls
      exact (h1.trans_eq h2).trans hls
    have hsqrt_prod := sqrt_ls_prod (T := T) (P := P) (L := L) (z := (z : ℝ)) (A2 := A2) (B2 := B2)
      (by linarith) (by linarith) (Nat.cast_nonneg z)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc ∫ s in S, ‖G s‖
        ≤ ∫ s in S, (W * ΛM) * (fInf s * fOne s) :=
          setIntegral_mono_on hG_int.norm.integrableOn (hfg_int.const_mul _) hSm hpt_le
      _ = (W * ΛM) * ∫ s in S, fInf s * fOne s := integral_const_mul _ _
      _ ≤ (W * ΛM) * (Real.sqrt (∫ s in S, fInf s ^ 2) * Real.sqrt (∫ s in S, fOne s ^ 2)) :=
          mul_le_mul_of_nonneg_left (cs_setIntegral hfInf_sq_S hfOne_sq_S hfg_int)
            (mul_nonneg hW hΛM_nn)
      _ ≤ (W * ΛM) * (Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + P / z) * A2) *
          Real.sqrt (4 * 10 ^ 8 * T ^ 2 * (1 + L / z) * B2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hmono_inf)
            (Real.sqrt_le_sqrt hmono_one) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg hW hΛM_nn)
      _ = W * T ^ 2 * S_ls := by rw [hsqrt_prod]; simp only [S_ls]; ring
  -- Bound `∫ s in Set.Icc (-(2^N * H)) (2^N * H), ‖G s‖` uniformly in `N`
  have htr_real : ∀ s : ℝ,
      ‖if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)‖ / 4 ≤
        2000 * Real.log (b / a) * V * (E + Real.log (2 + |s|)) *
          (if s = 0 then 1 else min 1 (10 * H ^ 4 / |s| ^ 4)) := by
    intro s
    cases same
    · simpa [H, E] using hBessel.minus_reg_bound (r := s) hE
    · simpa [H, E] using hBessel.plus_reg_bound (r := s) hE
  let Sbase : Set ℝ := Set.Icc (-H) H
  let Sq : ℕ → Set ℝ := fun q =>
    Set.Ico (-(2 ^ (q + 1) * H)) (-(2 ^ q * H)) ∪ Set.Ioc (2 ^ q * H) (2 ^ (q + 1) * H)
  have hSq_meas : ∀ q, MeasurableSet (Sq q) := fun q => measurableSet_Ico.union measurableSet_Ioc
  have hSq_sub : ∀ q, Sq q ⊆ Set.Icc (-(2 ^ (q + 1) * H)) (2 ^ (q + 1) * H) := by
    intro q s hs
    have h0 : 0 < 2 ^ q * H := by positivity
    have h1 : 2 ^ q * H ≤ 2 ^ (q + 1) * H := by
      rw [pow_succ]; nlinarith only [h0]
    rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith
  have hSq_abs : ∀ q s, s ∈ Sq q → 2 ^ q * H < |s| ∧ |s| ≤ 2 ^ (q + 1) * H := by
    intro q s hs
    have h0 : 0 < 2 ^ q * H := by positivity
    rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith
    · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  have hbase_bd : ∫ s in Sbase, ‖G s‖ ≤
      (2000 * Real.log (b / a) * V * (E + Real.log (2 + H))) * H ^ 2 * S_ls := by
    refine hshell Sbase H (2000 * Real.log (b / a) * V * (E + Real.log (2 + H)))
      measurableSet_Icc subset_rfl hH (by positivity) fun s hs => ?_
    have habs : |s| ≤ H := abs_le.2 hs
    have h1 := htr_real s
    have hfac1 : (if s = 0 then (1 : ℝ) else min 1 (10 * H ^ 4 / |s| ^ 4)) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hif_nn : 0 ≤ (if s = 0 then (1 : ℝ) else min 1 (10 * H ^ 4 / |s| ^ 4)) := by
      split_ifs
      · norm_num
      · exact le_min zero_le_one (by positivity)
    have hlog_le : Real.log (2 + |s|) ≤ Real.log (2 + H) :=
      Real.log_le_log (by positivity) (by linarith)
    have hE_nn : 0 ≤ E + Real.log (2 + |s|) := by
      have : 0 ≤ Real.log (2 + |s|) := Real.log_nonneg (by linarith [abs_nonneg s])
      linarith
    calc ‖if same then plusTransform φ (s : ℂ) else minusTransform φ (s : ℂ)‖ / 4
        ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + |s|)) *
            (if s = 0 then 1 else min 1 (10 * H ^ 4 / |s| ^ 4)) := h1
      _ ≤ 2000 * Real.log (b / a) * V * (E + Real.log (2 + H)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hfac1
            hif_nn (by positivity)
      _ = _ := mul_one _
  have hq_bd : ∀ q : ℕ, ∫ s in Sq q, ‖G s‖ ≤
      80000 * Real.log (b / a) * V * H ^ 2 * S_ls *
        ((E + Real.log (2 + H)) * (1 / 4 : ℝ) ^ q + Real.log 2 * ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q)) := by
    intro q
    set Tq := 2 ^ (q + 1) * H
    have hTq : 1 ≤ Tq := by
      have hp : (1 : ℝ) ≤ 2 ^ (q + 1) := one_le_pow₀ (by norm_num)
      nlinarith only [hp, hH]
    have hETq_nn : 0 ≤ E + Real.log (2 + Tq) := by
      have : 0 ≤ Real.log (2 + Tq) := Real.log_nonneg (by linarith)
      linarith
    set Wq := 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) * (10 / ((2 : ℝ) ^ q) ^ 4)
    have hsh := hshell (Sq q) Tq Wq (hSq_meas q) (hSq_sub q) hTq (by positivity) fun s hs => ?_
    · have hlog := log_two_add_pow_mul_le hH q
      have hpow_alg : (10 / ((2 : ℝ) ^ q) ^ 4) * Tq ^ 2 = 40 * H ^ 2 * (1 / 4 : ℝ) ^ q :=
        shell_pow_alg H q
      have hW_eq : Wq * Tq ^ 2 * S_ls =
          80000 * Real.log (b / a) * V * H ^ 2 * S_ls * ((E + Real.log (2 + Tq)) * (1 / 4 : ℝ) ^ q) := by
        calc Wq * Tq ^ 2 * S_ls
            = 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) *
                ((10 / ((2 : ℝ) ^ q) ^ 4) * Tq ^ 2) * S_ls := by simp only [Wq]; ring
          _ = 2000 * Real.log (b / a) * V * (E + Real.log (2 + Tq)) *
                (40 * H ^ 2 * (1 / 4 : ℝ) ^ q) * S_ls := by rw [hpow_alg]
          _ = _ := by ring
      rw [hW_eq] at hsh
      refine hsh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hle : E + Real.log (2 + Tq) ≤ (E + Real.log (2 + H)) + (q + 1 : ℝ) * Real.log 2 := by
        simp only [Tq]; linarith
      calc (E + Real.log (2 + Tq)) * (1 / 4 : ℝ) ^ q
          ≤ ((E + Real.log (2 + H)) + (q + 1 : ℝ) * Real.log 2) * (1 / 4 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (E + Real.log (2 + H)) * (1 / 4 : ℝ) ^ q + Real.log 2 * ((q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) := by
            ring
    · obtain ⟨hlo, hhi⟩ := hSq_abs q s hs
      have hs_ne : s ≠ 0 := by
        intro h0
        have hpos : (0 : ℝ) < 2 ^ q * H := by positivity
        rw [h0, abs_zero] at hlo
        linarith
      have h1 := htr_real s
      rw [ite_eq_right_iff.2 (fun h => absurd h hs_ne)] at h1
      have hlog_le : Real.log (2 + |s|) ≤ Real.log (2 + Tq) :=
        Real.log_le_log (by positivity) (by linarith)
      have hpow_le : 10 * H ^ 4 / |s| ^ 4 ≤ 10 / ((2 : ℝ) ^ q) ^ 4 := by
        have h4 : (2 ^ q * H) ^ 4 ≤ |s| ^ 4 := pow_le_pow_left₀ (by positivity) hlo.le 4
        calc 10 * H ^ 4 / |s| ^ 4
            ≤ 10 * H ^ 4 / (2 ^ q * H) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) h4
          _ = 10 / ((2 : ℝ) ^ q) ^ 4 := by rw [mul_pow]; field_simp
      have hE_nn : 0 ≤ E + Real.log (2 + |s|) := by
        have : 0 ≤ Real.log (2 + |s|) := Real.log_nonneg (by linarith [abs_nonneg s])
        linarith
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        ((min_le_right _ _).trans hpow_le) (le_min zero_le_one (by positivity)) (by positivity))
  -- Split `Icc (-(2^N * H)) (2^N * H)` inductively by `N`
  have hIcc_split : ∀ N : ℕ,
      ∫ s in Set.Icc (-(2 ^ N * H)) (2 ^ N * H), ‖G s‖ =
        (∫ s in Sbase, ‖G s‖) + ∑ q ∈ range N, ∫ s in Sq q, ‖G s‖ := by
    intro N
    induction N with
    | zero => simp [Sbase]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have hunion : Set.Icc (-(2 ^ (N + 1) * H)) (2 ^ (N + 1) * H) =
          Set.Icc (-(2 ^ N * H)) (2 ^ N * H) ∪ Sq N := by
        ext s
        simp only [Set.mem_Icc, Set.mem_union, Sq, Set.mem_Ico, Set.mem_Ioc]
        have hposN : (0 : ℝ) < 2 ^ N * H := by positivity
        have h1 : 2 ^ N * H ≤ 2 ^ (N + 1) * H := by
          rw [pow_succ]; nlinarith only [hposN]
        constructor
        · intro ⟨hl, hr⟩
          by_cases h1' : -(2 ^ N * H) ≤ s
          · by_cases h2' : s ≤ 2 ^ N * H
            · exact Or.inl ⟨h1', h2'⟩
            · exact Or.inr (Or.inr ⟨lt_of_not_ge h2', hr⟩)
          · exact Or.inr (Or.inl ⟨hl, lt_of_not_ge h1'⟩)
        · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩) <;> constructor <;> linarith
      have hdisj : Disjoint (Set.Icc (-(2 ^ N * H)) (2 ^ N * H)) (Sq N) := by
        rw [Set.disjoint_left]
        intro s hs1 hs2
        have h1 : |s| ≤ 2 ^ N * H := abs_le.2 hs1
        have h2 : 2 ^ N * H < |s| := (hSq_abs N s hs2).1
        linarith
      rw [hunion, setIntegral_union hdisj (hSq_meas N) hG_int.norm.integrableOn hG_int.norm.integrableOn]
  have hN_bd : ∀ N : ℕ, ∫ s in Set.Icc (-(2 ^ N * H)) (2 ^ N * H), ‖G s‖ ≤
      260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by
    intro N
    rw [hIcc_split N]
    have hsum_q : ∑ q ∈ range N, ∫ s in Sq q, ‖G s‖ ≤
        250000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by
      have h1 := Finset.sum_le_sum fun q (_ : q ∈ range N) => hq_bd q
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have hs1 := sum_range_inv_four_pow_le N
      have hs2 := sum_range_succ_mul_inv_four_pow_le N
      have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hcomb : (E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) +
          Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) ≤
          (25 / 8 : ℝ) * (E + Real.log (2 + H)) := by
        have ha' : (E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) ≤
            (E + Real.log (2 + H)) * (4 / 3) :=
          mul_le_mul_of_nonneg_left hs1 (by linarith)
        have hb' : Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q) ≤ 1 * (16 / 9) :=
          mul_le_mul hlog2_lt hs2 (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
        linarith
      calc ∑ q ∈ range N, ∫ s in Sq q, ‖G s‖
          ≤ 80000 * Real.log (b / a) * V * H ^ 2 * S_ls *
              ((E + Real.log (2 + H)) * (∑ q ∈ range N, (1 / 4 : ℝ) ^ q) +
                Real.log 2 * (∑ q ∈ range N, (q + 1 : ℝ) * (1 / 4 : ℝ) ^ q)) := h1
        _ ≤ 80000 * Real.log (b / a) * V * H ^ 2 * S_ls * ((25 / 8 : ℝ) * (E + Real.log (2 + H))) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = 250000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by ring
    have hnn : 0 ≤ Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := by positivity
    linarith
  -- Pass `N → ∞` by dominated convergence on `indicator (Icc (-(2^N * H)) (2^N * H)) ‖G‖`
  have htend : Tendsto (fun N : ℕ => ∫ s in Set.Icc (-(2 ^ N * H)) (2 ^ N * H), ‖G s‖)
      atTop (nhds (∫ s : ℝ, ‖G s‖)) := by
    simp_rw [← integral_indicator measurableSet_Icc]
    refine tendsto_integral_of_dominated_convergence (fun s => ‖G s‖)
      (fun N => hG_int.norm.aestronglyMeasurable.indicator measurableSet_Icc)
      hG_int.norm
      (fun N => Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) s)]
        exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) s)
      (Filter.Eventually.of_forall fun s => ?_)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|s| / H)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hmem : s ∈ Set.Icc (-(2 ^ N * H)) (2 ^ N * H) := by
      rw [Set.mem_Icc, ← abs_le]
      have h1 : |s| < (N₀ : ℝ) * H := (div_lt_iff₀ (by linarith : 0 < H)).1 hN₀
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h3 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      nlinarith only [h1, h2, h3, hH]
    exact (Set.indicator_of_mem hmem (fun s => ‖G s‖)).symm
  have hfull : ∫ s : ℝ, ‖G s‖ ≤
      260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls :=
    le_of_tendsto htend (Filter.Eventually.of_forall hN_bd)
  calc ‖∫ s : ℝ, G s‖
      ≤ ∫ s : ℝ, ‖G s‖ := norm_integral_le_integral_norm _
    _ ≤ 260000 * Real.log (b / a) * V * H ^ 2 * (E + Real.log (2 + H)) * S_ls := hfull
    _ = _ := by simp only [S_ls, ΛM, A2, B2]; ring

end GoldbachBelowTwo.Spectral.R1b.MidFreq
