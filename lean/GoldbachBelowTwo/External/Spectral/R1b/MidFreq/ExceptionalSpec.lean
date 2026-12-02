import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.RegularSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, step 5: Exceptional Maaß spectrum bound

Given `D : SpectralData z` (`0 < z`), `hBessel : BesselTransformBounds`, a Kuznetsov test
function `φ` with `EulerBound φ a b V`, dyadic blocks `Ms ⊆ (P, 2P]` and `Ns ⊆ (L, 2L]`
(`P, L ≥ 1/2`), a Hecke multiplier `M ≥ 1` with `(M, z) = 1` and `(M, n) = 1` for all `n ∈ Ns`,
and `K_exc ≥ 1` dominating `a⁻¹ / √(max(1, z/P) * max(1, z/L))`, this module bounds the
exceptional Maaß spectrum sum (`(D.t j).re = 0 ∧ (D.t j).im ≠ 0`) using:
* `D.kimSarnak_exc` (`|ν_j| ≤ 7/64`) and `D.kimSarnak_hecke` (`|λ_j(M)| ≤ τ(M) M^{7/64}`),
* `plus_exc_bound` (same sign) or the proved `minusTransform_exc_bound` (opposite sign),
* `SpectralData.distExceptional` discharged with the proved `besselK_lower_bound`.
-/

open Complex MeasureTheory Finset

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

private theorem inv_norm_cosh_I_mul_le_two {ν : ℝ} (hν : |ν| ≤ 7 / 64) :
    1 / ‖Complex.cosh ((Real.pi : ℂ) * (I * (ν : ℂ)))‖ ≤ 2 := by
  have h1 : (Real.pi : ℂ) * (I * (ν : ℂ)) = ((Real.pi * ν : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have habs : |Real.pi * ν| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos hpi_pos]
    nlinarith
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * ν) := by
    have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    rw [← hcos_pi3, ← Real.cos_abs (Real.pi * ν)]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ habs
  have hcos_pos : 0 < |Real.cos (Real.pi * ν)| := by
    rw [abs_of_pos (by linarith)]; linarith
  rw [div_le_iff₀ hcos_pos, abs_of_pos (by linarith)]
  linarith

private theorem exc_weight_factor {a Xm Xn K ν : ℝ}
    (ha : 0 < a) (hXm : 1 ≤ Xm) (hXn : 1 ≤ Xn) (hK : 1 ≤ K)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 7 / 64)
    (hRatio : a⁻¹ / Real.sqrt (Xm * Xn) ≤ K) :
    1 + a ^ (-2 * ν) ≤ (1 + K ^ (7 / 32 : ℝ)) * (Xm ^ ν * Xn ^ ν) := by
  have hXm_pos : 0 < Xm := by linarith
  have hXn_pos : 0 < Xn := by linarith
  have hXm_pow : 1 ≤ Xm ^ ν := Real.one_le_rpow hXm hν0
  have hXn_pow : 1 ≤ Xn ^ ν := Real.one_le_rpow hXn hν0
  have hprod_ge1 : 1 ≤ Xm ^ ν * Xn ^ ν := one_le_mul_of_one_le_of_one_le hXm_pow hXn_pow
  have hsqrt_pos : 0 < Real.sqrt (Xm * Xn) := Real.sqrt_pos.2 (mul_pos hXm_pos hXn_pos)
  have hainv_le : a⁻¹ ≤ K * Real.sqrt (Xm * Xn) := (div_le_iff₀ hsqrt_pos).1 hRatio
  have hpow1 : a ^ (-2 * ν) = (a⁻¹) ^ (2 * ν) := by
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]; congr 1; ring
  have hpow2 : (K * Real.sqrt (Xm * Xn)) ^ (2 * ν) = K ^ (2 * ν) * (Xm ^ ν * Xn ^ ν) := by
    rw [Real.mul_rpow (by linarith) hsqrt_pos.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (2 * ν) = ν by ring,
      Real.mul_rpow hXm_pos.le hXn_pos.le]
  have hKpow : K ^ (2 * ν) ≤ K ^ (7 / 32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have h2 : a ^ (-2 * ν) ≤ K ^ (7 / 32 : ℝ) * (Xm ^ ν * Xn ^ ν) := by
    rw [hpow1]
    calc (a⁻¹) ^ (2 * ν) ≤ (K * Real.sqrt (Xm * Xn)) ^ (2 * ν) :=
          Real.rpow_le_rpow (by positivity) hainv_le (by linarith)
      _ = K ^ (2 * ν) * (Xm ^ ν * Xn ^ ν) := hpow2
      _ ≤ K ^ (7 / 32 : ℝ) * (Xm ^ ν * Xn ^ ν) :=
          mul_le_mul_of_nonneg_right hKpow (by positivity)
  linarith

private theorem exc_ls_const_bound {M z : ℝ} (hM : 0 < M) (hz : 0 < z) :
    60000 * (1 + 48 * M * max 1 (z / M) / z) ≤ 2940000 * (1 + M / z) := by
  by_cases h : z / M ≤ 1
  · rw [max_eq_left h]
    have : 48 * M * 1 / z = 48 * (M / z) := by ring
    rw [this]; nlinarith only [div_pos hM hz]
  · push Not at h
    rw [max_eq_right h.le]
    have hcancel : 48 * M * (z / M) / z = 48 := by field_simp
    rw [hcancel]
    have : 0 ≤ M / z := by positivity
    linarith

/-- Bound on the exceptional Maaß spectrum sum (`(D.t j).re = 0 ∧ (D.t j).im ≠ 0`). -/
theorem maass_exceptional_bound {z : ℕ} (hz : 0 < z) (D : SpectralData z)
    (hBessel : BesselTransformBounds) (same : Bool)
    {φ : ℝ → ℂ} {a b V P L K_exc : ℝ}
    (hE : EulerBound φ a b V) (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L) (hK_exc : 1 ≤ K_exc)
    (hRatio : a⁻¹ / Real.sqrt (max 1 ((z : ℝ) / P) * max 1 ((z : ℝ) / L)) ≤ K_exc)
    (Ms Ns : Finset ℕ) (M : ℕ) (α β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n) :
    let E := 1 + max |Real.log a| |Real.log b|
    let term : ℕ → ℂ := fun j =>
      if (D.t j).re = 0 ∧ (D.t j).im ≠ 0 then
        let tr := if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)
        ∑ m ∈ Ms, ∑ n ∈ Ns,
          α m * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
            (tr * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * D.t j) *
              (starRingEnd ℂ) (D.ρ j Cusp.inf m) *
              D.ρ j Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)))
      else 0
    Summable term ∧
    ‖∑' j, term j‖ ≤
      12 * 10 ^ 10 * Real.log (b / a) * V * E * (1 + b) * (1 + K_exc ^ (7 / 32 : ℝ)) *
        (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (∑ m ∈ Ms, ‖α m‖ ^ 2) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
  intro E term
  have ha : 0 < a := hE.2.1
  have hab : a < b := hE.2.2.1
  have hV : 0 ≤ V := hE.2.2.2.1
  have hb : 0 < b := lt_trans ha hab
  have hlogba : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  have hE1 : 1 ≤ E := by
    simp only [E]
    linarith [le_trans (abs_nonneg (Real.log a)) (le_max_left |Real.log a| |Real.log b|)]
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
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
    refine Finset.sum_congr rfl fun m _ => ?_; simp [aInf]
  have hB2 : ∑ k ∈ sgnIntBlock same Ns, ‖bOne k‖ ^ 2 = ∑ n ∈ Ns, ‖β n‖ ^ 2 := by
    rw [sum_sgnIntBlock_eq]
    refine Finset.sum_congr rfl fun n _ => ?_; cases same <;> simp [bOne, norm_e]
  have hMblk := sgnIntBlock_props hP hMs true
  have hNblk := sgnIntBlock_props hL hNs same
  set A2 := ∑ m ∈ Ms, ‖α m‖ ^ 2
  set B2 := ∑ n ∈ Ns, ‖β n‖ ^ 2
  set ΛM := tauR M * (M : ℝ) ^ (7 / 64 : ℝ)
  have hΛM_nn : 0 ≤ ΛM := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set Xm : ℝ := max 1 ((z : ℝ) / P)
  set Xn : ℝ := max 1 ((z : ℝ) / L)
  have hXm : 1 ≤ Xm := le_max_left _ _
  have hXn : 1 ≤ Xn := le_max_left _ _
  set W0 : ℝ := 4 * 10 ^ 4 * Real.log (b / a) * V * E * (1 + b) * (1 + K_exc ^ (7 / 32 : ℝ))
  have hW0_nn : 0 ≤ W0 := by positivity
  refine tsum_norm_le_of_finset_le fun J => ?_
  set Jexc := J.filter (fun j => (D.t j).re = 0 ∧ (D.t j).im ≠ 0)
  have hJ_eq : ∑ j ∈ J, ‖term j‖ = ∑ j ∈ Jexc, ‖term j‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (D.t j).re = 0 ∧ (D.t j).im ≠ 0
    · simp [h]
    · simp [term, h]
  rw [hJ_eq]
  -- Pointwise bound for `j ∈ Jexc`
  let Sm : ℕ → ℝ := fun j =>
    Xm ^ |(D.t j).im| *
      ‖∑ m ∈ posIntBlock Ms, aInf m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖
  let Sn : ℕ → ℝ := fun j =>
    Xn ^ |(D.t j).im| *
      ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (2 * Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖
  have hpt : ∀ j ∈ Jexc, ‖term j‖ ≤ W0 * ΛM * (Sm j * Sn j) := by
    intro j hj
    have hex := (mem_filter.1 hj).2
    have hre : (D.t j).re = 0 := hex.1
    have him : (D.t j).im ≠ 0 := hex.2
    have ht_eq : D.t j = I * ((D.t j).im : ℂ) := Complex.ext (by simp [hre]) (by simp)
    have hks : |(D.t j).im| ≤ 7 / 64 := D.kimSarnak_exc j hre
    dsimp only [term]
    rw [ite_eq_left_iff.2 (fun h => absurd hex h)]
    have hfac := maass_term_factor D same φ Ms Ns M α β hMs_pos hNs_pos hM_pos hMz hMNs j
    rw [hfac]
    -- Absorb the factor `4` into the two sums (`2` into each sum)
    have h2m : 2 * ‖∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ =
        ‖∑ m ∈ posIntBlock Ms, aInf m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ := by
      have heq : (∑ m ∈ posIntBlock Ms, aInf m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m) =
          (2 : ℂ) * ∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, norm_mul, Complex.norm_ofNat]
    have h2n : 2 * ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖ =
        ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (2 * Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖ := by
      have heq : (∑ k ∈ sgnIntBlock same Ns, bOne k * (2 * Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k) =
          (2 : ℂ) * ∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, norm_mul, Complex.norm_ofNat]
    have hnorm_eq :
        ‖((if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)) / 4) *
            (4 / Complex.cosh (Real.pi * D.t j)) * D.lam j M *
            (starRingEnd ℂ) (∑ m ∈ posIntBlock Ms, aInf m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m) *
            (∑ k ∈ sgnIntBlock same Ns, bOne k * (Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k)‖ =
        (‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4) *
          (1 / ‖Complex.cosh (Real.pi * D.t j)‖) * ‖D.lam j M‖ *
          (‖∑ m ∈ posIntBlock Ms, aInf m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
           ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (2 * Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖) := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, starRingEnd_apply, norm_star]
      rw [← h2m, ← h2n]; ring
    rw [hnorm_eq]
    have htr : ‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4 ≤
        2 * 10 ^ 4 * Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |(D.t j).im|)) := by
      rw [ht_eq]
      cases same
      · simpa [E] using minusTransform_exc_bound (ν := (D.t j).im) hE hks
      · simpa [E] using hBessel.plus_exc_bound (ν := (D.t j).im) hE (abs_pos.2 him) hks
    have hcosh : 1 / ‖Complex.cosh (Real.pi * D.t j)‖ ≤ 2 := by
      rw [ht_eq]; exact inv_norm_cosh_I_mul_le_two hks
    have hwt : 1 + a ^ (-2 * |(D.t j).im|) ≤
        (1 + K_exc ^ (7 / 32 : ℝ)) * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|) :=
      exc_weight_factor ha hXm hXn hK_exc (abs_nonneg _) hks hRatio
    have hlam : ‖D.lam j M‖ ≤ ΛM := D.kimSarnak_hecke j M hM_pos hMz
    have hcomb1 : (‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4) *
        (1 / ‖Complex.cosh (Real.pi * D.t j)‖) ≤
        W0 * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|) := by
      calc (‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4) *
              (1 / ‖Complex.cosh (Real.pi * D.t j)‖)
          ≤ (2 * 10 ^ 4 * Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |(D.t j).im|))) * 2 :=
            mul_le_mul htr hcosh (by positivity) (by positivity)
        _ = 4 * 10 ^ 4 * Real.log (b / a) * V * E * (1 + b) * (1 + a ^ (-2 * |(D.t j).im|)) := by ring
        _ ≤ 4 * 10 ^ 4 * Real.log (b / a) * V * E * (1 + b) *
              ((1 + K_exc ^ (7 / 32 : ℝ)) * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|)) :=
            mul_le_mul_of_nonneg_left hwt (by positivity)
        _ = W0 * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|) := by simp only [W0]; ring
    have hcomb2 : (‖if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)‖ / 4) *
        (1 / ‖Complex.cosh (Real.pi * D.t j)‖) * ‖D.lam j M‖ ≤
        W0 * ΛM * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|) := by
      calc _ ≤ (W0 * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|)) * ΛM :=
            mul_le_mul hcomb1 hlam (norm_nonneg _) (by positivity)
        _ = W0 * ΛM * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|) := by ring
    calc _ ≤ (W0 * ΛM * (Xm ^ |(D.t j).im| * Xn ^ |(D.t j).im|)) *
              (‖∑ m ∈ posIntBlock Ms, aInf m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ *
               ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (2 * Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖) :=
          mul_le_mul_of_nonneg_right hcomb2 (by positivity)
      _ = W0 * ΛM * (Sm j * Sn j) := by simp only [Sm, Sn]; ring
  -- Apply `distExceptional` + `besselK_lower_bound` on both columns
  have hSm_sq : ∑ j ∈ Jexc, Sm j ^ 2 ≤ 2940000 * (1 + P / z) * A2 := by
    have heq : ∑ j ∈ Jexc, Sm j ^ 2 = ∑ j ∈ Jexc, Xm ^ (2 * |(D.t j).im|) *
        ‖∑ m ∈ posIntBlock Ms, aInf m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j Cusp.inf m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Sm, mul_pow]
      rw [mul_comm 2 |(D.t j).im|, Real.rpow_mul (by linarith : (0 : ℝ) ≤ Xm)]
      norm_cast
    rw [heq]
    have hde := D.distExceptional hz Cusp.inf Xm P (posIntBlock Ms) aInf Jexc hXm hP
      hMblk.1 hMblk.2 (fun j hj => (mem_filter.1 hj).2)
      (fun j _ => besselK_lower_bound hXm (abs_nonneg _))
    rw [hA2] at hde
    have hc := exc_ls_const_bound (by linarith : 0 < P) hzR
    exact hde.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hSn_sq : ∑ j ∈ Jexc, Sn j ^ 2 ≤ 2940000 * (1 + L / z) * B2 := by
    have heq : ∑ j ∈ Jexc, Sn j ^ 2 = ∑ j ∈ Jexc, Xn ^ (2 * |(D.t j).im|) *
        ‖∑ k ∈ sgnIntBlock same Ns, bOne k * (2 * Real.sqrt (k.natAbs : ℝ) : ℂ) * D.ρ j Cusp.one k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Sn, mul_pow]
      rw [mul_comm 2 |(D.t j).im|, Real.rpow_mul (by linarith : (0 : ℝ) ≤ Xn)]
      norm_cast
    rw [heq]
    have hde := D.distExceptional hz Cusp.one Xn L (sgnIntBlock same Ns) bOne Jexc hXn hL
      hNblk.1 hNblk.2 (fun j hj => (mem_filter.1 hj).2)
      (fun j _ => besselK_lower_bound hXn (abs_nonneg _))
    rw [hB2] at hde
    have hc := exc_ls_const_bound (by linarith : 0 < L) hzR
    exact hde.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsqrt_prod :
      Real.sqrt (2940000 * (1 + P / z) * A2) * Real.sqrt (2940000 * (1 + L / z) * B2) =
      2940000 * Real.sqrt ((1 + P / z) * (1 + L / z)) * Real.sqrt A2 * Real.sqrt B2 := by
    have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul (by positivity)]
    have h : (2940000 * (1 + P / z) * A2) * (2940000 * (1 + L / z) * B2) =
        (2940000 : ℝ) ^ 2 * ((1 + P / z) * (1 + L / z)) * (A2 * B2) := by ring
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), Real.sqrt_mul hA2_nn]; ring
  have hcs := cs_finset_sum Jexc Sm Sn
  have hconst : 4 * 10 ^ 4 * 2940000 ≤ (12 * 10 ^ 10 : ℝ) := by norm_num
  calc ∑ j ∈ Jexc, ‖term j‖
      ≤ ∑ j ∈ Jexc, W0 * ΛM * (Sm j * Sn j) := Finset.sum_le_sum hpt
    _ = W0 * ΛM * ∑ j ∈ Jexc, Sm j * Sn j := by rw [Finset.mul_sum]
    _ ≤ W0 * ΛM * (Real.sqrt (∑ j ∈ Jexc, Sm j ^ 2) * Real.sqrt (∑ j ∈ Jexc, Sn j ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg hW0_nn hΛM_nn)
    _ ≤ W0 * ΛM * (Real.sqrt (2940000 * (1 + P / z) * A2) *
          Real.sqrt (2940000 * (1 + L / z) * B2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hSm_sq)
          (Real.sqrt_le_sqrt hSn_sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg hW0_nn hΛM_nn)
    _ = (4 * 10 ^ 4 * 2940000) * (Real.log (b / a) * V * E * (1 + b) *
          (1 + K_exc ^ (7 / 32 : ℝ)) * ΛM *
          Real.sqrt ((1 + P / z) * (1 + L / z)) * Real.sqrt A2 * Real.sqrt B2) := by
        rw [hsqrt_prod]; simp only [W0]; ring
    _ ≤ (12 * 10 ^ 10 : ℝ) * (Real.log (b / a) * V * E * (1 + b) *
          (1 + K_exc ^ (7 / 32 : ℝ)) * ΛM *
          Real.sqrt ((1 + P / z) * (1 + L / z)) * Real.sqrt A2 * Real.sqrt B2) := by
        refine mul_le_mul_of_nonneg_right hconst ?_
        have h1 : 0 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by positivity
        have h2 : 0 ≤ E := by linarith
        positivity
    _ = _ := by simp only [ΛM, A2, B2]; ring

end GoldbachBelowTwo.Spectral.R1b.MidFreq
