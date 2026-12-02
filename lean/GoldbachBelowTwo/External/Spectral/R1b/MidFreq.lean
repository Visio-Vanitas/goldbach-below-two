import GoldbachBelowTwo.External.Spectral.R1b.DerivBound
import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.ExceptionalSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, step 6: Full spectral assembly for `MidFreqBound ψ₁`

Assembles the retained-frequency spectral bound `MidFreqBound ψ₁` from:
* `SpectralPremises` (Kuznetsov at `(∞, 1)`, Hecke relations, Kim–Sarnak, Deligne, regular and
  exceptional large sieves),
* `MidFreqAnalyticHyp` (`BesselTransformBounds`, `KlInfOnePoissonEq`, `EisLocalL2`),
* `Separation.lean` (`norm_dyadicCell_le_of_separated`),
* `RegularSpec.lean` (`maass_regular_bound`, `holo_regular_bound`, `eis_regular_bound`),
* `ExceptionalSpec.lean` (`maass_exceptional_bound`).
-/

open Complex MeasureTheory Finset

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1 GoldbachBelowTwo.Spectral.R1b

/-! ### Helper lemmas for double finite sums, integrals, and `tsum` -/

private theorem sum_sum_sum_rot {ι₁ ι₂ ι₃ : Type*} [Fintype ι₃]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (f : ι₁ → ι₂ → ι₃ → ℂ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c : ι₃, f a b c = ∑ c : ι₃, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c := by
  have h1 : ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c : ι₃, f a b c =
      ∑ b ∈ s₂, ∑ a ∈ s₁, ∑ c : ι₃, f a b c := Finset.sum_comm
  have h2 : ∑ b ∈ s₂, ∑ a ∈ s₁, ∑ c : ι₃, f a b c =
      ∑ b ∈ s₂, ∑ c : ι₃, ∑ a ∈ s₁, f a b c :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h3 : ∑ b ∈ s₂, ∑ c : ι₃, ∑ a ∈ s₁, f a b c =
      ∑ c : ι₃, ∑ b ∈ s₂, ∑ a ∈ s₁, f a b c := Finset.sum_comm
  have h4 : ∑ c : ι₃, ∑ b ∈ s₂, ∑ a ∈ s₁, f a b c =
      ∑ c : ι₃, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact ((h1.trans h2).trans h3).trans h4

private theorem sum_sum_integral {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (f : ι₁ → ι₂ → ℝ → ℂ)
    (hf : ∀ i ∈ s₁, ∀ j ∈ s₂, Integrable (f i j)) :
    ∑ i ∈ s₁, ∑ j ∈ s₂, ∫ x, f i j x = ∫ x, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j x := by
  rw [integral_sum_of s₁ _ (fun i hi => integrable_sum_of s₂ _ (fun j hj => hf i hi j hj))]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (integral_sum_of s₂ _ (fun j hj => hf i hi j hj)).symm

private theorem summable_sum_of {ι α : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun k => ∑ i ∈ s, f i k) := by
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | insert a s ha ih =>
    have hrew : (fun k => ∑ i ∈ insert a s, f i k) = fun k => f a k + ∑ i ∈ s, f i k := by
      funext k; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem sum_sum_tsum {ι₁ ι₂ α : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (f : ι₁ → ι₂ → α → ℂ)
    (hf : ∀ i ∈ s₁, ∀ j ∈ s₂, Summable (f i j)) :
    ∑ i ∈ s₁, ∑ j ∈ s₂, ∑' k, f i j k = ∑' k, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j k := by
  have hinner : ∀ i ∈ s₁, ∑ j ∈ s₂, ∑' k, f i j k = ∑' k, ∑ j ∈ s₂, f i j k := fun i hi =>
    (Summable.tsum_finsetSum (fun j hj => hf i hi j hj)).symm
  rw [Finset.sum_congr rfl hinner]
  exact (Summable.tsum_finsetSum (fun i hi =>
    summable_sum_of s₂ (fun j => f i j) (fun j hj => hf i hi j hj))).symm

private theorem coprime_of_primeFactors_subset {a b c : ℕ} (ha : a ≠ 0)
    (hsub : a.primeFactors ⊆ c.primeFactors) (hbc : c.Coprime b) : a.Coprime b := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
  have hpc : p ∣ c := Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.2 ⟨hp, hpa, ha⟩))
  exact hp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hpc hpb)

/-! ### Single `(z, ν)` level bound from Kuznetsov + regular/exceptional large sieves -/

/-- Exact rewrite of the finite `c ∈ [1, ⌊8C⌋₊]` sum as `D * √z * ∑' c, kuzGeomTerm`. -/
private theorem c_sum_eq_tsum_kuzGeom {z m M n : ℕ} {C D Y₀ V : ℝ} {φ : ℝ → ℂ}
    (hz_pos : 0 < z) (hE : EulerBound φ (Y₀ / 4) (4 * Y₀) V) (hY0_pos : 0 < Y₀)
    (hMn_bound : 4 * Real.pi * Real.sqrt ((m : ℝ) * ((M * n : ℕ) : ℝ)) / Real.sqrt (z : ℝ) ≤ 2 * C * Y₀)
    (same : Bool) :
    (∑ c ∈ Icc 1 ⌊8 * C⌋₊,
      if c.Coprime z then
        ((D / c : ℝ) : ℂ) *
          φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((M * n : ℕ) : ℝ)) / ((c : ℝ) * Real.sqrt (z : ℝ))) *
          klInfOne z m (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) c
      else 0) =
    ((D * Real.sqrt (z : ℝ) : ℝ) : ℂ) *
      ∑' c : ℕ, kuzGeomTerm z φ m (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) c := by
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  have hsz_pos : 0 < Real.sqrt (z : ℝ) := Real.sqrt_pos.2 hzR
  have habs_m : ((m : ℤ).natAbs : ℝ) = (m : ℝ) := by simp
  have habs_Mn : ((if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)).natAbs : ℝ) =
      ((M * n : ℕ) : ℝ) := by
    cases same <;> simp
  have hsupp : ∀ c : ℕ, c ∉ Icc 1 ⌊8 * C⌋₊ →
      kuzGeomTerm z φ m (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) c = 0 := by
    intro c hc
    unfold kuzGeomTerm
    by_cases hcz : 0 < c ∧ c.Coprime z
    · rw [ite_eq_left_iff.2 (fun h => absurd hcz h), habs_m, habs_Mn]
      have hc1 : 1 ≤ c := hcz.1
      have hgt_fl : ⌊8 * C⌋₊ < c := by
        by_contra hle; exact hc (mem_Icc.2 ⟨hc1, Nat.le_of_not_lt hle⟩)
      have hc_gt : 8 * C < (c : ℝ) := by
        have h1 : 8 * C < (⌊8 * C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (⌊8 * C⌋₊ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hgt_fl
        linarith
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
      have hy_lt : 4 * Real.pi * Real.sqrt ((m : ℝ) * ((M * n : ℕ) : ℝ)) /
          ((c : ℝ) * Real.sqrt (z : ℝ)) < Y₀ / 4 := by
        rw [mul_comm (c : ℝ) (Real.sqrt (z : ℝ)), ← div_div, div_lt_iff₀ hc_pos]
        have h1 : 2 * C * Y₀ < (Y₀ / 4) * (c : ℝ) := by nlinarith only [hc_gt, hY0_pos]
        linarith
      have hφ0 : φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((M * n : ℕ) : ℝ)) /
          ((c : ℝ) * Real.sqrt (z : ℝ))) = 0 := by
        by_contra hne
        have hlo := (hE.2.2.2.2.1 _ hne).1
        linarith
      rw [hφ0, mul_zero]
    · exact ite_eq_right_iff.2 (fun h => absurd h hcz)
  rw [tsum_eq_sum hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc1 : 0 < c := (mem_Icc.1 hc).1
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  unfold kuzGeomTerm
  by_cases hcop : c.Coprime z
  · have hboth : 0 < c ∧ c.Coprime z := ⟨hc1, hcop⟩
    rw [ite_eq_left_iff.2 (fun h => absurd hcop h),
      ite_eq_left_iff.2 (fun h => absurd hboth h), habs_m, habs_Mn]
    have hcoeff : ((D / (c : ℝ) : ℝ) : ℂ) =
        ((D * Real.sqrt (z : ℝ) : ℝ) : ℂ) * ((1 / ((c : ℝ) * Real.sqrt (z : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hsz_ne : Real.sqrt (z : ℝ) ≠ 0 := hsz_pos.ne'
      have hc_ne : (c : ℝ) ≠ 0 := hcR.ne'
      field_simp
    rw [hcoeff]; ring
  · have hnot : ¬ (0 < c ∧ c.Coprime z) := fun h => hcop h.2
    rw [ite_eq_right_iff.2 (fun h => absurd h hcop),
      ite_eq_right_iff.2 (fun h => absurd h hnot), mul_zero]

/-- Combined spectral bound (regular + exceptional) for a fixed level `z`, smooth part `ν`,
and separated test function `φ` with `EulerBound φ (Y₀/4) (4*Y₀) V`. -/
private theorem reg_to_Sbase {z M : ℕ} {Y₀ V P L K_exc x : ℝ}
    (hY₀ : 0 < Y₀) (hV : 0 ≤ V) (hK_exc : 1 ≤ K_exc) (_hP : 1 / 2 ≤ P)
    (Ms Ns : Finset ℕ) (β : ℕ → ℂ)
    (hMs_card : (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) ≤ 2 * P)
    (hx : x ≤ 260000 * Real.log ((4 * Y₀) / (Y₀ / 4)) * V * (1 + 4 * Y₀) ^ 2 *
        ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (2 + (1 + 4 * Y₀))) *
        (4 * 10 ^ 8) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)) :
    x ≤ 104 * 10 ^ 12 * (Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
        ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
        (1 + K_exc ^ (7 / 32 : ℝ)) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)) := by
  have hba : (4 * Y₀) / (Y₀ / 4) = 16 := by field_simp; ring
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hE1 : 1 ≤ 1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| := by
    linarith [le_trans (abs_nonneg (Real.log (Y₀ / 4)))
      (le_max_left |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|)]
  have hlog3 : 0 ≤ Real.log (3 + 4 * Y₀) := Real.log_nonneg (by linarith)
  have hE_nn : 0 ≤ (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀) := by
    linarith
  have hK1 : 1 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by
    have : 0 ≤ K_exc ^ (7 / 32 : ℝ) := by positivity
    linarith
  have hΛM_nn : 0 ≤ tauR M * (M : ℝ) ^ (7 / 64 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsqrt_Ms : Real.sqrt (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) ≤ Real.sqrt (2 * P) :=
    Real.sqrt_le_sqrt hMs_card
  rw [hba, show 2 + (1 + 4 * Y₀) = 3 + 4 * Y₀ by ring] at hx
  have hconst : (260000 : ℝ) * (4 * 10 ^ 8) = 104 * 10 ^ 12 := by norm_num
  refine hx.trans ?_
  calc _ = 104 * 10 ^ 12 * (Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
          ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
          1 * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) * Real.sqrt ((1 + P / z) * (1 + L / z)) *
          Real.sqrt (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)) := by
        rw [← hconst]; ring
    _ ≤ 104 * 10 ^ 12 * (Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
          ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
          (1 + K_exc ^ (7 / 32 : ℝ)) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
          Real.sqrt ((1 + P / z) * (1 + L / z)) *
          Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)) := by gcongr

private theorem maass_total_bound {z : ℕ} (hz : 0 < z) (D : SpectralData z)
    (hA : MidFreqAnalyticHyp) (same : Bool)
    {φ : ℝ → ℂ} {Y₀ V P L K_exc : ℝ}
    (hY₀ : 0 < Y₀) (hE : EulerBound φ (Y₀ / 4) (4 * Y₀) V)
    (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L) (hK_exc : 1 ≤ K_exc)
    (hRatio : (Y₀ / 4)⁻¹ / Real.sqrt (max 1 ((z : ℝ) / P) * max 1 ((z : ℝ) / L)) ≤ K_exc)
    (Ms Ns : Finset ℕ) (M : ℕ) (β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n)
    (hMs_card : (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) ≤ 2 * P) :
    ‖∑' j : ℕ,
        ∑ m ∈ Ms, ∑ n ∈ Ns,
          (1 : ℂ) * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
            ((if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)) *
              (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * D.t j) *
              (starRingEnd ℂ) (D.ρ j Cusp.inf m) *
              D.ρ j Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)))‖ ≤
      (104 * 10 ^ 12 + 12 * 10 ^ 10) *
        (Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
          ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
          (1 + K_exc ^ (7 / 32 : ℝ)) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
          Real.sqrt ((1 + P / z) * (1 + L / z)) *
          Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)) := by
  have hba : (4 * Y₀) / (Y₀ / 4) = 16 := by field_simp; ring
  have hV : 0 ≤ V := hE.2.2.2.1
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  set E := 1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|
  have hE1 : 1 ≤ E := by
    simp only [E]
    linarith [le_trans (abs_nonneg (Real.log (Y₀ / 4)))
      (le_max_left |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|)]
  have hlog3 : 0 ≤ Real.log (3 + 4 * Y₀) := Real.log_nonneg (by linarith)
  have h14Y : 1 ≤ 1 + 4 * Y₀ := by linarith
  have h14Y_le_sq : 1 + 4 * Y₀ ≤ (1 + 4 * Y₀) ^ 2 := by nlinarith only [h14Y]
  have hsqrt_Ms : Real.sqrt (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) ≤ Real.sqrt (2 * P) :=
    Real.sqrt_le_sqrt hMs_card
  set ΛM := tauR M * (M : ℝ) ^ (7 / 64 : ℝ)
  set Bnorm := Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)
  set Sbase := Real.log 16 * V * (1 + 4 * Y₀) ^ 2 * (E + Real.log (3 + 4 * Y₀)) *
    (1 + K_exc ^ (7 / 32 : ℝ)) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
    Real.sqrt (2 * P) * Bnorm
  have hΛM_nn : 0 ≤ ΛM := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let M_tot : ℕ → ℂ := fun j =>
    ∑ m ∈ Ms, ∑ n ∈ Ns,
      (1 : ℂ) * β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
        ((if same then plusTransform φ (D.t j) else minusTransform φ (D.t j)) *
          (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) / Complex.cosh (Real.pi * D.t j) *
          (starRingEnd ℂ) (D.ρ j Cusp.inf m) *
          D.ρ j Cusp.one (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)))
  let M_reg : ℕ → ℂ := fun j => if (D.t j).im = 0 then M_tot j else 0
  let M_exc : ℕ → ℂ := fun j => if (D.t j).re = 0 ∧ (D.t j).im ≠ 0 then M_tot j else 0
  have hM_split : ∀ j, M_tot j = M_reg j + M_exc j := by
    intro j
    dsimp only [M_reg, M_exc]
    by_cases him : (D.t j).im = 0
    · simp [him]
    · rcases D.t_range j with h0 | ⟨hre, _⟩
      · exact absurd h0 him
      · simp [him, hre]
  have hreg_bd := maass_regular_bound D hA.bessel hA.eisL2 same hE hP hL Ms Ns M (fun _ => 1) β
    hMs hNs hM_pos hMz hMNs
  have hexc_bd := maass_exceptional_bound hz D hA.bessel same hE hP hL hK_exc hRatio Ms Ns M
    (fun _ => 1) β hMs hNs hM_pos hMz hMNs
  have hM_reg_le : ‖∑' j, M_reg j‖ ≤ 104 * 10 ^ 12 * Sbase :=
    reg_to_Sbase hY₀ hV hK_exc hP Ms Ns β hMs_card hreg_bd.2
  have hM_exc_le : ‖∑' j, M_exc j‖ ≤ 12 * 10 ^ 10 * Sbase := by
    have h1 := hexc_bd.2
    rw [hba] at h1
    refine h1.trans ?_
    have hE_le : E ≤ E + Real.log (3 + 4 * Y₀) := by linarith
    have hE0 : 0 ≤ E := by linarith
    have hrew : 12 * 10 ^ 10 * Real.log 16 * V * E * (1 + 4 * Y₀) *
          (1 + K_exc ^ (7 / 32 : ℝ)) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
          Real.sqrt (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) * Bnorm =
        12 * 10 ^ 10 * (Real.log 16 * V * (1 + 4 * Y₀) * E *
          (1 + K_exc ^ (7 / 32 : ℝ)) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
          Real.sqrt (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) * Bnorm) := by
      simp only [← mul_assoc]
      congr 5
      rw [mul_assoc (12 * 10 ^ 10 * Real.log 16 * V), mul_comm E (1 + 4 * Y₀), ← mul_assoc]
    calc _ = 12 * 10 ^ 10 * (Real.log 16 * V * (1 + 4 * Y₀) * E *
            (1 + K_exc ^ (7 / 32 : ℝ)) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
            Real.sqrt (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) * Bnorm) := hrew
      _ ≤ 12 * 10 ^ 10 * (Real.log 16 * V * (1 + 4 * Y₀) ^ 2 * (E + Real.log (3 + 4 * Y₀)) *
            (1 + K_exc ^ (7 / 32 : ℝ)) * ΛM * Real.sqrt ((1 + P / z) * (1 + L / z)) *
            Real.sqrt (2 * P) * Bnorm) := by gcongr
      _ = 12 * 10 ^ 10 * Sbase := rfl
  have htsum_eq : ∑' j, M_tot j = (∑' j, M_reg j) + (∑' j, M_exc j) := by
    rw [show M_tot = fun j => M_reg j + M_exc j from funext hM_split]
    exact hreg_bd.1.tsum_add hexc_bd.1
  change ‖∑' j, M_tot j‖ ≤ (104 * 10 ^ 12 + 12 * 10 ^ 10) * Sbase
  rw [htsum_eq]
  calc ‖(∑' j, M_reg j) + (∑' j, M_exc j)‖
      ≤ ‖∑' j, M_reg j‖ + ‖∑' j, M_exc j‖ := norm_add_le _ _
    _ ≤ 104 * 10 ^ 12 * Sbase + 12 * 10 ^ 10 * Sbase := add_le_add hM_reg_le hM_exc_le
    _ = (104 * 10 ^ 12 + 12 * 10 ^ 10) * Sbase := (add_mul _ _ _).symm

private theorem single_level_opp {z : ℕ} (hz : 0 < z) (D : SpectralData z)
    (hA : MidFreqAnalyticHyp)
    {φ : ℝ → ℂ} {Y₀ V P L K_exc : ℝ}
    (hY₀ : 0 < Y₀) (hE : EulerBound φ (Y₀ / 4) (4 * Y₀) V)
    (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L) (hK_exc : 1 ≤ K_exc)
    (hRatio : (Y₀ / 4)⁻¹ / Real.sqrt (max 1 ((z : ℝ) / P) * max 1 ((z : ℝ) / L)) ≤ K_exc)
    (Ms Ns : Finset ℕ) (M : ℕ) (β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n)
    (hMs_pos : ∀ m ∈ Ms, 0 < m) (hNs_pos : ∀ n ∈ Ns, 0 < n)
    (hMs_card : (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) ≤ 2 * P) :
    ‖∑ m ∈ Ms, ∑ n ∈ Ns,
        β n * e (((M * n : ℕ) : ℝ) / z) *
          ∑' c : ℕ, kuzGeomTerm z φ m (-((M * n : ℕ) : ℤ)) c‖ ≤
      32 * 10 ^ 13 * Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
        ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
        (1 + K_exc ^ (7 / 32 : ℝ)) *
        (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
  have hV : 0 ≤ V := hE.2.2.2.1
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hE_nn : 0 ≤ (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀) := by
    have hlog3 : 0 ≤ Real.log (3 + 4 * Y₀) := Real.log_nonneg (by linarith)
    linarith [le_trans (abs_nonneg (Real.log (Y₀ / 4)))
      (le_max_left |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|)]
  have hK_nn : 0 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by positivity
  have hΛM_nn : 0 ≤ tauR M * (M : ℝ) ^ (7 / 64 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set Sbase := Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
    ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
    (1 + K_exc ^ (7 / 32 : ℝ)) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
    Real.sqrt ((1 + P / z) * (1 + L / z)) * Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)
  have hSbase_nn : 0 ≤ Sbase := by unfold Sbase; positivity
  have hM_tot_le : ‖∑' j : ℕ, ∑ m ∈ Ms, ∑ n ∈ Ns,
      (1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z) *
        (minusTransform φ (D.t j) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
          Complex.cosh (Real.pi * D.t j) *
          (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one (-((M * n : ℕ) : ℤ)))‖ ≤
      (104 * 10 ^ 12 + 12 * 10 ^ 10) * Sbase := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      maass_total_bound hz D hA false hY₀ hE hP hL hK_exc hRatio Ms Ns M β
        hMs hNs hM_pos hMz hMNs hMs_card
  have hkuz : ∀ m ∈ Ms, ∀ n ∈ Ns,
      let w : ℂ := (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ)
      let Mf := fun j => minusTransform φ (D.t j) * w / Complex.cosh (Real.pi * D.t j) *
        (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one (-((M * n : ℕ) : ℤ))
      let Ed := fun (d : Fin D.nE) (s : ℝ) => (1 / (4 * Real.pi) : ℝ) *
        (minusTransform φ s * w / Complex.cosh (Real.pi * s) *
          (starRingEnd ℂ) (D.ρE d Cusp.inf m s) * D.ρE d Cusp.one (-((M * n : ℕ) : ℤ)) s)
      Summable Mf ∧ (∀ d, Integrable (Ed d)) ∧
        (∑' c : ℕ, kuzGeomTerm z φ m (-((M * n : ℕ) : ℤ)) c) =
          (∑ d : Fin D.nE, ∫ s : ℝ, Ed d s) + (∑' j, Mf j) := by
    intro m hm n hn
    have h := (hA.kuzParens z D φ hE.1 m (M * n) (hMs_pos m hm) (mul_pos hM_pos (hNs_pos n hn))).2
    exact ⟨h.1, h.2.1, h.2.2.tsum_eq⟩
  have hEis_int : ∀ d : Fin D.nE, Integrable (fun s : ℝ =>
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        (1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (minusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
              Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one (-((M * n : ℕ) : ℤ)) s))) := by
    intro d
    refine integrable_sum_of Ms _ fun m hm => integrable_sum_of Ns _ fun n hn => ?_
    exact ((hkuz m hm n hn).2.1 d).const_mul ((1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z))
  set EisSum : ℂ := ∑ d : Fin D.nE, ∫ s : ℝ,
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        (1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (minusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
              Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one (-((M * n : ℕ) : ℤ)) s))
  set MaassSum : ℂ := ∑' j : ℕ, ∑ m ∈ Ms, ∑ n ∈ Ns,
      (1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z) *
        (minusTransform φ (D.t j) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
          Complex.cosh (Real.pi * D.t j) *
          (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one (-((M * n : ℕ) : ℤ)))
  have hgeom_eq :
      (∑ m ∈ Ms, ∑ n ∈ Ns,
        β n * e (((M * n : ℕ) : ℝ) / z) *
          ∑' c : ℕ, kuzGeomTerm z φ m (-((M * n : ℕ) : ℤ)) c) = EisSum + MaassSum := by
    have h1 : (∑ m ∈ Ms, ∑ n ∈ Ns,
        β n * e (((M * n : ℕ) : ℝ) / z) *
          ∑' c : ℕ, kuzGeomTerm z φ m (-((M * n : ℕ) : ℤ)) c) =
        (∑ m ∈ Ms, ∑ n ∈ Ns, ∑ d : Fin D.nE,
          ∫ s : ℝ, (1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z) *
            ((1 / (4 * Real.pi) : ℝ) *
              (minusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
                Complex.cosh (Real.pi * (s : ℂ)) *
                (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
                D.ρE d Cusp.one (-((M * n : ℕ) : ℤ)) s))) +
        (∑ m ∈ Ms, ∑ n ∈ Ns, ∑' j,
          (1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z) *
            (minusTransform φ (D.t j) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
              Complex.cosh (Real.pi * D.t j) *
              (starRingEnd ℂ) (D.ρ j Cusp.inf m) *
              D.ρ j Cusp.one (-((M * n : ℕ) : ℤ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(hkuz m hm n hn).2.2, mul_add, Finset.mul_sum, ← tsum_mul_left]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [← integral_const_mul]
        exact congrArg (integral volume) (funext fun s => by rw [one_mul])
      · exact congrArg tsum (funext fun j => by rw [one_mul])
    rw [h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · trans ∑ d : Fin D.nE, ∑ m ∈ Ms, ∑ n ∈ Ns,
          ∫ s : ℝ, (1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z) *
            ((1 / (4 * Real.pi) : ℝ) *
              (minusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
                Complex.cosh (Real.pi * (s : ℂ)) *
                (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
                D.ρE d Cusp.one (-((M * n : ℕ) : ℤ)) s))
      · exact sum_sum_sum_rot Ms Ns _
      · refine Finset.sum_congr rfl fun d _ => ?_
        exact sum_sum_integral Ms Ns _ fun m hm n hn =>
          ((hkuz m hm n hn).2.1 d).const_mul ((1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z))
    · exact sum_sum_tsum Ms Ns _ fun m hm n hn =>
        (hkuz m hm n hn).1.mul_left ((1 : ℂ) * β n * e (((M * n : ℕ) : ℝ) / z))
  rw [hgeom_eq]
  have heis_le : ‖EisSum‖ ≤ 104 * 10 ^ 12 * Sbase := by
    have hraw := eis_regular_bound D hA.bessel hA.eisL2 false hE hP hL Ms Ns M (fun _ => 1) β
      hMs hNs hM_pos hMz hMNs (by simpa only [Bool.false_eq_true, ↓reduceIte] using hEis_int)
    simp only [Bool.false_eq_true, ↓reduceIte] at hraw
    exact reg_to_Sbase hY₀ hV hK_exc hP Ms Ns β hMs_card hraw
  have hcoeff_opp : (104 * 10 ^ 12 : ℝ) + (104 * 10 ^ 12 + 12 * 10 ^ 10) ≤ 32 * 10 ^ 13 := by
    norm_num
  have hgoal_eq : 32 * 10 ^ 13 * Sbase =
      32 * 10 ^ 13 * Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
        ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
        (1 + K_exc ^ (7 / 32 : ℝ)) *
        (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
    simp only [Sbase, ← mul_assoc]
  rw [← hgoal_eq]
  calc ‖EisSum + MaassSum‖
      ≤ ‖EisSum‖ + ‖MaassSum‖ := norm_add_le _ _
    _ ≤ 104 * 10 ^ 12 * Sbase + (104 * 10 ^ 12 + 12 * 10 ^ 10) * Sbase :=
        add_le_add heis_le hM_tot_le
    _ = ((104 * 10 ^ 12 : ℝ) + (104 * 10 ^ 12 + 12 * 10 ^ 10)) * Sbase := (add_mul _ _ _).symm
    _ ≤ 32 * 10 ^ 13 * Sbase := mul_le_mul_of_nonneg_right hcoeff_opp hSbase_nn

private theorem single_level_same {z : ℕ} (hz : 0 < z) (D : SpectralData z)
    (hA : MidFreqAnalyticHyp)
    {φ : ℝ → ℂ} {Y₀ V P L K_exc : ℝ}
    (hY₀ : 0 < Y₀) (hE : EulerBound φ (Y₀ / 4) (4 * Y₀) V)
    (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L) (hK_exc : 1 ≤ K_exc)
    (hRatio : (Y₀ / 4)⁻¹ / Real.sqrt (max 1 ((z : ℝ) / P) * max 1 ((z : ℝ) / L)) ≤ K_exc)
    (Ms Ns : Finset ℕ) (M : ℕ) (β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n)
    (hMs_pos : ∀ m ∈ Ms, 0 < m) (hNs_pos : ∀ n ∈ Ns, 0 < n)
    (hMs_card : (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) ≤ 2 * P) :
    ‖∑ m ∈ Ms, ∑ n ∈ Ns,
        β n * e (-((M * n : ℕ) : ℝ) / z) *
          ∑' c : ℕ, kuzGeomTerm z φ m ((M * n : ℕ) : ℤ) c‖ ≤
      32 * 10 ^ 13 * Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
        ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
        (1 + K_exc ^ (7 / 32 : ℝ)) *
        (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
  have hV : 0 ≤ V := hE.2.2.2.1
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hE_nn : 0 ≤ (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀) := by
    have hlog3 : 0 ≤ Real.log (3 + 4 * Y₀) := Real.log_nonneg (by linarith)
    linarith [le_trans (abs_nonneg (Real.log (Y₀ / 4)))
      (le_max_left |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|)]
  have hK_nn : 0 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by positivity
  have hΛM_nn : 0 ≤ tauR M * (M : ℝ) ^ (7 / 64 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set Sbase := Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
    ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
    (1 + K_exc ^ (7 / 32 : ℝ)) * (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
    Real.sqrt ((1 + P / z) * (1 + L / z)) * Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2)
  have hSbase_nn : 0 ≤ Sbase := by unfold Sbase; positivity
  have hM_tot_le : ‖∑' j : ℕ, ∑ m ∈ Ms, ∑ n ∈ Ns,
      (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
        (plusTransform φ (D.t j) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
          Complex.cosh (Real.pi * D.t j) *
          (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one ((M * n : ℕ) : ℤ))‖ ≤
      (104 * 10 ^ 12 + 12 * 10 ^ 10) * Sbase := by
    simpa only [↓reduceIte] using
      maass_total_bound hz D hA true hY₀ hE hP hL hK_exc hRatio Ms Ns M β
        hMs hNs hM_pos hMz hMNs hMs_card
  have hkuz : ∀ m ∈ Ms, ∀ n ∈ Ns,
      let w : ℂ := (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ)
      let Mf := fun j => plusTransform φ (D.t j) * w / Complex.cosh (Real.pi * D.t j) *
        (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one ((M * n : ℕ) : ℤ)
      let Hk := fun k : ℕ => if 0 < k ∧ Even k then
        ∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) * w *
          (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one (M * n) else 0
      let Ed := fun (d : Fin D.nE) (s : ℝ) => (1 / (4 * Real.pi) : ℝ) *
        (plusTransform φ s * w / Complex.cosh (Real.pi * s) *
          (starRingEnd ℂ) (D.ρE d Cusp.inf m s) * D.ρE d Cusp.one ((M * n : ℕ) : ℤ) s)
      Summable Mf ∧ Summable Hk ∧ (∀ d, Integrable (Ed d)) ∧
        (∑' c : ℕ, kuzGeomTerm z φ m ((M * n : ℕ) : ℤ) c) =
          (∑' k, Hk k) + (∑ d : Fin D.nE, ∫ s : ℝ, Ed d s) + (∑' j, Mf j) := by
    intro m hm n hn
    have h := (hA.kuzParens z D φ hE.1 m (M * n) (hMs_pos m hm) (mul_pos hM_pos (hNs_pos n hn))).1
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.tsum_eq⟩
  have hEis_int : ∀ d : Fin D.nE, Integrable (fun s : ℝ =>
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (plusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
              Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one ((M * n : ℕ) : ℤ) s))) := by
    intro d
    refine integrable_sum_of Ms _ fun m hm => integrable_sum_of Ns _ fun n hn => ?_
    exact ((hkuz m hm n hn).2.2.1 d).const_mul ((1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z))
  let Hk_tot : ℕ → ℂ := fun k =>
    if 0 < k ∧ Even k then
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
          (∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) *
            (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) *
            (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one (M * n))
    else 0
  set EisSum : ℂ := ∑ d : Fin D.nE, ∫ s : ℝ,
      ∑ m ∈ Ms, ∑ n ∈ Ns,
        (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
          ((1 / (4 * Real.pi) : ℝ) *
            (plusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
              Complex.cosh (Real.pi * (s : ℂ)) *
              (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
              D.ρE d Cusp.one ((M * n : ℕ) : ℤ) s))
  set MaassSum : ℂ := ∑' j : ℕ, ∑ m ∈ Ms, ∑ n ∈ Ns,
      (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
        (plusTransform φ (D.t j) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
          Complex.cosh (Real.pi * D.t j) *
          (starRingEnd ℂ) (D.ρ j Cusp.inf m) * D.ρ j Cusp.one ((M * n : ℕ) : ℤ))
  have hgeom_eq :
      (∑ m ∈ Ms, ∑ n ∈ Ns,
        β n * e (-((M * n : ℕ) : ℝ) / z) *
          ∑' c : ℕ, kuzGeomTerm z φ m ((M * n : ℕ) : ℤ) c) =
      (∑' k, Hk_tot k) + EisSum + MaassSum := by
    have h1 : (∑ m ∈ Ms, ∑ n ∈ Ns,
        β n * e (-((M * n : ℕ) : ℝ) / z) *
          ∑' c : ℕ, kuzGeomTerm z φ m ((M * n : ℕ) : ℤ) c) =
        (∑ m ∈ Ms, ∑ n ∈ Ns, ∑' k,
          (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
            (if 0 < k ∧ Even k then
              ∑ f : Fin (D.dimH k), holoTransform φ k * (Real.Gamma k : ℂ) *
                (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) *
                (starRingEnd ℂ) (D.ρH k f Cusp.inf m) * D.ρH k f Cusp.one (M * n)
            else 0)) +
        (∑ m ∈ Ms, ∑ n ∈ Ns, ∑ d : Fin D.nE,
          ∫ s : ℝ, (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
            ((1 / (4 * Real.pi) : ℝ) *
              (plusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
                Complex.cosh (Real.pi * (s : ℂ)) *
                (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
                D.ρE d Cusp.one ((M * n : ℕ) : ℤ) s))) +
        (∑ m ∈ Ms, ∑ n ∈ Ns, ∑' j,
          (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
            (plusTransform φ (D.t j) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
              Complex.cosh (Real.pi * D.t j) *
              (starRingEnd ℂ) (D.ρ j Cusp.inf m) *
              D.ρ j Cusp.one ((M * n : ℕ) : ℤ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(hkuz m hm n hn).2.2.2, mul_add, mul_add, Finset.mul_sum, ← tsum_mul_left, ← tsum_mul_left]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact congrArg tsum (funext fun k => by rw [one_mul])
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [← integral_const_mul]
        exact congrArg (integral volume) (funext fun s => by rw [one_mul])
      · exact congrArg tsum (funext fun j => by rw [one_mul])
    rw [h1]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [sum_sum_tsum Ms Ns _ fun m hm n hn =>
        (hkuz m hm n hn).2.1.mul_left ((1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z))]
      refine congrArg tsum (funext fun k => ?_)
      dsimp only [Hk_tot]
      split_ifs
      · rfl
      · simp
    · trans ∑ d : Fin D.nE, ∑ m ∈ Ms, ∑ n ∈ Ns,
          ∫ s : ℝ, (1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z) *
            ((1 / (4 * Real.pi) : ℝ) *
              (plusTransform φ (s : ℂ) * (Real.sqrt ((m : ℝ) * (M * n : ℕ)) : ℂ) /
                Complex.cosh (Real.pi * (s : ℂ)) *
                (starRingEnd ℂ) (D.ρE d Cusp.inf m s) *
                D.ρE d Cusp.one ((M * n : ℕ) : ℤ) s))
      · exact sum_sum_sum_rot Ms Ns _
      · refine Finset.sum_congr rfl fun d _ => ?_
        exact sum_sum_integral Ms Ns _ fun m hm n hn =>
          ((hkuz m hm n hn).2.2.1 d).const_mul ((1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z))
    · exact sum_sum_tsum Ms Ns _ fun m hm n hn =>
        (hkuz m hm n hn).1.mul_left ((1 : ℂ) * β n * e (-((M * n : ℕ) : ℝ) / z))
  rw [hgeom_eq]
  have hholo_le : ‖∑' k, Hk_tot k‖ ≤ 104 * 10 ^ 12 * Sbase :=
    reg_to_Sbase hY₀ hV hK_exc hP Ms Ns β hMs_card
      (holo_regular_bound D hA.bessel hA.eisL2 hE hP hL Ms Ns M (fun _ => 1) β
        hMs hNs hM_pos hMz hMNs).2
  have heis_le : ‖EisSum‖ ≤ 104 * 10 ^ 12 * Sbase := by
    have hraw := eis_regular_bound D hA.bessel hA.eisL2 true hE hP hL Ms Ns M (fun _ => 1) β
      hMs hNs hM_pos hMz hMNs (by simpa only [↓reduceIte] using hEis_int)
    simp only [↓reduceIte] at hraw
    exact reg_to_Sbase hY₀ hV hK_exc hP Ms Ns β hMs_card hraw
  have hcoeff_same : ((104 * 10 ^ 12 : ℝ) + 104 * 10 ^ 12) + (104 * 10 ^ 12 + 12 * 10 ^ 10) ≤
      32 * 10 ^ 13 := by norm_num
  have hgoal_eq : 32 * 10 ^ 13 * Sbase =
      32 * 10 ^ 13 * Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
        ((1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|) + Real.log (3 + 4 * Y₀)) *
        (1 + K_exc ^ (7 / 32 : ℝ)) *
        (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
    simp only [Sbase, ← mul_assoc]
  rw [← hgoal_eq]
  calc ‖(∑' k, Hk_tot k) + EisSum + MaassSum‖
      ≤ ‖(∑' k, Hk_tot k) + EisSum‖ + ‖MaassSum‖ := norm_add_le _ _
    _ ≤ (‖∑' k, Hk_tot k‖ + ‖EisSum‖) + ‖MaassSum‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (104 * 10 ^ 12 * Sbase + 104 * 10 ^ 12 * Sbase) + (104 * 10 ^ 12 + 12 * 10 ^ 10) * Sbase :=
        add_le_add (add_le_add hholo_le heis_le) hM_tot_le
    _ = (((104 * 10 ^ 12 : ℝ) + 104 * 10 ^ 12) + (104 * 10 ^ 12 + 12 * 10 ^ 10)) * Sbase := by
        rw [← add_mul, ← add_mul]
    _ ≤ 32 * 10 ^ 13 * Sbase := mul_le_mul_of_nonneg_right hcoeff_same hSbase_nn

theorem single_level_spectral_bound {z : ℕ} (hz : 0 < z) (D : SpectralData z)
    (hA : MidFreqAnalyticHyp) (same : Bool)
    {φ : ℝ → ℂ} {Y₀ V P L K_exc : ℝ}
    (hY₀ : 0 < Y₀) (hE : EulerBound φ (Y₀ / 4) (4 * Y₀) V)
    (hP : 1 / 2 ≤ P) (hL : 1 / 2 ≤ L) (hK_exc : 1 ≤ K_exc)
    (hRatio : (Y₀ / 4)⁻¹ / Real.sqrt (max 1 ((z : ℝ) / P) * max 1 ((z : ℝ) / L)) ≤ K_exc)
    (Ms Ns : Finset ℕ) (M : ℕ) (β : ℕ → ℂ)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hNs : ∀ n ∈ Ns, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L)
    (hM_pos : 0 < M) (hMz : M.Coprime z) (hMNs : ∀ n ∈ Ns, M.Coprime n) :
    let E := 1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|
    ‖∑ m ∈ Ms, ∑ n ∈ Ns,
        β n * e (if same then -((M * n : ℕ) : ℝ) / z else ((M * n : ℕ) : ℝ) / z) *
          ∑' c : ℕ, kuzGeomTerm z φ m (if same then ((M * n : ℕ) : ℤ) else -((M * n : ℕ) : ℤ)) c‖ ≤
      32 * 10 ^ 13 * Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
        (E + Real.log (3 + 4 * Y₀)) * (1 + K_exc ^ (7 / 32 : ℝ)) *
        (tauR M * (M : ℝ) ^ (7 / 64 : ℝ)) *
        Real.sqrt ((1 + P / z) * (1 + L / z)) *
        Real.sqrt (2 * P) * Real.sqrt (∑ n ∈ Ns, ‖β n‖ ^ 2) := by
  intro E
  have hMs_pos : ∀ m ∈ Ms, 0 < m := fun m hm => by
    have : (0 : ℝ) < (m : ℝ) := by linarith [(hMs m hm).1]
    exact_mod_cast this
  have hNs_pos : ∀ n ∈ Ns, 0 < n := fun n hn => by
    have : (0 : ℝ) < (n : ℝ) := by linarith [(hNs n hn).1]
    exact_mod_cast this
  have hMs_card : (∑ _m ∈ Ms, ‖(1 : ℂ)‖ ^ 2) ≤ 2 * P := by
    simp only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : Ms ⊆ Icc 1 ⌊2 * P⌋₊ := fun m hm =>
      mem_Icc.2 ⟨hMs_pos m hm, Nat.le_floor (hMs m hm).2⟩
    have hle : (Ms.card : ℝ) ≤ ((Icc 1 ⌊2 * P⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard : (Icc 1 ⌊2 * P⌋₊).card = ⌊2 * P⌋₊ := by simp
    rw [hcard] at hle
    exact hle.trans (Nat.floor_le (by linarith))
  cases same
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      single_level_opp hz D hA hY₀ hE hP hL hK_exc hRatio Ms Ns M β
        hMs hNs hM_pos hMz hMNs hMs_pos hNs_pos hMs_card
  · simpa only [↓reduceIte] using
      single_level_same hz D hA hY₀ hE hP hL hK_exc hRatio Ms Ns M β
        hMs hNs hM_pos hMz hMNs hMs_pos hNs_pos hMs_card

/-! ### Sum over levels `z` for a fixed `A`-smooth part `ν`, then over `ν` -/

private theorem separatedCell_nu_bound (hS : SpectralPremises) (hA : MidFreqAnalyticHyp)
    {a ε sgn : ℤ} {Y Z C D P V : ℝ} {Sβ' : Finset (ℤ × ℕ)} {β : ℤ × ℕ → ℂ} {Ms' : Finset ℕ}
    {φ : ℝ → ℂ} {ν : ℕ}
    (ha : a ≠ 0) (hε : ε = 1 ∨ ε = -1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hY : 1 / 2 ≤ Y) (hZ : 1 / 2 ≤ Z) (hC : 1 / 2 ≤ C) (hD : 1 / 2 ≤ D) (hP : 1 / 2 ≤ P)
    (hSβ' : ∀ uz ∈ Sβ', Y < |(uz.1 : ℝ)| ∧ |(uz.1 : ℝ)| ≤ 2 * Y ∧ Z < uz.2 ∧ (uz.2 : ℝ) ≤ 2 * Z ∧
      uz.2.Coprime a.natAbs ∧ 0 < sgn * uz.1)
    (hMs' : ∀ m ∈ Ms', P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hE : EulerBound φ
      (4 * Real.pi * Real.sqrt ((a.natAbs : ℝ) * P * Y) / (C * Real.sqrt Z) / 4)
      (4 * (4 * Real.pi * Real.sqrt ((a.natAbs : ℝ) * P * Y) / (C * Real.sqrt Z))) V)
    (hν_pos : 0 < ν) (hν_pf : ν.primeFactors ⊆ a.natAbs.primeFactors)
    (hSβ'_ν : ∀ uz ∈ Sβ', (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime a.natAbs) :
    let A := a.natAbs
    let Y₀ := 4 * Real.pi * Real.sqrt ((A : ℝ) * P * Y) / (C * Real.sqrt Z)
    ‖separatedCellSum a ε C D Sβ' β Ms' φ‖ ≤
      10 ^ 17 * D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
        (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀)) *
        (1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ)) *
        Real.sqrt (1 + P / Z) *
        tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) *
        Real.sqrt (1 + Y / ((ν : ℝ) * Z)) *
        Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2) * V := by
  intro A Y₀
  have hA_pos : 0 < A := Int.natAbs_pos.2 ha
  have hA_ne : A ≠ 0 := hA_pos.ne'
  have hY₀_pos : 0 < Y₀ := by simp only [Y₀]; positivity
  have hV : 0 ≤ V := hE.2.2.2.1
  set E := 1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|
  set K_exc := max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))
  have hK_exc : 1 ≤ K_exc := le_max_left _ _
  have hE1 : 1 ≤ E := by
    simp only [E]
    linarith [le_trans (abs_nonneg (Real.log (Y₀ / 4)))
      (le_max_left |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|)]
  have hlog3 : 0 ≤ Real.log (3 + 4 * Y₀) := Real.log_nonneg (by linarith)
  -- If `Sβ'` is empty, the LHS is 0 ≤ RHS!
  by_cases hempty : Sβ' = ∅
  · subst hempty
    simp only [separatedCellSum, Finset.sum_empty, norm_zero]
    have hE_nn : 0 ≤ E + Real.log (3 + 4 * Y₀) := by linarith
    have hK_nn : 0 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by positivity
    have htau_nn : 0 ≤ tauR (A * ν) := Nat.cast_nonneg _
    positivity
  -- Otherwise `Sβ'.Nonempty`, so `1 / 2 ≤ Y / ν`!
  obtain ⟨uz₀, huz₀⟩ := Finset.nonempty_iff_ne_empty.2 hempty
  set L : ℝ := Y / (ν : ℝ)
  have hL : 1 / 2 ≤ L := by
    have h1 := hSβ' uz₀ huz₀
    have h2 := hSβ'_ν uz₀ huz₀
    have hdvd : ν ∣ uz₀.1.natAbs := Int.natCast_dvd.1 h2.1
    have hu_gt : Y < (uz₀.1.natAbs : ℝ) := by
      have : (uz₀.1.natAbs : ℝ) = |(uz₀.1 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith [h1.1]
    have hu_le : (uz₀.1.natAbs : ℝ) ≤ 2 * Y := by
      have : (uz₀.1.natAbs : ℝ) = |(uz₀.1 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith [h1.2.1]
    have hq_pos : 0 < uz₀.1.natAbs / ν := by
      by_contra h0
      have h0' : uz₀.1.natAbs / ν = 0 := Nat.eq_zero_of_not_pos h0
      have hmul : ν * (uz₀.1.natAbs / ν) = uz₀.1.natAbs := Nat.mul_div_cancel' hdvd
      rw [h0', mul_zero] at hmul
      rw [← hmul, Nat.cast_zero] at hu_gt
      linarith
    have hq_ge1 : (1 : ℝ) ≤ ((uz₀.1.natAbs / ν : ℕ) : ℝ) := by exact_mod_cast hq_pos
    have hmulR : (ν : ℝ) * ((uz₀.1.natAbs / ν : ℕ) : ℝ) = (uz₀.1.natAbs : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
    rw [show L = Y / (ν : ℝ) from rfl, le_div_iff₀ hνR]
    nlinarith only [hq_ge1, hmulR, hu_le, hνR]
  -- Determine `same : Bool` from the fixed sign of `a * u` vs `ε`
  let sgnA : ℤ := if 0 < a then 1 else -1
  let σ : ℤ := sgnA * sgn
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp only [σ, sgnA]
    rcases hsgn with rfl | rfl <;> split_ifs <;> simp
  let same : Bool := decide (σ = ε)
  have hsign_au : ∀ uz ∈ Sβ', a * uz.1 = (if same then ε else -ε) * ((A * uz.1.natAbs : ℕ) : ℤ) := by
    intro uz huz
    have hu_sgn : 0 < sgn * uz.1 := (hSβ' uz huz).2.2.2.2.2
    have hu_eq : uz.1 = sgn * (uz.1.natAbs : ℤ) := by
      rcases hsgn with rfl | rfl
      · simp only [one_mul] at hu_sgn ⊢; exact (Int.natAbs_of_nonneg hu_sgn.le).symm
      · simp only [neg_mul, one_mul, Left.neg_pos_iff] at hu_sgn
        have hpos : 0 ≤ -uz.1 := by omega
        have hna : ((-uz.1).natAbs : ℤ) = -uz.1 := Int.natAbs_of_nonneg hpos
        rw [Int.natAbs_neg] at hna; omega
    have ha_eq : a = sgnA * (A : ℤ) := by
      dsimp only [sgnA, A]
      split_ifs with h
      · simp only [one_mul]; exact (Int.natAbs_of_nonneg h.le).symm
      · have hneg : a < 0 := lt_of_le_of_ne (not_lt.1 h) ha
        have hna : ((-a).natAbs : ℤ) = -a := Int.natAbs_of_nonneg (by omega)
        rw [Int.natAbs_neg] at hna; linarith
    have hσε : σ = if same then ε else -ε := by
      dsimp only [same]
      by_cases h : σ = ε
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases hσ with h1 | h1 <;> rcases hε with h2 | h2 <;> omega
    calc a * uz.1 = (sgnA * (A : ℤ)) * (sgn * (uz.1.natAbs : ℤ)) := by rw [← ha_eq, ← hu_eq]
      _ = σ * ((A * uz.1.natAbs : ℕ) : ℤ) := by simp only [σ, Nat.cast_mul]; ring
      _ = (if same then ε else -ε) * ((A * uz.1.natAbs : ℕ) : ℤ) := by rw [hσε]
  -- Partition `Sβ'` by `z = uz.2`
  set Zs : Finset ℕ := Sβ'.image Prod.snd
  let fiber : ℕ → Finset (ℤ × ℕ) := fun z => Sβ'.filter (fun uz => uz.2 = z)
  let NsOf : ℕ → Finset ℕ := fun z => (fiber z).image (fun uz => uz.1.natAbs / ν)
  let βOf : ℕ → ℕ → ℂ := fun z n => β (sgn * ((ν * n : ℕ) : ℤ), z)
  have hsep_split : separatedCellSum a ε C D Sβ' β Ms' φ =
      ∑ z ∈ Zs, ((D * Real.sqrt (z : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ Ms', ∑ n ∈ NsOf z,
          βOf z n * e (if same then -(((A * ν) * n : ℕ) : ℝ) / z else (((A * ν) * n : ℕ) : ℝ) / z) *
            ∑' c : ℕ, kuzGeomTerm z φ m
              (if same then (((A * ν) * n : ℕ) : ℤ) else -(((A * ν) * n : ℕ) : ℤ)) c := by
    unfold separatedCellSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Zs)
      (fun uz huz => mem_image_of_mem _ huz)]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨uz1, huz1, rfl⟩ := mem_image.1 hz
    set z0 := uz1.2
    have hz0_gt : Z < (z0 : ℝ) := (hSβ' uz1 huz1).2.2.1
    have hz0_pos : 0 < z0 := by
      have : (0 : ℝ) < (z0 : ℝ) := by linarith
      exact_mod_cast this
    -- Map `uz ↦ uz.1.natAbs / ν` is injective on `fiber z0`
    have hinj : Set.InjOn (fun uz : ℤ × ℕ => uz.1.natAbs / ν) (fiber z0 : Set (ℤ × ℕ)) := by
      intro x hx y hy heq
      have hx' := mem_filter.1 hx
      have hy' := mem_filter.1 hy
      have hxz : x.2 = z0 := hx'.2
      have hyz : y.2 = z0 := hy'.2
      have hxdvd : ν ∣ x.1.natAbs := Int.natCast_dvd.1 (hSβ'_ν x hx'.1).1
      have hydvd : ν ∣ y.1.natAbs := Int.natCast_dvd.1 (hSβ'_ν y hy'.1).1
      have hna : x.1.natAbs = y.1.natAbs := by
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hxdvd, ← Nat.mul_div_cancel' hydvd, heq]
      have hxs : 0 < sgn * x.1 := (hSβ' x hx'.1).2.2.2.2.2
      have hys : 0 < sgn * y.1 := (hSβ' y hy'.1).2.2.2.2.2
      have hx1 : x.1 = y.1 := by
        rcases hsgn with rfl | rfl
        · simp only [one_mul] at hxs hys
          have h1 : (x.1.natAbs : ℤ) = x.1 := Int.natAbs_of_nonneg hxs.le
          have h2 : (y.1.natAbs : ℤ) = y.1 := Int.natAbs_of_nonneg hys.le
          omega
        · simp only [neg_mul, one_mul, Left.neg_pos_iff] at hxs hys
          have h1 : (x.1.natAbs : ℤ) = -x.1 := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
          have h2 : (y.1.natAbs : ℤ) = -y.1 := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
          omega
      exact Prod.ext hx1 (hxz.trans hyz.symm)
    -- Rewrite the RHS sum over `n ∈ NsOf z0` as a sum over `uz ∈ fiber z0`
    rw [Finset.sum_comm, Finset.mul_sum]
    dsimp only [NsOf]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun uz huz => ?_
    have huz' := mem_filter.1 huz
    have huz_Sβ := huz'.1
    have huz_z : uz.2 = z0 := huz'.2
    have hdvd : ν ∣ uz.1.natAbs := Int.natCast_dvd.1 (hSβ'_ν uz huz_Sβ).1
    have hu_mul : ν * (uz.1.natAbs / ν) = uz.1.natAbs := Nat.mul_div_cancel' hdvd
    have hAν_mul : (A * ν) * (uz.1.natAbs / ν) = A * uz.1.natAbs := by
      rw [mul_assoc, hu_mul]
    have hβ_eq : βOf z0 (uz.1.natAbs / ν) = β uz := by
      dsimp only [βOf]
      congr 1
      refine Prod.ext ?_ huz_z.symm
      rw [hu_mul]
      have hus := (hSβ' uz huz_Sβ).2.2.2.2.2
      rcases hsgn with rfl | rfl
      · simp only [one_mul] at hus ⊢; exact Int.natAbs_of_nonneg hus.le
      · simp only [neg_mul, one_mul, Left.neg_pos_iff] at hus ⊢
        have h1 : (uz.1.natAbs : ℤ) = -uz.1 := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
        omega
    rw [hβ_eq, huz_z]
    -- Push `∑ m ∈ Ms'` outside `∑ c` on LHS
    have hswap : β uz * ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
        (if c.Coprime z0 then
          ∑ m ∈ Ms', ((D / c : ℝ) : ℂ) *
            φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((A : ℝ) * (uz.1.natAbs : ℝ))) /
              ((c : ℝ) * Real.sqrt (z0 : ℝ))) *
            poissonKl (a * uz.1) z0 c (ε * (m : ℤ))
        else 0) =
        ∑ m ∈ Ms', β uz * ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
          if c.Coprime z0 then
            ((D / c : ℝ) : ℂ) *
              φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((A : ℝ) * (uz.1.natAbs : ℝ))) /
                ((c : ℝ) * Real.sqrt (z0 : ℝ))) *
              poissonKl (a * uz.1) z0 c (ε * (m : ℤ))
          else 0 := by
      rw [Finset.mul_sum]
      trans ∑ c ∈ Icc 1 ⌊8 * C⌋₊, ∑ m ∈ Ms',
          β uz * if c.Coprime z0 then
            ((D / c : ℝ) : ℂ) *
              φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((A : ℝ) * (uz.1.natAbs : ℝ))) /
                ((c : ℝ) * Real.sqrt (z0 : ℝ))) *
              poissonKl (a * uz.1) z0 c (ε * (m : ℤ))
          else 0
      · refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hcop : c.Coprime z0
        · rw [ite_eq_left_iff.2 (fun h => absurd hcop h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [ite_eq_left_iff.2 (fun h => absurd hcop h)]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hcop), mul_zero]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [ite_eq_right_iff.2 (fun h => absurd h hcop), mul_zero]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    rw [hswap]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hMn_bound : 4 * Real.pi * Real.sqrt ((m : ℝ) * (((A * ν) * (uz.1.natAbs / ν) : ℕ) : ℝ)) /
        Real.sqrt (z0 : ℝ) ≤ 2 * C * Y₀ := by
      rw [hAν_mul]
      have hm_le : (m : ℝ) ≤ 2 * P := (hMs' m hm).2
      have hu_le : (uz.1.natAbs : ℝ) ≤ 2 * Y := by
        have : (uz.1.natAbs : ℝ) = |(uz.1 : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        linarith [(hSβ' uz huz_Sβ).2.1]
      have hsq_le : Real.sqrt ((m : ℝ) * ((A * uz.1.natAbs : ℕ) : ℝ)) ≤
          2 * Real.sqrt ((A : ℝ) * P * Y) := by
        have h1 : (m : ℝ) * ((A * uz.1.natAbs : ℕ) : ℝ) ≤ 4 * ((A : ℝ) * P * Y) := by
          push_cast
          have h2 : (m : ℝ) * (uz.1.natAbs : ℝ) ≤ (2 * P) * (2 * Y) :=
            mul_le_mul hm_le hu_le (Nat.cast_nonneg _) (by linarith)
          have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
          nlinarith only [h2, hA_nn]
        calc Real.sqrt ((m : ℝ) * ((A * uz.1.natAbs : ℕ) : ℝ))
            ≤ Real.sqrt (4 * ((A : ℝ) * P * Y)) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt ((A : ℝ) * P * Y) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsz_ge : Real.sqrt Z ≤ Real.sqrt (z0 : ℝ) := Real.sqrt_le_sqrt hz0_gt.le
      calc 4 * Real.pi * Real.sqrt ((m : ℝ) * ((A * uz.1.natAbs : ℕ) : ℝ)) / Real.sqrt (z0 : ℝ)
          ≤ 4 * Real.pi * (2 * Real.sqrt ((A : ℝ) * P * Y)) / Real.sqrt Z := by
            exact div_le_div₀ (by positivity) (by gcongr) (Real.sqrt_pos.2 (by linarith)) hsz_ge
        _ = 2 * C * Y₀ := by
            simp only [Y₀]
            have hCne : C ≠ 0 := by linarith
            field_simp
    have hcsum := c_sum_eq_tsum_kuzGeom (D := D) hz0_pos hE hY₀_pos hMn_bound same
    have hkl_rew : ∀ c ∈ Icc 1 ⌊8 * C⌋₊,
        (if c.Coprime z0 then
          ((D / c : ℝ) : ℂ) *
            φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((A : ℝ) * (uz.1.natAbs : ℝ))) /
              ((c : ℝ) * Real.sqrt (z0 : ℝ))) *
            poissonKl (a * uz.1) z0 c (ε * (m : ℤ))
        else 0) =
        e (if same then -(((A * ν) * (uz.1.natAbs / ν) : ℕ) : ℝ) / z0
            else (((A * ν) * (uz.1.natAbs / ν) : ℕ) : ℝ) / z0) *
          (if c.Coprime z0 then
            ((D / c : ℝ) : ℂ) *
              φ (4 * Real.pi * Real.sqrt ((m : ℝ) * (((A * ν) * (uz.1.natAbs / ν) : ℕ) : ℝ)) /
                ((c : ℝ) * Real.sqrt (z0 : ℝ))) *
              klInfOne z0 m
                (if same then (((A * ν) * (uz.1.natAbs / ν) : ℕ) : ℤ)
                  else -(((A * ν) * (uz.1.natAbs / ν) : ℕ) : ℤ)) c
          else 0) := by
      intro c hc
      have hc_pos : 0 < c := (mem_Icc.1 hc).1
      by_cases hcop : c.Coprime z0
      · rw [ite_eq_left_iff.2 (fun h => absurd hcop h), ite_eq_left_iff.2 (fun h => absurd hcop h)]
        rw [hsign_au uz huz_Sβ, ← hAν_mul]
        have hcast_mul : (((A * ν) * (uz.1.natAbs / ν) : ℕ) : ℝ) =
            (A : ℝ) * (uz.1.natAbs : ℝ) := by
          rw [hAν_mul]; push_cast; ring
        rw [hcast_mul]
        cases same
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [poissonKl_opp_of_klEq hA.klEq hc_pos hcop hε, ← hcast_mul]; ring
        · simp only [↓reduceIte]
          rw [poissonKl_same_of_klEq hA.klEq hc_pos hcop hε, ← hcast_mul]; ring
      · simp [hcop]
    rw [Finset.sum_congr rfl hkl_rew, ← Finset.mul_sum, hcsum]
    ring
  -- Now bound each `z ∈ Zs` using `single_level_spectral_bound`, then sum over `z` by CS!
  rw [hsep_split]
  set M_fac : ℝ := 32 * 10 ^ 13 * Real.log 16 * V * (1 + 4 * Y₀) ^ 2 *
    (E + Real.log (3 + 4 * Y₀)) * (1 + K_exc ^ (7 / 32 : ℝ)) *
    (tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ)) *
    Real.sqrt ((1 + P / Z) * (1 + L / Z)) * Real.sqrt (2 * P)
  have hMfac_nn : 0 ≤ M_fac := by
    have hE_nn : 0 ≤ E + Real.log (3 + 4 * Y₀) := by linarith
    have hK_nn : 0 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by positivity
    have htau_nn : 0 ≤ tauR (A * ν) := Nat.cast_nonneg _
    have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    unfold M_fac; positivity
  have hz_bound : ∀ z ∈ Zs,
      ‖((D * Real.sqrt (z : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ Ms', ∑ n ∈ NsOf z,
          βOf z n * e (if same then -(((A * ν) * n : ℕ) : ℝ) / z else (((A * ν) * n : ℕ) : ℝ) / z) *
            ∑' c : ℕ, kuzGeomTerm z φ m
              (if same then (((A * ν) * n : ℕ) : ℤ) else -(((A * ν) * n : ℕ) : ℤ)) c‖ ≤
      (D * Real.sqrt (2 * Z) * M_fac) * Real.sqrt (∑ n ∈ NsOf z, ‖βOf z n‖ ^ 2) := by
    intro z hz
    obtain ⟨uz1, huz1, rfl⟩ := mem_image.1 hz
    set z0 := uz1.2
    have hz_gt : Z < (z0 : ℝ) := (hSβ' uz1 huz1).2.2.1
    have hz_le : (z0 : ℝ) ≤ 2 * Z := (hSβ' uz1 huz1).2.2.2.1
    have hz_copA : z0.Coprime A := (hSβ' uz1 huz1).2.2.2.2.1
    have hz_pos : 0 < z0 := by
      have : (0 : ℝ) < (z0 : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨D_spec⟩ := hS.data z0 hz_pos
    have hM_pos : 0 < A * ν := mul_pos hA_pos hν_pos
    have hMz : (A * ν).Coprime z0 :=
      (hz_copA.symm).mul_left (coprime_of_primeFactors_subset hν_pos.ne' hν_pf hz_copA.symm)
    have hNs_props : ∀ n ∈ NsOf z0, L < (n : ℝ) ∧ (n : ℝ) ≤ 2 * L := by
      intro n hn
      obtain ⟨uz, huz, rfl⟩ := mem_image.1 hn
      have huzS := (mem_filter.1 huz).1
      have hdvd : ν ∣ uz.1.natAbs := Int.natCast_dvd.1 (hSβ'_ν uz huzS).1
      have hmul : (ν : ℝ) * ((uz.1.natAbs / ν : ℕ) : ℝ) = (uz.1.natAbs : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hcast : (uz.1.natAbs : ℝ) = |(uz.1 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
      have h1 := (hSβ' uz huzS).1
      have h2 := (hSβ' uz huzS).2.1
      rw [← hcast] at h1 h2
      constructor
      · rw [show L = Y / (ν : ℝ) from rfl, div_lt_iff₀ hνR]; linarith
      · rw [show 2 * L = (2 * Y) / (ν : ℝ) from by simp only [L]; ring, le_div_iff₀ hνR]; linarith
    have hMNs : ∀ n ∈ NsOf z0, (A * ν).Coprime n := by
      intro n hn
      obtain ⟨uz, huz, rfl⟩ := mem_image.1 hn
      have huzS := (mem_filter.1 huz).1
      have hcopA : (uz.1.natAbs / ν).Coprime A := (hSβ'_ν uz huzS).2
      exact (hcopA.symm).mul_left (coprime_of_primeFactors_subset hν_pos.ne' hν_pf hcopA.symm)
    have hRatio : (Y₀ / 4)⁻¹ / Real.sqrt (max 1 ((z0 : ℝ) / P) * max 1 ((z0 : ℝ) / L)) ≤ K_exc := by
      have hXm : (z0 : ℝ) / P ≤ max 1 ((z0 : ℝ) / P) := le_max_right _ _
      have hXn : (z0 : ℝ) / L ≤ max 1 ((z0 : ℝ) / L) := le_max_right _ _
      have hprod_ge : ((z0 : ℝ) / P) * ((z0 : ℝ) / L) ≤
          max 1 ((z0 : ℝ) / P) * max 1 ((z0 : ℝ) / L) :=
        mul_le_mul hXm hXn (by positivity) (by positivity)
      have hsqrt_ge : (z0 : ℝ) * Real.sqrt ((ν : ℝ) / (P * Y)) ≤
          Real.sqrt (max 1 ((z0 : ℝ) / P) * max 1 ((z0 : ℝ) / L)) := by
        have hrew : ((z0 : ℝ) / P) * ((z0 : ℝ) / L) = (z0 : ℝ) ^ 2 * ((ν : ℝ) / (P * Y)) := by
          simp only [L]
          have hνne : (ν : ℝ) ≠ 0 := by positivity
          have hPne : P ≠ 0 := by linarith
          have hYne : Y ≠ 0 := by linarith
          field_simp [hνne, hPne, hYne]
        calc (z0 : ℝ) * Real.sqrt ((ν : ℝ) / (P * Y))
            = Real.sqrt ((z0 : ℝ) ^ 2 * ((ν : ℝ) / (P * Y))) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
          _ = Real.sqrt (((z0 : ℝ) / P) * ((z0 : ℝ) / L)) := by rw [← hrew]
          _ ≤ Real.sqrt (max 1 ((z0 : ℝ) / P) * max 1 ((z0 : ℝ) / L)) := Real.sqrt_le_sqrt hprod_ge
      have hden_pos : 0 < (z0 : ℝ) * Real.sqrt ((ν : ℝ) / (P * Y)) := by positivity
      have hstep1 : (Y₀ / 4)⁻¹ / Real.sqrt (max 1 ((z0 : ℝ) / P) * max 1 ((z0 : ℝ) / L)) ≤
          (Y₀ / 4)⁻¹ / ((z0 : ℝ) * Real.sqrt ((ν : ℝ) / (P * Y))) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hsqrt_ge
      have hstep2 : (Y₀ / 4)⁻¹ / ((z0 : ℝ) * Real.sqrt ((ν : ℝ) / (P * Y))) ≤
          C / (Real.pi * Real.sqrt ((A : ℝ) * Z)) := by
        have hY0inv : (Y₀ / 4)⁻¹ = C * Real.sqrt Z / (Real.pi * Real.sqrt ((A : ℝ) * P * Y)) := by
          simp only [Y₀]; field_simp
        rw [hY0inv, div_div]
        have hsimp : Real.pi * Real.sqrt ((A : ℝ) * P * Y) * ((z0 : ℝ) * Real.sqrt ((ν : ℝ) / (P * Y))) =
            Real.pi * (z0 : ℝ) * Real.sqrt ((A : ℝ) * (ν : ℝ)) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_mul (by positivity)]
          have hP0 : Real.sqrt P ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
          have hY0' : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
          field_simp
        rw [hsimp]
        have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_pos
        have hAν : Real.sqrt (A : ℝ) ≤ Real.sqrt ((A : ℝ) * (ν : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hν1, show (0 : ℝ) ≤ (A : ℝ) from Nat.cast_nonneg A])
        have hzZ : Real.sqrt Z * Real.sqrt Z ≤ (z0 : ℝ) := by
          rw [Real.mul_self_sqrt (by linarith)]; exact hz_gt.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsqZ : Real.sqrt ((A : ℝ) * Z) = Real.sqrt (A : ℝ) * Real.sqrt Z :=
          Real.sqrt_mul (Nat.cast_nonneg A) Z
        rw [hsqZ]
        have h1 : C * Real.sqrt Z * (Real.pi * (Real.sqrt (A : ℝ) * Real.sqrt Z)) =
            (C * Real.pi) * (Real.sqrt Z * Real.sqrt Z) * Real.sqrt (A : ℝ) := by ring
        have h2 : C * (Real.pi * (z0 : ℝ) * Real.sqrt ((A : ℝ) * (ν : ℝ))) =
            (C * Real.pi) * (z0 : ℝ) * Real.sqrt ((A : ℝ) * (ν : ℝ)) := by ring
        rw [h1, h2]
        gcongr
      exact (hstep1.trans hstep2).trans (le_max_right _ _)
    have hsp := single_level_spectral_bound hz_pos D_spec hA same hY₀_pos hE hP hL hK_exc hRatio
      Ms' (NsOf z0) (A * ν) (βOf z0) hMs' hNs_props hM_pos hMz hMNs
    have hPL_le : Real.sqrt ((1 + P / (z0 : ℝ)) * (1 + L / (z0 : ℝ))) ≤
        Real.sqrt ((1 + P / Z) * (1 + L / Z)) := by
      refine Real.sqrt_le_sqrt (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ P) (by linarith : 0 < Z) hz_gt.le]
      · linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ L) (by linarith : 0 < Z) hz_gt.le]
    have hDz : ‖((D * Real.sqrt (z0 : ℝ) : ℝ) : ℂ)‖ ≤ D * Real.sqrt (2 * Z) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz_le) (by linarith)
    rw [norm_mul]
    have hsp' : ‖∑ m ∈ Ms', ∑ n ∈ NsOf z0,
          βOf z0 n * e (if same then -(((A * ν) * n : ℕ) : ℝ) / z0 else (((A * ν) * n : ℕ) : ℝ) / z0) *
            ∑' c : ℕ, kuzGeomTerm z0 φ m
              (if same then (((A * ν) * n : ℕ) : ℤ) else -(((A * ν) * n : ℕ) : ℤ)) c‖ ≤
        M_fac * Real.sqrt (∑ n ∈ NsOf z0, ‖βOf z0 n‖ ^ 2) := by
      refine hsp.trans ?_
      have hE_nn : 0 ≤ E + Real.log (3 + 4 * Y₀) := by linarith
      have hK_nn : 0 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by positivity
      have htau_nn : 0 ≤ tauR (A * ν) := Nat.cast_nonneg _
      have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      simp only [M_fac]; gcongr
    calc ‖((D * Real.sqrt (z0 : ℝ) : ℝ) : ℂ)‖ * ‖_‖
        ≤ (D * Real.sqrt (2 * Z)) * (M_fac * Real.sqrt (∑ n ∈ NsOf z0, ‖βOf z0 n‖ ^ 2)) :=
          mul_le_mul hDz hsp' (norm_nonneg _) (by positivity)
      _ = (D * Real.sqrt (2 * Z) * M_fac) * Real.sqrt (∑ n ∈ NsOf z0, ‖βOf z0 n‖ ^ 2) := by ring
  -- Sum over `z ∈ Zs` and apply Cauchy–Schwarz!
  have hZs_card : (Zs.card : ℝ) ≤ 2 * Z := by
    have hsub : Zs ⊆ Icc 1 ⌊2 * Z⌋₊ := by
      intro z hz
      obtain ⟨uz, huz, rfl⟩ := mem_image.1 hz
      have h1 : (0 : ℝ) < (uz.2 : ℝ) := by linarith [(hSβ' uz huz).2.2.1]
      exact mem_Icc.2 ⟨by exact_mod_cast h1, Nat.le_floor (hSβ' uz huz).2.2.2.1⟩
    have hle : (Zs.card : ℝ) ≤ ((Icc 1 ⌊2 * Z⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard : (Icc 1 ⌊2 * Z⌋₊).card = ⌊2 * Z⌋₊ := by simp
    rw [hcard] at hle
    exact hle.trans (Nat.floor_le (by linarith))
  have hB2_sum : ∑ z ∈ Zs, ∑ n ∈ NsOf z, ‖βOf z n‖ ^ 2 = ∑ uz ∈ Sβ', ‖β uz‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Zs)
      (fun uz huz => mem_image_of_mem _ huz)]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨uz1, huz1, rfl⟩ := mem_image.1 hz
    set z0 := uz1.2
    have hinj : Set.InjOn (fun uz : ℤ × ℕ => uz.1.natAbs / ν) (fiber z0 : Set (ℤ × ℕ)) := by
      intro x hx y hy heq
      have hx' := mem_filter.1 hx
      have hy' := mem_filter.1 hy
      have hxdvd : ν ∣ x.1.natAbs := Int.natCast_dvd.1 (hSβ'_ν x hx'.1).1
      have hydvd : ν ∣ y.1.natAbs := Int.natCast_dvd.1 (hSβ'_ν y hy'.1).1
      have hna : x.1.natAbs = y.1.natAbs := by
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hxdvd, ← Nat.mul_div_cancel' hydvd, heq]
      have hxs := (hSβ' x hx'.1).2.2.2.2.2
      have hys := (hSβ' y hy'.1).2.2.2.2.2
      have hx1 : x.1 = y.1 := by
        rcases hsgn with rfl | rfl
        · simp only [one_mul] at hxs hys
          have h1 := Int.natAbs_of_nonneg hxs.le
          have h2 := Int.natAbs_of_nonneg hys.le
          omega
        · simp only [neg_mul, one_mul, Left.neg_pos_iff] at hxs hys
          have h1 : (x.1.natAbs : ℤ) = -x.1 := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
          have h2 : (y.1.natAbs : ℤ) = -y.1 := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
          omega
      exact Prod.ext hx1 (hx'.2.trans hy'.2.symm)
    dsimp only [NsOf]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun uz huz => ?_
    have huz' := mem_filter.1 huz
    have hdvd : ν ∣ uz.1.natAbs := Int.natCast_dvd.1 (hSβ'_ν uz huz'.1).1
    have hu_mul : ν * (uz.1.natAbs / ν) = uz.1.natAbs := Nat.mul_div_cancel' hdvd
    dsimp only [βOf]
    congr 2
    congr 1
    refine Prod.ext ?_ huz'.2.symm
    rw [hu_mul]
    have hus := (hSβ' uz huz'.1).2.2.2.2.2
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hus ⊢; exact Int.natAbs_of_nonneg hus.le
    · simp only [neg_mul, one_mul, Left.neg_pos_iff] at hus ⊢
      have h1 : (uz.1.natAbs : ℤ) = -uz.1 := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
      omega
  have hcs_z : ∑ z ∈ Zs, Real.sqrt (∑ n ∈ NsOf z, ‖βOf z n‖ ^ 2) ≤
      Real.sqrt (2 * Z) * Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2) := by
    have h1 := cs_finset_sum Zs (fun _ => (1 : ℝ)) (fun z => Real.sqrt (∑ n ∈ NsOf z, ‖βOf z n‖ ^ 2))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hsq : ∑ z ∈ Zs, Real.sqrt (∑ n ∈ NsOf z, ‖βOf z n‖ ^ 2) ^ 2 = ∑ uz ∈ Sβ', ‖β uz‖ ^ 2 := by
      rw [← hB2_sum]
      refine Finset.sum_congr rfl fun z _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hZs_card) (Real.sqrt_nonneg _))
  -- Combine constants: `2 * √2 * (32 * 10^13) * log 16 ≤ 10^17`
  have hnum_const : 2 * Real.sqrt 2 * (32 * 10 ^ 13 * Real.log 16) ≤ 10 ^ 17 := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hlog16_le : Real.log 16 ≤ 4 := by
      have h16 : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      push_cast; linarith
    have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    nlinarith only [hsq2, hlog16_le, hlog16_nn, Real.sqrt_nonneg 2]
  have hL_div : L / Z = Y / ((ν : ℝ) * Z) := by simp only [L]; ring
  calc ‖∑ z ∈ Zs, _‖
      ≤ ∑ z ∈ Zs, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ Zs, (D * Real.sqrt (2 * Z) * M_fac) * Real.sqrt (∑ n ∈ NsOf z, ‖βOf z n‖ ^ 2) :=
        Finset.sum_le_sum hz_bound
    _ = (D * Real.sqrt (2 * Z) * M_fac) * ∑ z ∈ Zs, Real.sqrt (∑ n ∈ NsOf z, ‖βOf z n‖ ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (D * Real.sqrt (2 * Z) * M_fac) * (Real.sqrt (2 * Z) * Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_z (by positivity)
    _ = (2 * Real.sqrt 2 * (32 * 10 ^ 13 * Real.log 16)) *
        (D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
          (E + Real.log (3 + 4 * Y₀)) * (1 + K_exc ^ (7 / 32 : ℝ)) *
          Real.sqrt (1 + P / Z) * tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) *
          Real.sqrt (1 + Y / ((ν : ℝ) * Z)) * Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2) * V) := by
        have hZsq : Real.sqrt (2 * Z) * Real.sqrt (2 * Z) = 2 * Z := Real.mul_self_sqrt (by linarith)
        have hPsq : Real.sqrt (2 * P) = Real.sqrt 2 * Real.sqrt P := Real.sqrt_mul (by norm_num) P
        have hPLsq : Real.sqrt ((1 + P / Z) * (1 + L / Z)) =
            Real.sqrt (1 + P / Z) * Real.sqrt (1 + Y / ((ν : ℝ) * Z)) := by
          rw [hL_div, Real.sqrt_mul (by positivity)]
        calc (D * Real.sqrt (2 * Z) * M_fac) * (Real.sqrt (2 * Z) * Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2))
            = D * (Real.sqrt (2 * Z) * Real.sqrt (2 * Z)) * M_fac * Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2) := by ring
          _ = D * (2 * Z) * M_fac * Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2) := by rw [hZsq]
          _ = _ := by simp only [M_fac]; rw [hPsq, hPLsq]; ring
    _ ≤ 10 ^ 17 *
        (D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
          (E + Real.log (3 + 4 * Y₀)) * (1 + K_exc ^ (7 / 32 : ℝ)) *
          Real.sqrt (1 + P / Z) * tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) *
          Real.sqrt (1 + Y / ((ν : ℝ) * Z)) * Real.sqrt (∑ uz ∈ Sβ', ‖β uz‖ ^ 2) * V) := by
        refine mul_le_mul_of_nonneg_right hnum_const ?_
        have hE_nn : 0 ≤ E + Real.log (3 + 4 * Y₀) := by linarith
        have hK_nn : 0 ≤ 1 + K_exc ^ (7 / 32 : ℝ) := by positivity
        have htau_nn : 0 ≤ tauR (A * ν) := Nat.cast_nonneg _
        positivity
    _ = _ := by simp only [E, K_exc]; ring

/-! ### Full assembly: `MidFreqBound ψ₁` from `SpectralPremises` and `MidFreqAnalyticHyp` -/

/-- **Main spectral reduction theorem**: `SpectralPremises` and `MidFreqAnalyticHyp` imply
`MidFreqBound ψ₁`. -/
theorem midFreqBound_of_analyticHyp (hS : SpectralPremises) (hA : MidFreqAnalyticHyp) :
    MidFreqBound ψ₁ := by
  intro a x J Y Z C D sgn Sβ β hH
  obtain ⟨ha, hx, hJ, hY, hZ, hC, hD, hsgn, hSβ⟩ := hH
  set A := a.natAbs
  have hA_ne : A ≠ 0 := (Int.natAbs_pos.2 ha).ne'
  set H := freqCut x J C D
  set TJ := (8 * J * Real.log x) ^ 2
  set Pmax := 5 * C / (2 * D) * TJ
  have hdyad := norm_poissonSum_midFreqs_le ψ₁ a x J C D Sβ β hx hJ hC hD
  refine hdyad.trans ?_
  unfold cellPart
  simp only [dyadicKs] at hdyad ⊢
  have htwo : (2 : ℝ) * ∑ k ∈ (range (⌈Real.logb 2 (2 * Pmax)⌉₊ + 1)).filter
        (fun k => (2 : ℝ) ^ k / 2 < Pmax),
      kernelCell A Y Z C D ((2 : ℝ) ^ k / 2) Sβ β =
      ∑ _ε ∈ ({1, -1} : Finset ℤ), ∑ k ∈ (range (⌈Real.logb 2 (2 * Pmax)⌉₊ + 1)).filter
        (fun k => (2 : ℝ) ^ k / 2 < Pmax),
      kernelCell A Y Z C D ((2 : ℝ) ^ k / 2) Sβ β := by
    rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]; ring
  rw [htwo]
  refine Finset.sum_le_sum fun ε hε => Finset.sum_le_sum fun k _ => ?_
  have hε' : ε = 1 ∨ ε = -1 := by simpa using hε
  set P : ℝ := (2 : ℝ) ^ k / 2
  have hP : 1 / 2 ≤ P := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    simp only [P]; linarith
  set Ms := dyadicBlock H P
  have hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P := fun m hm => (mem_filter.1 hm).2
  set K : ℝ := kernelCell A Y Z C D P Sβ β / 10 ^ 60
  have hK_nn : 0 ≤ K := by
    unfold K kernelCell
    set Y₀ := 4 * Real.pi * Real.sqrt ((A : ℝ) * P * Y) / (C * Real.sqrt Z)
    have hY₀_pos : 0 < Y₀ := by simp only [Y₀]; positivity
    have hlog3 : 0 ≤ Real.log (3 + 4 * Y₀) := Real.log_nonneg (by linarith)
    have hE_nn : 0 ≤ 1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀) := by
      linarith [le_trans (abs_nonneg (Real.log (Y₀ / 4)))
        (le_max_left |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|)]
    have hK_exc_nn : 0 ≤ 1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ) := by
      positivity
    have hsum_nn : 0 ≤ ∑ ν ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun ν => ν.primeFactors ⊆ A.primeFactors),
        tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) * Real.sqrt (1 + Y / ((ν : ℝ) * Z)) *
          Bnu A ν Sβ β :=
      Finset.sum_nonneg fun ν _ => by
        have h1 : 0 ≤ tauR (A * ν) := Nat.cast_nonneg _
        have h2 : 0 ≤ Bnu A ν Sβ β := Real.sqrt_nonneg _
        positivity
    positivity
  have hsep_cell := norm_dyadicCell_le_of_separated (bump_ψ₁ bumpDerivBound_ψ₁) (β := β) ha hε'
    hY hZ hC hD hP hK_nn
    (fun uz huz => ⟨(hSβ uz huz).1, (hSβ uz huz).2.1, (hSβ uz huz).2.2.1, (hSβ uz huz).2.2.2.1⟩)
    hMs (K := K) fun Sβ' Ms' φ V hSβ'_sub hMs'_sub hE => ?_
  · refine hsep_cell.trans_eq ?_
    simp only [K]
    exact mul_div_cancel₀ _ (by positivity)
  · -- Bound `‖separatedCellSum a ε C D Sβ' β Ms' φ‖ ≤ K * V` by partitioning `Sβ'` over `ν`!
    unfold K kernelCell
    set Y₀ := 4 * Real.pi * Real.sqrt ((A : ℝ) * P * Y) / (C * Real.sqrt Z)
    have hpart := sum_Sβ_partition_nu hA_ne hY Sβ'
      (fun uz huz => ⟨(hSβ uz (hSβ'_sub huz)).1, (hSβ uz (hSβ'_sub huz)).2.1⟩)
      (fun uz => β uz * ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
        if c.Coprime uz.2 then
          ∑ m ∈ Ms', ((D / c : ℝ) : ℂ) *
            φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((A : ℝ) * (uz.1.natAbs : ℝ))) /
              ((c : ℝ) * Real.sqrt (uz.2 : ℝ))) *
            poissonKl (a * uz.1) uz.2 c (ε * (m : ℤ))
        else 0)
    change ‖∑ uz ∈ Sβ', _‖ ≤ _
    rw [hpart]
    refine (norm_sum_le _ _).trans ?_
    have hnu_le : ∀ ν ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun ν => ν.primeFactors ⊆ A.primeFactors),
        ‖separatedCellSum a ε C D
          (Sβ'.filter (fun uz => (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime A)) β Ms' φ‖ ≤
        10 ^ 17 * D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
          (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀)) *
          (1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ)) *
          Real.sqrt (1 + P / Z) *
          (tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) *
            Real.sqrt (1 + Y / ((ν : ℝ) * Z)) * Bnu A ν Sβ β) * V := by
      intro ν hν
      have hν_mem := mem_filter.1 hν
      have hν_pos : 0 < ν := (mem_Icc.1 hν_mem.1).1
      have hν_pf : ν.primeFactors ⊆ A.primeFactors := hν_mem.2
      have hbd := separatedCell_nu_bound (β := β) hS hA ha hε' hsgn hY hZ hC hD hP
        (fun uz huz => hSβ uz (hSβ'_sub (mem_filter.1 huz).1))
        (fun m hm => hMs m (hMs'_sub hm)) hE hν_pos hν_pf
        (fun uz huz => (mem_filter.1 huz).2)
      refine hbd.trans ?_
      have hBnu_le : Real.sqrt (∑ uz ∈ Sβ'.filter (fun uz => (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime A),
          ‖β uz‖ ^ 2) ≤ Bnu A ν Sβ β := by
        unfold Bnu
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _))
        exact Finset.filter_subset_filter _ hSβ'_sub
      have hY₀_pos : 0 < Y₀ := by simp only [Y₀]; positivity
      have hlog3 : 0 ≤ Real.log (3 + 4 * Y₀) := Real.log_nonneg (by linarith)
      have hE_nn : 0 ≤ 1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀) := by
        linarith [le_trans (abs_nonneg (Real.log (Y₀ / 4)))
          (le_max_left |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)|)]
      have hK_exc_nn : 0 ≤ 1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ) := by
        positivity
      have htau_nn : 0 ≤ tauR (A * ν) := Nat.cast_nonneg _
      have hV_nn : 0 ≤ V := hE.2.2.2.1
      set F1 : ℝ := 10 ^ 17 * D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
          (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀)) *
          (1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ)) *
          Real.sqrt (1 + P / Z)
      set F2 : ℝ := tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) *
          Real.sqrt (1 + Y / ((ν : ℝ) * Z))
      have hF1_nn : 0 ≤ F1 := by
        have h17 : (0 : ℝ) ≤ (10 : ℝ) ^ 17 := by positivity
        have hsqP : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
        have hsqPZ : 0 ≤ Real.sqrt (1 + P / Z) := Real.sqrt_nonneg _
        have h1Y : 0 ≤ (1 + 4 * Y₀) ^ 2 := sq_nonneg _
        have hDZ : 0 ≤ D * Z := mul_nonneg (by linarith) (by linarith)
        simp only [F1]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg h17 (by linarith)) (by linarith)) hsqP) h1Y) hE_nn) hK_exc_nn) hsqPZ
      have hF2_nn : 0 ≤ F2 := by
        simp only [F2]
        exact mul_nonneg (mul_nonneg htau_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.sqrt_nonneg _)
      have hmul_le : F1 * (F2 * Real.sqrt (∑ uz ∈ Sβ'.filter (fun uz =>
            (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime A), ‖β uz‖ ^ 2)) * V ≤
          F1 * (F2 * Bnu A ν Sβ β) * V :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBnu_le hF2_nn) hF1_nn) hV_nn
      exact (by simp only [A, F2, mul_assoc] : _ = F1 * (F2 * Real.sqrt (∑ uz ∈ Sβ'.filter (fun uz =>
        (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime A), ‖β uz‖ ^ 2)) * V).trans_le hmul_le
    set c17 : ℝ := (10 : ℝ) ^ 17
    set c60 : ℝ := (10 : ℝ) ^ 60
    set c77 : ℝ := (10 : ℝ) ^ 77
    set Pfac : ℝ := D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
        (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀)) *
        (1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ)) *
        Real.sqrt (1 + P / Z)
    set Snu : ℝ := ∑ ν ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun ν => ν.primeFactors ⊆ A.primeFactors),
        tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) *
          Real.sqrt (1 + Y / ((ν : ℝ) * Z)) * Bnu A ν Sβ β
    have h10 : c77 / c60 = c17 := by
      simp only [c77, c60, c17]
      rw [show (77 : ℕ) = 17 + 60 from rfl, pow_add, mul_div_cancel_right₀ _ (by positivity)]
    have hsum_bd : ∑ ν ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun ν => ν.primeFactors ⊆ A.primeFactors),
        ‖separatedCellSum a ε C D
          (Sβ'.filter (fun uz => (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime A)) β Ms' φ‖ ≤
        c17 * Pfac * Snu * V := by
      refine (Finset.sum_le_sum hnu_le).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hassoc : c17 * D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
          (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀)) *
          (1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ)) *
          Real.sqrt (1 + P / Z) = c17 * Pfac := by
        simp only [Pfac]; ring
      rw [hassoc]
    refine hsum_bd.trans_eq ?_
    have hrhs_assoc : c77 * D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
        (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀)) *
        (1 + (max 1 (C / (Real.pi * Real.sqrt ((A : ℝ) * Z)))) ^ (7 / 32 : ℝ)) *
        Real.sqrt (1 + P / Z) = c77 * Pfac := by
      simp only [Pfac]; ring
    dsimp only
    rw [hrhs_assoc]
    show c17 * Pfac * Snu * V = c77 * Pfac * Snu / c60 * V
    rw [show c77 * Pfac * Snu / c60 = (c77 / c60) * Pfac * Snu by ring, h10]

end GoldbachBelowTwo.Spectral.R1b.MidFreq
