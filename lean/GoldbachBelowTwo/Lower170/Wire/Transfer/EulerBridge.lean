import GoldbachBelowTwo.Lower170.Wire.AllRows
import GoldbachBelowTwo.Distribution.TransferEuler.Close.DeepTower
import GoldbachBelowTwo.Distribution.TransferEuler.Deep
import GoldbachBelowTwo.Distribution.Elementary
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Transfer-Euler bridge & Class-B `RowIntegralCert` for all 190 rows + `roughCount`

Connects all 6 presieved main-term sums (`mainRoughLower`, `mainPre`, `mainPreLower`,
`mainTable1`, `main2001Pre`) at the deep-tower presieve cut `w₀Deep = E 2 5000`,
`εDeep = 4 / 10^10000` (matching `Distribution/TransferEuler/Close/DeepTower.lean`, where
`25000 · εDeep = 10⁻⁹⁹⁹⁵` instead of `AllRows.lean`'s coarse `25000 · (1/1000) = 25`)
to `TransferEulerStatement` and `MertensRSPremise`:

1. **Deep-tower presieve & `TransferEulerDeepPremise` (`Section 1`)**:
   * `transferEulerDeep_of_mertens : MertensRSPremise → TransferEulerDeepPremise`;
   * `mertens_siftP_high_deep` & `mertens_siftHigh_deep`: all-levels Mertens condition on
     primes `≥ w₀Deep` with constant `1 + εDeep`.
2. **Unconditional Chebyshev mass bounds (`Section 2`)**:
   * `shiftedCoprimePrimes_card_le`: `|shiftedCoprimePrimes N| ≤ 4 N / log N`;
   * `sum_sieveMass_markedFam_le`, `sum_sieveMass_coarseFam_le`,
     `sum_sieveMass_table1_B3_le`, `sum_sieveMass_table1_B4_le`.
3. **Euler-product & Buchstab main-term comparison (`Section 3`)**:
   * `eulerProd_siftP_bounds_deep`: compares `eulerProd gShift (siftP 1 N z)` to
     `CN N * (2 e^{-γ} / log z)` within relative error `10⁻⁸⁹⁹⁹` for all `z ∈ [N^{10⁻³²⁰}, N]`;
   * `mainPreUpperGen_le_ideal` & `mainPreLowerGen_ge_ideal`.
4. **Class-B `RowIntegralCert` & discharge of all 6 main-term inequalities (`Section 4`)**:
   * Isolates ONLY the Class-B numerical enclosures (`encRough`, `encRow`) and pure ideal
     Buchstab–Euler prime-sum evaluations (`evalRough`, `evalMarkedNeg`, `evalMarkedPos`,
     `evalTable1`, `evalCoarsePos`, `eval2001`) against `roughIntegral` / `rowIntegral`;
   * Proves all 6 `main*_of_cert` inequalities with transfer error `≤ δEuler · H_N` (`δEuler = 10⁻⁵⁰`).
-/

namespace GoldbachBelowTwo.Lower170.Wire.Transfer

open Finset Real
open GoldbachBelowTwo SignedWeight GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
  GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.Elementary
  GoldbachBelowTwo.Distribution.TransferEuler GoldbachBelowTwo.Distribution.TransferEuler.Inputs
  GoldbachBelowTwo.Distribution.TransferEuler.Close

/-! ### Section 1: Deep-tower presieve cut & `TransferEulerDeepPremise` -/

/-- Deep-tower presieve cutoff `w₀Deep = E 2 5000 = 10^(10^5000)` (matching `DeepTower.lean`). -/
@[irreducible] def w₀Deep : ℕ := E 2 5000

theorem w₀Deep_def : w₀Deep = E 2 5000 := by unfold w₀Deep; rfl

/-- Deep-tower linear-sieve Mertens slack `εDeep = 4 · 10⁻¹⁰⁰⁰⁰` (`25000 · εDeep = 10⁻⁹⁹⁹⁵`). -/
@[irreducible] noncomputable def εDeep : ℝ := 4 / (10 : ℝ) ^ (10000 : ℕ)

theorem εDeep_def : εDeep = 4 / (10 : ℝ) ^ (10000 : ℕ) := by unfold εDeep; rfl

/-- Uniform Euler-transfer tolerance `δEuler = 10⁻⁵⁰` per unit `H_N`. -/
noncomputable def δEuler : ℝ := 1 / (10 : ℝ) ^ (50 : ℕ)

/-- Minimum cutoff exponent `vMinDeep = 10⁻³²⁰` (matching `TransferEulerDeepPremise`). -/
@[irreducible] noncomputable def vMinDeep : ℝ := 1 / (10 : ℝ) ^ (320 : ℕ)

theorem vMinDeep_def : vMinDeep = 1 / (10 : ℝ) ^ (320 : ℕ) := by unfold vMinDeep; rfl

private lemma vMinDeep_pos : (0 : ℝ) < vMinDeep := by rw [vMinDeep_def]; positivity
private lemma vMinDeep_nonneg : (0 : ℝ) ≤ vMinDeep := vMinDeep_pos.le

private lemma ten_pow_nonneg' (n : ℕ) : (0 : ℝ) ≤ (10 : ℝ) ^ n := pow_nonneg (by norm_num) n
private lemma ten_pow_mono' {a b : ℕ} (h : a ≤ b) : (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private lemma mul_ten_pow_le' {c : ℝ} {a b k : ℕ} (hc : c ≤ (10 : ℝ) ^ a) (hab : a + b ≤ k) :
    c * (10 : ℝ) ^ b ≤ (10 : ℝ) ^ k :=
  calc c * (10 : ℝ) ^ b
      ≤ (10 : ℝ) ^ a * (10 : ℝ) ^ b := mul_le_mul_of_nonneg_right hc (ten_pow_nonneg' b)
    _ = (10 : ℝ) ^ (a + b) := (pow_add (10 : ℝ) a b).symm
    _ ≤ (10 : ℝ) ^ k := ten_pow_mono' hab

/-- `TransferEulerDeepPremise` (`TransferEulerStatement (E 7 14000) 10⁻³²⁰ 10⁻⁹⁰⁰⁰`)
is discharged from `MertensRSPremise` alone via `DeepTower.lean`. -/
theorem transferEulerDeep_of_mertens (hM : MertensRSPremise) : TransferEulerDeepPremise :=
  transferEulerDeepPremise_of_inputs (transferEulerDeepInputsPremise_of_mertens hM)

theorem εDeep_pos : 0 < εDeep := by rw [εDeep_def]; positivity

theorem εDeep_le : εDeep ≤ 1 / 1000 := by
  rw [εDeep_def, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact le_trans (by norm_num : (4 : ℝ) * 1000 ≤ (10 : ℝ) ^ (4 : ℕ)) (ten_pow_mono' (by omega))

private lemma E1_le_E2_5000 {d : ℕ} (hd : d < 10 ^ 5) : E 1 d ≤ E 2 5000 := by
  have h1 : d < E 1 5 := by rw [E_one]; exact hd
  have h2 : E 1 5 ≤ E 1 5000 := (E_strictMono 1).monotone (by omega)
  have h3 : E 1 d < E 1 (E 1 5000) := E_strictMono 1 (lt_of_lt_of_le h1 h2)
  rw [← E_add 1 1 5000] at h3
  exact h3.le

private lemma E1_cast' (n : ℕ) : ((E 1 n : ℕ) : ℝ) = (10 : ℝ) ^ n := by
  rw [E_one, Nat.cast_pow, Nat.cast_ofNat]

theorem w₀Deep_ge_ten_pow_11000 : (10 : ℝ) ^ (11000 : ℕ) ≤ (w₀Deep : ℝ) := by
  rw [w₀Deep_def]
  have h : ((E 1 11000 : ℕ) : ℝ) ≤ (E 2 5000 : ℝ) := by
    exact_mod_cast E1_le_E2_5000 (by norm_num)
  rwa [E1_cast'] at h

private theorem mertensK_E2_le_param {j c d : ℕ}
    (hj5 : 5 ≤ j) (hc1 : 1 ≤ c) (hc2j : c ≤ j * 2) (hc1d : c + 1 ≤ d) (hd5 : d < 10 ^ 5) :
    mertensK (E 2 j) ≤ 1 + 4 * (1 / (10 : ℝ) ^ c) := by
  have hj1 : 1 ≤ j := by omega
  have hw_d : (10 : ℝ) ^ d ≤ (E 2 j : ℝ) := by
    have h1 : d < E 1 5 := by rw [E_one]; exact hd5
    have h2 : E 1 5 ≤ E 1 j := (E_strictMono 1).monotone (by omega)
    have h3 : E 1 d ≤ E 2 j := by
      have hlt := E_strictMono 1 (lt_of_lt_of_le h1 h2)
      rw [← E_add 1 1 j] at hlt
      exact hlt.le
    have h4 : ((E 1 d : ℕ) : ℝ) ≤ (E 2 j : ℝ) := by exact_mod_cast h3
    rwa [E1_cast'] at h4
  have hw3 : (3 : ℝ) ≤ (E 2 j : ℝ) :=
    le_trans (le_trans (by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ)) (ten_pow_mono' (by omega))) hw_d
  have hu0 : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ c := by positivity
  have hu10 : (1 : ℝ) / (10 : ℝ) ^ c ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ)) (ten_pow_mono' hc1))
  have h1 : 1 / ((E 2 j : ℝ) - 2) ≤ 1 / (10 : ℝ) ^ c := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [le_sub_iff_add_le]
    have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ c :=
      le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ)) (ten_pow_mono' hc1)
    have hadd : (10 : ℝ) ^ c + 2 ≤ 2 * (10 : ℝ) ^ c := by linarith only [h2]
    exact le_trans hadd (le_trans (mul_ten_pow_le' (a := 1) (by norm_num) (by omega)) hw_d)
  have h2 : 1 / (2 * Real.log (E 2 j : ℝ) ^ 2) ≤ 1 / (10 : ℝ) ^ c := by
    apply one_div_le_one_div_of_le (by positivity)
    have hlog : (10 : ℝ) ^ j < Real.log (E 2 j : ℝ) := by
      have hl := E_lt_log (j := 1) (t := j) (N := E 2 j) hj1 le_rfl
      rwa [E1_cast'] at hl
    have hsq : ((10 : ℝ) ^ j) ^ 2 ≤ Real.log (E 2 j : ℝ) ^ 2 :=
      pow_le_pow_left₀ (ten_pow_nonneg' j) hlog.le 2
    rw [← pow_mul] at hsq
    exact le_trans (ten_pow_mono' hc2j)
      (le_trans hsq (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
  exact mertensK_le hw3 hu0 hu10 h1 h2

theorem mertensK_w₀Deep_le : mertensK w₀Deep ≤ 1 + εDeep := by
  rw [w₀Deep_def, εDeep_def, ← mul_one_div]
  exact mertensK_E2_le_param (j := 5000) (c := 10000) (d := 11000)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- All-levels Mertens condition on `≥ w₀Deep` of `siftP 1 N z`, with constant `1 + εDeep`. -/
theorem mertens_siftP_high_deep (hM : MertensRSPremise) {N : ℕ} (hN : InRange N) (z : ℝ) :
    AllLevelsMertensCond gShift ((siftP 1 N z).filter (fun p => ¬ p < w₀Deep)) (1 + εDeep) := by
  have hR : (siftP 1 N z).filter (fun p => ¬ p < w₀Deep) = siftR 1 N z w₀Deep := rfl
  have hw286 : (286 : ℝ) ≤ (w₀Deep : ℝ) :=
    le_trans (le_trans (by norm_num : (286 : ℝ) ≤ (10 : ℝ) ^ (3 : ℕ)) (ten_pow_mono' (by omega)))
      w₀Deep_ge_ten_pow_11000
  rw [hR, gShift_eq_gT]
  refine mertens_mono (fun p hp => (siftP_local hN.1 (Finset.mem_filter.1 hp).1).2.2.le)
    mertensK_w₀Deep_le
    (allLevelsMertensCond_siftR hM (by rw [one_mul]; exact even_iff_two_dvd.1 hN.1) z hw286)

theorem mertens_siftHigh_deep (hM : MertensRSPremise) {N : ℕ} (hN : InRange N) :
    AllLevelsMertensCond gShift (siftHigh N w₀Deep) (1 + εDeep) := by
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : 1 < 4096) (le_trans E7_ge hN.2)
  have hEq : siftHigh N w₀Deep = (siftP 1 N (zRough N)).filter (fun p => ¬ p < w₀Deep) := by
    unfold siftHigh; rw [siftPrimes_eq_siftP hN1]
  rw [hEq]
  exact mertens_siftP_high_deep hM hN (zRough N)

/-! ### Section 2: Unconditional Chebyshev mass bounds -/

/-- Unconditional Chebyshev upper bound `|shiftedCoprimePrimes N| ≤ 4 N / log N` on `N ≥ E_7(14000)`. -/
theorem shiftedCoprimePrimes_card_le {N : ℕ} (hN : E 7 14000 ≤ N) :
    ((shiftedCoprimePrimes N).card : ℝ) ≤ 4 * (N : ℝ) / Real.log N := by
  classical
  have hN4 : 4096 ≤ N := le_trans E7_ge hN
  have hL := log_ge_of_range hN
  clear hN
  have hL1 : (1 : ℝ) ≤ Real.log N := le_trans (one_le_pow₀ (by norm_num)) hL
  have hL0 : 0 < Real.log N := by linarith only [hL1]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set S := shiftedCoprimePrimes N
  set Slo := S.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt N)
  set Shi := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt N)
  have hcard_le : (S.card : ℝ) ≤ (Slo.card : ℝ) + (Shi.card : ℝ) := by
    have hsplit : S = Slo ∪ Shi := (Finset.filter_union_filter_not_eq _ _).symm
    have hnat : S.card ≤ Slo.card + Shi.card := by
      calc S.card = (Slo ∪ Shi).card := congrArg Finset.card hsplit
        _ ≤ Slo.card + Shi.card := Finset.card_union_le _ _
    exact_mod_cast hnat
  -- Bound `Slo.card ≤ √N + 1 ≤ N / log N`
  have hlo : (Slo.card : ℝ) ≤ (N : ℝ) / Real.log N := by
    have hsub : Slo ⊆ Finset.range (⌊Real.sqrt N⌋₊ + 1) := fun p hp =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.1 hp).2))
    have h1 : (Slo.card : ℝ) ≤ Real.sqrt N + 1 := by
      have h2 : (Slo.card : ℝ) ≤ (⌊Real.sqrt N⌋₊ : ℝ) + 1 := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_range _).le
      linarith only [h2, Nat.floor_le (Real.sqrt_nonneg N)]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    have h1le : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
    -- `log N ≤ (1/2) √N` via `log(√N) ≤ √(√N)`? Even simpler: `log N = 4 log(N^{1/4}) ≤ 4 N^{1/4}`
    have hlog_le : (2 * Real.log N) ≤ Real.sqrt N := by
      have hN4pos : 0 < Real.sqrt (Real.sqrt N) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hN0)
      have hlog4 : Real.log N = 4 * Real.log (Real.sqrt (Real.sqrt N)) := by
        rw [Real.log_sqrt (Real.sqrt_nonneg N), Real.log_sqrt hN0.le]; ring
      have hsub1 : Real.log (Real.sqrt (Real.sqrt N)) ≤ Real.sqrt (Real.sqrt N) :=
        le_trans (Real.log_le_sub_one_of_pos hN4pos) (by linarith)
      -- Wait: `8 * N^{1/4} ≤ N^{1/2}` iff `8 ≤ N^{1/4}` iff `4096 ≤ N`!
      have h8 : (8 : ℝ) ≤ Real.sqrt (Real.sqrt N) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg N),
            Real.le_sqrt (by norm_num) hN0.le]
        norm_num
        exact_mod_cast hN4
      have hmul : Real.sqrt (Real.sqrt N) * Real.sqrt (Real.sqrt N) = Real.sqrt N :=
        Real.mul_self_sqrt (Real.sqrt_nonneg N)
      have h8mul := mul_le_mul_of_nonneg_right h8 hN4pos.le
      linarith only [hlog4, hsub1, h8mul, hmul]
    rw [le_div_iff₀ hL0]
    have h2s : Real.sqrt N + 1 ≤ 2 * Real.sqrt N := by linarith only [h1le]
    calc (Slo.card : ℝ) * Real.log N
        ≤ (2 * Real.sqrt N) * Real.log N := mul_le_mul_of_nonneg_right (le_trans h1 h2s) hL0.le
      _ = Real.sqrt N * (2 * Real.log N) := by ring
      _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg N)
      _ = N := hsq
  -- Bound `Shi.card ≤ 3 N / log N` via Chebyshev `θ(N) ≤ (log 4) N`
  have hhi : (Shi.card : ℝ) ≤ 3 * (N : ℝ) / Real.log N := by
    have hsub : Shi ⊆ Nat.primesLE N := by
      intro p hp
      have hp1 := Finset.mem_filter.1 (Finset.mem_filter.1 hp).1
      rw [Nat.mem_primesLE]
      exact ⟨(Finset.mem_range.1 hp1.1).le, hp1.2.1⟩
    have hsum : (Shi.card : ℝ) * (Real.log N / 2) ≤ Chebyshev.theta (N : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      calc (Shi.card : ℝ) * (Real.log N / 2)
          = ∑ _p ∈ Shi, (Real.log N / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ Shi, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hgt : Real.sqrt N < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.1 hp).2
            have hlog := Real.log_lt_log (Real.sqrt_pos.2 hN0) hgt
            rw [Real.log_sqrt hN0.le] at hlog
            exact hlog.le
        _ ≤ ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
    have htheta : Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    have hlog4 : 2 * Real.log 4 ≤ 3 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h2 := Real.log_two_lt_d9
      linarith only [h4, h2]
    rw [le_div_iff₀ hL0]
    have h1 : (Shi.card : ℝ) * Real.log N ≤ (2 * Real.log 4) * N := by linarith only [hsum, htheta]
    have h2 := mul_le_mul_of_nonneg_right hlog4 hN0.le
    linarith only [h1, h2]
  have hsum : (N : ℝ) / Real.log N + 3 * (N : ℝ) / Real.log N = 4 * (N : ℝ) / Real.log N := by ring
  linarith only [hcard_le, hlo, hhi, hsum]

/-- Any nonzero `m < N` has at most `11` rough prime factors (`logRatio N q ≥ 100/1149`). -/
theorem card_rough_primeFactors_le_11 {N m : ℕ} (hN : 1 < N) (hmN : m < N) (hm0 : m ≠ 0) :
    (m.primeFactors.filter (fun q => ((roughExp : ℚ) : ℝ) ≤ logRatio N q)).card ≤ 11 := by
  set F := m.primeFactors.filter (fun q => ((roughExp : ℚ) : ℝ) ≤ logRatio N q)
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hsd : (∏ ℓ ∈ F, ℓ) ∣ m :=
    (Finset.prod_dvd_prod_of_subset F m.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  have hcard := card_mul_le_log (a := (100 / 1149 : ℝ) * Real.log N) hm0 hsd
    (fun ℓ hℓ => by
      have h1 := (Finset.mem_filter.1 hℓ).2
      rw [roughExp_cast] at h1
      unfold logRatio at h1
      rwa [le_div_iff₀ hlN] at h1)
    (fun ℓ hℓ => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hℓ).1).pos)
  have hm : Real.log m < Real.log N :=
    Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hmN)
  by_contra hc
  push Not at hc
  have h12 : (12 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hc
  nlinarith only [hcard, hm, h12, hlN]

/-- Any nonzero `m < N` has at most `10^320` prime factors `≥ N^{vMinDeep}`. -/
theorem card_primeFactors_ge_vMin_le {N m : ℕ} (hN : 1 < N) (hmN : m < N) (hm0 : m ≠ 0) :
    ((m.primeFactors.filter (fun q : ℕ => (N : ℝ) ^ vMinDeep ≤ (q : ℝ))).card : ℝ) ≤
      (10 : ℝ) ^ (320 : ℕ) := by
  set F := m.primeFactors.filter (fun q : ℕ => (N : ℝ) ^ vMinDeep ≤ (q : ℝ))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hsd : (∏ ℓ ∈ F, ℓ) ∣ m :=
    (Finset.prod_dvd_prod_of_subset F m.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  have hcard := card_mul_le_log (a := vMinDeep * Real.log N) hm0 hsd
    (fun ℓ hℓ => by
      have hge := (Finset.mem_filter.1 hℓ).2
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hge
      rwa [Real.log_rpow hN0] at hlog)
    (fun ℓ hℓ => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hℓ).1).pos)
  have hm : Real.log m < Real.log N :=
    Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hmN)
  have hlt : (F.card : ℝ) * vMinDeep < 1 := by
    have h1 : (F.card : ℝ) * vMinDeep * Real.log N < 1 * Real.log N := by
      rw [mul_assoc, one_mul]
      exact lt_of_le_of_lt hcard hm
    exact lt_of_mul_lt_mul_right h1 hlN.le
  rw [vMinDeep_def] at hlt
  rw [mul_one_div, div_lt_one (by positivity)] at hlt
  exact hlt.le

private lemma sieveMass_markedI_eq' (N : ℕ) (S : Finset ℕ) :
    sieveMass (markedI N S) (fun _ => 1) =
      ∑ p ∈ shiftedCoprimePrimes N, if (∏ q ∈ S, q) ∣ N - p then (1 : ℝ) else 0 := by
  classical
  have h := sieveCount_markedI N S ∅
  simp only [sieveCount_empty, Finset.notMem_empty, false_implies, implies_true, and_true] at h
  exact h

private theorem sum_sieveMass_roughFam_le {N : ℕ} (hN : E 7 14000 ≤ N)
    (fam : Finset (Finset ℕ))
    (hfam : ∀ S ∈ fam, ∀ q ∈ S, q.Prime ∧ ((roughExp : ℚ) : ℝ) ≤ logRatio N q) :
    ∑ S ∈ fam, sieveMass (markedI N S) (fun _ => 1) ≤ 8192 * ((N : ℝ) / Real.log N) := by
  classical
  have hN4 : 4096 ≤ N := le_trans E7_ge hN
  have hN1 : 1 < N := by omega
  have hcardP := shiftedCoprimePrimes_card_le hN
  clear hN
  have hswap : ∑ S ∈ fam, sieveMass (markedI N S) (fun _ => 1) =
      ∑ p ∈ shiftedCoprimePrimes N,
        ((fam.filter (fun S => (∏ q ∈ S, q) ∣ N - p)).card : ℝ) := by
    simp_rw [sieveMass_markedI_eq']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  have hpt : ∀ p ∈ shiftedCoprimePrimes N,
      ((fam.filter (fun S => (∏ q ∈ S, q) ∣ N - p)).card : ℝ) ≤ 2048 := by
    intro p hp
    obtain ⟨hpr, hpP, -⟩ := Finset.mem_filter.1 hp
    have hpN : p < N := Finset.mem_range.1 hpr
    have hp2 := hpP.two_le
    set F := (N - p).primeFactors.filter (fun q => ((roughExp : ℚ) : ℝ) ≤ logRatio N q)
    have hsub : fam.filter (fun S => (∏ q ∈ S, q) ∣ N - p) ⊆ F.powerset := by
      intro S hS
      obtain ⟨hSf, hdvd⟩ := Finset.mem_filter.1 hS
      rw [Finset.mem_powerset]
      intro q hq
      have hq' := hfam S hSf q hq
      exact Finset.mem_filter.2
        ⟨Nat.mem_primeFactors.2 ⟨hq'.1, (Finset.dvd_prod_of_mem _ hq).trans hdvd, by omega⟩, hq'.2⟩
    have h1 : (fam.filter (fun S => (∏ q ∈ S, q) ∣ N - p)).card ≤ 2 ^ F.card := by
      simpa [Finset.card_powerset] using Finset.card_le_card hsub
    have h2 : F.card ≤ 11 := card_rough_primeFactors_le_11 hN1 (by omega) (by omega)
    have h3 : 2 ^ F.card ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) h2
    exact_mod_cast le_trans h1 h3
  calc ∑ p ∈ shiftedCoprimePrimes N, ((fam.filter (fun S => (∏ q ∈ S, q) ∣ N - p)).card : ℝ)
      ≤ ∑ _p ∈ shiftedCoprimePrimes N, (2048 : ℝ) := Finset.sum_le_sum hpt
    _ = ((shiftedCoprimePrimes N).card : ℝ) * 2048 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (N : ℝ) / Real.log N) * 2048 := mul_le_mul_of_nonneg_right hcardP (by norm_num)
    _ = 8192 * ((N : ℝ) / Real.log N) := by ring

theorem sum_sieveMass_markedFam_le {key : List ℕ} {N : ℕ} (hN : E 7 14000 ≤ N) :
    ∑ S ∈ markedFam key N, sieveMass (markedI N S) (fun _ => 1) ≤ 8192 * ((N : ℝ) / Real.log N) :=
  sum_sieveMass_roughFam_le hN (markedFam key N) fun _ hS q hq =>
    ⟨((mem_markedFam hS).1 q hq).2.1, ((mem_markedFam hS).1 q hq).2.2⟩

theorem sum_sieveMass_coarseFam_le {key : List ℕ} {N : ℕ} (hN : E 7 14000 ≤ N) :
    ∑ S ∈ coarseFam key N, sieveMass (markedI N S) (fun _ => 1) ≤ 8192 * ((N : ℝ) / Real.log N) :=
  sum_sieveMass_roughFam_le hN (coarseFam key N) fun _ hS q hq =>
    ⟨((mem_coarseFam hS).1 q hq).2.1, ((mem_coarseFam hS).1 q hq).2.2.1⟩

theorem sum_sieveMass_table1_B3_le {key : List ℕ} {N : ℕ} (hN : E 7 14000 ≤ N)
    (w₁ : ℕ → Finset ℕ → ℝ)
    (hw₁ : ∀ S ∈ markedFam key N, (N : ℝ) ^ vMinDeep ≤ w₁ N S) :
    ∑ S ∈ markedFam key N, ∑ r ∈ siftPrimesGe N (w₁ N S),
        sieveMass (markedI N (insert r S)) (fun _ => 1)
      ≤ 8192 * (10 : ℝ) ^ (320 : ℕ) * ((N : ℝ) / Real.log N) := by
  classical
  have hN4 : 4096 ≤ N := le_trans E7_ge hN
  have hN1 : 1 < N := by omega
  have hbase := sum_sieveMass_markedFam_le (key := key) hN
  clear hN
  have hinner : ∀ S ∈ markedFam key N,
      ∑ r ∈ siftPrimesGe N (w₁ N S), sieveMass (markedI N (insert r S)) (fun _ => 1)
        ≤ (10 : ℝ) ^ (320 : ℕ) * sieveMass (markedI N S) (fun _ => 1) := by
    intro S hS
    have hSrough : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q :=
      fun q hq => ((mem_markedFam hS).1 q hq).2.2
    simp_rw [sieveMass_markedI_eq']
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpr, hpP, -⟩ := Finset.mem_filter.1 hp
    have hpN : p < N := Finset.mem_range.1 hpr
    have hp2 := hpP.two_le
    by_cases hB : (∏ q ∈ S, q) ∣ N - p
    · rw [ite_eq_left hB, mul_one]
      set F := (N - p).primeFactors.filter (fun q : ℕ => (N : ℝ) ^ vMinDeep ≤ (q : ℝ))
      have hsub : (siftPrimesGe N (w₁ N S)).filter (fun r => (∏ q ∈ insert r S, q) ∣ N - p) ⊆ F := by
        intro r hr
        obtain ⟨hrG, hdvd⟩ := Finset.mem_filter.1 hr
        obtain ⟨hrP, hrw⟩ := Finset.mem_filter.1 hrG
        have hrPrime : r.Prime := (Finset.mem_filter.1 hrP).2.1
        have hrNotS : r ∉ S := siftPrimes_not_mem_of_rough hSrough hrP
        rw [Finset.prod_insert hrNotS] at hdvd
        exact Finset.mem_filter.2
          ⟨Nat.mem_primeFactors.2 ⟨hrPrime, dvd_trans (dvd_mul_right r _) hdvd, by omega⟩,
            le_trans (hw₁ S hS) hrw⟩
      have hsum : (∑ r ∈ siftPrimesGe N (w₁ N S),
            if (∏ q ∈ insert r S, q) ∣ N - p then (1 : ℝ) else 0) =
          (((siftPrimesGe N (w₁ N S)).filter (fun r => (∏ q ∈ insert r S, q) ∣ N - p)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (card_primeFactors_ge_vMin_le hN1 (by omega) (by omega))
    · rw [ite_eq_right hB, mul_zero]
      have hzero : ∀ r ∈ siftPrimesGe N (w₁ N S),
          (if (∏ q ∈ insert r S, q) ∣ N - p then (1 : ℝ) else 0) = 0 := by
        intro r hr
        have hrNotS := siftPrimes_not_mem_of_rough hSrough (Finset.mem_filter.1 hr).1
        have hnd : ¬ (∏ q ∈ insert r S, q) ∣ N - p := by
          rw [Finset.prod_insert hrNotS]
          intro h; exact hB (dvd_trans (dvd_mul_left _ r) h)
        exact ite_eq_right hnd
      rw [Finset.sum_eq_zero hzero]
  calc ∑ S ∈ markedFam key N, ∑ r ∈ siftPrimesGe N (w₁ N S),
          sieveMass (markedI N (insert r S)) (fun _ => 1)
      ≤ ∑ S ∈ markedFam key N, (10 : ℝ) ^ (320 : ℕ) * sieveMass (markedI N S) (fun _ => 1) :=
        Finset.sum_le_sum hinner
    _ = (10 : ℝ) ^ (320 : ℕ) * ∑ S ∈ markedFam key N, sieveMass (markedI N S) (fun _ => 1) := by
        rw [← Finset.mul_sum]
    _ ≤ (10 : ℝ) ^ (320 : ℕ) * (8192 * ((N : ℝ) / Real.log N)) :=
        mul_le_mul_of_nonneg_left hbase (ten_pow_nonneg' 320)
    _ = 8192 * (10 : ℝ) ^ (320 : ℕ) * ((N : ℝ) / Real.log N) := by
        generalize (10 : ℝ) ^ (320 : ℕ) = c; ring

theorem sum_sieveMass_table1_B4_le {key : List ℕ} {N : ℕ} (hN : E 7 14000 ≤ N)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (hw₁ : ∀ S ∈ markedFam key N, (N : ℝ) ^ vMinDeep ≤ w₁ N S)
    (hw₂ : ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S), (N : ℝ) ^ vMinDeep ≤ w₂ N S r) :
    ∑ S ∈ markedFam key N, ∑ r ∈ siftPrimesGe N (w₁ N S),
        ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
          sieveMass (markedI N (insert ℓ (insert r S))) (fun _ => 1)
      ≤ 8192 * (10 : ℝ) ^ (640 : ℕ) * ((N : ℝ) / Real.log N) := by
  classical
  have hN4 : 4096 ≤ N := le_trans E7_ge hN
  have hN1 : 1 < N := by omega
  have hB3 := sum_sieveMass_table1_B3_le (key := key) hN w₁ hw₁
  clear hN
  have hinner : ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
          sieveMass (markedI N (insert ℓ (insert r S))) (fun _ => 1)
        ≤ (10 : ℝ) ^ (320 : ℕ) * sieveMass (markedI N (insert r S)) (fun _ => 1) := by
    intro S hS r hr
    have hSrough : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q :=
      fun q hq => ((mem_markedFam hS).1 q hq).2.2
    simp_rw [sieveMass_markedI_eq']
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpr, hpP, -⟩ := Finset.mem_filter.1 hp
    have hpN : p < N := Finset.mem_range.1 hpr
    have hp2 := hpP.two_le
    by_cases hB : (∏ q ∈ insert r S, q) ∣ N - p
    · rw [ite_eq_left hB, mul_one]
      set F := (N - p).primeFactors.filter (fun q : ℕ => (N : ℝ) ^ vMinDeep ≤ (q : ℝ))
      have hsub : (siftPrimesIco N (w₂ N S r) r).filter
          (fun ℓ => (∏ q ∈ insert ℓ (insert r S), q) ∣ N - p) ⊆ F := by
        intro ℓ hℓ
        obtain ⟨hℓI, hdvd⟩ := Finset.mem_filter.1 hℓ
        obtain ⟨hℓP, hℓw, hℓr⟩ := Finset.mem_filter.1 hℓI
        have hℓPrime : ℓ.Prime := (Finset.mem_filter.1 hℓP).2.1
        have hℓNot : ℓ ∉ insert r S := by
          rw [Finset.mem_insert]; rintro (rfl | hℓS)
          · exact Nat.lt_irrefl _ hℓr
          · exact siftPrimes_not_mem_of_rough hSrough hℓP hℓS
        rw [Finset.prod_insert hℓNot] at hdvd
        exact Finset.mem_filter.2
          ⟨Nat.mem_primeFactors.2 ⟨hℓPrime, dvd_trans (dvd_mul_right ℓ _) hdvd, by omega⟩,
            le_trans (hw₂ S hS r hr) hℓw⟩
      have hsum : (∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
            if (∏ q ∈ insert ℓ (insert r S), q) ∣ N - p then (1 : ℝ) else 0) =
          (((siftPrimesIco N (w₂ N S r) r).filter
            (fun ℓ => (∏ q ∈ insert ℓ (insert r S), q) ∣ N - p)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (card_primeFactors_ge_vMin_le hN1 (by omega) (by omega))
    · rw [ite_eq_right hB, mul_zero]
      have hzero : ∀ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
          (if (∏ q ∈ insert ℓ (insert r S), q) ∣ N - p then (1 : ℝ) else 0) = 0 := by
        intro ℓ hℓ
        obtain ⟨hℓP, -, hℓr⟩ := Finset.mem_filter.1 hℓ
        have hℓNot : ℓ ∉ insert r S := by
          rw [Finset.mem_insert]; rintro (rfl | hℓS)
          · exact Nat.lt_irrefl _ hℓr
          · exact siftPrimes_not_mem_of_rough hSrough hℓP hℓS
        have hnd : ¬ (∏ q ∈ insert ℓ (insert r S), q) ∣ N - p := by
          rw [Finset.prod_insert hℓNot]
          intro h; exact hB (dvd_trans (dvd_mul_left _ ℓ) h)
        exact ite_eq_right hnd
      rw [Finset.sum_eq_zero hzero]
  have h640 : (10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (320 : ℕ) = (10 : ℝ) ^ (640 : ℕ) := by
    rw [← pow_add]
  calc ∑ S ∈ markedFam key N, ∑ r ∈ siftPrimesGe N (w₁ N S),
          ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
            sieveMass (markedI N (insert ℓ (insert r S))) (fun _ => 1)
      ≤ ∑ S ∈ markedFam key N, ∑ r ∈ siftPrimesGe N (w₁ N S),
          (10 : ℝ) ^ (320 : ℕ) * sieveMass (markedI N (insert r S)) (fun _ => 1) :=
        Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun r hr => hinner S hS r hr
    _ = (10 : ℝ) ^ (320 : ℕ) * ∑ S ∈ markedFam key N, ∑ r ∈ siftPrimesGe N (w₁ N S),
          sieveMass (markedI N (insert r S)) (fun _ => 1) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (10 : ℝ) ^ (320 : ℕ) * (8192 * (10 : ℝ) ^ (320 : ℕ) * ((N : ℝ) / Real.log N)) :=
        mul_le_mul_of_nonneg_left hB3 (ten_pow_nonneg' 320)
    _ = 8192 * ((10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (320 : ℕ)) * ((N : ℝ) / Real.log N) := by
        generalize (10 : ℝ) ^ (320 : ℕ) = c; ring
    _ = 8192 * (10 : ℝ) ^ (640 : ℕ) * ((N : ℝ) / Real.log N) := by rw [h640]

/-! ### Section 3: Euler-product & Buchstab main-term comparison -/

private theorem log_ge_13999_of_E7 {N : ℕ} (hN : E 7 14000 ≤ N) :
    (10 : ℝ) ^ (13999 : ℕ) ≤ Real.log N := by
  have h1 := log_gt_E6 hN
  have h2 : E 1 13999 ≤ E 6 13999 := E_mono_index (by omega) _
  have h3 : ((E 1 13999 : ℕ) : ℝ) ≤ (E 6 13999 : ℝ) := by exact_mod_cast h2
  rw [E_one, Nat.cast_pow, Nat.cast_ofNat] at h3
  exact le_trans h3 h1.le

private theorem Flin_le_four {s : ℝ} (hs : 1 ≤ s) : Flin s ≤ 4 := by
  have h1 : Flin s ≤ Flin 1 :=
    buchstabF_antitoneOn_one cBuchstab_pos (by norm_num : (1 : ℝ) ∈ Set.Ici 1) hs hs
  have h2 : Flin 1 = cBuchstab := by
    unfold Flin
    rw [buchstabF_on_zero_two cBuchstab (by norm_num) (by norm_num), div_one]
  have he : Real.exp Real.eulerMascheroniConstant ≤ 2 := by
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    have hlog2 := Real.log_two_gt_d9
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp]
    linarith only [hγ, hlog2]
  have hc : cBuchstab ≤ 4 := by unfold cBuchstab; linarith only [he]
  linarith only [h1, h2, hc]

private theorem flin_le_four (s : ℝ) : flin s ≤ 4 := by
  by_cases hs : s ≤ 2
  · rw [flin_le_two hs]; norm_num
  · push Not at hs
    have hlt : flin s < Flin s := buchstabf_lt_buchstabF cBuchstab_pos (by linarith)
    linarith only [hlt, Flin_le_four (by linarith : (1 : ℝ) ≤ s)]

/-- Tight Euler-product comparison for `siftP 1 N z` whenever `N^{vMinDeep} ≤ z ≤ N`. -/
theorem eulerProd_siftP_bounds_deep (hM : MertensRSPremise) {N : ℕ} (hN : InRange N)
    {z : ℝ} (hzlo : (N : ℝ) ^ vMinDeep ≤ z) (hzhi : z ≤ (N : ℝ)) :
    CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
        - (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ))
      ≤ eulerProd gShift (siftP 1 N z) ∧
    eulerProd gShift (siftP 1 N z) ≤
      CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
        + (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : 2 ∣ 1 * N := by rw [one_mul]; exact even_iff_two_dvd.1 hN.1
  have hBN0 : 1 * N ≠ 0 := by omega
  have hL := log_ge_13999_of_E7 hN.2
  clear hN
  have hLpos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hlogz_ge : vMinDeep * Real.log N ≤ Real.log z := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hzlo
    rwa [Real.log_rpow hN0] at h1
  have hlogz_10000 : (10 : ℝ) ^ (10000 : ℕ) ≤ Real.log z := by
    have h1 : (10 : ℝ) ^ (10000 : ℕ) ≤ vMinDeep * Real.log N := by
      rw [vMinDeep_def]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      calc (10 : ℝ) ^ (10000 : ℕ) * (10 : ℝ) ^ (320 : ℕ)
          = (10 : ℝ) ^ (10320 : ℕ) := (pow_add (10 : ℝ) 10000 320).symm
        _ ≤ (10 : ℝ) ^ (13999 : ℕ) := ten_pow_mono' (by omega)
        _ ≤ Real.log N := hL
    exact le_trans h1 hlogz_ge
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le (by positivity) hlogz_10000
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hzlo
  have hz_ge : 1 + (10 : ℝ) ^ (10000 : ℕ) ≤ z := by
    have h1 : 1 + Real.log z ≤ z := by
      have := Real.add_one_le_exp (Real.log z); rw [Real.exp_log hz_pos] at this; linarith
    exact le_trans (add_le_add_right hlogz_10000 1) h1
  have hz286 : (286 : ℝ) ≤ z := by
    have h1 : (286 : ℝ) ≤ (10 : ℝ) ^ (10000 : ℕ) :=
      le_trans (by norm_num : (286 : ℝ) ≤ (10 : ℝ) ^ (3 : ℕ)) (ten_pow_mono' (by omega))
    exact le_trans h1 (le_trans (le_add_of_nonneg_left zero_le_one) hz_ge)
  have hlogz_le : Real.log z ≤ Real.log N := Real.log_le_log hz_pos hzhi
  -- Common scalar bounds: `η = 1/(2 log² z) ≤ 10⁻¹⁰⁰⁰⁰`, `q = 1/(⌈z⌉-2) ≤ 10⁻⁹⁹⁹⁹`
  set η := 1 / (2 * Real.log z ^ 2)
  set q := 1 / ((⌈z⌉₊ : ℝ) - 2)
  have hη_le : η ≤ 1 / (10 : ℝ) ^ (10000 : ℕ) := by
    unfold η
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (1 : ℝ) ≤ Real.log z := le_trans (one_le_pow₀ (by norm_num)) hlogz_10000
    have hsq : Real.log z ≤ Real.log z ^ 2 := by nlinarith only [h1]
    exact le_trans hlogz_10000 (le_trans hsq (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
  have hz_sub2 : (10 : ℝ) ^ (9999 : ℕ) ≤ z - 2 := by
    rw [le_sub_iff_add_le]
    have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ (9999 : ℕ) :=
      le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ)) (ten_pow_mono' (by omega))
    have hadd : (10 : ℝ) ^ (9999 : ℕ) + 2 ≤ 2 * (10 : ℝ) ^ (9999 : ℕ) := by
      generalize (10 : ℝ) ^ (9999 : ℕ) = c at h2 ⊢; linarith only [h2]
    have h2pow : (2 : ℝ) * (10 : ℝ) ^ (9999 : ℕ) ≤ (10 : ℝ) ^ (10000 : ℕ) :=
      mul_ten_pow_le' (a := 1) (b := 9999) (k := 10000) (by norm_num) (by omega)
    exact le_trans hadd (le_trans h2pow (le_trans (le_add_of_nonneg_left zero_le_one) hz_ge))
  have hq_le : q ≤ 1 / (10 : ℝ) ^ (9999 : ℕ) := by
    unfold q
    apply one_div_le_one_div_of_le (by positivity)
    generalize (10 : ℝ) ^ (9999 : ℕ) = c at hz_sub2 ⊢
    linarith only [hz_sub2, Nat.le_ceil z]
  have hq_half : q ≤ 1 / 2 :=
    le_trans hq_le (one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ)) (ten_pow_mono' (by omega))))
  have hA_le : 2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z ≤
      2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N := by
    have he1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hnum : 2 * Real.exp (-Real.eulerMascheroniConstant) ≤ 2 := by linarith only [he1]
    calc 2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
        ≤ 2 / Real.log z := div_le_div_of_nonneg_right hnum hlogz_pos.le
      _ ≤ 2 / (vMinDeep * Real.log N) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos vMinDeep_pos hLpos) hlogz_ge
      _ = 2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N := by
          rw [vMinDeep_def]; generalize (10 : ℝ) ^ (320 : ℕ) = t; field_simp
  have hA_nonneg : 0 ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z :=
    div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hlogz_pos.le
  have hC0 : 0 ≤ CN N := (CN_pos N).le
  -- `eulerProd gShift (siftP 1 N z) = sieveV gT (siftP 1 N z)` definitionally
  have hVeq : eulerProd gShift (siftP 1 N z) = sieveV gT (siftP 1 N z) := rfl
  rw [hVeq]
  constructor
  · -- Lower bound via `sieveV_lower_mertens` and `hiFactor_le_exp`
    have hloM := sieveV_lower_mertens hM h2 hBN0 hz286
    rw [one_mul] at hloM
    have hHi := hiFactor_le_exp hBN0 (by linarith only [hz286] : (2 : ℝ) < z)
    rw [one_mul] at hHi
    have hHi1 : 1 ≤ hiFactor 1 N z := one_le_hiFactor 1 N z
    have hx_le : Real.log N / ((z - 2) * Real.log z) ≤ 1 / (10 : ℝ) ^ (9500 : ℕ) := by
      have hden : (10 : ℝ) ^ (9500 : ℕ) * Real.log N ≤ (z - 2) * Real.log z := by
        have h1 : (10 : ℝ) ^ (9500 : ℕ) * (10 : ℝ) ^ (320 : ℕ) ≤ z - 2 :=
          le_trans (by rw [← pow_add]; exact ten_pow_mono' (by omega)) hz_sub2
        have h2 : (10 : ℝ) ^ (320 : ℕ) * vMinDeep = 1 := by
          rw [vMinDeep_def]; rw [mul_one_div_cancel (by positivity)]
        calc (10 : ℝ) ^ (9500 : ℕ) * Real.log N
            = (10 : ℝ) ^ (9500 : ℕ) * (10 : ℝ) ^ (320 : ℕ) * (vMinDeep * Real.log N) := by
              rw [mul_assoc, ← mul_assoc ((10 : ℝ) ^ (320 : ℕ)), h2, one_mul]
          _ ≤ (z - 2) * Real.log z :=
              mul_le_mul h1 hlogz_ge (mul_nonneg vMinDeep_nonneg hLpos.le)
                (by linarith only [hz286])
      rw [div_le_div_iff₀ (mul_pos (by linarith only [hz286]) hlogz_pos) (by positivity), one_mul,
          mul_comm]
      exact hden
    have hexp_le : Real.exp (Real.log N / ((z - 2) * Real.log z)) ≤ 1 + 2 / (10 : ℝ) ^ (9500 : ℕ) := by
      set x := Real.log N / ((z - 2) * Real.log z)
      have hx0 : 0 ≤ x := div_nonneg hLpos.le (mul_nonneg (by linarith only [hz286]) hlogz_pos.le)
      have hxhalf : x ≤ 1 / 2 := le_trans hx_le (one_div_le_one_div_of_le (by norm_num)
        (le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ)) (ten_pow_mono' (by omega))))
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 : (1 - x) * Real.exp x ≤ 1 := by
        calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : Real.exp x ≤ 1 + 2 * x := by
        have hpos : 0 < 1 - x := by linarith only [hxhalf]
        have h4 : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' hpos).2 h2
        have h5 : 1 / (1 - x) ≤ 1 + 2 * x := by rw [div_le_iff₀ hpos]; nlinarith only [hx0, hxhalf]
        exact le_trans h4 h5
      have h2x : 2 * x ≤ 2 / (10 : ℝ) ^ (9500 : ℕ) := by
        rw [show (2 : ℝ) / (10 : ℝ) ^ (9500 : ℕ) = 2 * (1 / (10 : ℝ) ^ (9500 : ℕ)) by
              generalize (10 : ℝ) ^ (9500 : ℕ) = c; ring]
        exact mul_le_mul_of_nonneg_left hx_le (by norm_num)
      generalize (10 : ℝ) ^ (9500 : ℕ) = c at h2x ⊢
      linarith only [h3, h2x]
    have hVge : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 - η))
        / (1 + 2 / (10 : ℝ) ^ (9500 : ℕ)) ≤ sieveV gT (siftP 1 N z) := by
      rw [div_le_iff₀ (by positivity)]
      exact le_trans hloM (mul_le_mul_of_nonneg_left (le_trans hHi hexp_le) (sieveV_nonneg 1 N z))
    have hfrac : 1 - (η + 2 / (10 : ℝ) ^ (9500 : ℕ)) ≤ (1 - η) / (1 + 2 / (10 : ℝ) ^ (9500 : ℕ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hη0 : 0 ≤ η := by unfold η; positivity
      have h95 : (0 : ℝ) ≤ 2 / (10 : ℝ) ^ (9500 : ℕ) := by positivity
      generalize (2 : ℝ) / (10 : ℝ) ^ (9500 : ℕ) = u at h95 ⊢
      nlinarith only [hη0, h95]
    have hsum_err : η + 2 / (10 : ℝ) ^ (9500 : ℕ) ≤ 3 / (10 : ℝ) ^ (9500 : ℕ) := by
      have h1 : η ≤ 1 / (10 : ℝ) ^ (9500 : ℕ) :=
        le_trans hη_le (one_div_le_one_div_of_le (by positivity) (ten_pow_mono' (by omega)))
      calc η + 2 / (10 : ℝ) ^ (9500 : ℕ)
          ≤ 1 / (10 : ℝ) ^ (9500 : ℕ) + 2 / (10 : ℝ) ^ (9500 : ℕ) := add_le_add_left h1 _
        _ = 3 / (10 : ℝ) ^ (9500 : ℕ) := by rw [← add_div]; norm_num
    have hprod_err : (2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N) * (3 / (10 : ℝ) ^ (9500 : ℕ)) ≤
        (1 / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) := by
      rw [div_mul_div_comm, div_mul_div_comm, one_mul,
          div_le_div_iff₀ (mul_pos hLpos (by positivity)) (mul_pos hLpos (by positivity))]
      have h6 : (6 : ℝ) * (10 : ℝ) ^ (8820 : ℕ) ≤ (10 : ℝ) ^ (9500 : ℕ) :=
        mul_ten_pow_le' (a := 1) (by norm_num) (by omega)
      have h8820 : (10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8500 : ℕ) = (10 : ℝ) ^ (8820 : ℕ) := by
        rw [← pow_add]
      calc 2 * (10 : ℝ) ^ (320 : ℕ) * 3 * (Real.log N * (10 : ℝ) ^ (8500 : ℕ))
          = 6 * ((10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8500 : ℕ)) * Real.log N := by
            generalize (10 : ℝ) ^ (320 : ℕ) = a; generalize (10 : ℝ) ^ (8500 : ℕ) = b; ring
        _ = (6 * (10 : ℝ) ^ (8820 : ℕ)) * Real.log N := by rw [h8820]
        _ ≤ (10 : ℝ) ^ (9500 : ℕ) * Real.log N := mul_le_mul_of_nonneg_right h6 hLpos.le
        _ = 1 * (Real.log N * (10 : ℝ) ^ (9500 : ℕ)) := by
            generalize (10 : ℝ) ^ (9500 : ℕ) = c; ring
    have hA_err : (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) *
          (η + 2 / (10 : ℝ) ^ (9500 : ℕ)) ≤ (1 / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) :=
      le_trans (mul_le_mul hA_le hsum_err (by unfold η; positivity) (by positivity)) hprod_err
    have hstep1 : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          (1 - (η + 2 / (10 : ℝ) ^ (9500 : ℕ)))) ≤
        CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 - η))
          / (1 + 2 / (10 : ℝ) ^ (9500 : ℕ)) := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac hA_nonneg) hC0
      rwa [← mul_div_assoc (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z),
           ← mul_div_assoc (CN N)] at hmul
    have hstep2 : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
          - (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) ≤
        CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          (1 - (η + 2 / (10 : ℝ) ^ (9500 : ℕ)))) := by
      have hmul := mul_le_mul_of_nonneg_left hA_err hC0
      have hrw : CN N * ((1 / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ))) =
          (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) := by
        generalize (10 : ℝ) ^ (8500 : ℕ) = c; ring
      have hsub : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
            (1 - (η + 2 / (10 : ℝ) ^ (9500 : ℕ)))) =
          CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
            - CN N * ((2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) *
                (η + 2 / (10 : ℝ) ^ (9500 : ℕ))) := by
        generalize (10 : ℝ) ^ (9500 : ℕ) = c; ring
      generalize (10 : ℝ) ^ (8500 : ℕ) = c1 at hmul hrw ⊢
      generalize (10 : ℝ) ^ (9500 : ℕ) = c2 at hmul hsub ⊢
      linarith only [hmul, hrw, hsub]
    exact le_trans (le_trans hstep2 hstep1) hVge
  · -- Upper bound via `sieveV_upper_mertens`
    have hupM := sieveV_upper_mertens hM h2 hBN0 hz286
    rw [one_mul] at hupM
    have hqpos : 0 < 1 - q := by linarith only [hq_half]
    have hVle : sieveV gT (siftP 1 N z) ≤
        CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 + η)) / (1 - q) := by
      rw [le_div_iff₀ hqpos]; exact hupM
    have hq0 : 0 ≤ q := by
      unfold q
      apply div_nonneg zero_le_one
      have hceil := Nat.le_ceil z
      have hpos := ten_pow_nonneg' 9999
      generalize (10 : ℝ) ^ (9999 : ℕ) = c at hz_sub2 hpos
      linarith only [hz_sub2, hceil, hpos]
    have hfrac : (1 + η) / (1 - q) ≤ 1 + 4 * (η + q) := by
      rw [div_le_iff₀ hqpos]
      have hη0 : 0 ≤ η := by unfold η; positivity
      nlinarith only [hη0, hq0, hq_half]
    have hsum_err : 4 * (η + q) ≤ 8 / (10 : ℝ) ^ (9999 : ℕ) := by
      have h1 : η ≤ 1 / (10 : ℝ) ^ (9999 : ℕ) :=
        le_trans hη_le (one_div_le_one_div_of_le (by positivity) (ten_pow_mono' (by omega)))
      calc 4 * (η + q)
          ≤ 4 * (1 / (10 : ℝ) ^ (9999 : ℕ) + 1 / (10 : ℝ) ^ (9999 : ℕ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 hq_le) (by norm_num)
        _ = 8 / (10 : ℝ) ^ (9999 : ℕ) := by
            generalize (10 : ℝ) ^ (9999 : ℕ) = c; ring
    have hprod_err : (2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N) * (8 / (10 : ℝ) ^ (9999 : ℕ)) ≤
        (1 / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) := by
      rw [div_mul_div_comm, div_mul_div_comm, one_mul,
          div_le_div_iff₀ (mul_pos hLpos (by positivity)) (mul_pos hLpos (by positivity))]
      have h16 : (16 : ℝ) * (10 : ℝ) ^ (8820 : ℕ) ≤ (10 : ℝ) ^ (9999 : ℕ) :=
        mul_ten_pow_le' (a := 2) (by norm_num) (by omega)
      have h8820 : (10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8500 : ℕ) = (10 : ℝ) ^ (8820 : ℕ) := by
        rw [← pow_add]
      calc 2 * (10 : ℝ) ^ (320 : ℕ) * 8 * (Real.log N * (10 : ℝ) ^ (8500 : ℕ))
          = 16 * ((10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8500 : ℕ)) * Real.log N := by
            generalize (10 : ℝ) ^ (320 : ℕ) = a; generalize (10 : ℝ) ^ (8500 : ℕ) = b; ring
        _ = (16 * (10 : ℝ) ^ (8820 : ℕ)) * Real.log N := by rw [h8820]
        _ ≤ (10 : ℝ) ^ (9999 : ℕ) * Real.log N := mul_le_mul_of_nonneg_right h16 hLpos.le
        _ = 1 * (Real.log N * (10 : ℝ) ^ (9999 : ℕ)) := by
            generalize (10 : ℝ) ^ (9999 : ℕ) = c; ring
    have hA_err : (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) * (4 * (η + q)) ≤
        (1 / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) :=
      le_trans (mul_le_mul hA_le hsum_err
        (mul_nonneg (by norm_num) (add_nonneg (by unfold η; positivity) hq0))
        (by positivity)) hprod_err
    have hstep1 : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 + η)) / (1 - q) ≤
        CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 + 4 * (η + q))) := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac hA_nonneg) hC0
      rwa [← mul_div_assoc (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z),
           ← mul_div_assoc (CN N)] at hmul
    have hstep2 : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 + 4 * (η + q))) ≤
        CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
          + (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) := by
      have hmul := mul_le_mul_of_nonneg_left hA_err hC0
      have hrw : CN N * ((1 / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ))) =
          (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) := by
        generalize (10 : ℝ) ^ (8500 : ℕ) = c; ring
      have hadd : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
            (1 + 4 * (η + q))) =
          CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
            + CN N * ((2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) * (4 * (η + q))) := by ring
      generalize (10 : ℝ) ^ (8500 : ℕ) = c at hmul hrw ⊢
      linarith only [hmul, hrw, hadd]
    exact le_trans hVle (le_trans hstep1 hstep2)

/-- Ideal Buchstab–Euler upper main term for sifting `I` at cutoff `z` and level `D`. -/
noncomputable def idealUpperGen (z D : ℝ) (I : Finset ℕ) (N : ℕ) : ℝ :=
  sieveMass I (fun _ => 1) *
    (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
      Flin (Real.log D / Real.log z)))

/-- Ideal Buchstab–Euler lower main term for sifting `I` at cutoff `z` and level `D`. -/
noncomputable def idealLowerGen (z D : ℝ) (I : Finset ℕ) (N : ℕ) : ℝ :=
  sieveMass I (fun _ => 1) *
    (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
      flin (Real.log D / Real.log z)))

/-- Pointwise upper main-term transfer: `mainPreUpperGen εDeep ≤ idealUpperGen + 10⁻⁸⁰⁰⁰ · X · C_N/L`. -/
theorem mainPreUpperGen_le_ideal (hM : MertensRSPremise) {N : ℕ} (hN : InRange N)
    {z D : ℝ} (hzlo : (N : ℝ) ^ vMinDeep ≤ z) (hzhi : z ≤ (N : ℝ)) (hzD : z ≤ D)
    (I : Finset ℕ) :
    mainPreUpperGen εDeep z D I (siftP 1 N z) ≤
      idealUpperGen z D I N +
        sieveMass I (fun _ => 1) * (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL := log_ge_13999_of_E7 hN.2
  have hLpos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hV := (eulerProd_siftP_bounds_deep hM hN hzlo hzhi).2
  clear hN
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hzlo
  have hlogz_ge : vMinDeep * Real.log N ≤ Real.log z := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hzlo
    rwa [Real.log_rpow hN0] at h1
  have hlogz_pos : 0 < Real.log z :=
    lt_of_lt_of_le (mul_pos (by rw [vMinDeep_def]; positivity) hLpos) hlogz_ge
  have hs1 : 1 ≤ Real.log D / Real.log z := by
    rw [one_le_div hlogz_pos]; exact Real.log_le_log hz_pos hzD
  have hF0 : 0 ≤ Flin (Real.log D / Real.log z) :=
    (buchstabF_pos cBuchstab_pos (by linarith only [hs1])).le
  have hF4 : Flin (Real.log D / Real.log z) ≤ 4 := Flin_le_four hs1
  have hV0 : 0 ≤ eulerProd gShift (siftP 1 N z) := sieveV_nonneg 1 N z
  have hA_le : 2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z ≤
      2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N := by
    have he1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    calc 2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
        ≤ 2 / Real.log z := div_le_div_of_nonneg_right (by linarith only [he1]) hlogz_pos.le
      _ ≤ 2 / (vMinDeep * Real.log N) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos vMinDeep_pos hLpos) hlogz_ge
      _ = 2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N := by
          rw [vMinDeep_def]; generalize (10 : ℝ) ^ (320 : ℕ) = t; field_simp
  have hV_crude : eulerProd gShift (siftP 1 N z) ≤
      (CN N / Real.log N) * (3 * (10 : ℝ) ^ (320 : ℕ)) := by
    have h1 : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) ≤
        (CN N / Real.log N) * (2 * (10 : ℝ) ^ (320 : ℕ)) := by
      rw [show (CN N / Real.log N) * (2 * (10 : ℝ) ^ (320 : ℕ)) =
            CN N * (2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N) by
            generalize (10 : ℝ) ^ (320 : ℕ) = t; ring]
      exact mul_le_mul_of_nonneg_left hA_le (CN_pos N).le
    have h2 : 1 / (10 : ℝ) ^ (8500 : ℕ) ≤ (10 : ℝ) ^ (320 : ℕ) :=
      le_trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num)))
        (by rw [div_one]; exact one_le_pow₀ (by norm_num))
    have hCdiv : 0 ≤ CN N / Real.log N := div_nonneg (CN_pos N).le hLpos.le
    have h3 : (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) ≤
        (CN N / Real.log N) * (10 : ℝ) ^ (320 : ℕ) := mul_le_mul_of_nonneg_left h2 hCdiv
    generalize (10 : ℝ) ^ (320 : ℕ) = t at h1 h3 ⊢
    generalize (10 : ℝ) ^ (8500 : ℕ) = u at hV h3
    linarith only [hV, h1, h3]
  have hε_term : (3 * (10 : ℝ) ^ (320 : ℕ)) * (25000 * εDeep) ≤ 1 / (2 * (10 : ℝ) ^ (8000 : ℕ)) := by
    rw [εDeep_def]
    rw [show (3 * (10 : ℝ) ^ (320 : ℕ)) * (25000 * (4 / (10 : ℝ) ^ (10000 : ℕ))) =
          300000 * (10 : ℝ) ^ (320 : ℕ) / (10 : ℝ) ^ (10000 : ℕ) by
          generalize (10 : ℝ) ^ (320 : ℕ) = a; generalize (10 : ℝ) ^ (10000 : ℕ) = b; ring,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h6 : (600000 : ℝ) * (10 : ℝ) ^ (8320 : ℕ) ≤ (10 : ℝ) ^ (10000 : ℕ) :=
      mul_ten_pow_le' (a := 6) (by norm_num) (by omega)
    have hadd : (10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8000 : ℕ) = (10 : ℝ) ^ (8320 : ℕ) := by
      rw [← pow_add]
    calc 300000 * (10 : ℝ) ^ (320 : ℕ) * (2 * (10 : ℝ) ^ (8000 : ℕ))
        = 600000 * ((10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8000 : ℕ)) := by
          generalize (10 : ℝ) ^ (320 : ℕ) = a; generalize (10 : ℝ) ^ (8000 : ℕ) = b; ring
      _ = 600000 * (10 : ℝ) ^ (8320 : ℕ) := by rw [hadd]
      _ ≤ (10 : ℝ) ^ (10000 : ℕ) := h6
  have h4_term : (1 / (10 : ℝ) ^ (8500 : ℕ)) * 4 ≤ 1 / (2 * (10 : ℝ) ^ (8000 : ℕ)) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [show (4 : ℝ) * (2 * (10 : ℝ) ^ (8000 : ℕ)) = 8 * (10 : ℝ) ^ (8000 : ℕ) by
          generalize (10 : ℝ) ^ (8000 : ℕ) = t; ring]
    exact mul_ten_pow_le' (a := 1) (by norm_num) (by omega)
  have hX0 : 0 ≤ sieveMass I (fun _ => (1 : ℝ)) := Finset.sum_nonneg fun _ _ => zero_le_one
  have hCdiv : 0 ≤ CN N / Real.log N := div_nonneg (CN_pos N).le hLpos.le
  have hdens : eulerProd gShift (siftP 1 N z) * (Flin (Real.log D / Real.log z) + 25000 * εDeep) ≤
      CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
        Flin (Real.log D / Real.log z)) + (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) := by
    have h1 : eulerProd gShift (siftP 1 N z) * Flin (Real.log D / Real.log z) ≤
        (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
          + (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ))) * Flin (Real.log D / Real.log z) :=
      mul_le_mul_of_nonneg_right hV hF0
    have h2 : (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) * Flin (Real.log D / Real.log z) ≤
        (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left hF4 (by positivity)) h4_term) hCdiv
    have h3 : eulerProd gShift (siftP 1 N z) * (25000 * εDeep) ≤
        (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) := by
      have h3a := mul_le_mul_of_nonneg_right hV_crude
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25000) εDeep_pos.le)
      rw [mul_assoc] at h3a
      exact le_trans h3a (mul_le_mul_of_nonneg_left hε_term hCdiv)
    have hhalf : (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) + (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) =
        1 / (10 : ℝ) ^ (8000 : ℕ) := by
      generalize (10 : ℝ) ^ (8000 : ℕ) = c; ring
    have hexp : eulerProd gShift (siftP 1 N z) * (Flin (Real.log D / Real.log z) + 25000 * εDeep) =
        eulerProd gShift (siftP 1 N z) * Flin (Real.log D / Real.log z)
          + eulerProd gShift (siftP 1 N z) * (25000 * εDeep) := mul_add _ _ _
    have hrw1 : (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
          + (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ))) * Flin (Real.log D / Real.log z) =
        CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          Flin (Real.log D / Real.log z))
          + (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) * Flin (Real.log D / Real.log z) := by
      generalize (10 : ℝ) ^ (8500 : ℕ) = u; ring
    have hrw2 : (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) +
          (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) =
        (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) := by rw [← mul_add, hhalf]
    generalize (10 : ℝ) ^ (8500 : ℕ) = u at h1 h2 hrw1
    generalize (10 : ℝ) ^ (8000 : ℕ) = v at h2 h3 hrw2 ⊢
    linarith only [hexp, h1, hrw1, h2, h3, hrw2]
  unfold mainPreUpperGen idealUpperGen
  have hmul := mul_le_mul_of_nonneg_left hdens hX0
  have hrw : sieveMass I (fun _ => 1) *
        (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          Flin (Real.log D / Real.log z)) + (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ))) =
      sieveMass I (fun _ => 1) *
        (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          Flin (Real.log D / Real.log z))) +
        sieveMass I (fun _ => 1) * (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) := by
    generalize (10 : ℝ) ^ (8000 : ℕ) = v; ring
  exact le_trans hmul hrw.le

/-- Pointwise lower main-term transfer: `idealLowerGen - 10⁻⁸⁰⁰⁰ · X · C_N/L ≤ mainPreLowerGen εDeep`. -/
theorem mainPreLowerGen_ge_ideal (hM : MertensRSPremise) {N : ℕ} (hN : InRange N)
    {z D : ℝ} (hzlo : (N : ℝ) ^ vMinDeep ≤ z) (hzhi : z ≤ (N : ℝ)) (I : Finset ℕ) :
    idealLowerGen z D I N -
        sieveMass I (fun _ => 1) * (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ))
      ≤ mainPreLowerGen εDeep z D I (siftP 1 N z) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL := log_ge_13999_of_E7 hN.2
  have hLpos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  obtain ⟨hVlo, hVhi⟩ := eulerProd_siftP_bounds_deep hM hN hzlo hzhi
  clear hN
  have hlogz_ge : vMinDeep * Real.log N ≤ Real.log z := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hzlo
    rwa [Real.log_rpow hN0] at h1
  have hlogz_pos : 0 < Real.log z :=
    lt_of_lt_of_le (mul_pos vMinDeep_pos hLpos) hlogz_ge
  have hf0 : 0 ≤ flin (Real.log D / Real.log z) := buchstabf_nonneg cBuchstab_pos.le _
  have hf4 : flin (Real.log D / Real.log z) ≤ 4 := flin_le_four _
  have hA_le : 2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z ≤
      2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N := by
    have he1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    calc 2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
        ≤ 2 / Real.log z := div_le_div_of_nonneg_right (by linarith only [he1]) hlogz_pos.le
      _ ≤ 2 / (vMinDeep * Real.log N) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos vMinDeep_pos hLpos) hlogz_ge
      _ = 2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N := by
          rw [vMinDeep_def]; generalize (10 : ℝ) ^ (320 : ℕ) = t; field_simp
  have hCdiv : 0 ≤ CN N / Real.log N := div_nonneg (CN_pos N).le hLpos.le
  have hV_crude : eulerProd gShift (siftP 1 N z) ≤
      (CN N / Real.log N) * (3 * (10 : ℝ) ^ (320 : ℕ)) := by
    have h1 : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) ≤
        (CN N / Real.log N) * (2 * (10 : ℝ) ^ (320 : ℕ)) := by
      rw [show (CN N / Real.log N) * (2 * (10 : ℝ) ^ (320 : ℕ)) =
            CN N * (2 * (10 : ℝ) ^ (320 : ℕ) / Real.log N) by
            generalize (10 : ℝ) ^ (320 : ℕ) = t; ring]
      exact mul_le_mul_of_nonneg_left hA_le (CN_pos N).le
    have h2 : 1 / (10 : ℝ) ^ (8500 : ℕ) ≤ (10 : ℝ) ^ (320 : ℕ) :=
      le_trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num)))
        (by rw [div_one]; exact one_le_pow₀ (by norm_num))
    have h3 : (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) ≤
        (CN N / Real.log N) * (10 : ℝ) ^ (320 : ℕ) := mul_le_mul_of_nonneg_left h2 hCdiv
    generalize (10 : ℝ) ^ (320 : ℕ) = t at h1 h3 ⊢
    generalize (10 : ℝ) ^ (8500 : ℕ) = u at hVhi h3
    linarith only [hVhi, h1, h3]
  have hε_term : (3 * (10 : ℝ) ^ (320 : ℕ)) * (25000 * εDeep) ≤ 1 / (2 * (10 : ℝ) ^ (8000 : ℕ)) := by
    rw [εDeep_def]
    rw [show (3 * (10 : ℝ) ^ (320 : ℕ)) * (25000 * (4 / (10 : ℝ) ^ (10000 : ℕ))) =
          300000 * (10 : ℝ) ^ (320 : ℕ) / (10 : ℝ) ^ (10000 : ℕ) by
          generalize (10 : ℝ) ^ (320 : ℕ) = a; generalize (10 : ℝ) ^ (10000 : ℕ) = b; ring,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h6 : (600000 : ℝ) * (10 : ℝ) ^ (8320 : ℕ) ≤ (10 : ℝ) ^ (10000 : ℕ) :=
      mul_ten_pow_le' (a := 6) (by norm_num) (by omega)
    have hadd : (10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8000 : ℕ) = (10 : ℝ) ^ (8320 : ℕ) := by
      rw [← pow_add]
    calc 300000 * (10 : ℝ) ^ (320 : ℕ) * (2 * (10 : ℝ) ^ (8000 : ℕ))
        = 600000 * ((10 : ℝ) ^ (320 : ℕ) * (10 : ℝ) ^ (8000 : ℕ)) := by
          generalize (10 : ℝ) ^ (320 : ℕ) = a; generalize (10 : ℝ) ^ (8000 : ℕ) = b; ring
      _ = 600000 * (10 : ℝ) ^ (8320 : ℕ) := by rw [hadd]
      _ ≤ (10 : ℝ) ^ (10000 : ℕ) := h6
  have h4_term : (1 / (10 : ℝ) ^ (8500 : ℕ)) * 4 ≤ 1 / (2 * (10 : ℝ) ^ (8000 : ℕ)) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [show (4 : ℝ) * (2 * (10 : ℝ) ^ (8000 : ℕ)) = 8 * (10 : ℝ) ^ (8000 : ℕ) by
          generalize (10 : ℝ) ^ (8000 : ℕ) = t; ring]
    exact mul_ten_pow_le' (a := 1) (by norm_num) (by omega)
  have hX0 : 0 ≤ sieveMass I (fun _ => (1 : ℝ)) := Finset.sum_nonneg fun _ _ => zero_le_one
  have hdens : CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
        flin (Real.log D / Real.log z)) - (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤
      eulerProd gShift (siftP 1 N z) * (flin (Real.log D / Real.log z) - 25000 * εDeep) := by
    have h1 : (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
          - (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ))) * flin (Real.log D / Real.log z) ≤
        eulerProd gShift (siftP 1 N z) * flin (Real.log D / Real.log z) :=
      mul_le_mul_of_nonneg_right hVlo hf0
    have h2 : (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) * flin (Real.log D / Real.log z) ≤
        (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_trans (mul_le_mul_of_nonneg_left hf4 (by positivity)) h4_term) hCdiv
    have h3 : eulerProd gShift (siftP 1 N z) * (25000 * εDeep) ≤
        (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) := by
      have h3a := mul_le_mul_of_nonneg_right hV_crude
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25000) εDeep_pos.le)
      rw [mul_assoc] at h3a
      exact le_trans h3a (mul_le_mul_of_nonneg_left hε_term hCdiv)
    have hhalf : (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) + (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) =
        1 / (10 : ℝ) ^ (8000 : ℕ) := by
      generalize (10 : ℝ) ^ (8000 : ℕ) = c; ring
    have hexp : eulerProd gShift (siftP 1 N z) * (flin (Real.log D / Real.log z) - 25000 * εDeep) =
        eulerProd gShift (siftP 1 N z) * flin (Real.log D / Real.log z)
          - eulerProd gShift (siftP 1 N z) * (25000 * εDeep) := mul_sub _ _ _
    have hrw1 : (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z)
          - (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ))) * flin (Real.log D / Real.log z) =
        CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          flin (Real.log D / Real.log z))
          - (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8500 : ℕ)) * flin (Real.log D / Real.log z) := by
      generalize (10 : ℝ) ^ (8500 : ℕ) = u; ring
    have hrw2 : (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) +
          (CN N / Real.log N) * (1 / (2 * (10 : ℝ) ^ (8000 : ℕ))) =
        (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) := by rw [← mul_add, hhalf]
    generalize (10 : ℝ) ^ (8500 : ℕ) = u at h1 h2 hrw1
    generalize (10 : ℝ) ^ (8000 : ℕ) = v at h2 h3 hrw2 ⊢
    linarith only [hexp, h1, hrw1, h2, h3, hrw2]
  unfold mainPreLowerGen idealLowerGen
  have hmul := mul_le_mul_of_nonneg_left hdens hX0
  have hrw : sieveMass I (fun _ => 1) *
        (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          flin (Real.log D / Real.log z)) - (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ))) =
      sieveMass I (fun _ => 1) *
        (CN N * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          flin (Real.log D / Real.log z))) -
        sieveMass I (fun _ => 1) * (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) := by
    generalize (10 : ℝ) ^ (8000 : ℕ) = v; ring
  exact le_trans hrw.symm.le hmul

/-! ### Section 4: Ideal Buchstab–Euler main terms, `RowIntegralCert`, and discharge of all 6 classes -/

/-- Ideal Buchstab–Euler main term for `roughCount`. -/
noncomputable def idealRoughLower (θR : ℝ) (N : ℕ) : ℝ :=
  idealLowerGen (zRough N) ((N : ℝ) ^ θR) (shiftedSet N) N

/-- Ideal Buchstab–Euler upper main term for a marked row `key`. -/
noncomputable def idealMarkedUpper (θ : ℝ) (key : List ℕ) (N : ℕ) : ℝ :=
  ∑ S ∈ markedFam key N, idealUpperGen (zRough N) (levelD θ N S) (markedI N S) N

/-- Ideal Buchstab–Euler lower main term for a marked row `key`. -/
noncomputable def idealMarkedLower (θ : ℝ) (key : List ℕ) (N : ℕ) : ℝ :=
  ∑ S ∈ markedFam key N, idealLowerGen (zRough N) (levelD θ N S) (markedI N S) N

/-- Ideal Buchstab–Euler two-stage main term for a Table-1 row `key`. -/
noncomputable def idealTable1 (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (key : List ℕ) (N : ℕ) : ℝ :=
  ∑ S ∈ markedFam key N,
    (idealLowerGen (min (w₁ N S) (zRough N)) (D₂ N S) (markedI N S) N -
      ∑ r ∈ siftPrimesGe N (w₁ N S),
        (idealUpperGen (min (w₂ N S r) (r : ℝ)) (D₃ N S r) (markedI N (insert r S)) N -
          ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
            idealLowerGen (ℓ : ℝ) (D₄ N S r ℓ) (markedI N (insert ℓ (insert r S))) N))

/-- Ideal Buchstab–Euler lower main term for a coarse-pair row `key`. -/
noncomputable def idealCoarseLower (θ : ℝ) (key : List ℕ) (N : ℕ) : ℝ :=
  ∑ S ∈ coarseFam key N, idealLowerGen (zRough N) (levelD θ N S) (markedI N S) N

/-- Ideal Buchstab–Euler main term for the roughness-difference row `[2001]`. -/
noncomputable def ideal2001 (θ1 θ0 : ℝ) (N : ℕ) : ℝ :=
  idealLowerGen (zBand1 N) ((N : ℝ) ^ θ1) (shiftedSet N) N -
    idealUpperGen (zRough N) ((N : ℝ) ^ θ0) (shiftedSet N) N

/-- **Class-B numerical multiple-integral certificate** for all 190 rows of `Rows170.rows` plus
`roughCount`: isolates ONLY the numerical integral enclosures (`encRough`, `encRow`) and the
evaluation of the pure ideal Buchstab–Euler prime sums (with `eulerProd` and `25000 · εDeep`
already discharged by `EulerBridge`) against `roughIntegral` / `rowIntegral`. -/
structure RowIntegralCert where
  roughIntegral : ℝ
  rowIntegral : List ℕ → ℝ
  ηInt : ℝ
  ηInt_nonneg : 0 ≤ ηInt
  ηInt_le : ηInt ≤ 5 / 10 ^ 7
  -- Level exponents for `roughCount`, marked/coarse rows, and row `[2001]`
  θR : ℝ
  θ : List ℕ → ℝ
  hθNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg →
    ((keyUpperExp r.1 : ℚ) : ℝ) + 100 / 1149 ≤ θ r.1
  θ2001₁ : ℝ
  θ2001₀ : ℝ
  hθ2001₀ : (100 : ℝ) / 1149 ≤ θ2001₀
  -- Table-1 cutoffs and levels
  w₁ : List ℕ → ℕ → Finset ℕ → ℝ
  w₂ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ
  D₂ : List ℕ → ℕ → Finset ℕ → ℝ
  D₃ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ
  D₄ : List ℕ → ℕ → Finset ℕ → ℕ → ℕ → ℝ
  hw₁_min : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
    ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, (N : ℝ) ^ vMinDeep ≤ w₁ r.1 N S
  hD₂ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
    ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, 0 < D₂ r.1 N S
  hw₂_min : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
    ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S),
      (N : ℝ) ^ vMinDeep ≤ w₂ r.1 N S q
  hD₃ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
    ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S),
      min (w₂ r.1 N S q) (q : ℝ) ≤ D₃ r.1 N S q
  hD₄ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
    ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S),
      ∀ ℓ ∈ siftPrimesIco N (w₂ r.1 N S q) q, 0 < D₄ r.1 N S q ℓ
  -- Class-B multiple-integral enclosures
  encRough : (Rows170.roughPrice : ℝ) ≤ roughIntegral
  encRow : ∀ r ∈ Rows170.rows, (r.price : ℝ) ≤ rowIntegral r.1
  -- Pure ideal Buchstab–Euler prime-sum evaluations (no `eulerProd` or `25000 · εDeep`)
  evalRough : ∀ N, InRange N → (roughIntegral - ηInt) * H N ≤ idealRoughLower θR N
  evalMarkedNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → ∀ N, InRange N →
    idealMarkedUpper (θ r.1) r.1 N ≤ -((rowIntegral r.1 - ηInt) * H N)
  evalMarkedPos : ∀ r ∈ Rows170.rows, classifyRow r = .markedPos → ∀ N, InRange N →
    (rowIntegral r.1 - ηInt) * H N ≤ idealMarkedLower (θ r.1) r.1 N
  evalTable1 : ∀ r ∈ Rows170.rows, classifyRow r = .table1 → ∀ N, InRange N →
    (rowIntegral r.1 - ηInt) * H N ≤
      idealTable1 (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1) r.1 N
  evalCoarsePos : ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos → ∀ N, InRange N →
    (rowIntegral r.1 - ηInt) * H N ≤ idealCoarseLower (θ r.1) r.1 N
  eval2001 : ∀ N, InRange N → (rowIntegral [2001] - ηInt) * H N ≤ ideal2001 θ2001₁ θ2001₀ N

private lemma vMinDeep_le_roughExp : vMinDeep ≤ (100 : ℝ) / 1149 := by
  rw [vMinDeep_def]
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact le_trans (by norm_num : (1149 : ℝ) ≤ 100 * (10 : ℝ) ^ (2 : ℕ))
    (mul_le_mul_of_nonneg_left (ten_pow_mono' (by omega)) (by norm_num))

private lemma zRough_ge_vMin {N : ℕ} (hN : E 7 14000 ≤ N) : (N : ℝ) ^ vMinDeep ≤ zRough N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by norm_num : 1 ≤ 4096) (le_trans E7_ge hN)
  exact Real.rpow_le_rpow_of_exponent_le hN1 vMinDeep_le_roughExp

private lemma zBand1_ge_vMin {N : ℕ} (hN : E 7 14000 ≤ N) : (N : ℝ) ^ vMinDeep ≤ zBand1 N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by norm_num : 1 ≤ 4096) (le_trans E7_ge hN)
  exact Real.rpow_le_rpow_of_exponent_le hN1 (le_trans vMinDeep_le_roughExp (by norm_num))

private lemma one_lt_rpow_vMin {N : ℕ} (hN : E 7 14000 ≤ N) : (1 : ℝ) < (N : ℝ) ^ vMinDeep := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 4096) (le_trans E7_ge hN)
  exact Real.one_lt_rpow hN1 vMinDeep_pos

private lemma mass_err_le_δEuler {N : ℕ} {C : ℝ} (hC : C ≤ 24576 * (10 : ℝ) ^ (640 : ℕ)) :
    C * ((N : ℝ) / Real.log N) * (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤
      δEuler * H N := by
  have hH : ((N : ℝ) / Real.log N) * (CN N / Real.log N) = H N := by
    unfold H; ring
  have hH0 : 0 ≤ H N := by
    unfold H; exact div_nonneg (mul_nonneg (CN_pos N).le (Nat.cast_nonneg N)) (sq_nonneg _)
  have hconst : C * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤ δEuler := by
    unfold δEuler
    have h1 : C * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤
        (24576 * (10 : ℝ) ^ (640 : ℕ)) * (1 / (10 : ℝ) ^ (8000 : ℕ)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have h2 : (24576 * (10 : ℝ) ^ (640 : ℕ)) * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤
        1 / (10 : ℝ) ^ (50 : ℕ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hadd : (10 : ℝ) ^ (640 : ℕ) * (10 : ℝ) ^ (50 : ℕ) = (10 : ℝ) ^ (690 : ℕ) := by
        rw [← pow_add]
      calc 24576 * (10 : ℝ) ^ (640 : ℕ) * (10 : ℝ) ^ (50 : ℕ)
          = 24576 * ((10 : ℝ) ^ (640 : ℕ) * (10 : ℝ) ^ (50 : ℕ)) := by
            generalize (10 : ℝ) ^ (640 : ℕ) = a; generalize (10 : ℝ) ^ (50 : ℕ) = b; ring
        _ = 24576 * (10 : ℝ) ^ (690 : ℕ) := by rw [hadd]
        _ ≤ (10 : ℝ) ^ (8000 : ℕ) := mul_ten_pow_le' (a := 5) (by norm_num) (by omega)
    exact le_trans h1 h2
  calc C * ((N : ℝ) / Real.log N) * (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ))
      = (C * (1 / (10 : ℝ) ^ (8000 : ℕ))) * (((N : ℝ) / Real.log N) * (CN N / Real.log N)) := by
        generalize (10 : ℝ) ^ (8000 : ℕ) = c; ring
    _ = (C * (1 / (10 : ℝ) ^ (8000 : ℕ))) * H N := by rw [hH]
    _ ≤ δEuler * H N := mul_le_mul_of_nonneg_right hconst hH0

private lemma small_coeff_le : (8192 : ℝ) ≤ 24576 * (10 : ℝ) ^ (640 : ℕ) :=
  le_trans (by norm_num : (8192 : ℝ) ≤ 24576 * 1)
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by norm_num))

/-- (1) `roughCount` main-term transfer at `εDeep`. -/
theorem mainRough_of_cert (hM : MertensRSPremise) (cert : RowIntegralCert)
    (N : ℕ) (hN : InRange N) :
    (cert.roughIntegral - (cert.ηInt + δEuler)) * H N ≤
      mainRoughLower εDeep (fun n => (n : ℝ) ^ cert.θR) N := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hlow := mainPreLowerGen_ge_ideal hM hN (zRough_ge_vMin hN.2) (zRough_le hN1.le)
    (D := (N : ℝ) ^ cert.θR) (shiftedSet N)
  rw [← siftPrimes_eq_siftP hN1] at hlow
  have hmass : sieveMass (shiftedSet N) (fun _ => 1) ≤ 8192 * ((N : ℝ) / Real.log N) := by
    rw [sieveMass_shiftedSet]
    have h4 := shiftedCoprimePrimes_card_le hN.2
    have hnn : 0 ≤ (N : ℝ) / Real.log N := div_nonneg (Nat.cast_nonneg N) (Real.log_natCast_nonneg N)
    linarith only [h4, hnn, show 4 * (N : ℝ) / Real.log N = 4 * ((N : ℝ) / Real.log N) by ring]
  have herr : sieveMass (shiftedSet N) (fun _ => 1) * (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤
      δEuler * H N :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmass (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N)))
      (by positivity)) (mass_err_le_δEuler small_coeff_le)
  have heval := cert.evalRough N hN
  unfold mainRoughLower
  unfold idealRoughLower at heval
  generalize (10 : ℝ) ^ (8000 : ℕ) = c at hlow herr
  linarith only [hlow, herr, heval]

/-- (2) `markedNeg` (102 rows) main-term transfer at `εDeep`. -/
theorem mainMarkedNeg_of_cert (hM : MertensRSPremise) (cert : RowIntegralCert)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .markedNeg)
    (N : ℕ) (hN : InRange N) :
    ∑ S ∈ markedFam r.1 N, mainPre εDeep (levelD (cert.θ r.1)) N S ≤
      -((cert.rowIntegral r.1 - (cert.ηInt + δEuler)) * H N) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hk := (rows170_markedNeg_spec r hr hc).2
  have hθ := cert.hθNeg r hr hc
  have hsum : ∑ S ∈ markedFam r.1 N, mainPre εDeep (levelD (cert.θ r.1)) N S ≤
      idealMarkedUpper (cert.θ r.1) r.1 N +
        (∑ S ∈ markedFam r.1 N, sieveMass (markedI N S) (fun _ => 1)) *
          (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) := by
    rw [Finset.sum_mul, Finset.sum_mul, idealMarkedUpper, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    have hzD := zRough_le_levelD_exact hk hθ hN1 hS
    have h1 := mainPreUpperGen_le_ideal hM hN (zRough_ge_vMin hN.2) (zRough_le hN1.le) hzD (markedI N S)
    rw [← siftPrimes_eq_siftP hN1] at h1
    exact h1
  have herr := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_sieveMass_markedFam_le (key := r.1) hN.2)
      (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N))) (by positivity))
    (mass_err_le_δEuler small_coeff_le)
  have heval := cert.evalMarkedNeg r hr hc N hN
  generalize (10 : ℝ) ^ (8000 : ℕ) = c at hsum herr
  linarith only [hsum, herr, heval]

/-- (3) `markedPos` (76 rows) main-term transfer at `εDeep`. -/
theorem mainMarkedPos_of_cert (hM : MertensRSPremise) (cert : RowIntegralCert)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .markedPos)
    (N : ℕ) (hN : InRange N) :
    (cert.rowIntegral r.1 - (cert.ηInt + δEuler)) * H N ≤
      ∑ S ∈ markedFam r.1 N, mainPreLower εDeep (levelD (cert.θ r.1)) N S := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hsum : idealMarkedLower (cert.θ r.1) r.1 N -
        (∑ S ∈ markedFam r.1 N, sieveMass (markedI N S) (fun _ => 1)) *
          (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤
      ∑ S ∈ markedFam r.1 N, mainPreLower εDeep (levelD (cert.θ r.1)) N S := by
    rw [Finset.sum_mul, Finset.sum_mul, idealMarkedLower, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have h1 := mainPreLowerGen_ge_ideal hM hN (zRough_ge_vMin hN.2) (zRough_le hN1.le)
      (D := levelD (cert.θ r.1) N S) (markedI N S)
    rw [← siftPrimes_eq_siftP hN1] at h1
    exact h1
  have herr := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_sieveMass_markedFam_le (key := r.1) hN.2)
      (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N))) (by positivity))
    (mass_err_le_δEuler small_coeff_le)
  have heval := cert.evalMarkedPos r hr hc N hN
  generalize (10 : ℝ) ^ (8000 : ℕ) = c at hsum herr
  linarith only [hsum, herr, heval]

/-- (4) `table1` (8 rows) two-stage Buchstab main-term transfer at `εDeep`. -/
theorem mainTable1_of_cert (hM : MertensRSPremise) (cert : RowIntegralCert)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .table1)
    (N : ℕ) (hN : InRange N) :
    (cert.rowIntegral r.1 - (cert.ηInt + δEuler)) * H N ≤
      ∑ S ∈ markedFam r.1 N,
        mainTable1 εDeep (cert.w₁ r.1) (cert.w₂ r.1) (cert.D₂ r.1) (cert.D₃ r.1) (cert.D₄ r.1) N S := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hw₁ := cert.hw₁_min r hr hc N hN
  have hw₂ := cert.hw₂_min r hr hc N hN
  have hD₃ := cert.hD₃ r hr hc N hN
  set Efac := (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ))
  have hS_pt : ∀ S ∈ markedFam r.1 N,
      (idealLowerGen (min (cert.w₁ r.1 N S) (zRough N)) (cert.D₂ r.1 N S) (markedI N S) N -
        ∑ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
          (idealUpperGen (min (cert.w₂ r.1 N S q) (q : ℝ)) (cert.D₃ r.1 N S q) (markedI N (insert q S)) N -
            ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
              idealLowerGen (ℓ : ℝ) (cert.D₄ r.1 N S q ℓ) (markedI N (insert ℓ (insert q S))) N))
      - (sieveMass (markedI N S) (fun _ => 1) * Efac +
          ∑ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
            (sieveMass (markedI N (insert q S)) (fun _ => 1) * Efac +
              ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
                sieveMass (markedI N (insert ℓ (insert q S))) (fun _ => 1) * Efac))
      ≤ mainTable1 εDeep (cert.w₁ r.1) (cert.w₂ r.1) (cert.D₂ r.1) (cert.D₃ r.1) (cert.D₄ r.1) N S := by
    intro S hS
    have h2 : idealLowerGen (min (cert.w₁ r.1 N S) (zRough N)) (cert.D₂ r.1 N S) (markedI N S) N
        - sieveMass (markedI N S) (fun _ => 1) * Efac
        ≤ mainB2 εDeep (cert.w₁ r.1) (cert.D₂ r.1) N S := by
      have h := mainPreLowerGen_ge_ideal hM hN (le_min (hw₁ S hS) (zRough_ge_vMin hN.2))
        (le_trans (min_le_right _ _) (zRough_le hN1.le)) (D := cert.D₂ r.1 N S) (markedI N S)
      rw [← siftPrimes_filter_lt_eq_siftP hN1] at h
      simpa [mainB2, siftPrimesBelow, Efac, mul_assoc] using h
    have h34 : ∀ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
        (mainB3 εDeep (cert.w₂ r.1) (cert.D₃ r.1) N S q -
          ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q, mainB4 εDeep (cert.D₄ r.1) N S q ℓ)
        ≤ (idealUpperGen (min (cert.w₂ r.1 N S q) (q : ℝ)) (cert.D₃ r.1 N S q) (markedI N (insert q S)) N -
            ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
              idealLowerGen (ℓ : ℝ) (cert.D₄ r.1 N S q ℓ) (markedI N (insert ℓ (insert q S))) N)
          + (sieveMass (markedI N (insert q S)) (fun _ => 1) * Efac +
              ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
                sieveMass (markedI N (insert ℓ (insert q S))) (fun _ => 1) * Efac) := by
      intro q hq
      have hqP : q ∈ siftPrimes N := (Finset.mem_filter.1 hq).1
      have hqw : (N : ℝ) ^ vMinDeep ≤ (q : ℝ) := le_trans (hw₁ S hS) (Finset.mem_filter.1 hq).2
      have hqN : (q : ℝ) ≤ (N : ℝ) := le_trans (siftPrimes_lt_zRough hN1 hqP).le (zRough_le hN1.le)
      have h3 : mainB3 εDeep (cert.w₂ r.1) (cert.D₃ r.1) N S q ≤
          idealUpperGen (min (cert.w₂ r.1 N S q) (q : ℝ)) (cert.D₃ r.1 N S q) (markedI N (insert q S)) N
            + sieveMass (markedI N (insert q S)) (fun _ => 1) * Efac := by
        have h := mainPreUpperGen_le_ideal hM hN (le_min (hw₂ S hS q hq) hqw)
          (le_trans (min_le_right _ _) hqN) (hD₃ S hS q hq) (markedI N (insert q S))
        rw [← siftPrimesBelowLt_eq_siftP hN1 (cert.w₂ r.1 N S q) hqP] at h
        simpa [mainB3, Efac, mul_assoc] using h
      have h4 : ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
            (idealLowerGen (ℓ : ℝ) (cert.D₄ r.1 N S q ℓ) (markedI N (insert ℓ (insert q S))) N
              - sieveMass (markedI N (insert ℓ (insert q S))) (fun _ => 1) * Efac) ≤
          ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q, mainB4 εDeep (cert.D₄ r.1) N S q ℓ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓP : ℓ ∈ siftPrimes N := (Finset.mem_filter.1 hℓ).1
        have hℓw : (N : ℝ) ^ vMinDeep ≤ (ℓ : ℝ) :=
          le_trans (hw₂ S hS q hq) (Finset.mem_filter.1 hℓ).2.1
        have hℓN : (ℓ : ℝ) ≤ (N : ℝ) :=
          le_trans (siftPrimes_lt_zRough hN1 hℓP).le (zRough_le hN1.le)
        have h := mainPreLowerGen_ge_ideal hM hN hℓw hℓN (D := cert.D₄ r.1 N S q ℓ)
          (markedI N (insert ℓ (insert q S)))
        rw [← siftPrimes_filter_nat_lt_eq_siftP hN1 hℓP] at h
        simpa [mainB4, siftPrimesLt, Efac, mul_assoc] using h
      rw [Finset.sum_sub_distrib] at h4
      have hsub := sub_le_sub h3 h4
      have hrw : ∀ a b c d : ℝ, a + b - (c - d) = (a - c) + (b + d) := fun _ _ _ _ => by ring
      rwa [hrw] at hsub
    have hsum34 := Finset.sum_le_sum h34
    rw [Finset.sum_add_distrib] at hsum34
    unfold mainTable1
    have hsub := sub_le_sub h2 hsum34
    have hrw : ∀ a b c d : ℝ, a - b - (c + d) = (a - c) - (b + d) := fun _ _ _ _ => by ring
    rwa [hrw] at hsub
  have hsum := Finset.sum_le_sum hS_pt
  rw [Finset.sum_sub_distrib] at hsum
  have hM2 := sum_sieveMass_markedFam_le (key := r.1) hN.2
  have hM3 := sum_sieveMass_table1_B3_le (key := r.1) hN.2 (cert.w₁ r.1) hw₁
  have hM4 := sum_sieveMass_table1_B4_le (key := r.1) hN.2 (cert.w₁ r.1) (cert.w₂ r.1) hw₁ hw₂
  have htot_mass :
      (∑ S ∈ markedFam r.1 N,
        (sieveMass (markedI N S) (fun _ => 1) +
          ∑ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
            (sieveMass (markedI N (insert q S)) (fun _ => 1) +
              ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
                sieveMass (markedI N (insert ℓ (insert q S))) (fun _ => 1))))
      ≤ 24576 * (10 : ℝ) ^ (640 : ℕ) * ((N : ℝ) / Real.log N) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : (8192 : ℝ) ≤ 8192 * (10 : ℝ) ^ (640 : ℕ) :=
      le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
    have h2 : (8192 : ℝ) * (10 : ℝ) ^ (320 : ℕ) ≤ 8192 * (10 : ℝ) ^ (640 : ℕ) :=
      mul_le_mul_of_nonneg_left (ten_pow_mono' (by omega)) (by norm_num)
    have hnn : 0 ≤ (N : ℝ) / Real.log N := div_nonneg (Nat.cast_nonneg N) (Real.log_natCast_nonneg N)
    have hM2' := le_trans hM2 (mul_le_mul_of_nonneg_right h1 hnn)
    have hM3' := le_trans hM3 (mul_le_mul_of_nonneg_right h2 hnn)
    generalize (10 : ℝ) ^ (640 : ℕ) = c at hM2' hM3' hM4 ⊢
    linarith only [hM2', hM3', hM4]
  have herr_eq :
      (∑ S ∈ markedFam r.1 N,
        (sieveMass (markedI N S) (fun _ => 1) * Efac +
          ∑ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
            (sieveMass (markedI N (insert q S)) (fun _ => 1) * Efac +
              ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
                sieveMass (markedI N (insert ℓ (insert q S))) (fun _ => 1) * Efac))) =
      (∑ S ∈ markedFam r.1 N,
        (sieveMass (markedI N S) (fun _ => 1) +
          ∑ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
            (sieveMass (markedI N (insert q S)) (fun _ => 1) +
              ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
                sieveMass (markedI N (insert ℓ (insert q S))) (fun _ => 1)))) * Efac := by
    simp only [Finset.sum_mul, add_mul]
  have hEfac0 : 0 ≤ Efac := mul_nonneg (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N)) (by positivity)
  have herr : (∑ S ∈ markedFam r.1 N,
        (sieveMass (markedI N S) (fun _ => 1) * Efac +
          ∑ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
            (sieveMass (markedI N (insert q S)) (fun _ => 1) * Efac +
              ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
                sieveMass (markedI N (insert ℓ (insert q S))) (fun _ => 1) * Efac))) ≤ δEuler * H N := by
    rw [herr_eq]
    have h1 := mul_le_mul_of_nonneg_right htot_mass hEfac0
    have h2 : 24576 * (10 : ℝ) ^ (640 : ℕ) * ((N : ℝ) / Real.log N) * Efac ≤ δEuler * H N := by
      unfold Efac
      rw [← mul_assoc]
      exact mass_err_le_δEuler le_rfl
    exact le_trans h1 h2
  have heval := cert.evalTable1 r hr hc N hN
  unfold idealTable1 at heval
  exact le_trans (by linarith only [heval] :
      (cert.rowIntegral r.1 - (cert.ηInt + δEuler)) * H N ≤
        (∑ S ∈ markedFam r.1 N,
          (idealLowerGen (min (cert.w₁ r.1 N S) (zRough N)) (cert.D₂ r.1 N S) (markedI N S) N -
            ∑ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
              (idealUpperGen (min (cert.w₂ r.1 N S q) (q : ℝ)) (cert.D₃ r.1 N S q) (markedI N (insert q S)) N -
                ∑ ℓ ∈ siftPrimesIco N (cert.w₂ r.1 N S q) q,
                  idealLowerGen (ℓ : ℝ) (cert.D₄ r.1 N S q ℓ) (markedI N (insert ℓ (insert q S))) N))) -
          δEuler * H N)
    (le_trans (sub_le_sub_left herr _) hsum)

/-- (5) `coarsePairPos` (3 rows) main-term transfer at `εDeep`. -/
theorem mainCoarsePos_of_cert (hM : MertensRSPremise) (cert : RowIntegralCert)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .coarsePairPos)
    (N : ℕ) (hN : InRange N) :
    (cert.rowIntegral r.1 - (cert.ηInt + δEuler)) * H N ≤
      ∑ S ∈ coarseFam r.1 N, mainPreLower εDeep (levelD (cert.θ r.1)) N S := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hsum : idealCoarseLower (cert.θ r.1) r.1 N -
        (∑ S ∈ coarseFam r.1 N, sieveMass (markedI N S) (fun _ => 1)) *
          (CN N / Real.log N) * (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤
      ∑ S ∈ coarseFam r.1 N, mainPreLower εDeep (levelD (cert.θ r.1)) N S := by
    rw [Finset.sum_mul, Finset.sum_mul, idealCoarseLower, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have h1 := mainPreLowerGen_ge_ideal hM hN (zRough_ge_vMin hN.2) (zRough_le hN1.le)
      (D := levelD (cert.θ r.1) N S) (markedI N S)
    rw [← siftPrimes_eq_siftP hN1] at h1
    exact h1
  have herr := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_sieveMass_coarseFam_le (key := r.1) hN.2)
      (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N))) (by positivity))
    (mass_err_le_δEuler small_coeff_le)
  have heval := cert.evalCoarsePos r hr hc N hN
  generalize (10 : ℝ) ^ (8000 : ℕ) = c at hsum herr
  linarith only [hsum, herr, heval]

/-- (6) `row [2001]` main-term transfer at `εDeep`. -/
theorem main2001_of_cert (hM : MertensRSPremise) (cert : RowIntegralCert)
    (N : ℕ) (hN : InRange N) :
    (cert.rowIntegral [2001] - (cert.ηInt + δEuler)) * H N ≤
      main2001Pre εDeep (fun n => (n : ℝ) ^ cert.θ2001₁) (fun n => (n : ℝ) ^ cert.θ2001₀) N := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
  have hzD0 : zRough N ≤ (N : ℝ) ^ cert.θ2001₀ := by
    unfold zRough; exact Real.rpow_le_rpow_of_exponent_le hN1R cert.hθ2001₀
  have hlow := mainPreLowerGen_ge_ideal hM hN (zBand1_ge_vMin hN.2) (zBand1_le hN1.le)
    (D := (N : ℝ) ^ cert.θ2001₁) (shiftedSet N)
  rw [← siftPrimesBand1_eq_siftP hN1] at hlow
  have hup := mainPreUpperGen_le_ideal hM hN (zRough_ge_vMin hN.2) (zRough_le hN1.le)
    hzD0 (shiftedSet N)
  rw [← siftPrimes_eq_siftP hN1] at hup
  have hmass : 2 * sieveMass (shiftedSet N) (fun _ => 1) ≤ 8192 * ((N : ℝ) / Real.log N) := by
    rw [sieveMass_shiftedSet]
    have h4 := shiftedCoprimePrimes_card_le hN.2
    have hnn : 0 ≤ (N : ℝ) / Real.log N := div_nonneg (Nat.cast_nonneg N) (Real.log_natCast_nonneg N)
    linarith only [h4, hnn, show 4 * (N : ℝ) / Real.log N = 4 * ((N : ℝ) / Real.log N) by ring]
  have herr : 2 * sieveMass (shiftedSet N) (fun _ => 1) * (CN N / Real.log N) *
        (1 / (10 : ℝ) ^ (8000 : ℕ)) ≤ δEuler * H N :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmass (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N)))
      (by positivity)) (mass_err_le_δEuler small_coeff_le)
  have heval := cert.eval2001 N hN
  unfold main2001Pre mainBand1Lower mainRoughUpper
  unfold ideal2001 at heval
  generalize (10 : ℝ) ^ (8000 : ℕ) = c at hlow hup herr
  linarith only [hlow, hup, herr, heval]

/-- Convenience helper: Table-1 cutoffs `≥ N^{vMinDeep}` automatically satisfy `1 < w₁` and `1 < w₂`. -/
theorem RowIntegralCert.hw₁ (cert : RowIntegralCert) :
    ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, 1 < cert.w₁ r.1 N S :=
  fun r hr hc N hN S hS => lt_of_lt_of_le (one_lt_rpow_vMin hN.2) (cert.hw₁_min r hr hc N hN S hS)

theorem RowIntegralCert.hw₂ (cert : RowIntegralCert) :
    ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (cert.w₁ r.1 N S),
        1 < cert.w₂ r.1 N S q :=
  fun r hr hc N hN S hS q hq =>
    lt_of_lt_of_le (one_lt_rpow_vMin hN.2) (cert.hw₂_min r hr hc N hN S hS q hq)

end GoldbachBelowTwo.Lower170.Wire.Transfer
