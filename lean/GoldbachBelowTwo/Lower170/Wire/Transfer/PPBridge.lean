import GoldbachBelowTwo.Lower170.Wire.AllRows
import GoldbachBelowTwo.Distribution.Statements
import GoldbachBelowTwo.Distribution.Elementary
import GoldbachBelowTwo.Distribution.TransferEuler.Totient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Transfer-PP bridge for all 5 row classes of `Rows170.rows` plus `roughCount`

Connects the presieved Rosser–Iwaniec remainder sums (`wRem` of `lamRoughLower`, `lamPre`,
`lamPreLower`, `remTable1`, `rem2001Pre`) across all 190 rows and `roughCount` to
`Distribution.TransferPPStatement deepColumn`:

1. **Elementary bounds**: `divisors_card_le_two_mul_sqrt`, `mul_N_div_log10_le_H`,
   `ten_pow_300_mul_log4_le_rpow_alpha`.
2. **Exact algebraic `wRem` → `primeProgErr` bridge**: `wRem_shiftedSet_eq_primeProgErr`,
   `sum_wRem_markedI_eq_primeProgErr_sub`, `remTable1_sum_eq_three_stages`,
   `rem2001Pre_eq_primeProgErr_sub`.
3. **Single-prime `primePPChart` + proved `Elementary.lean` difference bound**:
   `primeProgErr_sub_PPChart_error_le` and `primeProgErr_le_of_transferPP`.
4. **Admissible `PPChart` realizations**: `AdmissiblePPChart`, `HasPPRemRealization`,
   `HasPPRemRealization.ofPrimeProgErr`, `HasPPRemRealization.abs_le_of_transferPP`,
   and `Rows170PPRealization` discharging all 6 remainder bounds with `δPP = 1 / 10 ^ 50`.
-/

namespace GoldbachBelowTwo.Lower170.Wire.Transfer

open Finset Real
open GoldbachBelowTwo SignedWeight GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
  GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.Elementary
  GoldbachBelowTwo.Distribution.TransferEuler

/-! ### Section 1: Elementary bounds on `N ≥ E_7(14000)` -/

/-- The uniform remainder tolerance `δPP = 10⁻⁵⁰` per unit `H_N`. -/
noncomputable def δPP : ℝ := 1 / 10 ^ 50

/-- Total scalar weight cap for multi-chart realizations (`10^1000`). -/
noncomputable def chartWeightCap : ℝ := (10 : ℝ) ^ (1000 : ℕ)

private lemma ten_pow_nonneg (n : ℕ) : (0 : ℝ) ≤ (10 : ℝ) ^ n := pow_nonneg (by norm_num) n
private lemma ten_pow_mono {a b : ℕ} (h : a ≤ b) : (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private lemma mul_ten_pow_le {c : ℝ} {a b k : ℕ} (hc : c ≤ (10 : ℝ) ^ a) (hab : a + b ≤ k) :
    c * (10 : ℝ) ^ b ≤ (10 : ℝ) ^ k :=
  calc c * (10 : ℝ) ^ b
      ≤ (10 : ℝ) ^ a * (10 : ℝ) ^ b := mul_le_mul_of_nonneg_right hc (ten_pow_nonneg b)
    _ = (10 : ℝ) ^ (a + b) := (pow_add (10 : ℝ) a b).symm
    _ ≤ (10 : ℝ) ^ k := ten_pow_mono hab

theorem two_inv_100_le_δPP : (2 : ℝ) / 10 ^ 100 ≤ δPP := by
  unfold δPP
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_ten_pow_le (a := 1) (by norm_num) (by omega)

/-- Elementary divisor-count bound `τ(m) ≤ 2 (√m + 1)`. -/
theorem divisors_card_le_two_mul_sqrt (m : ℕ) :
    (m.divisors.card : ℝ) ≤ 2 * (Real.sqrt m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set s := Nat.sqrt m
  have hlo : (m.divisors.filter (fun d => d ≤ s)).card ≤ s + 1 := by
    have hsub : m.divisors.filter (fun d => d ≤ s) ⊆ Finset.range (s + 1) := fun d hd =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hd).2)
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hhi : (m.divisors.filter (fun d => ¬ d ≤ s)).card ≤ s + 1 := by
    have hinj : Set.InjOn (fun d => m / d) (m.divisors.filter (fun d => ¬ d ≤ s) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 := Nat.mem_divisors.1 (Finset.mem_filter.1 hd₁).1
      have h2 := Nat.mem_divisors.1 (Finset.mem_filter.1 hd₂).1
      have hqpos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm h1.1) (Nat.pos_of_dvd_of_pos h1.1 hm)
      have hm1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' h1.1
      have hm2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' h2.1
      rw [← heq] at hm2
      exact Nat.eq_of_mul_eq_mul_right hqpos (hm1.trans hm2.symm)
    have hsub : (m.divisors.filter (fun d => ¬ d ≤ s)).image (fun d => m / d) ⊆
        Finset.range (s + 1) := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hq
      have hdgt : s + 1 ≤ d := by have := (Finset.mem_filter.1 hd).2; omega
      have hsq : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
      have hqle : m / d ≤ s := by
        by_contra h
        have hqge : s + 1 ≤ m / d := by omega
        have hmul : (s + 1) * (s + 1) ≤ d * (m / d) := Nat.mul_le_mul hdgt hqge
        have hle : d * (m / d) ≤ m := Nat.mul_div_le m d
        omega
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hqle)
    calc (m.divisors.filter (fun d => ¬ d ≤ s)).card
        = ((m.divisors.filter (fun d => ¬ d ≤ s)).image (fun d => m / d)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (s + 1)).card := Finset.card_le_card hsub
      _ = s + 1 := Finset.card_range _
  have hcard : m.divisors.card ≤ 2 * (s + 1) := by
    have hsplit : m.divisors =
        m.divisors.filter (fun d => d ≤ s) ∪ m.divisors.filter (fun d => ¬ d ≤ s) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    calc m.divisors.card
        = (m.divisors.filter (fun d => d ≤ s) ∪ m.divisors.filter (fun d => ¬ d ≤ s)).card :=
            congrArg Finset.card hsplit
      _ ≤ (m.divisors.filter (fun d => d ≤ s)).card +
            (m.divisors.filter (fun d => ¬ d ≤ s)).card := Finset.card_union_le _ _
      _ ≤ (s + 1) + (s + 1) := Nat.add_le_add hlo hhi
      _ = 2 * (s + 1) := by ring
  have hsle : (s : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg m), sq]
    exact_mod_cast Nat.sqrt_le m
  have hcardR : (m.divisors.card : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast hcard
  linarith only [hcardR, hsle]

/-- On `N ≥ E_7(14000)`, `M · N / (log N)^10 ≤ 10⁻¹⁰⁰ · H_N` for every `M ≤ chartWeightCap`. -/
theorem mul_N_div_log10_le_H {N : ℕ} {M : ℝ} (hN : E 7 14000 ≤ N) (hM : M ≤ chartWeightCap) :
    M * ((N : ℝ) / Real.log N ^ 10) ≤ (1 / (10 : ℝ) ^ (100 : ℕ)) * H N := by
  have hL := log_ge_of_range hN
  clear hN
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hH := H_ge N
  have hL8 : 2 * (10 : ℝ) ^ (1100 : ℕ) ≤ Real.log N ^ 8 := by
    have h1600 : 2 * (10 : ℝ) ^ (1100 : ℕ) ≤ (10 : ℝ) ^ (1600 : ℕ) :=
      mul_ten_pow_le (a := 1) (by norm_num) (by omega)
    have hpow : ((10 : ℝ) ^ (200 : ℕ)) ^ 8 ≤ Real.log N ^ 8 :=
      pow_le_pow_left₀ (ten_pow_nonneg 200) hL 8
    rw [← pow_mul] at hpow
    exact le_trans h1600 hpow
  have hstep1 : M * ((N : ℝ) / Real.log N ^ 10) ≤ chartWeightCap * ((N : ℝ) / Real.log N ^ 10) :=
    mul_le_mul_of_nonneg_right hM (div_nonneg (Nat.cast_nonneg N) (pow_nonneg hL0.le 10))
  have hstep2 : chartWeightCap * ((N : ℝ) / Real.log N ^ 10) ≤
      (1 / (10 : ℝ) ^ (100 : ℕ)) * ((N : ℝ) / (2 * Real.log N ^ 2)) := by
    unfold chartWeightCap
    have h1100 : (10 : ℝ) ^ (1000 : ℕ) * (2 * (10 : ℝ) ^ (100 : ℕ)) =
        2 * (10 : ℝ) ^ (1100 : ℕ) := by
      calc (10 : ℝ) ^ (1000 : ℕ) * (2 * (10 : ℝ) ^ (100 : ℕ))
          = 2 * ((10 : ℝ) ^ (1000 : ℕ) * (10 : ℝ) ^ (100 : ℕ)) := by
            rw [← mul_assoc, mul_comm ((10 : ℝ) ^ (1000 : ℕ)) 2, mul_assoc]
        _ = 2 * (10 : ℝ) ^ (1100 : ℕ) := by rw [← pow_add]
    have hlhs : (10 : ℝ) ^ (1000 : ℕ) * ((N : ℝ) / Real.log N ^ 10) =
        (N : ℝ) * (10 : ℝ) ^ (1000 : ℕ) / Real.log N ^ 10 := by
      rw [mul_div_assoc', mul_comm]
    have hrhs : (1 / (10 : ℝ) ^ (100 : ℕ)) * ((N : ℝ) / (2 * Real.log N ^ 2)) =
        (N : ℝ) / (2 * (10 : ℝ) ^ (100 : ℕ) * Real.log N ^ 2) := by
      rw [div_mul_div_comm, one_mul, ← mul_assoc, mul_comm ((10 : ℝ) ^ (100 : ℕ)) 2]
    rw [hlhs, hrhs, div_le_div_iff₀ (pow_pos hL0 10) (by positivity)]
    have h10 : Real.log N ^ 10 = Real.log N ^ 8 * Real.log N ^ 2 := by ring
    rw [h10]
    calc (N : ℝ) * (10 : ℝ) ^ (1000 : ℕ) * (2 * (10 : ℝ) ^ (100 : ℕ) * Real.log N ^ 2)
        = (N : ℝ) * ((10 : ℝ) ^ (1000 : ℕ) * (2 * (10 : ℝ) ^ (100 : ℕ)) * Real.log N ^ 2) := by
          generalize (10 : ℝ) ^ (1000 : ℕ) = a; generalize (10 : ℝ) ^ (100 : ℕ) = b; ring
      _ = (N : ℝ) * (2 * (10 : ℝ) ^ (1100 : ℕ) * Real.log N ^ 2) := by rw [h1100]
      _ ≤ (N : ℝ) * (Real.log N ^ 8 * Real.log N ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL8 (sq_nonneg _)) (Nat.cast_nonneg N)
  have hHmul := mul_le_mul_of_nonneg_left hH (one_div_nonneg.2 (ten_pow_nonneg 100))
  exact le_trans (le_trans hstep1 hstep2) hHmul

/-- Lower cutoff exponent `10⁻¹⁰` used in `primeLogRegion` (satisfies `deepColumn.α ≤ 10⁻¹⁰ ≤ 1/8`). -/
noncomputable def primeCutExp : ℝ := 1 / (10 : ℝ) ^ (10 : ℕ)

/-- On `N ≥ E_7(14000)`, `10^300 · (log N)^4 ≤ N^{primeCutExp}`. -/
theorem ten_pow_300_mul_log4_le_rpow_primeCut {N : ℕ} (hN : E 7 14000 ≤ N) :
    (10 : ℝ) ^ (300 : ℕ) * Real.log N ^ 4 ≤ (N : ℝ) ^ primeCutExp := by
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 4096) (le_trans E7_ge hN)
  have hL := log_ge_of_E7 hN
  clear hN
  set L := Real.log N
  have hL1 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ (by norm_num)) hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hsL : (10 : ℝ) ^ (350 : ℕ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (ten_pow_nonneg 350) hL0.le, ← pow_mul]
    exact hL
  have hsLpos : 0 < Real.sqrt L := lt_of_lt_of_le (by positivity) hsL
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      rw [Real.log_sqrt hL0.le]; ring
    linarith only [h1, Real.log_le_sub_one_of_pos hsLpos]
  have hLss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have h30 : (16 : ℝ) * (10 : ℝ) ^ (10 : ℕ) ≤ Real.sqrt L :=
    le_trans (mul_ten_pow_le (a := 2) (by norm_num) (by omega)) hsL
  have hpart1 : 4 * Real.log L ≤ L / (2 * (10 : ℝ) ^ (10 : ℕ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc 4 * Real.log L * (2 * (10 : ℝ) ^ (10 : ℕ))
        ≤ 4 * (2 * Real.sqrt L) * (2 * (10 : ℝ) ^ (10 : ℕ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL (by norm_num)) (by positivity)
      _ = Real.sqrt L * (16 * (10 : ℝ) ^ (10 : ℕ)) := by ring
      _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_left h30 hsLpos.le
      _ = L := hLss
  have hpart2 : (900 : ℝ) ≤ L / (2 * (10 : ℝ) ^ (10 : ℕ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc (900 : ℝ) * (2 * (10 : ℝ) ^ (10 : ℕ))
        = (1800 : ℝ) * (10 : ℝ) ^ (10 : ℕ) := by ring
      _ ≤ (10 : ℝ) ^ (700 : ℕ) := mul_ten_pow_le (a := 4) (by norm_num) (by omega)
      _ ≤ L := hL
  have hexp_arg : (900 : ℝ) + 4 * Real.log L ≤ L * primeCutExp := by
    unfold primeCutExp
    have hsplit : L * (1 / (10 : ℝ) ^ (10 : ℕ)) =
        L / (2 * (10 : ℝ) ^ (10 : ℕ)) + L / (2 * (10 : ℝ) ^ (10 : ℕ)) := by ring
    rw [hsplit]
    exact add_le_add hpart2 hpart1
  have h300 : (10 : ℝ) ^ (300 : ℕ) ≤ Real.exp 900 := by
    have h := ten_pow_le_exp 300
    norm_num at h
    exact h
  have hL4 : L ^ 4 = Real.exp (4 * Real.log L) := by
    rw [show (4 : ℝ) * Real.log L = ((4 : ℕ) : ℝ) * Real.log L by norm_num,
        Real.exp_nat_mul, Real.exp_log hL0]
  calc (10 : ℝ) ^ (300 : ℕ) * L ^ 4
      ≤ Real.exp 900 * Real.exp (4 * Real.log L) := by
        rw [hL4]; exact mul_le_mul_of_nonneg_right h300 (Real.exp_pos _).le
    _ = Real.exp (900 + 4 * Real.log L) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (L * primeCutExp) := Real.exp_le_exp.2 hexp_arg
    _ = (N : ℝ) ^ primeCutExp := (Real.rpow_def_of_pos hNpos _).symm

/-! ### Section 2: Exact algebraic `wRem` → `primeProgErr` bridge -/

/-- Coprime moduli `< N`. -/
def Ds (N : ℕ) : Finset ℕ := (Finset.range N).filter (fun d => d.Coprime N)

open Classical in
/-- Shifted-prime arithmetic progression remainder weighted by `μ` on `Ds N`. -/
noncomputable def primeProgErr (N : ℕ) (μ : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Ds N, μ d *
    ∑ p ∈ shiftedCoprimePrimes N,
      ((if d ∣ N - p then (1 : ℝ) else 0) - 1 / (Nat.totient d : ℝ))

open Classical in
/-- Single-stage modulus weight restricted to divisors of `∏ P`. -/
noncomputable def singleWeight (P : Finset ℕ) (lam : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∣ ∏ p ∈ P, p then lam d else 0

open Classical in
/-- Product-modulus weight `m = (∏ mark i) * d` for a marked family `A`. -/
noncomputable def prodWeight {α : Type*} (A : Finset α) (mark P : α → Finset ℕ)
    (lam : α → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ A,
    if (∏ q ∈ mark i, q) ∣ m ∧ (m / ∏ q ∈ mark i, q) ∣ ∏ p ∈ P i, p then
      lam i (m / ∏ q ∈ mark i, q)
    else 0

open Classical in
/-- Base-modulus weight `m = ∏ mark i` (carrying the sieve density `wDensity`) for `A`. -/
noncomputable def baseWeight {α : Type*} (A : Finset α) (mark P : α → Finset ℕ)
    (lam : α → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ A, if ∏ q ∈ mark i, q = m then wDensity (P i) gShift (lam i) else 0

theorem gMul_gShift_eq_inv_totient {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hd : d ∈ (∏ p ∈ P, p).divisors) :
    gMul gShift d = 1 / (Nat.totient d : ℝ) := by
  have hPsq : Squarefree (∏ p ∈ P, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq))
      (fun p hp => (hP p hp).prime.squarefree)
  have hdsq : Squarefree d := hPsq.squarefree_of_dvd (Nat.mem_divisors.1 hd).1
  have hrad : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hdsq
  unfold gMul gShift
  have hinv := inv_totient_prod d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hrad] at hinv
  exact hinv.symm

theorem markedI_eq_empty_of_not_coprime {N : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hnc : ¬ (∏ q ∈ S, q).Coprime N) :
    markedI N S = ∅ := by
  unfold markedI
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro p hp hdvd
  obtain ⟨hpr, hpP, hpN⟩ := Finset.mem_filter.1 hp
  have hpNlt : p < N := Finset.mem_range.1 hpr
  have hex : ∃ q ∈ S, q ∣ N := by
    by_contra hall
    push Not at hall
    apply hnc
    exact Nat.Coprime.prod_left fun q hq => (Nat.Prime.coprime_iff_not_dvd (hS q hq)).2 (hall q hq)
  obtain ⟨q, hqS, hqN⟩ := hex
  have hqsub : q ∣ N - p := (Finset.dvd_prod_of_mem _ hqS).trans hdvd
  have hqp : q ∣ p := by
    have hadd : N - p + p = N := Nat.sub_add_cancel hpNlt.le
    exact (Nat.dvd_add_right hqsub).1 (hadd.symm ▸ hqN)
  exact hpN ((Nat.prime_dvd_prime_iff_eq (hS q hqS) hpP).1 hqp ▸ hqN)

theorem markedI_eq_empty_of_ge {N : ℕ} {S : Finset ℕ} (hge : N ≤ ∏ q ∈ S, q) :
    markedI N S = ∅ := by
  unfold markedI
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro p hp hdvd
  obtain ⟨hpr, hpP, -⟩ := Finset.mem_filter.1 hp
  have hp2 := hpP.two_le
  have hpN : p < N := Finset.mem_range.1 hpr
  have hle := Nat.le_of_dvd (by omega : 0 < N - p) hdvd
  omega

theorem sieveMass_markedI_eq (N : ℕ) (S : Finset ℕ) :
    sieveMass (markedI N S) (fun _ => 1) =
      ∑ p ∈ shiftedCoprimePrimes N, if (∏ q ∈ S, q) ∣ N - p then (1 : ℝ) else 0 := by
  classical
  have h := sieveCount_markedI N S ∅
  simp only [sieveCount_empty, Finset.notMem_empty, false_implies, implies_true, and_true] at h
  exact h

theorem sieveDivMass_markedI_eq (N : ℕ) (S : Finset ℕ) (d : ℕ) :
    sieveDivMass (markedI N S) (fun _ => 1) d =
      ∑ p ∈ shiftedCoprimePrimes N, if (∏ q ∈ S, q) * d ∣ N - p then (1 : ℝ) else 0 := by
  classical
  rw [sieveDivMass, Finset.sum_filter, markedI, Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun p _ => ?_
    set B := ∏ q ∈ S, q
    have hiff : (B ∣ N - p ∧ d ∣ (N - p) / B) ↔ B * d ∣ N - p :=
      ⟨fun ⟨h1, h2⟩ => Nat.mul_dvd_of_dvd_div h1 h2,
       fun h => ⟨dvd_trans (dvd_mul_right B d) h, Nat.dvd_div_of_mul_dvd h⟩⟩
    by_cases h : B * d ∣ N - p
    · have h' := hiff.2 h; simp [h, h'.1, h'.2]
    · by_cases hB : B ∣ N - p
      · have hnd : ¬ d ∣ (N - p) / B := fun hd => h (hiff.1 ⟨hB, hd⟩)
        simp [h, hB, hnd]
      · simp [h, hB]
  · intro p₁ hp₁ p₂ hp₂ he
    have h1 := Finset.mem_filter.1 hp₁
    have h2 := Finset.mem_filter.1 hp₂
    have hN1 : p₁ < N := Finset.mem_range.1 (Finset.mem_filter.1 h1.1).1
    have hN2 : p₂ < N := Finset.mem_range.1 (Finset.mem_filter.1 h2.1).1
    have := (Nat.div_left_inj h1.2 h2.2).1 he
    omega

/-- **Exact algebraic bridge for `shiftedSet N`** (`roughCount` and both terms of `[2001]`). -/
theorem wRem_shiftedSet_eq_primeProgErr {N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ N) {lam : ℕ → ℝ}
    (hsupp : ∀ d ∈ (∏ p ∈ P, p).divisors, lam d ≠ 0 → d < N) :
    wRem (shiftedSet N) (fun _ => 1) gShift P lam = primeProgErr N (singleWeight P lam) := by
  classical
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hP0 : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hPprime p hp).ne_zero
  have hPcop : (∏ p ∈ P, p).Coprime N :=
    Nat.Coprime.prod_left fun p hp => (Nat.Prime.coprime_iff_not_dvd (hP p hp).1).2 (hP p hp).2
  have hsub : ((∏ p ∈ P, p).divisors.filter (fun d => d < N)) ⊆ Ds N := by
    intro d hd
    obtain ⟨hdv, hdN⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hdN,
      Nat.Coprime.coprime_dvd_left (Nat.mem_divisors.1 hdv).1 hPcop⟩
  unfold wRem primeProgErr singleWeight
  rw [← Finset.sum_subset (Finset.filter_subset (fun d => d < N) (∏ p ∈ P, p).divisors)]
  · rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdv := (Finset.mem_filter.1 hd).1
      have hddiv : d ∣ ∏ p ∈ P, p := (Nat.mem_divisors.1 hdv).1
      rw [ite_eq_left hddiv]
      congr 1
      rw [sieveRem, ← markedI_empty_eq_shiftedSet,
          sieveDivMass_markedI_eq N ∅ d, sieveMass_markedI_eq N ∅,
          gMul_gShift_eq_inv_totient hPprime hdv]
      simp only [Finset.prod_empty, one_mul, one_dvd, ↓reduceIte, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.sum_sub_distrib]
      ring
    · intro d hd hnot
      have hdN : d < N := Finset.mem_range.1 (Finset.mem_filter.1 hd).1
      have hndiv : ¬ d ∣ ∏ p ∈ P, p := fun hdiv =>
        hnot (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdiv, hP0⟩, hdN⟩)
      simp [hndiv]
  · intro d hd hnot
    by_cases h0 : lam d = 0
    · simp [h0]
    · exact absurd (Finset.mem_filter.2 ⟨hd, hsupp d hd h0⟩) hnot

/-- **Exact algebraic bridge for any marked family** (`markedNeg`, `markedPos`, `coarsePairPos`,
and all three Buchstab stages of `table1`). -/
theorem sum_wRem_markedI_eq_primeProgErr_sub {α : Type*} {N : ℕ} (A : Finset α)
    (mark P : α → Finset ℕ) (lam : α → ℕ → ℝ)
    (hmark : ∀ i ∈ A, ∀ q ∈ mark i, q.Prime)
    (hP : ∀ i ∈ A, ∀ p ∈ P i, p.Prime ∧ ¬ p ∣ N)
    (hdisj : ∀ i ∈ A, Disjoint (mark i) (P i))
    (hsupp : ∀ i ∈ A, ∀ d ∈ (∏ p ∈ P i, p).divisors, lam i d ≠ 0 →
      (∏ q ∈ mark i, q) * d < N) :
    ∑ i ∈ A, wRem (markedI N (mark i)) (fun _ => 1) gShift (P i) (lam i) =
      primeProgErr N (prodWeight
        (A.filter (fun i => (∏ q ∈ mark i, q).Coprime N ∧ ∏ q ∈ mark i, q < N)) mark P lam)
      - primeProgErr N (baseWeight
        (A.filter (fun i => (∏ q ∈ mark i, q).Coprime N ∧ ∏ q ∈ mark i, q < N)) mark P lam) := by
  classical
  set A' := A.filter (fun i => (∏ q ∈ mark i, q).Coprime N ∧ ∏ q ∈ mark i, q < N)
  set errAt : ℕ → ℝ := fun m =>
    ∑ p ∈ shiftedCoprimePrimes N, ((if m ∣ N - p then (1 : ℝ) else 0) - 1 / (Nat.totient m : ℝ))
  have hrestrict : ∑ i ∈ A, wRem (markedI N (mark i)) (fun _ => 1) gShift (P i) (lam i) =
      ∑ i ∈ A', wRem (markedI N (mark i)) (fun _ => 1) gShift (P i) (lam i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
    have hfail : ¬ (∏ q ∈ mark i, q).Coprime N ∨ N ≤ ∏ q ∈ mark i, q := by
      by_contra h; push Not at h; exact hni (Finset.mem_filter.2 ⟨hi, h.1, h.2⟩)
    have hemp : markedI N (mark i) = ∅ := by
      rcases hfail with hnc | hge
      · exact markedI_eq_empty_of_not_coprime (hmark i hi) hnc
      · exact markedI_eq_empty_of_ge hge
    simp [wRem, sieveRem, sieveDivMass, sieveMass, hemp]
  have hterm : ∀ i ∈ A',
      wRem (markedI N (mark i)) (fun _ => 1) gShift (P i) (lam i) =
        (∑ m ∈ Ds N, (if (∏ q ∈ mark i, q) ∣ m ∧ (m / ∏ q ∈ mark i, q) ∣ ∏ p ∈ P i, p then
            lam i (m / ∏ q ∈ mark i, q) else 0) * errAt m)
        - (∑ m ∈ Ds N, (if ∏ q ∈ mark i, q = m then
            wDensity (P i) gShift (lam i) else 0) * errAt m) := by
    intro i hi'
    have hi : i ∈ A := (Finset.mem_filter.1 hi').1
    obtain ⟨hBcop, hBlt⟩ := (Finset.mem_filter.1 hi').2
    set B := ∏ q ∈ mark i, q
    have hBpos : 0 < B := Finset.prod_pos fun q hq => (hmark i hi q hq).pos
    have hPpr : ∀ p ∈ P i, p.Prime := fun p hp => (hP i hi p hp).1
    have hP0 : ∏ p ∈ P i, p ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hPpr p hp).ne_zero
    have hPcop : (∏ p ∈ P i, p).Coprime N :=
      Nat.Coprime.prod_left fun p hp => (Nat.Prime.coprime_iff_not_dvd (hP i hi p hp).1).2
        (hP i hi p hp).2
    have hBPcop : B.Coprime (∏ p ∈ P i, p) :=
      Nat.Coprime.prod_left fun q hq => Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes (hmark i hi q hq) (hPpr p hp)).2
          (fun heq => Finset.disjoint_left.1 (hdisj i hi) hq (heq ▸ hp))
    have hsplit_i : wRem (markedI N (mark i)) (fun _ => 1) gShift (P i) (lam i) =
        (∑ d ∈ (∏ p ∈ P i, p).divisors, lam i d * errAt (B * d))
        - wDensity (P i) gShift (lam i) * errAt B := by
      unfold wRem wDensity
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hddiv : d ∣ ∏ p ∈ P i, p := (Nat.mem_divisors.1 hd).1
      have hBdcop : B.Coprime d := Nat.Coprime.coprime_dvd_right hddiv hBPcop
      have hφmul : (Nat.totient (B * d) : ℝ) = (Nat.totient B : ℝ) * (Nat.totient d : ℝ) := by
        rw [Nat.totient_mul hBdcop, Nat.cast_mul]
      rw [sieveRem, sieveDivMass_markedI_eq N (mark i) d, sieveMass_markedI_eq N (mark i),
          gMul_gShift_eq_inv_totient hPpr hd]
      simp only [errAt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hφmul]
      ring
    have hfirst : (∑ d ∈ (∏ p ∈ P i, p).divisors, lam i d * errAt (B * d)) =
        ∑ m ∈ Ds N, (if B ∣ m ∧ m / B ∣ ∏ p ∈ P i, p then lam i (m / B) else 0) * errAt m := by
      set D0 := (∏ p ∈ P i, p).divisors.filter (fun d => B * d < N)
      have hD0 : ∑ d ∈ (∏ p ∈ P i, p).divisors, lam i d * errAt (B * d) =
          ∑ d ∈ D0, lam i d * errAt (B * d) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
        by_cases h0 : lam i d = 0
        · simp [h0]
        · exact absurd (Finset.mem_filter.2 ⟨hd, hsupp i hi d hd h0⟩) hnd
      rw [hD0]
      set Ds' := (Ds N).filter (fun m => B ∣ m ∧ m / B ∣ ∏ p ∈ P i, p)
      have hDs' : ∑ m ∈ Ds N,
            (if B ∣ m ∧ m / B ∣ ∏ p ∈ P i, p then lam i (m / B) else 0) * errAt m =
          ∑ m ∈ Ds', lam i (m / B) * errAt m := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hDs']
      refine Finset.sum_nbij' (fun d => B * d) (fun m => m / B) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hdv, hlt⟩ := Finset.mem_filter.1 hd
        have hddiv := (Nat.mem_divisors.1 hdv).1
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt,
          hBcop.mul_left (Nat.Coprime.coprime_dvd_left hddiv hPcop)⟩,
          dvd_mul_right B d, ?_⟩
        rw [Nat.mul_div_cancel_left d hBpos]; exact hddiv
      · intro m hm
        obtain ⟨hmDs, hBm, hdivP⟩ := Finset.mem_filter.1 hm
        have hmN : m < N := Finset.mem_range.1 (Finset.mem_filter.1 hmDs).1
        refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdivP, hP0⟩, ?_⟩
        rwa [Nat.mul_div_cancel' hBm]
      · intro d _; exact Nat.mul_div_cancel_left d hBpos
      · intro m hm; exact Nat.mul_div_cancel' (Finset.mem_filter.1 hm).2.1
      · intro d _; rw [Nat.mul_div_cancel_left d hBpos]
    have hsecond : wDensity (P i) gShift (lam i) * errAt B =
        ∑ m ∈ Ds N, (if B = m then wDensity (P i) gShift (lam i) else 0) * errAt m := by
      have hBmem : B ∈ Ds N := Finset.mem_filter.2 ⟨Finset.mem_range.2 hBlt, hBcop⟩
      symm
      rw [Finset.sum_eq_single B]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hn; exact absurd hBmem hn
    rw [hsplit_i, hfirst, hsecond]
  rw [hrestrict, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  unfold primeProgErr prodWeight baseWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_comm]

theorem remTable1_sum_eq_three_stages {key : List ℕ} (w₀' : ℕ)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (N : ℕ) :
    ∑ S ∈ markedFam key N, remTable1 w₀' w₁ w₂ D₂ D₃ D₄ N S =
      (∑ S ∈ markedFam key N, remB2 w₀' w₁ D₂ N S)
      - (∑ x ∈ (markedFam key N).sigma (fun S => siftPrimesGe N (w₁ N S)),
          remB3 w₀' w₂ D₃ N x.1 x.2)
      + (∑ x ∈ ((markedFam key N).sigma (fun S => siftPrimesGe N (w₁ N S))).sigma
          (fun Sr => siftPrimesIco N (w₂ N Sr.1 Sr.2) Sr.2),
          remB4 w₀' D₄ N x.1.1 x.1.2 x.2) := by
  unfold remTable1
  simp_rw [Finset.sum_sub_distrib, Finset.sum_sigma]
  ring

theorem rem2001Pre_eq_primeProgErr_sub {N : ℕ} (w₀' : ℕ) (D1 D0 : ℕ → ℝ)
    (hsupp1 : ∀ d ∈ (∏ p ∈ siftPrimesBand1 N, p).divisors,
      lamBand1Lower w₀' D1 N d ≠ 0 → d < N)
    (hsupp0 : ∀ d ∈ (∏ p ∈ siftPrimes N, p).divisors,
      lamRoughUpper w₀' D0 N d ≠ 0 → d < N) :
    rem2001Pre w₀' D1 D0 N =
      primeProgErr N (singleWeight (siftPrimesBand1 N) (lamBand1Lower w₀' D1 N))
      - primeProgErr N (singleWeight (siftPrimes N) (lamRoughUpper w₀' D0 N)) := by
  unfold rem2001Pre
  have h1 : ∀ p ∈ siftPrimesBand1 N, p.Prime ∧ ¬ p ∣ N := fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2.1, (Finset.mem_filter.1 hp).2.2.1⟩
  have h0 : ∀ p ∈ siftPrimes N, p.Prime ∧ ¬ p ∣ N := fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2.1, (Finset.mem_filter.1 hp).2.2.1⟩
  rw [wRem_shiftedSet_eq_primeProgErr h1 hsupp1, wRem_shiftedSet_eq_primeProgErr h0 hsupp0]

/-! ### Section 3: Single-prime `primePPChart` and proved `Elementary.lean` difference bound -/

/-- The 1-prime, 1-wall logarithmic region `-log p < -primeCutExp · log N` (`p > N^{10⁻¹⁰}`). -/
noncomputable def primeLogRegion : LogRegion 1 where
  walls := [(fun _ => (-1 : ℝ), -primeCutExp)]

/-- The single-prime `PPChart` with modulus atoms `atoms`. -/
noncomputable def primePPChart (atoms : List ModAtom) : PPChart where
  k := 1
  region := primeLogRegion
  atoms := atoms

theorem primeLogRegion_mem_iff {N : ℕ} (hN : 1 < N) {t : Fin 1 → ℕ} (ht : (t 0).Prime) :
    primeLogRegion.mem N t ↔ (N : ℝ) ^ primeCutExp < (t 0 : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht0 : (0 : ℝ) < t 0 := by exact_mod_cast ht.pos
  unfold LogRegion.mem primeLogRegion
  simp only [List.mem_singleton, forall_eq, Fin.sum_univ_one, neg_mul, one_mul]
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hNr _) ht0, Real.log_rpow hNr, mul_comm]
  exact neg_lt_neg_iff

theorem primeLogRegion_lower {N : ℕ} (hN : E 7 14000 ≤ N) (t : Fin 1 → ℕ)
    (ht : primeLogRegion.mem N t) (i : Fin 1) :
    (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ) := by
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num : 1 < 4096) (le_trans E7_ge hN)
  clear hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have hcpos : 0 < primeCutExp := by unfold primeCutExp; positivity
  unfold LogRegion.mem primeLogRegion at ht
  simp only [List.mem_singleton, forall_eq, Fin.sum_univ_one, neg_mul, one_mul] at ht
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hlog : primeCutExp * Real.log N < Real.log (t 0) := lt_of_neg_lt_neg ht
  have htpos : (0 : ℝ) < (t 0 : ℝ) := by
    rcases Nat.eq_zero_or_pos (t 0) with h0 | hp
    · exfalso
      rw [h0, Nat.cast_zero, Real.log_zero] at hlog
      exact not_lt_of_gt (mul_pos hcpos hL) hlog
    · exact_mod_cast hp
  have hlt : (N : ℝ) ^ primeCutExp < (t 0 : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hNr _) htpos, Real.log_rpow hNr]
    exact hlog
  have hαle : deepColumn.α ≤ primeCutExp := by
    unfold deepColumn primeCutExp; dsimp only
    exact one_div_le_one_div_of_le (by positivity) (ten_pow_mono (by omega))
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1R hαle) hlt.le

theorem primeLogRegion_slopes :
    ∀ w ∈ primeLogRegion.walls, ∀ i : Fin 1, |w.1 i| ≤ 1 := by
  intro w hw _
  unfold primeLogRegion at hw
  simp only [List.mem_singleton] at hw
  subst hw
  norm_num

open Classical in
theorem primePPChart_error_eq {N : ℕ} (hN : 1 < N) (atoms : List ModAtom) :
    (primePPChart atoms).error N =
      ∑ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ primeCutExp < (p : ℝ)),
        ∑ d ∈ Ds N, (primePPChart atoms).lam d *
          ((if d ∣ N - p then (1 : ℝ) else 0)
            - (if p.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) := by
  unfold PPChart.error Ds
  change (∑ t ∈ (Fintype.piFinset (fun _ : Fin 1 => (Finset.range N).filter Nat.Prime)).filter
        (fun t => primeLogRegion.mem N t ∧ ∏ i : Fin 1, t i < N),
      ∑ d ∈ (Finset.range N).filter (fun d => d.Coprime N), (primePPChart atoms).lam d *
        ((if (∏ i : Fin 1, t i) ≡ N [MOD d] then (1 : ℝ) else 0)
          - (if (∏ i : Fin 1, t i).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ))) = _
  refine Finset.sum_nbij' (fun t : Fin 1 → ℕ => t 0) (fun p : ℕ => fun _ : Fin 1 => p) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht ⊢
    have h0 := ht.1 0
    exact ⟨h0.1, h0.2, (primeLogRegion_mem_iff hN h0.2).1 ht.2.1⟩
  · intro p hp
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hp ⊢
    refine ⟨fun _ => ⟨hp.1, hp.2.1⟩, (primeLogRegion_mem_iff hN hp.2.1).2 hp.2.2, ?_⟩
    simpa [Fin.prod_univ_one] using hp.1
  · intro t _; ext i; rw [Fin.eq_zero i]
  · intro p _; rfl
  · intro t ht
    have h0 : t 0 < N := by
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht
      exact (ht.1 0).1
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Fin.prod_univ_one]
    have hdvd : (t 0 ≡ N [MOD d]) ↔ (d ∣ N - t 0) := Nat.modEq_iff_dvd' h0.le
    by_cases h : d ∣ N - t 0
    · rw [ite_eq_left (hdvd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hdvd.1 h')), ite_eq_right h]

private theorem primeProgErr_sub_raw {N : ℕ} (hN : 1 < N)
    (hEα2 : (2 : ℝ) ≤ (N : ℝ) ^ primeCutExp)
    (atoms : List ModAtom) (μ : ℕ → ℝ)
    (hμ : ∀ d ∈ Ds N, μ d = (primePPChart atoms).lam d)
    (hM : ∀ d ∈ Ds N, |μ d| ≤ 10 * Real.log N) :
    |primeProgErr N μ - (primePPChart atoms).error N| ≤
      (10 * Real.log N) * N * (Real.exp 1 * (1 + Real.log N) / ((N : ℝ) ^ primeCutExp - 1))
      + ((N : ℝ) ^ primeCutExp + 1 + 2 * Real.log N) *
          ((10 * Real.log N) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + Real.log N))) := by
  classical
  set L := Real.log N
  set Eα := (N : ℝ) ^ primeCutExp
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg N
  have hEα_pos : 0 < Eα := by linarith only [hEα2]
  have hEα_sub : 0 < Eα - 1 := by linarith only [hEα2]
  set Scop := shiftedCoprimePrimes N
  set Sbig := (Finset.range N).filter (fun p : ℕ => p.Prime ∧ Eα < (p : ℝ))
  set Good := Scop.filter (fun p : ℕ => Eα < (p : ℝ))
  set Small := Scop.filter (fun p : ℕ => ¬ Eα < (p : ℝ))
  set DivN := Sbig.filter (fun p : ℕ => p ∣ N)
  have hScop : Scop = Good ∪ Small := (Finset.filter_union_filter_not_eq _ _).symm
  have hSbig : Sbig = Good ∪ DivN := by
    ext p; simp only [Sbig, Good, DivN, Scop, shiftedCoprimePrimes, Finset.mem_union,
      Finset.mem_filter]; tauto
  have hdisj1 : Disjoint Good Small := Finset.disjoint_filter_filter_not _ _ _
  have hdisj2 : Disjoint Good DivN := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).2.2 (Finset.mem_filter.1 hp2).2
  set F1 : ℕ → ℝ := fun p => ∑ d ∈ Ds N, μ d *
      ((if d ∣ N - p then (1 : ℝ) else 0) - 1 / (Nat.totient d : ℝ))
  set F2 : ℕ → ℝ := fun p => ∑ d ∈ Ds N, μ d *
      ((if d ∣ N - p then (1 : ℝ) else 0) - (if p.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ))
  have hProg : primeProgErr N μ = ∑ p ∈ Scop, F1 p := by
    unfold primeProgErr F1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hChart : (primePPChart atoms).error N = ∑ p ∈ Sbig, F2 p := by
    rw [primePPChart_error_eq hN atoms]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d hd => by rw [hμ d hd]
  have hdiff : primeProgErr N μ - (primePPChart atoms).error N =
      (∑ p ∈ Good, (F1 p - F2 p)) + (∑ p ∈ Small, F1 p) - (∑ p ∈ DivN, F2 p) := by
    rw [hProg, hChart, hScop, Finset.sum_union hdisj1, hSbig, Finset.sum_union hdisj2,
        Finset.sum_sub_distrib]
    ring
  have hDs_sub : Ds N ⊆ Finset.Icc 1 N := by
    intro d hd
    obtain ⟨hdN, hdcop⟩ := Finset.mem_filter.1 hd
    have hdlt : d < N := Finset.mem_range.1 hdN
    have hdpos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hp
      · exfalso; rw [Nat.coprime_zero_left] at hdcop; omega
      · exact hp
    exact Finset.mem_Icc.2 ⟨hdpos, hdlt.le⟩
  have hTotAll : ∑ d ∈ Ds N, (Nat.totient d : ℝ)⁻¹ ≤ Real.exp 1 * (1 + L) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hDs_sub fun d _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      (sum_inv_totient_le N)
  have hP1 : |∑ p ∈ Good, (F1 p - F2 p)| ≤
      (10 * L) * N * (Real.exp 1 * (1 + L) / (Eα - 1)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ p ∈ Good, |F1 p - F2 p| ≤ (10 * L) * (Real.exp 1 * (1 + L) / (Eα - 1)) := by
      intro p hp
      have hpP : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1
      have hpBig : Eα < (p : ℝ) := (Finset.mem_filter.1 hp).2
      have hFsub : F1 p - F2 p = ∑ d ∈ Ds N, μ d *
          (if ¬ d.Coprime p then -(Nat.totient d : ℝ)⁻¹ else 0) := by
        unfold F1 F2; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hc : d.Coprime p
        · have hc' : p.Coprime d := hc.symm
          rw [ite_eq_left hc', ite_eq_right (not_not.mpr hc)]
          ring
        · have hc' : ¬ p.Coprime d := fun h => hc h.symm
          rw [ite_eq_right hc', ite_eq_left hc, zero_div, sub_zero, one_div]
          ring
      rw [hFsub]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ d ∈ Ds N, |μ d * (if ¬ d.Coprime p then -(Nat.totient d : ℝ)⁻¹ else 0)|
          ≤ ∑ d ∈ Ds N, (10 * L) * (if ¬ d.Coprime p then (Nat.totient d : ℝ)⁻¹ else 0) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [abs_mul]
            have h2 : |if ¬ d.Coprime p then -(Nat.totient d : ℝ)⁻¹ else 0| =
                if ¬ d.Coprime p then (Nat.totient d : ℝ)⁻¹ else 0 := by
              by_cases hc : d.Coprime p
              · rw [ite_eq_right (not_not.mpr hc), ite_eq_right (not_not.mpr hc), abs_zero]
              · rw [ite_eq_left hc, ite_eq_left hc, abs_neg]
                exact abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
            rw [h2]
            exact mul_le_mul_of_nonneg_right (hM d hd) (by split_ifs <;> positivity)
        _ = (10 * L) * ∑ d ∈ (Ds N).filter (fun d => ¬ d.Coprime p), (Nat.totient d : ℝ)⁻¹ := by
            rw [← Finset.mul_sum, Finset.sum_filter]
        _ ≤ (10 * L) * ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Coprime p), (Nat.totient d : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset_filter _ hDs_sub) fun _ _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
        _ ≤ (10 * L) * (Real.exp 1 * (1 : ℕ) * (1 + L) / (Eα - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_inv_totient_not_coprime_le N p 1 hpP.ne_zero (by linarith only [hEα2])
              (fun q hq => by rw [hpP.primeFactors, Finset.mem_singleton] at hq; rw [hq]; exact hpBig.le)
              (by rw [hpP.primeFactors, Finset.card_singleton])
        _ = (10 * L) * (Real.exp 1 * (1 + L) / (Eα - 1)) := by push_cast; ring
    have hcardG : (Good.card : ℝ) ≤ N := by
      have hsub : Good ⊆ Finset.range N := fun p hp =>
        (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; exact_mod_cast this
    calc ∑ p ∈ Good, |F1 p - F2 p|
        ≤ ∑ _p ∈ Good, (10 * L) * (Real.exp 1 * (1 + L) / (Eα - 1)) := Finset.sum_le_sum hpt
      _ = (Good.card : ℝ) * ((10 * L) * (Real.exp 1 * (1 + L) / (Eα - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((10 * L) * (Real.exp 1 * (1 + L) / (Eα - 1))) :=
          mul_le_mul_of_nonneg_right hcardG (by positivity)
      _ = (10 * L) * N * (Real.exp 1 * (1 + L) / (Eα - 1)) := by ring
  have hF_le : ∀ (c : ℕ → ℕ → ℝ), (∀ p d, 0 ≤ c p d ∧ c p d ≤ 1) →
      ∀ p < N,
        |∑ d ∈ Ds N, μ d * ((if d ∣ N - p then (1 : ℝ) else 0) - c p d / (Nat.totient d : ℝ))|
          ≤ (10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L)) := by
    intro c hc p hpN
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hsplit : ∑ d ∈ Ds N, |μ d * ((if d ∣ N - p then (1 : ℝ) else 0) - c p d / (Nat.totient d : ℝ))|
        ≤ (10 * L) * ((∑ d ∈ Ds N, if d ∣ N - p then (1 : ℝ) else 0)
            + ∑ d ∈ Ds N, (Nat.totient d : ℝ)⁻¹) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [abs_mul]
      have h1 : |(if d ∣ N - p then (1 : ℝ) else 0) - c p d / (Nat.totient d : ℝ)| ≤
          (if d ∣ N - p then (1 : ℝ) else 0) + (Nat.totient d : ℝ)⁻¹ := by
        have ha : |(if d ∣ N - p then (1 : ℝ) else 0)| = if d ∣ N - p then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        have hb : |c p d / (Nat.totient d : ℝ)| ≤ (Nat.totient d : ℝ)⁻¹ := by
          rw [abs_of_nonneg (div_nonneg (hc p d).1 (Nat.cast_nonneg _)), div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.2 (Nat.cast_nonneg _)) (hc p d).2
        linarith only [abs_sub (if d ∣ N - p then (1 : ℝ) else 0) (c p d / (Nat.totient d : ℝ)), ha, hb]
      exact mul_le_mul (hM d hd) h1 (abs_nonneg _) (by positivity)
    have hdiv_le : (∑ d ∈ Ds N, if d ∣ N - p then (1 : ℝ) else 0) ≤ 2 * (Real.sqrt N + 1) := by
      have hpos : 0 < N - p := by omega
      have hsub : (Ds N).filter (fun d => d ∣ N - p) ⊆ (N - p).divisors := fun d hd =>
        Nat.mem_divisors.2 ⟨(Finset.mem_filter.1 hd).2, hpos.ne'⟩
      have hsum : (∑ d ∈ Ds N, if d ∣ N - p then (1 : ℝ) else 0) =
          (((Ds N).filter (fun d => d ∣ N - p)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      have hsqrt : Real.sqrt (N - p : ℕ) ≤ Real.sqrt N :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N p)
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (le_trans (divisors_card_le_two_mul_sqrt (N - p)) (by linarith only [hsqrt]))
    exact le_trans hsplit (mul_le_mul_of_nonneg_left (add_le_add hdiv_le hTotAll) (by positivity))
  have hSmall_card : (Small.card : ℝ) ≤ Eα + 1 := by
    have hsub : Small ⊆ Finset.range (⌊Eα⌋₊ + 1) := fun p hp =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (not_lt.1 (Finset.mem_filter.1 hp).2)))
    have h1 : (Small.card : ℝ) ≤ (⌊Eα⌋₊ : ℝ) + 1 := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_range _).le
    linarith only [h1, Nat.floor_le hEα_pos.le]
  have hDivN_card : (DivN.card : ℝ) ≤ 2 * L := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hsd : (∏ ℓ ∈ DivN, ℓ) ∣ N := by
      refine (Finset.prod_dvd_prod_of_subset DivN N.primeFactors id ?_).trans
        (Nat.prod_primeFactors_dvd N)
      intro p hp; have hp1 := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨(Finset.mem_filter.1 hp1.1).2.1, hp1.2, by omega⟩
    have hcard := card_mul_le_log (a := Real.log 2) (by omega : N ≠ 0) hsd
      (fun ℓ hℓ => Real.log_le_log (by norm_num)
        (by exact_mod_cast (Finset.mem_filter.1 (Finset.mem_filter.1 hℓ).1).2.1.two_le))
      (fun ℓ hℓ => (Finset.mem_filter.1 (Finset.mem_filter.1 hℓ).1).2.1.pos)
    have h0 : (0 : ℝ) ≤ DivN.card := Nat.cast_nonneg _
    nlinarith only [hcard, hlog2, h0]
  have hP2 : |∑ p ∈ Small, F1 p| ≤
      (Eα + 1) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ p ∈ Small, |F1 p|
        ≤ ∑ _p ∈ Small, (10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L)) :=
          Finset.sum_le_sum fun p hp =>
            hF_le (fun _ _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩) p
              (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1)
      _ = (Small.card : ℝ) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall_card (by positivity)
  have hP3 : |∑ p ∈ DivN, F2 p| ≤
      (2 * L) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ p ∈ DivN, |F2 p|
        ≤ ∑ _p ∈ DivN, (10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L)) :=
          Finset.sum_le_sum fun p hp =>
            hF_le (fun p d => if p.Coprime d then 1 else 0)
              (fun _ _ => by split_ifs <;> norm_num) p
              (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1)
      _ = (DivN.card : ℝ) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hDivN_card (by positivity)
  have htri : |primeProgErr N μ - (primePPChart atoms).error N| ≤
      |∑ p ∈ Good, (F1 p - F2 p)| + |∑ p ∈ Small, F1 p| + |∑ p ∈ DivN, F2 p| := by
    rw [hdiff]
    have h1 := abs_sub ((∑ p ∈ Good, (F1 p - F2 p)) + ∑ p ∈ Small, F1 p) (∑ p ∈ DivN, F2 p)
    have h2 := abs_add_le (∑ p ∈ Good, (F1 p - F2 p)) (∑ p ∈ Small, F1 p)
    linarith only [h1, h2]
  have hsum23 :
      (Eα + 1) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) +
        (2 * L) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) =
      (Eα + 1 + 2 * L) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) := by ring
  linarith only [htri, hP1, hP2, hP3, hsum23]

/-- **Elementary difference bound**: `|primeProgErr N μ - (primePPChart atoms).error N| ≤ 10⁻¹⁰⁰ · H_N`
whenever `μ` agrees with `(primePPChart atoms).lam` on `Ds N` and `|μ d| ≤ 10 · log N`. -/
theorem primeProgErr_sub_PPChart_error_le {N : ℕ} (hN : InRange N)
    (atoms : List ModAtom) (μ : ℕ → ℝ)
    (hμ : ∀ d ∈ Ds N, μ d = (primePPChart atoms).lam d)
    (hM : ∀ d ∈ Ds N, |μ d| ≤ 10 * Real.log N) :
    |primeProgErr N μ - (primePPChart atoms).error N| ≤ (1 / (10 : ℝ) ^ (100 : ℕ)) * H N := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL700 := log_ge_of_E7 hN.2
  have hRpow := ten_pow_300_mul_log4_le_rpow_primeCut hN.2
  have hHge := H_ge N
  clear hN
  set L := Real.log N
  set Eα := (N : ℝ) ^ primeCutExp
  have hL1 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ (by norm_num)) hL700
  have hL0 : 0 < L := by linarith only [hL1]
  have hEα2 : (2 : ℝ) ≤ Eα := by
    have h1 : (2 : ℝ) ≤ (10 : ℝ) ^ (300 : ℕ) :=
      le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ)) (ten_pow_mono (by omega))
    have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL1
    exact le_trans (le_mul_of_one_le_right (by norm_num) hL4)
      (le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hL0.le 4)) hRpow)
  have hraw := primeProgErr_sub_raw hN1 hEα2 atoms μ hμ hM
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hP1_fin : (10 * L) * N * (Real.exp 1 * (1 + L) / (Eα - 1)) ≤
      (1 / (2 * (10 : ℝ) ^ (100 : ℕ))) * ((N : ℝ) / (2 * L ^ 2)) := by
    have hden : (10 : ℝ) ^ (300 : ℕ) * L ^ 4 / 2 ≤ Eα - 1 := by
      generalize (10 : ℝ) ^ (300 : ℕ) = c at hRpow ⊢
      linarith only [hRpow, hEα2]
    have hnum : (10 * L) * (Real.exp 1 * (1 + L)) ≤ 60 * L ^ 2 := by
      have h1L : 1 + L ≤ 2 * L := by linarith only [hL1]
      have heL : Real.exp 1 * (1 + L) ≤ 6 * L := by
        have h := mul_le_mul he3 h1L (by linarith only [hL0]) (by norm_num)
        linarith only [h]
      nlinarith only [heL, hL0]
    have hdiv1 : (10 * L) * N * (Real.exp 1 * (1 + L) / (Eα - 1)) ≤
        (N : ℝ) * (60 * L ^ 2) / ((10 : ℝ) ^ (300 : ℕ) * L ^ 4 / 2) := by
      rw [show (10 * L) * N * (Real.exp 1 * (1 + L) / (Eα - 1)) =
            (N : ℝ) * ((10 * L) * (Real.exp 1 * (1 + L))) / (Eα - 1) by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hN0.le)
        (by positivity) hden
    have hrhs : (1 / (2 * (10 : ℝ) ^ (100 : ℕ))) * ((N : ℝ) / (2 * L ^ 2)) =
        (N : ℝ) / (4 * (10 : ℝ) ^ (100 : ℕ) * L ^ 2) := by
      set c := (10 : ℝ) ^ (100 : ℕ); ring
    have h480 : (480 : ℝ) * (10 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (300 : ℕ) :=
      mul_ten_pow_le (a := 3) (by norm_num) (by omega)
    have hdiv2 : (N : ℝ) * (60 * L ^ 2) / ((10 : ℝ) ^ (300 : ℕ) * L ^ 4 / 2) ≤
        (N : ℝ) / (4 * (10 : ℝ) ^ (100 : ℕ) * L ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (N : ℝ) * (60 * L ^ 2) * (4 * (10 : ℝ) ^ (100 : ℕ) * L ^ 2)
          = (N : ℝ) * ((480 * (10 : ℝ) ^ (100 : ℕ)) * L ^ 4 / 2) := by ring
        _ ≤ (N : ℝ) * ((10 : ℝ) ^ (300 : ℕ) * L ^ 4 / 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h480 (pow_nonneg hL0.le 4))
                (by norm_num)) hN0.le
    rw [hrhs]; exact le_trans hdiv1 hdiv2
  have hP23_fin :
      (Eα + 1 + 2 * L) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) ≤
        (1 / (2 * (10 : ℝ) ^ (100 : ℕ))) * ((N : ℝ) / (2 * L ^ 2)) := by
    have hα8 : primeCutExp ≤ 1 / 8 := by
      unfold primeCutExp; norm_num
    have hEα_le_N8 : Eα ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1R hα8
    have hN8_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hL_le_N8 : L ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have hL_le_R : L ≤ (10 : ℝ) ^ (300 : ℕ) * L ^ 4 := by
        have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (300 : ℕ) := one_le_pow₀ (by norm_num)
        have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
        have h1 : L ≤ L ^ 4 := by
          have : L ^ 4 = L * L ^ 3 := by ring
          nlinarith only [this, hL3, hL0]
        exact le_trans h1 (le_mul_of_one_le_left (pow_nonneg hL0.le 4) h10)
      exact le_trans (le_trans hL_le_R hRpow) hEα_le_N8
    have hL_le_sqrt : L ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      exact le_trans hL_le_N8 (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num))
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1R
    have hfac1 : Eα + 1 + 2 * L ≤ 4 * (N : ℝ) ^ (1 / 8 : ℝ) := by
      linarith only [hEα_le_N8, hN8_ge1, hL_le_N8]
    have hfac2 : 2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L) ≤ 10 * Real.sqrt N := by
      have h1L : 1 + L ≤ 2 * Real.sqrt N := by linarith only [hsqrt_ge1, hL_le_sqrt]
      have heL : Real.exp 1 * (1 + L) ≤ 6 * Real.sqrt N := by
        have h := mul_le_mul he3 h1L (by linarith only [hL0]) (by norm_num)
        linarith only [h]
      linarith only [heL, hsqrt_ge1]
    have hprod_le :
        (Eα + 1 + 2 * L) * ((10 * L) * (2 * (Real.sqrt N + 1) + Real.exp 1 * (1 + L))) ≤
          400 * L * (N : ℝ) ^ (5 / 8 : ℝ) := by
      have h1 := mul_le_mul hfac1
        (mul_le_mul_of_nonneg_left hfac2 (by positivity : (0 : ℝ) ≤ 10 * L))
        (by positivity) (by positivity)
      have hrpow_mul : (N : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt N = (N : ℝ) ^ (5 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN0]; norm_num
      calc _ ≤ 4 * (N : ℝ) ^ (1 / 8 : ℝ) * (10 * L * (10 * Real.sqrt N)) := h1
        _ = 400 * L * ((N : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt N) := by ring
        _ = 400 * L * (N : ℝ) ^ (5 / 8 : ℝ) := by rw [hrpow_mul]
    have hN38 : (10 : ℝ) ^ (300 : ℕ) * L ^ 4 ≤ (N : ℝ) ^ (3 / 8 : ℝ) :=
      le_trans hRpow (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hα8]))
    have hN58_mul : (N : ℝ) ^ (5 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) = N := by
      rw [← Real.rpow_add hN0]; norm_num
    have h1600 : (1600 : ℝ) * (10 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (300 : ℕ) :=
      mul_ten_pow_le (a := 4) (by norm_num) (by omega)
    have hL34 : L ^ 3 ≤ L ^ 4 := by
      have : L ^ 4 = L ^ 3 * L := by ring
      nlinarith only [this, hL1, pow_pos hL0 3]
    have hL3 : 1600 * (10 : ℝ) ^ (100 : ℕ) * L ^ 3 ≤ (10 : ℝ) ^ (300 : ℕ) * L ^ 4 :=
      mul_le_mul h1600 hL34 (pow_nonneg hL0.le 3) (ten_pow_nonneg 300)
    have hrhs : (1 / (2 * (10 : ℝ) ^ (100 : ℕ))) * ((N : ℝ) / (2 * L ^ 2)) =
        (N : ℝ) / (4 * (10 : ℝ) ^ (100 : ℕ) * L ^ 2) := by
      set c := (10 : ℝ) ^ (100 : ℕ); ring
    rw [hrhs, le_div_iff₀ (by positivity)]
    calc _ ≤ 400 * L * (N : ℝ) ^ (5 / 8 : ℝ) * (4 * (10 : ℝ) ^ (100 : ℕ) * L ^ 2) :=
          mul_le_mul_of_nonneg_right hprod_le
            (mul_nonneg (mul_nonneg (by norm_num) (ten_pow_nonneg 100)) (sq_nonneg _))
      _ = (N : ℝ) ^ (5 / 8 : ℝ) * (1600 * (10 : ℝ) ^ (100 : ℕ) * L ^ 3) := by ring
      _ ≤ (N : ℝ) ^ (5 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans hL3 hN38) (Real.rpow_nonneg hN0.le _)
      _ = N := hN58_mul
  have hHmul := mul_le_mul_of_nonneg_left hHge (one_div_nonneg.2 (ten_pow_nonneg 100))
  have hhalf : (1 / (2 * (10 : ℝ) ^ (100 : ℕ))) * ((N : ℝ) / (2 * L ^ 2)) +
      (1 / (2 * (10 : ℝ) ^ (100 : ℕ))) * ((N : ℝ) / (2 * L ^ 2)) =
      (1 / (10 : ℝ) ^ (100 : ℕ)) * ((N : ℝ) / (2 * L ^ 2)) := by
    set c := (10 : ℝ) ^ (100 : ℕ); ring
  linarith only [hraw, hP1_fin, hP23_fin, hhalf, hHmul]

/-- Discharges `|primeProgErr N μ| ≤ (2 / 10 ^ 100) · H_N` from `TransferPPStatement deepColumn`
whenever `μ` is realized on `Ds N` by admissible `ModAtom`s on `primePPChart`. -/
theorem primeProgErr_le_of_transferPP (hPP : TransferPPStatement deepColumn)
    {N : ℕ} (hN : InRange N) (atoms : List ModAtom) (μ : ℕ → ℝ)
    (hμ : ∀ d ∈ Ds N, μ d = (primePPChart atoms).lam d)
    (hM : ∀ d ∈ Ds N, |μ d| ≤ 10 * Real.log N)
    (hadm : ∀ a ∈ atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hnorm : (primePPChart atoms).norm ≤ deepColumn.F) :
    |primeProgErr N μ| ≤ (2 / (10 : ℝ) ^ (100 : ℕ)) * H N := by
  have hErr := hPP N (primePPChart atoms) hN.1 hN.2
    (by change 1 ≤ 1; norm_num)
    (by change 1 ≤ 20900; norm_num)
    (fun t ht i => primeLogRegion_lower hN.2 t ht i)
    (by change 1 ≤ 10 ^ 10; norm_num)
    primeLogRegion_slopes hadm hnorm
  have hErrH : |(primePPChart atoms).error N| ≤ (1 / (10 : ℝ) ^ (100 : ℕ)) * H N := by
    have h1 := mul_N_div_log10_le_H hN.2 (M := 1) (one_le_pow₀ (by norm_num))
    rw [one_mul] at h1
    exact le_trans hErr h1
  have hDiff := primeProgErr_sub_PPChart_error_le hN atoms μ hμ hM
  have htri : |primeProgErr N μ| ≤
      |primeProgErr N μ - (primePPChart atoms).error N| + |(primePPChart atoms).error N| := by
    simpa [sub_add_cancel] using
      abs_add_le (primeProgErr N μ - (primePPChart atoms).error N) ((primePPChart atoms).error N)
  have h2 : (1 / (10 : ℝ) ^ (100 : ℕ)) * H N + (1 / (10 : ℝ) ^ (100 : ℕ)) * H N =
      (2 / (10 : ℝ) ^ (100 : ℕ)) * H N := by
    set c := (10 : ℝ) ^ (100 : ℕ); ring
  linarith only [htri, hDiff, hErrH, h2]

/-! ### Section 4: Admissible `PPChart` realizations for all 5 row classes + `roughCount` -/

/-- A `PPChart` satisfying all geometric and tensor-atom admissibility conditions of
`TransferPPStatement deepColumn` at `N`. -/
structure AdmissiblePPChart (N : ℕ) where
  chart : PPChart
  hk1 : 1 ≤ chart.k
  hkmax : chart.k ≤ deepColumn.kmax
  hlower : ∀ t : Fin chart.k → ℕ, chart.region.mem N t → ∀ i, (N : ℝ) ^ deepColumn.α ≤ t i
  hwalls : chart.region.walls.length ≤ deepColumn.walls
  hslopes : ∀ w ∈ chart.region.walls, ∀ i, |w.1 i| ≤ 1
  hadm : ∀ a ∈ chart.atoms, a.Admissible N deepColumn.ζ deepColumn.K
  hnorm : chart.norm ≤ deepColumn.F

/-- Realization of a sieve remainder `E` at `N` as a finite linear combination of
`deepColumn`-admissible `PPChart.error`s (covering both direct `k = 1` tensor-atom
factorizations via `ofPrimeProgErr` and switched / well-factorable multi-prime chart
decompositions), with total scalar weight `≤ chartWeightCap` and residual `≤ 10⁻¹⁰⁰ · H_N`. -/
def HasPPRemRealization (N : ℕ) (E : ℝ) : Prop :=
  ∃ terms : List (ℝ × AdmissiblePPChart N),
    (terms.map (fun t => |t.1|)).sum ≤ chartWeightCap ∧
    |E - (terms.map (fun t => t.1 * t.2.chart.error N)).sum| ≤ (1 / (10 : ℝ) ^ (100 : ℕ)) * H N

/-- Direct `k = 1` constructor for `HasPPRemRealization` from an admissible `primePPChart` atom list. -/
theorem HasPPRemRealization.ofPrimeProgErr {N : ℕ} (hN : InRange N)
    (atoms : List ModAtom) (μ : ℕ → ℝ)
    (hμ : ∀ d ∈ Ds N, μ d = (primePPChart atoms).lam d)
    (hM : ∀ d ∈ Ds N, |μ d| ≤ 10 * Real.log N)
    (hadm : ∀ a ∈ atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hnorm : (primePPChart atoms).norm ≤ deepColumn.F) :
    HasPPRemRealization N (primeProgErr N μ) :=
  ⟨[(1, {
    chart := primePPChart atoms
    hk1 := by change 1 ≤ 1; norm_num
    hkmax := by change 1 ≤ 20900; norm_num
    hlower := fun t ht i => primeLogRegion_lower hN.2 t ht i
    hwalls := by change 1 ≤ 10 ^ 10; norm_num
    hslopes := primeLogRegion_slopes
    hadm := hadm
    hnorm := hnorm
  })], by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_one]
    exact one_le_pow₀ (by norm_num), by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      using primeProgErr_sub_PPChart_error_le hN atoms μ hμ hM⟩

/-- **Core discharge**: `TransferPPStatement deepColumn` bounds any `HasPPRemRealization N E` by
`δPP · H_N` (`δPP = 10⁻⁵⁰`). -/
theorem HasPPRemRealization.abs_le_of_transferPP (hPP : TransferPPStatement deepColumn)
    {N : ℕ} (hN : InRange N) {E : ℝ} (hR : HasPPRemRealization N E) :
    |E| ≤ δPP * H N := by
  obtain ⟨terms, hweight, happrox⟩ := hR
  have hsum : |(terms.map (fun t => t.1 * t.2.chart.error N)).sum| ≤
      (terms.map (fun t => |t.1|)).sum * ((N : ℝ) / Real.log N ^ 10) := by
    have haux : ∀ l : List (ℝ × AdmissiblePPChart N),
        |(l.map (fun t => t.1 * t.2.chart.error N)).sum| ≤
          (l.map (fun t => |t.1|)).sum * ((N : ℝ) / Real.log N ^ 10) := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        have hx : |x.1 * x.2.chart.error N| ≤ |x.1| * ((N : ℝ) / Real.log N ^ 10) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hPP N x.2.chart hN.1 hN.2 x.2.hk1 x.2.hkmax x.2.hlower x.2.hwalls x.2.hslopes
              x.2.hadm x.2.hnorm) (abs_nonneg _)
        exact le_trans (abs_add_le _ _) (add_le_add hx ih)
    exact haux terms
  have hcharts : |(terms.map (fun t => t.1 * t.2.chart.error N)).sum| ≤
      (1 / (10 : ℝ) ^ (100 : ℕ)) * H N :=
    le_trans hsum (mul_N_div_log10_le_H hN.2 hweight)
  have htri : |E| ≤ |E - (terms.map (fun t => t.1 * t.2.chart.error N)).sum| +
      |(terms.map (fun t => t.1 * t.2.chart.error N)).sum| := by
    simpa [sub_add_cancel] using
      abs_add_le (E - (terms.map (fun t => t.1 * t.2.chart.error N)).sum)
        ((terms.map (fun t => t.1 * t.2.chart.error N)).sum)
  have hH0 : 0 ≤ H N := H_nonneg_of_range hN.2
  have h2le : (2 / (10 : ℝ) ^ (100 : ℕ)) * H N ≤ δPP * H N :=
    mul_le_mul_of_nonneg_right two_inv_100_le_δPP hH0
  have h2 : (1 / (10 : ℝ) ^ (100 : ℕ)) * H N + (1 / (10 : ℝ) ^ (100 : ℕ)) * H N =
      (2 / (10 : ℝ) ^ (100 : ℕ)) * H N := by
    set c := (10 : ℝ) ^ (100 : ℕ); ring
  linarith only [htri, happrox, hcharts, h2, h2le]

/-- Minimal admissible `PPChart` realization bundle for all 5 row classes of `Rows170.rows`
plus `roughCount` at presieve cut `w₀'`, levels `θR, θ, θ2001₁, θ2001₀`, and Table-1 parameters. -/
structure Rows170PPRealization (w₀' : ℕ)
    (θR : ℝ) (θ : List ℕ → ℝ) (θ2001₁ θ2001₀ : ℝ)
    (w₁ : List ℕ → ℕ → Finset ℕ → ℝ)
    (w₂ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : List ℕ → ℕ → Finset ℕ → ℝ)
    (D₃ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ)
    (D₄ : List ℕ → ℕ → Finset ℕ → ℕ → ℕ → ℝ) : Prop where
  rough : ∀ N, InRange N →
    HasPPRemRealization N
      (wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
        (lamRoughLower w₀' (fun n => (n : ℝ) ^ θR) N))
  markedNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → ∀ N, InRange N →
    HasPPRemRealization N
      (∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀' (levelD (θ r.1)) N S))
  markedPos : ∀ r ∈ Rows170.rows, classifyRow r = .markedPos → ∀ N, InRange N →
    HasPPRemRealization N
      (∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀' (levelD (θ r.1)) N S))
  table1 : ∀ r ∈ Rows170.rows, classifyRow r = .table1 → ∀ N, InRange N →
    HasPPRemRealization N
      (∑ S ∈ markedFam r.1 N,
        remTable1 w₀' (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1) N S)
  coarsePos : ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos → ∀ N, InRange N →
    HasPPRemRealization N
      (∑ S ∈ coarseFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀' (levelD (θ r.1)) N S))
  row2001 : ∀ N, InRange N →
    HasPPRemRealization N
      (rem2001Pre w₀' (fun n => (n : ℝ) ^ θ2001₁) (fun n => (n : ℝ) ^ θ2001₀) N)

namespace Rows170PPRealization

variable {w₀' : ℕ} {θR : ℝ} {θ : List ℕ → ℝ} {θ2001₁ θ2001₀ : ℝ}
  {w₁ : List ℕ → ℕ → Finset ℕ → ℝ} {w₂ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ}
  {D₂ : List ℕ → ℕ → Finset ℕ → ℝ} {D₃ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ}
  {D₄ : List ℕ → ℕ → Finset ℕ → ℕ → ℕ → ℝ}

theorem remRough_of_transferPP (hPP : TransferPPStatement deepColumn)
    (R : Rows170PPRealization w₀' θR θ θ2001₁ θ2001₀ w₁ w₂ D₂ D₃ D₄)
    (N : ℕ) (hN : InRange N) :
    |wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
      (lamRoughLower w₀' (fun n => (n : ℝ) ^ θR) N)| ≤ δPP * H N :=
  (R.rough N hN).abs_le_of_transferPP hPP hN

theorem remMarkedNeg_of_transferPP (hPP : TransferPPStatement deepColumn)
    (R : Rows170PPRealization w₀' θR θ θ2001₁ θ2001₀ w₁ w₂ D₂ D₃ D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .markedNeg)
    (N : ℕ) (hN : InRange N) :
    |∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
      (lamPre w₀' (levelD (θ r.1)) N S)| ≤ δPP * H N :=
  (R.markedNeg r hr hc N hN).abs_le_of_transferPP hPP hN

theorem remMarkedPos_of_transferPP (hPP : TransferPPStatement deepColumn)
    (R : Rows170PPRealization w₀' θR θ θ2001₁ θ2001₀ w₁ w₂ D₂ D₃ D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .markedPos)
    (N : ℕ) (hN : InRange N) :
    |∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
      (lamPreLower w₀' (levelD (θ r.1)) N S)| ≤ δPP * H N :=
  (R.markedPos r hr hc N hN).abs_le_of_transferPP hPP hN

theorem remTab1_of_transferPP (hPP : TransferPPStatement deepColumn)
    (R : Rows170PPRealization w₀' θR θ θ2001₁ θ2001₀ w₁ w₂ D₂ D₃ D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .table1)
    (N : ℕ) (hN : InRange N) :
    |∑ S ∈ markedFam r.1 N,
      remTable1 w₀' (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1) N S| ≤ δPP * H N :=
  (R.table1 r hr hc N hN).abs_le_of_transferPP hPP hN

theorem remCoarsePos_of_transferPP (hPP : TransferPPStatement deepColumn)
    (R : Rows170PPRealization w₀' θR θ θ2001₁ θ2001₀ w₁ w₂ D₂ D₃ D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .coarsePairPos)
    (N : ℕ) (hN : InRange N) :
    |∑ S ∈ coarseFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
      (lamPreLower w₀' (levelD (θ r.1)) N S)| ≤ δPP * H N :=
  (R.coarsePos r hr hc N hN).abs_le_of_transferPP hPP hN

theorem rem2001_of_transferPP (hPP : TransferPPStatement deepColumn)
    (R : Rows170PPRealization w₀' θR θ θ2001₁ θ2001₀ w₁ w₂ D₂ D₃ D₄)
    (N : ℕ) (hN : InRange N) :
    |rem2001Pre w₀' (fun n => (n : ℝ) ^ θ2001₁) (fun n => (n : ℝ) ^ θ2001₀) N| ≤ δPP * H N :=
  (R.row2001 N hN).abs_le_of_transferPP hPP hN

end Rows170PPRealization

end GoldbachBelowTwo.Lower170.Wire.Transfer
