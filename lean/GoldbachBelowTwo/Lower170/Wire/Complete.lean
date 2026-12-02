import GoldbachBelowTwo.Lower170.Wire.Transfer.PPBridge
import GoldbachBelowTwo.Lower170.Wire.Transfer.EulerBridge
import GoldbachBelowTwo.Arithmetic.ErrorBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Complete transfer wiring for `Rows170Premises` (`1 + 1.70`)

Assembles `Rows170Premises` and proves `R.eRow ≤ eRowBudget` across ALL 190 rows of `Rows170.rows`
plus `roughCount` from:
* `MertensRSPremise` (which also discharges `TransferEulerDeepPremise` via
  `Transfer.transferEulerDeep_of_mertens` and `Distribution/TransferEuler/Close/DeepTower.lean`),
* `TransferPPStatement deepColumn` (discharging all 6 remainder sums via `Transfer.PPBridge`),
* `Transfer.RowIntegralCert` (the minimal Class-B numerical multiple-integral certificate), and
* `Transfer.Rows170PPRealization` (the `PPChart` tensor-atom realization at `w₀Deep = E 2 5000`).

Note: `AllRows.lean` hardcoded the coarse presieve slack `ε = 1/1000` (`25000 * ε = 25`), which is
too coarse for `eRow ≤ eRowBudget ≈ 2.33 · 10⁻⁵`. This module wires all 6 classes at the deep-tower
presieve cut `w₀Deep = E 2 5000`, `εDeep = 4 / 10^10000` (`25000 * εDeep = 10⁻⁹⁹⁹⁵`), matching
`Distribution/TransferEuler/Close/DeepTower.lean`, and verifies the exact error budget
`18 * (η + δ) + ∑ r ∈ Rows170.rows, r.amp * (η + δ) ≤ 18 * eRowBudget` explicitly in Lean.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open Finset Real
open GoldbachBelowTwo SignedWeight GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Lower170.Wire.Transfer
  GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-! ### Section 1: Deep-tower `(w₀Deep, εDeep)` `SieveDecomp` wrappers for Table-1 and row `[2001]` -/

/-- Per-set presieved two-stage Buchstab lower bound on `markedI N S` at `(w₀Deep, εDeep)`. -/
theorem sieveCount_ge_table1_deep {key : List ℕ} {N : ℕ} (hN : InRange N)
    {S : Finset ℕ} (hS : S ∈ markedFam key N) (hM : MertensRSPremise)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : 1 < w₁ N S) (hD₂ : 0 < D₂ N S)
    (hw₂ : ∀ r ∈ siftPrimesGe N (w₁ N S), 1 < w₂ N S r)
    (hD₃ : ∀ r ∈ siftPrimesGe N (w₁ N S), min (w₂ N S r) (r : ℝ) ≤ D₃ N S r)
    (hD₄ : ∀ r ∈ siftPrimesGe N (w₁ N S), ∀ ℓ ∈ siftPrimesIco N (w₂ N S r) r, 0 < D₄ N S r ℓ) :
    mainTable1 εDeep w₁ w₂ D₂ D₃ D₄ N S + remTable1 w₀Deep w₁ w₂ D₂ D₃ D₄ N S
      ≤ sieveCount (markedI N S) (fun _ => 1) (siftPrimes N) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hz2 : 2 ≤ zRough N := two_le_zRough hN4
  have hSrough : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q :=
    fun q hq => ((mem_markedFam hS).1 q hq).2.2
  have hP2_eq : siftPrimesBelow N (w₁ N S) = siftP 1 N (min (w₁ N S) (zRough N)) :=
    siftPrimes_filter_lt_eq_siftP hN1 (w₁ N S)
  have hM2 : AllLevelsMertensCond gShift
      ((siftPrimesBelow N (w₁ N S)).filter (fun p => ¬ p < w₀Deep)) (1 + εDeep) := by
    rw [hP2_eq]; exact mertens_siftP_high_deep hM hN _
  have h2 : mainB2 εDeep w₁ D₂ N S + remB2 w₀Deep w₁ D₂ N S ≤
      sieveCount (markedI N S) (fun _ => 1) (siftPrimesBelow N (w₁ N S)) :=
    sieveCount_ge_preGen w₀Deep (lt_min hw₁ (by linarith)) hD₂ εDeep_pos εDeep_le
      (fun _ hq => siftPrimes_local hN.1 (Finset.mem_filter.1 hq).1)
      (fun _ hq => lt_min (Finset.mem_filter.1 hq).2
        (siftPrimes_lt_zRough hN1 (Finset.mem_filter.1 hq).1))
      hM2
  have h34 : ∀ r ∈ siftPrimesGe N (w₁ N S),
      sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesBelowLt N (w₂ N S r) r)
        - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
            sieveCount (markedI N (insert ℓ (insert r S))) (fun _ => 1) (siftPrimesLt N ℓ)
      ≤ (mainB3 εDeep w₂ D₃ N S r - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r, mainB4 εDeep D₄ N S r ℓ)
        + (remB3 w₀Deep w₂ D₃ N S r - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r, remB4 w₀Deep D₄ N S r ℓ) := by
    intro r hr
    have hrP : r ∈ siftPrimes N := (Finset.mem_filter.1 hr).1
    have hrPrime : r.Prime := (Finset.mem_filter.1 hrP).2.1
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hrPrime.one_lt
    have hP3_eq : siftPrimesBelowLt N (w₂ N S r) r = siftP 1 N (min (w₂ N S r) (r : ℝ)) :=
      siftPrimesBelowLt_eq_siftP hN1 (w₂ N S r) hrP
    have hM3 : AllLevelsMertensCond gShift
        ((siftPrimesBelowLt N (w₂ N S r) r).filter (fun p => ¬ p < w₀Deep)) (1 + εDeep) := by
      rw [hP3_eq]; exact mertens_siftP_high_deep hM hN _
    have h3 : sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesBelowLt N (w₂ N S r) r)
        ≤ mainB3 εDeep w₂ D₃ N S r + remB3 w₀Deep w₂ D₃ N S r :=
      sieveCount_le_preGen w₀Deep (lt_min (hw₂ r hr) hr1) (hD₃ r hr) εDeep_pos εDeep_le
        (fun _ hq => siftPrimes_local hN.1 (Finset.mem_filter.1 hq).1)
        (fun _ hq => (Finset.mem_filter.1 hq).2) hM3
    have h4 : ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
          (mainB4 εDeep D₄ N S r ℓ + remB4 w₀Deep D₄ N S r ℓ)
        ≤ ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
            sieveCount (markedI N (insert ℓ (insert r S))) (fun _ => 1) (siftPrimesLt N ℓ) := by
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hℓP : ℓ ∈ siftPrimes N := (Finset.mem_filter.1 hℓ).1
      have hℓPrime : ℓ.Prime := (Finset.mem_filter.1 hℓP).2.1
      have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓPrime.one_lt
      have hP4_eq : siftPrimesLt N ℓ = siftP 1 N (ℓ : ℝ) :=
        siftPrimes_filter_nat_lt_eq_siftP hN1 hℓP
      have hM4 : AllLevelsMertensCond gShift
          ((siftPrimesLt N ℓ).filter (fun p => ¬ p < w₀Deep)) (1 + εDeep) := by
        rw [hP4_eq]; exact mertens_siftP_high_deep hM hN _
      exact sieveCount_ge_preGen w₀Deep hℓ1 (hD₄ r hr ℓ hℓ) εDeep_pos εDeep_le
        (fun _ hq => siftPrimes_local hN.1 (Finset.mem_filter.1 hq).1)
        (fun _ hq => by exact_mod_cast (Finset.mem_filter.1 hq).2) hM4
    rw [Finset.sum_add_distrib] at h4
    linarith only [h3, h4]
  have hsum := Finset.sum_le_sum h34
  rw [Finset.sum_add_distrib] at hsum
  rw [markedI_buchstab_two hSrough (w₁ N S) (w₂ N S)]
  unfold mainTable1 remTable1
  linarith only [h2, hsum]

/-- Deep-tower two-stage Buchstab decomposition for a positive Table-1 row (`excSum ≥ 0`). -/
noncomputable def presieveTable1DecompDeep (key : List ℕ) (hk : MarkedKey key)
    (hM : MertensRSPremise)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 1 < w₁ N S)
    (hD₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 0 < D₂ N S)
    (hw₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S), 1 < w₂ N S r)
    (hD₃ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      min (w₂ N S r) (r : ℝ) ≤ D₃ N S r)
    (hD₄ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      ∀ ℓ ∈ siftPrimesIco N (w₂ N S r) r, 0 < D₄ N S r ℓ)
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, remTable1 w₀Deep w₁ w₂ D₂ D₃ D₄ N S| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤ ∑ S ∈ markedFam key N, mainTable1 εDeep w₁ w₂ D₂ D₃ D₄ N S) :
    SieveDecomp (rowSum key) 1 Iint η δ := by
  let core : SieveDecomp (fun N => rowSum key N - excSum key N) 1 Iint η δ :=
    { fam := markedFam key
      cnt := fun N S => sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
      main := mainTable1 εDeep w₁ w₂ D₂ D₃ D₄
      rem := remTable1 w₀Deep w₁ w₂ D₂ D₃ D₄
      decomp := fun N _ => by rw [rowSum_eq_sieveCount hk N]; ring
      sieve := fun N hN S hS => by
        simpa using sieveCount_ge_table1_deep hN hS hM w₁ w₂ D₂ D₃ D₄
          (hw₁ N hN S hS) (hD₂ N hN S hS) (hw₂ N hN S hS) (hD₃ N hN S hS) (hD₄ N hN S hS)
      remainder := remainder
      mainTerm := fun N hN => by simpa using mainTerm N hN
      sign := Or.inl rfl }
  have h := core.addExc (empty_not_mem_markedFam hk) (fun N _ => by
    show -(0 * H N) ≤ 1 * excSum key N
    simpa using excSum_nonneg hk N)
  rw [add_zero] at h
  exact h

/-- Deep-tower roughness-difference decomposition for row `[2001]` at `(w₀Deep, εDeep)`. -/
noncomputable def presieveRow2001DecompDeep (hM : MertensRSPremise) (θ1 : ℝ) {θ0 : ℝ}
    (hθ0 : (100 : ℝ) / 1149 ≤ θ0) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |rem2001Pre w₀Deep (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤
        main2001Pre εDeep (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N) :
    SieveDecomp (rowSum [2001]) 1 Iint (η + ηx) δ where
  fam _ := {∅}
  cnt N _ := rowSum [2001] N
  main N _ := main2001Pre εDeep (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N + excSum [2001] N
  rem N _ := rem2001Pre w₀Deep (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N
  decomp N _ := by simp
  sieve N hN _ _ := by
    have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
    have hN1 : 1 < N := by omega
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
    have hD1pos : 0 < (N : ℝ) ^ θ1 := Real.rpow_pos_of_pos (by positivity) θ1
    have hzD0 : zRough N ≤ (N : ℝ) ^ θ0 := by
      unfold zRough; exact Real.rpow_le_rpow_of_exponent_le hN1R hθ0
    have hM1 : AllLevelsMertensCond gShift
        ((siftPrimesBand1 N).filter (fun p => ¬ p < w₀Deep)) (1 + εDeep) := by
      rw [siftPrimesBand1_eq_siftP hN1]
      exact mertens_siftP_high_deep hM hN (zBand1 N)
    have hlow : mainBand1Lower εDeep (fun n => (n : ℝ) ^ θ1) N
        + wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimesBand1 N)
          (lamBand1Lower w₀Deep (fun n => (n : ℝ) ^ θ1) N)
        ≤ sieveCount (shiftedSet N) (fun _ => 1) (siftPrimesBand1 N) :=
      sieveCount_ge_preGen w₀Deep (by linarith [two_le_zBand1 hN4]) hD1pos εDeep_pos εDeep_le
        (fun _ hq => siftPrimesBand1_local hN.1 hq)
        (fun _ hq => siftPrimesBand1_lt_zBand1 hN1 hq) hM1
    have hup := sieveCount_shiftedSet_le_pre hN w₀Deep εDeep_pos εDeep_le
      (fun n => (n : ℝ) ^ θ0) hzD0 (mertens_siftHigh_deep hM hN)
    have hdiff := rowSum_2001_eq_sieveCount_diff N
    unfold main2001Pre rem2001Pre
    simp only [one_mul]
    linarith only [hlow, hup, hdiff]
  remainder N hN := by simpa using remainder N hN
  mainTerm N hN := by
    have h1 := mainTerm N hN
    have h2 := neg_ηx_H_le_excSum_2001 hN
    simp only [Finset.sum_singleton, one_mul]
    linarith only [h1, h2]
  sign := Or.inl rfl

/-! ### Section 2: Explicit rational amplitude sum & error budget verification -/

/-- Kernel-verified bound on the total amplitude of all 190 rows in `Rows170.rows`. -/
theorem rows170_amp_sum_le : (Rows170.rows.map Rows170.Row.amp).sum ≤ 740 := by
  decide +kernel

private lemma list_map_mul_sum {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_mul]

private lemma list_map_ratCast_sum {α : Type*} (l : List α) (f : α → ℚ) :
    (l.map fun x => (f x : ℝ)).sum = ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Uniform per-row main-term error tolerance `ηRow = cert.ηInt + δEuler + ηx`. -/
noncomputable abbrev ηRowTransfer (cert : RowIntegralCert) : ℝ :=
  cert.ηInt + δEuler + ηx

/-- Uniform per-row remainder tolerance `δRow = δPP = 10⁻⁵⁰`. -/
noncomputable abbrev δRowTransfer : ℝ := δPP

/-- Explicit verification of the `Rows170Premises` error budget against `eRowBudget`. -/
theorem transfer_error_budget (cert : RowIntegralCert) :
    18 * (ηRowTransfer cert + δRowTransfer) +
      (Rows170.rows.map fun r => (r.amp : ℝ) * (ηRowTransfer cert + δRowTransfer)).sum
      ≤ 18 * eRowBudget := by
  set c := ηRowTransfer cert + δRowTransfer
  have hδE_le : δEuler ≤ 1 / (10 : ℝ) ^ (9 : ℕ) :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hδP_le : δPP ≤ 1 / (10 : ℝ) ^ (9 : ℕ) :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hηx_le : ηx ≤ 1 / (10 : ℝ) ^ (9 : ℕ) :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hc0 : 0 ≤ c := by
    unfold c ηRowTransfer δRowTransfer δEuler δPP ηx
    have := cert.ηInt_nonneg
    positivity
  have hcle : c ≤ 503 / (10 : ℝ) ^ (9 : ℕ) := by
    have hI := cert.ηInt_le
    have hc_def : c = cert.ηInt + δEuler + ηx + δPP := rfl
    linarith only [hc_def, hI, hδE_le, hηx_le, hδP_le]
  have hamp : (Rows170.rows.map fun r => (r.amp : ℝ)).sum ≤ 740 := by
    rw [list_map_ratCast_sum]
    exact_mod_cast rows170_amp_sum_le
  rw [list_map_mul_sum, ← add_mul]
  calc (18 + (Rows170.rows.map fun r => (r.amp : ℝ)).sum) * c
      ≤ (18 + 740) * (503 / (10 : ℝ) ^ (9 : ℕ)) :=
        mul_le_mul (add_le_add_right hamp 18) hcle hc0 (by norm_num)
    _ ≤ 18 * eRowBudget := by unfold eRowBudget; norm_num

/-! ### Section 3: Master transfer assembly (`Rows170Premises` with `eRow ≤ eRowBudget`) -/

private lemma lower_slack_ηx {I η : ℝ} {N : ℕ} (hN : InRange N) {rhs : ℝ}
    (h : (I - η) * H N ≤ rhs) : (I - (η + ηx)) * H N ≤ rhs := by
  have hH0 : 0 ≤ H N := H_nonneg_of_range hN.2
  have hηx0 : (0 : ℝ) ≤ ηx := by unfold ηx; positivity
  nlinarith only [h, hH0, hηx0]

private noncomputable def decompRoughTransfer
    (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn) (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄) :
    SieveDecomp roughCount 1 cert.roughIntegral (ηRowTransfer cert) δRowTransfer :=
  presieveRoughDecompLower w₀Deep εDeep_pos εDeep_le (fun n => (n : ℝ) ^ cert.θR)
    (fun N hN => Real.rpow_pos_of_pos
      (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 4096) (le_trans E7_ge hN.2)) cert.θR)
    (fun N hN => mertens_siftHigh_deep hM hN)
    (hRem.remRough_of_transferPP hPP)
    (mainRough_of_cert hM cert)

private noncomputable def decompMarkedNegTransfer
    (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn) (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .markedNeg) :
    SieveDecomp (rowSum r.1) (-1) (cert.rowIntegral r.1) (ηRowTransfer cert) δRowTransfer :=
  presieveRowDecompUpper r.1 (rows170_markedNeg_spec r hr hc).2 w₀Deep εDeep_pos εDeep_le
    (levelD (cert.θ r.1))
    (fun N hN => mertens_siftHigh_deep hM hN)
    (fun N hN S hS => zRough_le_levelD_exact (rows170_markedNeg_spec r hr hc).2
      (cert.hθNeg r hr hc)
      (lt_of_lt_of_le (by norm_num : 1 < 4096) (le_trans E7_ge hN.2)) hS)
    (hRem.remMarkedNeg_of_transferPP hPP r hr hc)
    (mainMarkedNeg_of_cert hM cert r hr hc)

private noncomputable def decompMarkedPosTransfer
    (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn) (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .markedPos) :
    SieveDecomp (rowSum r.1) 1 (cert.rowIntegral r.1) (ηRowTransfer cert) δRowTransfer :=
  presieveRowDecompLower r.1 (rows170_markedPos_spec r hr hc).2 w₀Deep εDeep_pos εDeep_le
    (levelD (cert.θ r.1))
    (fun N hN => mertens_siftHigh_deep hM hN)
    (fun N hN S hS => levelD_pos
      (lt_of_lt_of_le (by norm_num : 0 < 4096) (le_trans E7_ge hN.2))
      (fun q hq => ((mem_markedFam hS).1 q hq).2.1.pos) (cert.θ r.1))
    (hRem.remMarkedPos_of_transferPP hPP r hr hc)
    (fun N hN => lower_slack_ηx hN (mainMarkedPos_of_cert hM cert r hr hc N hN))

private noncomputable def decompTable1Transfer
    (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn) (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .table1) :
    SieveDecomp (rowSum r.1) 1 (cert.rowIntegral r.1) (ηRowTransfer cert) δRowTransfer :=
  presieveTable1DecompDeep r.1 (rows170_table1_spec r hr hc).2.1 hM
    (cert.w₁ r.1) (cert.w₂ r.1) (cert.D₂ r.1) (cert.D₃ r.1) (cert.D₄ r.1)
    (cert.hw₁ r hr hc) (cert.hD₂ r hr hc) (cert.hw₂ r hr hc)
    (cert.hD₃ r hr hc) (cert.hD₄ r hr hc)
    (hRem.remTab1_of_transferPP hPP r hr hc)
    (fun N hN => lower_slack_ηx hN (mainTable1_of_cert hM cert r hr hc N hN))

private noncomputable def decompCoarsePosTransfer
    (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn) (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (hc : classifyRow r = .coarsePairPos) :
    SieveDecomp (rowSum r.1) 1 (cert.rowIntegral r.1) (ηRowTransfer cert) δRowTransfer :=
  presieveCoarseDecompLower r.1 (rows170_coarsePairPos_spec r hr hc).2 w₀Deep εDeep_pos εDeep_le
    (levelD (cert.θ r.1))
    (fun N hN => mertens_siftHigh_deep hM hN)
    (fun N hN S hS => levelD_pos
      (lt_of_lt_of_le (by norm_num : 0 < 4096) (le_trans E7_ge hN.2))
      (fun q hq => ((mem_coarseFam hS).1 q hq).2.1.pos) (cert.θ r.1))
    (hRem.remCoarsePos_of_transferPP hPP r hr hc)
    (fun N hN => lower_slack_ηx hN (mainCoarsePos_of_cert hM cert r hr hc N hN))

private noncomputable def decomp2001Transfer
    (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn) (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄) :
    SieveDecomp (rowSum [2001]) 1 (cert.rowIntegral [2001]) (ηRowTransfer cert) δRowTransfer :=
  presieveRow2001DecompDeep hM cert.θ2001₁ cert.hθ2001₀
    (hRem.rem2001_of_transferPP hPP)
    (main2001_of_cert hM cert)

/-- **Master `1 + 1.70` transfer assembly**: constructs `Rows170Premises` (with `eRow = eRowBudget`)
from `MertensRSPremise` (which also discharges `TransferEulerDeepPremise` via `DeepTower.lean`),
`TransferPPStatement deepColumn`, the Class-B numerical integral certificate `RowIntegralCert`,
and the `PPChart` tensor-atom realization `Rows170PPRealization`. -/
noncomputable def rows170Premises_of_transfer
    (hM : MertensRSPremise)
    (hPP : TransferPPStatement deepColumn)
    (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄) :
    Rows170Premises :=
  rows170Premises_of_theory eRowBudget
    cert.roughIntegral (ηRowTransfer cert) δRowTransfer
    cert.rowIntegral (fun _ => ηRowTransfer cert) (fun _ => δRowTransfer)
    (decompRoughTransfer hM hPP cert hRem)
    (rowFamily_all (rowIntegral := cert.rowIntegral)
      (η := fun _ => ηRowTransfer cert) (δ := fun _ => δRowTransfer)
      (decompMarkedNegTransfer hM hPP cert hRem)
      (decompMarkedPosTransfer hM hPP cert hRem)
      (decompTable1Transfer hM hPP cert hRem)
      (decompCoarsePosTransfer hM hPP cert hRem)
      (decomp2001Transfer hM hPP cert hRem))
    cert.encRough cert.encRow
    (transfer_error_budget cert)

/-- Explicit proof that `(rows170Premises_of_transfer ...).eRow = eRowBudget`. -/
theorem rows170Premises_of_transfer_eRow_eq
    (hM : MertensRSPremise)
    (hPP : TransferPPStatement deepColumn)
    (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄) :
    (rows170Premises_of_transfer hM hPP cert hRem).eRow = eRowBudget := rfl

/-- Explicit proof that `(rows170Premises_of_transfer ...).eRow ≤ eRowBudget`. -/
theorem rows170Premises_of_transfer_eRow_le
    (hM : MertensRSPremise)
    (hPP : TransferPPStatement deepColumn)
    (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄) :
    (rows170Premises_of_transfer hM hPP cert hRem).eRow ≤ eRowBudget := le_rfl

/-- Bundled version returning `R : Rows170Premises` together with `R.eRow ≤ eRowBudget`. -/
noncomputable def rows170Premises_of_transfer_budgeted
    (hM : MertensRSPremise)
    (hPP : TransferPPStatement deepColumn)
    (cert : RowIntegralCert)
    (hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
      cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄) :
    { R : Rows170Premises // R.eRow ≤ eRowBudget } :=
  ⟨rows170Premises_of_transfer hM hPP cert hRem,
   rows170Premises_of_transfer_eRow_le hM hPP cert hRem⟩

end GoldbachBelowTwo.Lower170.Wire
