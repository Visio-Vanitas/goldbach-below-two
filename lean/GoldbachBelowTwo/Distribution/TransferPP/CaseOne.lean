import GoldbachBelowTwo.Distribution.TransferPP.PrimeSeqHB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Single-prime (`C.k = 1`) case of `TransferPPStatement deepColumn`

Layer 3a:
* `ppChart_error_eq_sum_D`: rewrites `C.error N` to a sum over `d ∈ [1, D]` coprime to `N`
  (`D = ⌊N^{0.32}⌋₊`) using `AtomBounds.lam_ne_zero_bounds` (shared with `MultiBox`).
* `logRegion_caseOne_eq_Ico`: order-convexity of any 1D `LogRegion` on `Ico 1 N`.
* `transferPP_deep_caseOne`: proves `|C.error N| ≤ N / (log N)^10` for any admissible deep
  chart with `C.k = 1`, unconditionally from `DirichletZeroTheorem`.
-/

open Finset Real
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Shared reduction of `C.error N` to moduli `d ∈ [1, ⌊N^{0.32}⌋₊]` -/

open Classical in
/-- Rewrites `C.error N` as `∑_{d ∈ [1, D], (d,N)=1} C.lam d * ∑_{t ∈ T} apDiscTerm N d (∏ i, t i)`,
using `lam_ne_zero_bounds` to restrict moduli from `range N` to `Icc 1 D`. -/
theorem ppChart_error_eq_sum_D {N D : ℕ} {C : PPChart}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hadm : ∀ a ∈ C.atoms, a.Admissible N deepColumn.ζ deepColumn.K) :
    C.error N =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
            (fun t => C.region.mem N t ∧ ∏ i, t i < N),
          apDiscTerm N d (∏ i, t i) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 < N)
  have hD_lt_N : D < N := by
    have h1 : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (32 / 100 : ℝ) < (N : ℝ) := by
      calc (N : ℝ) ^ (32 / 100 : ℝ) < (N : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hsub : (Finset.Icc 1 D).filter (fun d => d.Coprime N) ⊆
      (Finset.range N).filter (fun d => d.Coprime N) := by
    intro d hd
    obtain ⟨hdIcc, hcop⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hdIcc).2 hD_lt_N), hcop⟩
  unfold PPChart.error
  rw [Finset.sum_comm]
  have hrestrict :
      ∑ d ∈ (Finset.range N).filter (fun d => d.Coprime N),
        ∑ t ∈ (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
            (fun t => C.region.mem N t ∧ ∏ i, t i < N),
          C.lam d * apDiscTerm N d (∏ i, t i) =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
        ∑ t ∈ (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
            (fun t => C.region.mem N t ∧ ∏ i, t i < N),
          C.lam d * apDiscTerm N d (∏ i, t i) := by
    symm
    refine Finset.sum_subset hsub fun d hd hnot => ?_
    have hlam0 : C.lam d = 0 := by
      by_contra hne
      obtain ⟨hd1, hd_lt, hcop⟩ := lam_ne_zero_bounds C hN hadm hne
      have hd_le_D : d ≤ D := by rw [hD]; exact Nat.le_floor hd_lt.le
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le_D⟩, hcop⟩)
    simp only [hlam0, zero_mul, Finset.sum_const_zero]
  change ∑ d ∈ (Finset.range N).filter (fun d => d.Coprime N),
      ∑ t ∈ (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
          (fun t => C.region.mem N t ∧ ∏ i, t i < N),
        C.lam d * apDiscTerm N d (∏ i, t i) = _
  rw [hrestrict]
  refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm

/-! ### Order-convexity of 1D `LogRegion` -/

open Classical in
/-- For `k = 1`, the subset of `Ico 1 N` satisfying `R.mem N (fun _ => p)` is either empty
or an integer interval `Ico A B` with `1 ≤ A < B ≤ N`. -/
theorem logRegion_caseOne_eq_Ico {k N : ℕ} (hk1 : k = 1) (R : LogRegion k) :
    let S := (Finset.Ico 1 N).filter (fun p => R.mem N (fun _ => p))
    S = ∅ ∨ ∃ A B : ℕ, 1 ≤ A ∧ A < B ∧ B ≤ N ∧ S = Finset.Ico A B := by
  intro S
  by_cases hne : S.Nonempty
  · right
    let A := S.min' hne
    let B := S.max' hne + 1
    have hA_mem : A ∈ S := Finset.min'_mem S hne
    have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
    have hA1 : 1 ≤ A := (Finset.mem_Ico.mp (Finset.mem_filter.mp hA_mem).1).1
    have hAB : A < B := Nat.lt_succ_of_le (Finset.min'_le S _ hmax_mem)
    have hBN : B ≤ N := Nat.succ_le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hmax_mem).1).2
    refine ⟨A, B, hA1, hAB, hBN, ?_⟩
    ext p
    simp only [Finset.mem_Ico]
    constructor
    · intro hp
      exact ⟨Finset.min'_le S p hp, Nat.lt_succ_of_le (Finset.le_max' S p hp)⟩
    · rintro ⟨hAp, hpB⟩
      have hp_le_max : p ≤ S.max' hne := Nat.le_of_lt_succ hpB
      have hp1 : 1 ≤ p := le_trans hA1 hAp
      have hpN : p < N := lt_of_lt_of_le hpB hBN
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp1, hpN⟩, ?_⟩
      intro w hw
      have hA_w := (Finset.mem_filter.mp hA_mem).2 w hw
      have hM_w := (Finset.mem_filter.mp hmax_mem).2 w hw
      let i0 : Fin k := ⟨0, by omega⟩
      have hsum_eq : ∀ n : ℕ, ∑ i : Fin k, w.1 i * Real.log (n : ℝ) = w.1 i0 * Real.log (n : ℝ) := fun n => by
        have huniv : (Finset.univ : Finset (Fin k)) = {i0} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]; omega
        rw [huniv, Finset.sum_singleton]
      rw [hsum_eq] at hA_w hM_w ⊢
      have hlog_lo : Real.log (A : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hA1) (Nat.cast_le.mpr hAp)
      have hlog_hi : Real.log (p : ℝ) ≤ Real.log ((S.max' hne : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hp1) (Nat.cast_le.mpr hp_le_max)
      rcases le_or_gt (0 : ℝ) (w.1 i0) with hs | hs
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_hi hs) hM_w
      · exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left hlog_lo hs.le) hA_w
  · left; exact Finset.not_nonempty_iff_eq_empty.mp hne

/-! ### Small-prime tail dominance helper -/

private theorem caseOne_small_dom {N S_card : ℕ} (hN : deepColumn.N₀ ≤ N)
    (hScard : (S_card : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 100) :
    deepColumn.F * 1 *
      (Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 63) +
        (S_card : ℝ) * (1 + Real.log N) ^ 8) ≤
    (N : ℝ) / (2 * (Real.log N) ^ 10) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1_ge1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_pos : 0 < L1 := by rw [hL1_def]; linarith only [hLpos]
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
  rw [← hF0, mul_one]
  have hFpos : 0 < F0 := by
    rw [hF0, deepColumn_F_eq]; generalize ((10 : ℕ) ^ 13007) = k; exact ten_pow_pos k
  have hlogF : Real.log F0 ≤ (E 2 13008 : ℝ) := by rw [hF0]; exact log_deepF_le_E2_13008
  have hsqrtS : Real.sqrt (S_card : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log N) ^ 50 := by
    calc Real.sqrt (S_card : ℝ)
        ≤ Real.sqrt ((N : ℝ) / (Real.log N) ^ 100) := Real.sqrt_le_sqrt hScard
      _ = Real.sqrt (N : ℝ) / Real.sqrt (((Real.log N) ^ 50) ^ 2) := by
          rw [Real.sqrt_div hNpos.le, ← pow_mul]
      _ = Real.sqrt (N : ℝ) / (Real.log N) ^ 50 := by rw [Real.sqrt_sq (pow_nonneg hLpos.le 50)]
  have hsqrtN63 : Real.sqrt ((N : ℝ) * L1 ^ 63) ≤ Real.sqrt (N : ℝ) * L1 ^ 32 := by
    have hle : (N : ℝ) * L1 ^ 63 ≤ (N : ℝ) * (L1 ^ 32) ^ 2 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)) hNpos.le
    calc Real.sqrt ((N : ℝ) * L1 ^ 63)
        ≤ Real.sqrt ((N : ℝ) * (L1 ^ 32) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (N : ℝ) * Real.sqrt ((L1 ^ 32) ^ 2) := Real.sqrt_mul hNpos.le _
      _ = Real.sqrt (N : ℝ) * L1 ^ 32 := by rw [Real.sqrt_sq (pow_nonneg hL1_pos.le 32)]
  have hT1 : Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 63) ≤
      (N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50 := by
    have hm := mul_le_mul hsqrtS hsqrtN63 (Real.sqrt_nonneg _) (by positivity)
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have heq : Real.sqrt (N : ℝ) / (Real.log N) ^ 50 * (Real.sqrt (N : ℝ) * L1 ^ 32) =
        (N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50 := by
      rw [div_mul_eq_mul_div]; congr 1
      calc Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * L1 ^ 32)
          = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * L1 ^ 32 := by ring
        _ = (N : ℝ) * L1 ^ 32 := by rw [hsq]
    linarith only [hm, heq]
  have hT2 : (S_card : ℝ) * L1 ^ 8 ≤ (N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50 := by
    have h1 : (S_card : ℝ) * L1 ^ 8 ≤ (N : ℝ) * L1 ^ 8 / (Real.log N) ^ 100 := by
      have hm := mul_le_mul_of_nonneg_right hScard (pow_nonneg hL1_pos.le 8)
      rwa [div_mul_eq_mul_div] at hm
    have hL50_le : (Real.log N) ^ 50 ≤ (Real.log N) ^ 100 := pow_le_pow_right₀ hL1_ge1 (by decide)
    have hL8_le : L1 ^ 8 ≤ L1 ^ 32 := pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)
    have h2 : (N : ℝ) * L1 ^ 8 / (Real.log N) ^ 100 ≤ (N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL8_le hNpos.le) (pow_pos hLpos 50) hL50_le
    exact le_trans h1 h2
  have hcomb : F0 * (Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 63) + (S_card : ℝ) * L1 ^ 8) ≤
      2 * F0 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50 := by
    have hsum : Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 63) + (S_card : ℝ) * L1 ^ 8 ≤
        2 * ((N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50) := by linarith only [hT1, hT2]
    have hm := mul_le_mul_of_nonneg_left hsum hFpos.le
    linarith only [hm, show F0 * (2 * ((N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50)) =
      2 * F0 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ 50 by ring]
  refine le_trans hcomb ?_
  rw [div_le_div_iff₀ (pow_pos hLpos 50) (mul_pos (by norm_num) (pow_pos hLpos 10))]
  have hdom : (4 * F0) * L1 ^ 32 ≤ (Real.log N) ^ 40 := by
    rw [hL1_def]
    refine deep_log_dominates hN (by positivity) ?_ (by decide) (by decide)
    rw [Real.log_mul (by norm_num) hFpos.ne']
    have hlog4 : Real.log 4 ≤ 4 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hE : (4 : ℝ) + (E 2 13008 : ℝ) ≤ (E 2 13015 : ℝ) := by
      have h1 : 4 ≤ E 2 13014 := le_trans (by rw [E_one]; norm_num : 4 ≤ E 1 1)
        (le_trans (E_mono_index (by decide) 1) (E_strictMono 2 (by decide)).le)
      have h2 : E 2 13008 ≤ E 2 13014 := (E_strictMono 2 (by decide)).le
      have h3 : 2 * E 2 13014 ≤ E 2 13015 := by
        have hk : 1 < 10 ^ 13014 := lt_of_lt_of_le (by norm_num : 1 < 10 ^ 1) (nat_pow_le_ten_pow (by decide))
        have hlt : E 2 13014 * 10 ^ 1 < E 2 13015 := E2_mul_pow_lt_E2_succ hk
        clear hN; omega
      have hnat : 4 + E 2 13008 ≤ E 2 13015 := by clear hN; omega
      exact_mod_cast hnat
    linarith only [hlog4, hlogF, hE]
  have hpow50 : (Real.log N) ^ 50 = (Real.log N) ^ 40 * (Real.log N) ^ 10 := by rw [← pow_add]
  rw [hpow50]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hNpos.le) (pow_nonneg hLpos.le 10)
  linarith only [hm,
    show 2 * F0 * (N : ℝ) * L1 ^ 32 * (2 * (Real.log N) ^ 10) =
      4 * F0 * L1 ^ 32 * (N : ℝ) * (Real.log N) ^ 10 by ring,
    show (N : ℝ) * ((Real.log N) ^ 40 * (Real.log N) ^ 10) =
      (Real.log N) ^ 40 * (N : ℝ) * (Real.log N) ^ 10 by ring]

/-! ### Main theorem: `transferPP_deep_caseOne` -/

open Classical in
/-- Single-prime (`C.k = 1`) case of `TransferPPStatement deepColumn`, proved unconditionally
from `DirichletZeroTheorem`. -/
theorem transferPP_deep_caseOne {N : ℕ} {C : PPChart}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hk1 : C.k = 1)
    (hadm : ∀ a ∈ C.atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hnorm : C.norm ≤ deepColumn.F) :
    |C.error N| ≤ (N : ℝ) / (Real.log N) ^ 10 := by
  set D : ℕ := ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊ with hD_def
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 ≤ N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1_ge1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD_def]; exact Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast le_trans h1 h2
  have hlam : ∀ d, |C.lam d| ≤ deepColumn.F * tau d ^ 2 := fun d =>
    le_trans (abs_lam_le_norm_mul_tau_sq C hadm d)
      (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  rw [ppChart_error_eq_sum_D hN hD_def hadm]
  -- Reduce the tuple sum over `Fin C.k` (`C.k = 1`) to a 1D prime sum over `S_reg.filter Nat.Prime`
  set S_reg := (Finset.Ico 1 N).filter (fun p => C.region.mem N (fun _ => p))
  have h1D : ∀ d,
      ∑ t ∈ (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
          (fun t => C.region.mem N t ∧ ∏ i, t i < N), apDiscTerm N d (∏ i, t i) =
      ∑ p ∈ S_reg.filter Nat.Prime, apDiscTerm N d p := by
    intro d
    let i0 : Fin C.k := ⟨0, by clear hN; omega⟩
    have huniv : (Finset.univ : Finset (Fin C.k)) = {i0} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]; clear hN; omega
    refine Finset.sum_nbij' (fun t => t i0) (fun p _ => p) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htpi, hmem, _⟩ := Finset.mem_filter.mp ht
      have hti0 := Finset.mem_filter.mp (Fintype.mem_piFinset.mp htpi i0)
      have hteq : t = fun _ => t i0 := by
        funext i
        have : i = i0 := Fin.ext (by clear hN; omega)
        subst this; rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨hti0.2.one_le, Finset.mem_range.mp hti0.1⟩, hteq ▸ hmem⟩, hti0.2⟩
    · intro p hp
      obtain ⟨hpS, hpP⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpIco, hpR⟩ := Finset.mem_filter.mp hpS
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hpIco).2, hpP⟩, hpR, ?_⟩
      rw [huniv, Finset.prod_singleton]; exact (Finset.mem_Ico.mp hpIco).2
    · intro t _
      funext i
      have : i = i0 := Fin.ext (by clear hN; omega)
      subst this; rfl
    · intro _ _; rfl
    · intro t _
      rw [huniv, Finset.prod_singleton]
  simp_rw [h1D]
  -- Apply order-convexity of `S_reg`
  rcases logRegion_caseOne_eq_Ico (N := N) hk1 C.region with hemp | ⟨A, B, hA1, hAB, hBN, hS_eq⟩
  · dsimp only [S_reg]
    rw [hemp]; simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity
  · dsimp only [S_reg]
    rw [hS_eq]
    -- Split `Ico A B` at `C₀ = max A (min B ⌊N / L^100⌋₊)`
    obtain ⟨m100, hm100⟩ : ∃ m : ℕ, m = 100 := ⟨_, rfl⟩
    set cut : ℕ := ⌊(N : ℝ) / (Real.log N) ^ m100⌋₊
    set C₀ : ℕ := max A (min B cut)
    have hAC0 : A ≤ C₀ := le_max_left _ _
    have hC0B : C₀ ≤ B := max_le hAB.le (min_le_left _ _)
    have hsplit_Ico : (Finset.Ico A B).filter Nat.Prime =
        (Finset.Ico A C₀).filter Nat.Prime ∪ (Finset.Ico C₀ B).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases lt_or_ge p C₀ with hlt | hge
        · left; exact ⟨⟨h1, hlt⟩, hp⟩
        · right; exact ⟨⟨hge, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, lt_of_lt_of_le h2 hC0B⟩, hp⟩
        · exact ⟨⟨le_trans hAC0 h1, h2⟩, hp⟩
    have hdisj_Ico : Disjoint ((Finset.Ico A C₀).filter Nat.Prime) ((Finset.Ico C₀ B).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have h1' := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
      have h2' := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      clear hN; omega
    have hsplit_sum :
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
          ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, apDiscTerm N d p =
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
          ∑ p ∈ (Finset.Ico A C₀).filter Nat.Prime, apDiscTerm N d p) +
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
          ∑ p ∈ (Finset.Ico C₀ B).filter Nat.Prime, apDiscTerm N d p) := by
      rw [hsplit_Ico, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_union hdisj_Ico, mul_add]
    rw [hsplit_sum]
    -- Part 1: small primes `Ico A C₀` bounded via `sum_disc_bounded_subset_le` + `caseOne_small_dom`
    have hpart1 : |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ p ∈ (Finset.Ico A C₀).filter Nat.Prime, apDiscTerm N d p| ≤
        (N : ℝ) / (2 * (Real.log N) ^ 10) := by
      have hcard_le : (((Finset.Ico A C₀).filter Nat.Prime).card : ℝ) ≤ (N : ℝ) / (Real.log N) ^ 100 := by
        rw [← hm100]
        by_cases hlt : A < C₀
        · have hC0_le_cut : C₀ ≤ cut := by
            dsimp only [C₀] at hlt ⊢
            have hlt' : A < min B cut := by clear hN; omega
            rw [max_eq_right hlt'.le]
            exact min_le_right _ _
          have h1 : ((Finset.Ico A C₀).filter Nat.Prime).card ≤ cut := by
            calc ((Finset.Ico A C₀).filter Nat.Prime).card
                ≤ (Finset.Ico A C₀).card := Finset.card_filter_le _ _
              _ = C₀ - A := Nat.card_Ico A C₀
              _ ≤ cut := by clear hN; omega
          exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by positivity))
        · rw [Finset.Ico_eq_empty hlt, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
          positivity
      have hdisc := sum_disc_bounded_subset_le (N := N) (D := D) (F := deepColumn.F) (M := 1)
        deepF_nonneg zero_le_one hD_le_N hlam
        (S := (Finset.Ico A C₀).filter Nat.Prime)
        (fun p hp => lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2 (le_trans hC0B hBN))
        (w := fun _ => 1) (fun _ _ => by norm_num)
      simp only [one_mul] at hdisc
      exact le_trans hdisc (caseOne_small_dom hN hcard_le)
    -- Part 2: large primes `Ico C₀ B` bounded via `prime_mul_seq_error_bound` (`M = 1, sM = {1}, β = 1`)
    have hpart2 : |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ p ∈ (Finset.Ico C₀ B).filter Nat.Prime, apDiscTerm N d p| ≤
        (N : ℝ) / (2 * (Real.log N) ^ 10) := by
      by_cases hC0ltB : C₀ < B
      · have hcut_le_C0 : cut ≤ C₀ := by
          have hmin : min B cut = cut := by
            have : ¬ B ≤ cut := fun hle => by
              have h1 : min B cut = B := min_eq_left hle
              dsimp only [C₀] at hC0ltB; rw [h1] at hC0ltB
              have := le_max_right A B; clear hN; omega
            exact min_eq_right (by clear hN; omega)
          dsimp only [C₀]; rw [hmin]; exact le_max_right _ _
        have hC0_lo : (N : ℝ) ^ (66 / 100 : ℝ) ≤ (C₀ : ℝ) := by
          have hdom : (2 : ℝ) * (1 + Real.log N) ^ m100 ≤ (N : ℝ) ^ (34 / 100 : ℝ) := by
            refine deep_rpow_dominates hN (by norm_num) ?_ (by rw [hm100]; decide) ?_
            · have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              have hE : (2 : ℝ) ≤ (E 2 13015 : ℝ) := by
                have : 2 ≤ E 2 13015 := le_trans (by rw [E_one]; norm_num : 2 ≤ E 1 1)
                  (le_trans (E_mono_index (by decide) 1) (E_strictMono 2 (by decide)).le)
                exact_mod_cast this
              linarith only [h1, hE]
            · have h10 : (10 : ℝ) ≤ (E 1 330 : ℝ) := by
                have : 10 ≤ E 1 330 := by
                  rw [E_one]; exact le_trans (by norm_num : 10 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by decide))
                exact_mod_cast this
              have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) h10
              linarith only [this]
          have hL100_le : (Real.log N) ^ m100 ≤ (1 + Real.log N) ^ m100 :=
            pow_le_pow_left₀ hLpos.le (by linarith only [hLpos]) m100
          have hL100_pos : 0 < (Real.log N) ^ m100 := real_pow_pos hLpos m100
          have hdiv : 2 * (N : ℝ) ^ (66 / 100 : ℝ) ≤ (N : ℝ) / (Real.log N) ^ m100 := by
            rw [le_div_iff₀ hL100_pos]
            have hN100 : (N : ℝ) ^ (66 / 100 : ℝ) * (N : ℝ) ^ (34 / 100 : ℝ) = (N : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            calc 2 * (N : ℝ) ^ (66 / 100 : ℝ) * (Real.log N) ^ m100
                = (N : ℝ) ^ (66 / 100 : ℝ) * (2 * (Real.log N) ^ m100) := by ring
              _ ≤ (N : ℝ) ^ (66 / 100 : ℝ) * (2 * (1 + Real.log N) ^ m100) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL100_le (by norm_num)) (by positivity)
              _ ≤ (N : ℝ) ^ (66 / 100 : ℝ) * (N : ℝ) ^ (34 / 100 : ℝ) :=
                  mul_le_mul_of_nonneg_left hdom (by positivity)
              _ = (N : ℝ) := hN100
          have hN66_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (66 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
          have hfl : (N : ℝ) / (Real.log N) ^ m100 < (cut : ℝ) + 1 :=
            Nat.lt_floor_add_one ((N : ℝ) / (Real.log N) ^ m100)
          have hle_C0 : (cut : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hcut_le_C0
          linarith only [hdiv, hN66_ge1, hfl, hle_C0]
        have hHB := prime_mul_seq_error_bound (N := N) (D := D) (A := C₀) (B := B) (M := 1)
          hZ hN hD_def hlam (sM := {1}) (β := fun _ => 1) le_rfl
          (by simpa using Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 33 / 100))
          (fun m hm => by rw [Finset.mem_singleton.mp hm]; omega)
          (fun _ _ => by rw [abs_one]; exact hL1_ge1)
          (by simp)
          hC0_lo hBN (by
            have hBR : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN
            rw [Nat.cast_one, one_mul]; linarith only [hBR, hNpos])
          (fun m hm n hn => by rw [Finset.mem_singleton.mp hm, one_mul]; exact lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hBN)
        simp only [Finset.sum_singleton, one_mul] at hHB
        refine le_trans hHB ?_
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (mul_pos (by norm_num) (real_pow_pos hLpos 10))]
        have hpow_ge : 2 * (Real.log N) ^ 10 ≤ (Real.log N) ^ (2_140_000 : ℝ) := by
          have h11 : 2 * (Real.log N) ^ 10 ≤ (Real.log N) ^ (11 : ℝ) := by
            have h1 : 2 * (Real.log N) ^ 10 ≤ Real.log N * (Real.log N) ^ 10 :=
              mul_le_mul_of_nonneg_right (by linarith only [hL1000]) (pow_nonneg hLpos.le 10)
            have h2 : Real.log N * (Real.log N) ^ 10 = (Real.log N) ^ (11 : ℝ) := by
              rw [← pow_succ', ← Real.rpow_natCast]; norm_num
            rw [← h2]; exact h1
          exact le_trans h11 (Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by norm_num))
        exact mul_le_mul_of_nonneg_left hpow_ge hNpos.le
      · rw [Finset.Ico_eq_empty hC0ltB]
        simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, abs_zero]
        positivity
    have hhalf : (N : ℝ) / (2 * (Real.log N) ^ 10) + (N : ℝ) / (2 * (Real.log N) ^ 10) =
        (N : ℝ) / (Real.log N) ^ 10 := by
      rw [← add_div, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith only [abs_add_le
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ p ∈ (Finset.Ico A C₀).filter Nat.Prime, apDiscTerm N d p)
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ p ∈ (Finset.Ico C₀ B).filter Nat.Prime, apDiscTerm N d p),
      hpart1, hpart2, hhalf]

end GoldbachBelowTwo.Distribution.TransferPP
