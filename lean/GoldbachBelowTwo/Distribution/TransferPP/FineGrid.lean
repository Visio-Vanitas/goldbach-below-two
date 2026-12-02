import GoldbachBelowTwo.Distribution.TransferPP.CaseOneBox

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Fine dyadic-subdivided grid, `divK 7` boundary bound, and parameterized Type II bilinear bound

Shared infrastructure for `PrimeSeqHB`, `CaseOne`, and `MultiBox`:
* `fineLo`, `fineHi`, `fineCell`, `fineGrid`: exact disjoint partition of `Ico 1 N` into at most
  `3 * T * (1 + log N)` sub-dyadic intervals of multiplicative ratio `≤ 1 + 2 / T`.
* `ten_pow20_le_log_log_deep`, `wDeep_lt_N_rpow_alpha`, `deep_exp_neg_sq_log_dominates_big`,
  `roughSWHyp_deep_gen`.
* `sum_divK7_sq_le`, `sum_divK7_pow_four_le`, `sum_disc_divK7_subset_le`.
* `typeII_bilinear_box_bound_gen`: parameterized version of `typeII_bilinear_box_bound` supporting
  arbitrary exponents `(R_exp, b_exp, out_exp)` up to `3.5 * 10^7` (for `CaseOne`, Case A, and Case B).
-/

open Finset Real
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Fine dyadic-subdivided grid -/

/-- Lower endpoint of the `(e, j)`-th fine cell in `[2^e, 2^{e+1})` at subdivision `T`. -/
def fineLo (e j T : ℕ) : ℕ := 2 ^ e + (j * 2 ^ e) / T

/-- Upper endpoint of the `(e, j)`-th fine cell in `[2^e, 2^{e+1})` at subdivision `T`. -/
def fineHi (e j T : ℕ) : ℕ := 2 ^ e + ((j + 1) * 2 ^ e) / T

/-- The `(e, j)`-th fine cell `Ico (fineLo e j T) (fineHi e j T)`. -/
def fineCell (e j T : ℕ) : Finset ℕ := Finset.Ico (fineLo e j T) (fineHi e j T)

/-- Grid indices `(e, j)` covering `Ico 1 (N + 1)` at subdivision `T`. -/
def fineGrid (N T : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (Nat.log 2 N + 1)) ×ˢ (Finset.range T)

theorem fineLo_le_fineHi (e j T : ℕ) : fineLo e j T ≤ fineHi e j T := by
  unfold fineLo fineHi
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))) _

theorem two_pow_le_fineLo (e j T : ℕ) : 2 ^ e ≤ fineLo e j T :=
  Nat.le_add_right _ _

theorem fineHi_le_two_pow_succ {e j T : ℕ} (hj : j < T) : fineHi e j T ≤ 2 ^ (e + 1) := by
  unfold fineHi
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le j) hj
  have h1 : (j + 1) * 2 ^ e ≤ T * 2 ^ e := Nat.mul_le_mul_right _ hj
  have h2 : ((j + 1) * 2 ^ e) / T ≤ (T * 2 ^ e) / T := Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel_left _ hT] at h2
  have hpow : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; omega
  omega

theorem fineCell_subset_dyadic {e j T : ℕ} (hj : j < T) :
    fineCell e j T ⊆ Finset.Ico (2 ^ e) (2 ^ (e + 1)) := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
  exact Finset.mem_Ico.mpr ⟨le_trans (two_pow_le_fineLo e j T) hlo,
    lt_of_lt_of_le hhi (fineHi_le_two_pow_succ hj)⟩

theorem fineCell_pairwiseDisjoint (N T : ℕ) :
    Set.PairwiseDisjoint (fineGrid N T : Set (ℕ × ℕ)) (fun g => fineCell g.1 g.2 T) := by
  intro g₁ hg₁ g₂ hg₂ hne
  have hg₁' := Finset.mem_product.mp hg₁
  have hg₂' := Finset.mem_product.mp hg₂
  have hj₁ : g₁.2 < T := Finset.mem_range.mp hg₁'.2
  have hj₂ : g₂.2 < T := Finset.mem_range.mp hg₂'.2
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro n h1 h2
  by_cases he : g₁.1 = g₂.1
  · have hjne : g₁.2 ≠ g₂.2 := fun h => hne (Prod.ext he h)
    have hlo1 := (Finset.mem_Ico.mp h1).1
    have hhi1 := (Finset.mem_Ico.mp h1).2
    have hlo2 := (Finset.mem_Ico.mp h2).1
    have hhi2 := (Finset.mem_Ico.mp h2).2
    rw [he] at hlo1 hhi1
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have hle : fineHi g₂.1 g₁.2 T ≤ fineLo g₂.1 g₂.2 T := by
        unfold fineHi fineLo
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hlt)) _
      omega
    · have hle : fineHi g₂.1 g₂.2 T ≤ fineLo g₂.1 g₁.2 T := by
        unfold fineHi fineLo
        exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hgt)) _
      omega
  · have hd1 := Finset.mem_Ico.mp (fineCell_subset_dyadic hj₁ h1)
    have hd2 := Finset.mem_Ico.mp (fineCell_subset_dyadic hj₂ h2)
    rcases lt_or_gt_of_ne he with hlt | hgt
    · have hpow : 2 ^ (g₁.1 + 1) ≤ 2 ^ g₂.1 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 ^ (g₂.1 + 1) ≤ 2 ^ g₁.1 := Nat.pow_le_pow_right (by decide) hgt
      omega

/-- Every integer `n ∈ Icc 1 N` belongs to a unique cell of `fineGrid N T` (for `1 ≤ T`). -/
theorem exists_mem_fineGrid {N T n : ℕ} (hT : 1 ≤ T) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∃ g ∈ fineGrid N T, n ∈ fineCell g.1 g.2 T := by
  set e := Nat.log 2 n
  have he_le : 2 ^ e ≤ n := Nat.pow_log_le_self 2 (by omega)
  have he_lt : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have he_mem : e ∈ Finset.range (Nat.log 2 N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnN))
  -- Find the largest `j < T` with `fineLo e j T ≤ n`
  set s := (Finset.range T).filter (fun j => fineLo e j T ≤ n)
  have h0 : 0 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simp only [fineLo, zero_mul, Nat.zero_div, add_zero]
    exact he_le
  set j := s.max' ⟨0, h0⟩
  have hj_mem : j ∈ s := Finset.max'_mem s ⟨0, h0⟩
  have hjT : j < T := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  have hj_lo : fineLo e j T ≤ n := (Finset.mem_filter.mp hj_mem).2
  have hj_hi : n < fineHi e j T := by
    by_cases hlast : j + 1 = T
    · unfold fineHi
      rw [hlast, Nat.mul_div_cancel_left _ (by omega : 0 < T)]
      have hpow : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; omega
      omega
    · have hj1T : j + 1 < T := by omega
      by_contra hge
      push Not at hge
      have hmem1 : j + 1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1T, hge⟩
      have hle := Finset.le_max' s (j + 1) hmem1
      omega
  exact ⟨(e, j), Finset.mem_product.mpr ⟨he_mem, Finset.mem_range.mpr hjT⟩,
    Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩⟩

theorem fineCell_ratio_le {e j T x y : ℕ} (hT : 1 ≤ T)
    (hx : x ∈ fineCell e j T) (hy : y ∈ fineCell e j T) :
    (y : ℝ) ≤ (1 + 2 / (T : ℝ)) * (x : ℝ) := by
  obtain ⟨hxlo, _⟩ := Finset.mem_Ico.mp hx
  obtain ⟨_, hyhi⟩ := Finset.mem_Ico.mp hy
  have h2e_le : 2 ^ e ≤ x := le_trans (two_pow_le_fineLo e j T) hxlo
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    exact_mod_cast (by omega : 0 < x)
  have hdiff : fineHi e j T - fineLo e j T ≤ 2 ^ e / T + 1 := by
    unfold fineHi fineLo
    have hmul : (j + 1) * 2 ^ e = j * 2 ^ e + 2 ^ e := by ring
    rw [hmul, Nat.add_sub_add_left]
    have hdiv : (j * 2 ^ e + 2 ^ e) / T ≤ (j * 2 ^ e) / T + 2 ^ e / T + 1 := by
      have h1 := Nat.div_add_mod (j * 2 ^ e) T
      have h2 := Nat.div_add_mod (2 ^ e) T
      have hm1 : (j * 2 ^ e) % T < T := Nat.mod_lt _ hT
      have hm2 : (2 ^ e) % T < T := Nat.mod_lt _ hT
      have hlt : j * 2 ^ e + 2 ^ e < T * ((j * 2 ^ e) / T + 2 ^ e / T + 2) := by
        have : T * ((j * 2 ^ e) / T + 2 ^ e / T + 2) =
            T * ((j * 2 ^ e) / T) + T * (2 ^ e / T) + 2 * T := by ring
        omega
      have hq := (Nat.div_lt_iff_lt_mul hT).mpr (by rw [mul_comm]; exact hlt)
      omega
    exact Nat.sub_le_of_le_add (by omega)
  by_cases hsmall : 2 ^ e < T
  · have hq0 : 2 ^ e / T = 0 := Nat.div_eq_of_lt hsmall
    have hxy : y ≤ x := by omega
    have hxyR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxy
    have h2T : 0 ≤ 2 / (T : ℝ) := by positivity
    nlinarith only [hxyR, h2T, hxpos]
  · push Not at hsmall
    have hq1 : 1 ≤ 2 ^ e / T := (Nat.le_div_iff_mul_le hT).mpr (by simpa using hsmall)
    have hgap : y ≤ x + 2 * (2 ^ e / T) := by omega
    have hdivR : ((2 ^ e / T : ℕ) : ℝ) ≤ (x : ℝ) / (T : ℝ) := by
      have h1 : ((2 ^ e / T : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) / (T : ℝ) := Nat.cast_div_le
      have h2 : ((2 ^ e : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2e_le
      exact le_trans h1 (div_le_div_of_nonneg_right h2 hTpos.le)
    have hgapR : (y : ℝ) ≤ (x : ℝ) + 2 * ((2 ^ e / T : ℕ) : ℝ) := by exact_mod_cast hgap
    nlinarith only [hgapR, hdivR, show (1 + 2 / (T : ℝ)) * (x : ℝ) = (x : ℝ) + 2 * ((x : ℝ) / (T : ℝ)) by ring]

theorem fineCell_abs_log_sub_le {e j T x y : ℕ} (hT : 1 ≤ T)
    (hx : x ∈ fineCell e j T) (hy : y ∈ fineCell e j T) :
    |Real.log y - Real.log x| ≤ 2 / (T : ℝ) := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have := le_trans (two_pow_le_fineLo e j T) (Finset.mem_Ico.mp hx).1
    exact_mod_cast (by omega : 0 < x)
  have hypos : (0 : ℝ) < (y : ℝ) := by
    have := le_trans (two_pow_le_fineLo e j T) (Finset.mem_Ico.mp hy).1
    exact_mod_cast (by omega : 0 < y)
  have hsub : ∀ a b : ℕ, a ∈ fineCell e j T → b ∈ fineCell e j T → (0 : ℝ) < a → (0 : ℝ) < b →
      Real.log b - Real.log a ≤ 2 / (T : ℝ) := by
    intro a b ha hb ha0 hb0
    have hrat := fineCell_ratio_le hT ha hb
    have hdiv : (b : ℝ) / (a : ℝ) ≤ 1 + 2 / (T : ℝ) := (div_le_iff₀ ha0).mpr hrat
    calc Real.log b - Real.log a
        = Real.log ((b : ℝ) / (a : ℝ)) := (Real.log_div hb0.ne' ha0.ne').symm
      _ ≤ (b : ℝ) / (a : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ ≤ 2 / (T : ℝ) := by linarith only [hdiv]
  rw [abs_le]
  exact ⟨by linarith only [hsub y x hy hx hypos hxpos], hsub x y hx hy hxpos hypos⟩

theorem card_fineGrid_le {N T : ℕ} (hN : 1 ≤ N) :
    ((fineGrid N T).card : ℝ) ≤ 2 * (1 + Real.log N) * (T : ℝ) := by
  unfold fineGrid
  rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
  have h2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hnd : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log N :=
      Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at h3
  have hLnn : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  push_cast
  nlinarith only [hlog2, hnd, hLnn]

/-! ### Deep-column analytic helpers (`t ≥ 10^20`, `wDeep < N^α`, generalized `RoughSWHyp`) -/

theorem ten_pow20_le_log_log_deep {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    (10 : ℝ) ^ 20 ≤ Real.log (Real.log N) := by
  have h1 : E 1 20 ≤ E 5 13998 :=
    le_trans (E_mono_index (by norm_num) 20) (E_strictMono 5 (by omega)).le
  have h2 : (10 : ℝ) ^ 20 ≤ (E 5 13998 : ℝ) := by
    rw [← E1_cast_eq_ten_pow 20]
    exact Nat.cast_le.mpr h1
  exact le_trans h2 (E5_13998_lt_log_log hN).le

theorem wDeep_lt_N_rpow_alpha {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    wDeep N < (N : ℝ) ^ deepColumn.α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  rw [wDeep, Real.rpow_def_of_pos hNpos, deepColumn_alpha_eq_inv_E1]
  apply Real.exp_lt_exp.mpr
  set t := Real.log (Real.log N)
  have ht_gt : (E 1 320 : ℝ) < t := by
    have h1 : E 1 320 ≤ E 5 13998 :=
      le_trans (E_mono_index (by norm_num) 320) (E_strictMono 5 (by omega)).le
    exact lt_of_le_of_lt (Nat.cast_le.mpr h1) (E5_13998_lt_log_log hN)
  have ht1 : (1 : ℝ) ≤ t := by
    have := ten_pow20_le_log_log_deep hN; linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 20 by norm_num]
  have ht3 : (E 1 320 : ℝ) < t ^ 3 := by
    have hle : t ≤ t ^ 3 := le_self_pow₀ ht1 (by decide)
    linarith only [ht_gt, hle]
  rw [mul_one_div]
  exact div_lt_div_of_pos_left hLpos (E1_pos 320) ht3

/-- Generalized `deep_exp_neg_sq_log_dominates` for `M ≤ 35_000_000`. -/
theorem deep_exp_neg_sq_log_dominates_big {N : ℕ} (hN : deepColumn.N₀ ≤ N) {C : ℝ} {B M : ℕ}
    (hC : 0 < C) (hlogC : Real.log C ≤ (E 2 13015 : ℝ))
    (hB : B ≤ 10 ^ 6) (hM : M ≤ 35_000_000) :
    C * (1 + Real.log N) ^ B * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) ≤
      1 / (Real.log N) ^ M := by
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have h1Lpos : 0 < 1 + Real.log N := by linarith only [hL1000]
  set t := Real.log (Real.log N) with ht
  have ht20 : (10 : ℝ) ^ 20 ≤ t := ten_pow20_le_log_log_deep hN
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht20
  have hE2t : (E 2 13015 : ℝ) ≤ t := by
    have ha : E 2 13015 ≤ E 5 13015 := E_mono_index (by norm_num) 13015
    have hb : E 5 13015 ≤ E 5 13998 := (E_strictMono 5 (by omega)).le
    exact le_trans (Nat.cast_le.mpr (le_trans ha hb)) (E5_13998_lt_log_log hN).le
  have hlog1L : Real.log (1 + Real.log N) ≤ t + 1 := by
    have hle : 1 + Real.log N ≤ 2 * Real.log N := by linarith only [hL1000]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    calc Real.log (1 + Real.log N) ≤ Real.log (2 * Real.log N) := Real.log_le_log h1Lpos hle
      _ = Real.log 2 + t := Real.log_mul (by norm_num) hLpos.ne'
      _ ≤ t + 1 := by linarith only [h2]
  have hsum : Real.log C + (B : ℝ) * Real.log (1 + Real.log N) + (M : ℝ) * t ≤ 2 * t ^ 2 := by
    have hBR : (B : ℝ) ≤ (10 : ℝ) ^ 6 := by exact_mod_cast hB
    have hMR : (M : ℝ) ≤ 35_000_000 := by exact_mod_cast hM
    have hBprod : (B : ℝ) * Real.log (1 + Real.log N) ≤ (10 : ℝ) ^ 6 * (t + 1) :=
      mul_le_mul hBR hlog1L (Real.log_nonneg (by linarith only [hL1000])) (by norm_num)
    have hC_t : Real.log C ≤ t := le_trans hlogC hE2t
    nlinarith only [hC_t, hBprod, hMR, ht20, ht_pos]
  rw [le_div_iff₀ (real_pow_pos hLpos M)]
  have hLHS : C * (1 + Real.log N) ^ B * Real.exp (-(2 * t ^ 2)) * (Real.log N) ^ M =
      Real.exp (Real.log C + (B : ℝ) * Real.log (1 + Real.log N) + (M : ℝ) * t - 2 * t ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hC,
      ← Real.log_pow, Real.exp_log (real_pow_pos h1Lpos B),
      ← Real.log_pow, Real.exp_log (real_pow_pos hLpos M)]
    ring
  rw [hLHS, Real.exp_le_one_iff]
  linarith only [hsum]

/-- Generalized `RoughSWHyp` at `δ = 1/10`, `x = N`, `w = wDeep N`, for any `0 ≤ b ≤ 10^8`. -/
theorem roughSWHyp_deep_gen {N A B : ℕ} {U b : ℝ} (hN : deepColumn.N₀ ≤ N)
    (hb0 : 0 ≤ b) (hb8 : b ≤ 10 ^ 8)
    (hU : (N : ℝ) ^ (1 / 10 : ℝ) ≤ U) (hA : U ≤ A) (hB : (B : ℝ) ≤ 2 * U + 1) :
    RoughSWHyp (1 / 10) b (N : ℝ) U (wDeep N) A B where
  hδ := by norm_num
  hδ1 := by norm_num
  hb := hb0
  hx := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 10) (le_trans deepN0_ge_ten hN)
  hU := hU
  hA := hA
  hB := hB
  hw4 := wDeep_ge_exp4 hN
  hw := by
    unfold wDeep
    apply Real.exp_le_exp.mpr
    have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
    have htpos : 0 < Real.log (Real.log N) := lt_of_lt_of_le (by norm_num) (ten_pow20_le_log_log_deep hN)
    exact div_le_div_of_nonneg_right (by linarith only [hLpos]) (pow_nonneg htpos.le 3)
  ht8 := le_trans (by norm_num) (ten_pow20_le_log_log_deep hN)
  ht2 := by
    have ht20 := ten_pow20_le_log_log_deep hN
    have hsq : ((10 : ℝ) ^ 20) ^ 2 ≤ (Real.log (Real.log N)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ht20 2
    have hnum : 4 * (37 * b + 19) / (1 / 10 : ℝ) ≤ ((10 : ℝ) ^ 20) ^ 2 := by
      linarith only [hb8]
    linarith only [hsq, hnum]
  ht3 := by
    have ht7 := ten_pow7_le_log_log_deep hN
    have hcb : ((10 : ℝ) ^ 7) ^ 3 ≤ (Real.log (Real.log N)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) ht7 3
    have hlog10 : Real.log 10 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hp : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 3
      linarith only [hp, show (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hnum : 4 * (100 * Real.log 10 + 25 * Real.log 2) / (1 / 10 : ℝ) ≤ ((10 : ℝ) ^ 7) ^ 3 := by
      linarith only [hlog10, hlog2]
    linarith only [hcb, hnum]

/-! ### `divK 7` moments and boundary bound -/

theorem sum_divK7_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (divK 7 m : ℝ) ^ 2 ≤ (M : ℝ) * (1 + Real.log M) ^ 48 := by
  calc ∑ m ∈ Finset.Icc 1 M, (divK 7 m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, (divK 49 m : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [sq]; exact_mod_cast divK_mul_le 7 7 m
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 48 := sum_divK_le 48 M

theorem sum_divK7_pow_four_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (divK 7 m : ℝ) ^ 4 ≤ (M : ℝ) * (1 + Real.log M) ^ 2400 := by
  calc ∑ m ∈ Finset.Icc 1 M, (divK 7 m : ℝ) ^ 4
      ≤ ∑ m ∈ Finset.Icc 1 M, (divK 2401 m : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h1 : divK 7 m * divK 7 m ≤ divK 49 m := divK_mul_le 7 7 m
        have h2 : divK 49 m * divK 49 m ≤ divK 2401 m := divK_mul_le 49 49 m
        have h3 : (divK 7 m) ^ 4 ≤ divK 2401 m := by
          calc (divK 7 m) ^ 4 = (divK 7 m * divK 7 m) * (divK 7 m * divK 7 m) := by ring
            _ ≤ divK 49 m * divK 49 m := Nat.mul_le_mul h1 h1
            _ ≤ divK 2401 m := h2
        exact_mod_cast h3
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 2400 := sum_divK_le 2400 M

open Classical in
/-- `divK 7`-weighted discrepancy bound over `S ⊆ Ico 1 N` with `D ≤ N` (for Case B HB boundaries). -/
theorem sum_disc_divK7_subset_le {N D : ℕ} {F M : ℝ}
    (hF : 0 ≤ F) (hM : 0 ≤ M) (hDN : D ≤ N)
    {lam w : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n ∧ n < N)
    (hw : ∀ n ∈ S, |w n| ≤ M * (divK 7 n : ℝ)) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ S, w n * apDiscTerm N d n| ≤
      F * M * (Real.sqrt (S.card : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 2400) *
          Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) +
        Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 48) *
          (1 + Real.log N) ^ 8) := by
  have h1 := abs_sum_disc_weighted_le (D := D) (w := w) hF hlam (fun n hn => (hS n hn).2)
  have hlogD : 1 + Real.log D ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · simp; exact Real.log_natCast_nonneg N
    · linarith only [Real.log_le_log (by exact_mod_cast hDpos) (by exact_mod_cast hDN : (D : ℝ) ≤ N)]
  have hpow8 : (1 + Real.log D) ^ 8 ≤ (1 + Real.log N) ^ 8 :=
    pow_le_pow_left₀ (by have := Real.log_natCast_nonneg D; linarith) hlogD 8
  have hSsub : S ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.le⟩
  have hpart1 : ∑ n ∈ S, (divK 7 n : ℝ) * tau (N - n) ^ 3 ≤
      Real.sqrt (S.card : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 2400) *
          Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) := by
    refine le_trans (sum_le_sqrt_card_mul_sqrt_sum_sq (S := S) (f := fun n => (divK 7 n : ℝ) * tau (N - n) ^ 3)) ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have hCS2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => (divK 7 n : ℝ) ^ 2) (fun n => tau (N - n) ^ 6)
    have hsq_eq : ∑ n ∈ S, ((divK 7 n : ℝ) * tau (N - n) ^ 3) ^ 2 =
        ∑ n ∈ S, (divK 7 n : ℝ) ^ 2 * tau (N - n) ^ 6 :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsq_eq]
    have hle_sqrt : ∑ n ∈ S, (divK 7 n : ℝ) ^ 2 * tau (N - n) ^ 6 ≤
        Real.sqrt (∑ n ∈ S, ((divK 7 n : ℝ) ^ 2) ^ 2) *
          Real.sqrt (∑ n ∈ S, (tau (N - n) ^ 6) ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h0 : ∑ n ∈ S, (divK 7 n : ℝ) ^ 2 * tau (N - n) ^ 6 ≤
          Real.sqrt ((∑ n ∈ S, (divK 7 n : ℝ) ^ 2 * tau (N - n) ^ 6) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      exact le_trans h0 (Real.sqrt_le_sqrt hCS2)
    refine le_trans hle_sqrt (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · calc ∑ n ∈ S, ((divK 7 n : ℝ) ^ 2) ^ 2
          = ∑ n ∈ S, (divK 7 n : ℝ) ^ 4 := Finset.sum_congr rfl fun n _ => by ring
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (divK 7 n : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by positivity
        _ ≤ (N : ℝ) * (1 + Real.log N) ^ 2400 := sum_divK7_pow_four_le N
    · have hinj : Set.InjOn (fun n => N - n) (S : Set ℕ) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' := (hS a ha).2; have hb' := (hS b hb).2; omega
      have hsub : S.image (fun n => N - n) ⊆ Finset.Icc 1 N := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have := (hS n hn).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ n ∈ S, (tau (N - n) ^ 6) ^ 2
          = ∑ n ∈ S, tau (N - n) ^ 12 := Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ m ∈ S.image (fun n => N - n), tau m ^ 12 :=
            (Finset.sum_image (f := fun m => tau m ^ 12) hinj).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 N, tau m ^ 12 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold tau; positivity
        _ ≤ (N : ℝ) * (1 + Real.log N) ^ 4095 := sum_tau_pow_twelve_le N
  have hpart2 : ∑ n ∈ S, (divK 7 n : ℝ) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 48) := by
    refine le_trans (sum_le_sqrt_card_mul_sqrt_sum_sq (S := S) (f := fun n => (divK 7 n : ℝ))) ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    calc ∑ n ∈ S, (divK 7 n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, (divK 7 n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => sq_nonneg _
      _ ≤ (N : ℝ) * (1 + Real.log N) ^ 48 := sum_divK7_sq_le N
  refine le_trans h1 ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hF
  calc ∑ n ∈ S, |w n| * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8)
      ≤ ∑ n ∈ S, (M * (divK 7 n : ℝ)) * (tau (N - n) ^ 3 + (1 + Real.log N) ^ 8) := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul (hw n hn)
          (add_le_add le_rfl hpow8) (by unfold tau; positivity) (mul_nonneg hM (Nat.cast_nonneg _))
    _ = M * ((∑ n ∈ S, (divK 7 n : ℝ) * tau (N - n) ^ 3) +
          (∑ n ∈ S, (divK 7 n : ℝ)) * (1 + Real.log N) ^ 8) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ M * (Real.sqrt (S.card : ℝ) *
          Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 2400) *
            Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) +
          Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 48) *
            (1 + Real.log N) ^ 8) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hpart1 (mul_le_mul_of_nonneg_right hpart2 (by have := Real.log_natCast_nonneg N; positivity)))
          hM

/-! ### Parameterized Type II bilinear box bound -/

private theorem log_const_divD_le_E2_13015 {F : ℝ}
    (hFpos : 0 < F) (hlogF : Real.log F ≤ (E 2 13008 : ℝ)) :
    Real.log (3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100)) ≤ (E 2 13015 : ℝ) := by
  have hlogD2 : Real.log (WP57.divD 2 (1 / 100)) ≤ (E 2 13000 : ℝ) := by
    refine log_divD_le_E2_13000 (by norm_num) (by norm_num) ?_ (by norm_num)
    have h100 : (100 : ℝ) ≤ (E 1 330 : ℝ) := by
      have : 100 ≤ E 1 330 := by
        rw [E_one]; exact le_trans (by norm_num : 100 ≤ 10 ^ 2) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h100
  have hdivD_pos : 0 < WP57.divD 2 (1 / 100) := divD_pos (by norm_num) (by norm_num)
  have hE2_add : (E 2 13008 : ℝ) + (E 2 13000 : ℝ) + 100 ≤ (E 2 13015 : ℝ) := by
    have h1 : E 2 13008 ≤ E 2 13014 := (E_strictMono 2 (by omega)).le
    have h2 : E 2 13000 ≤ E 2 13014 := (E_strictMono 2 (by omega)).le
    have h3 : 100 ≤ E 2 13014 := le_trans (by rw [E_one]; norm_num : 100 ≤ E 1 2)
      (le_trans (E_mono_index (by norm_num) 2) (E_strictMono 2 (by omega)).le)
    have h4 : 3 * E 2 13014 ≤ E 2 13015 := by
      have hk : 1 < 10 ^ 13014 := lt_of_lt_of_le (by norm_num : 1 < 10 ^ 1) (nat_pow_le_ten_pow (by omega))
      have hlt := E2_mul_pow_lt_E2_succ hk
      have h310 : 3 * E 2 13014 ≤ E 2 13014 * 10 ^ 1 := by omega
      exact le_trans h310 hlt.le
    have hnat : E 2 13008 + E 2 13000 + 100 ≤ E 2 13015 := by omega
    exact_mod_cast hnat
  set c17 : ℝ := (3 : ℝ) * 2 ^ 17
  have h217 : Real.log c17 ≤ 100 := by
    have hle : c17 ≤ Real.exp 100 := by
      have h1 : c17 ≤ 10 ^ 6 := by dsimp only [c17]; norm_num
      have h2 : (10 : ℝ) ^ 6 ≤ Real.exp 100 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        have h100 : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h100]
        have hp := pow_le_pow_left₀ (by norm_num) he 100
        have h220 : (10 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 20 := by norm_num
        have h20 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [h220, h20, hp]
      linarith only [h1, h2]
    exact (Real.log_le_iff_le_exp (by dsimp only [c17]; norm_num)).mpr hle
  have hrew : 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) = F * WP57.divD 2 (1 / 100) * c17 := by
    dsimp only [c17]; ring
  rw [hrew, Real.log_mul (by positivity) (by dsimp only [c17]; norm_num),
    Real.log_mul hFpos.ne' hdivD_pos.ne']
  exact le_trans (add_le_add (add_le_add hlogF hlogD2) h217) hE2_add

open Classical in
private theorem typeII_low_k_gen {N R_cut L_A L_B b_exp k : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hR1 : 1 ≤ R_cut) (hRN : (R_cut : ℝ) ≤ (N : ℝ))
    {sA sB : Finset ℕ} {a b : ℕ → ℝ}
    (hLprod : (L_A : ℝ) * (L_B : ℝ) ≤ 2 ^ 14 * (N : ℝ))
    (hL1B : ∑ v ∈ sB, |b v| ≤ (L_B : ℝ) * (1 + Real.log N) ^ 10)
    (hLow : ∀ r ∈ Finset.Icc 2 R_cut, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
      ‖charSum sA a k ψ‖ ≤
        (Nat.totient r : ℝ) * tau k * (L_A : ℝ) * (1 + Real.log N) ^ 20 *
          (Real.log N) ^ (-(b_exp : ℝ))) :
    ∑ r ∈ Finset.Icc 2 R_cut, (tau r ^ 2 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
    tau k * (2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * (1 + Real.log N) ^ 33 *
      (Real.log N) ^ (-(b_exp : ℝ)) := by
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  clear hN
  set L1 : ℝ := 1 + Real.log N with hL1_def
  set Lnegb : ℝ := (Real.log N) ^ (-(b_exp : ℝ)) with hLnegb_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  have hLnegb_nn : 0 ≤ Lnegb := Real.rpow_nonneg hLpos.le _
  have hB_norm : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), ‖charSum sB b k ψ‖ ≤ (L_B : ℝ) * L1 ^ 10 := fun r ψ => by
    unfold charSum
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun v _ => ?_) hL1B)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |if v.Coprime k then b v else 0| * ‖ψ v‖
        ≤ |b v| * 1 := mul_le_mul (by split_ifs <;> simp) (DirichletCharacter.norm_le_one ψ _)
          (norm_nonneg _) (abs_nonneg _)
      _ = |b v| := mul_one _
  have hr_bound : ∀ r ∈ Finset.Icc 2 R_cut,
      (tau r ^ 2 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
      tau r ^ 2 * (R_cut : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb) := by
    intro r hr
    have hrpos : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hφpos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.2 hrpos
    have hφle : (Nat.totient r : ℝ) ≤ (R_cut : ℝ) :=
      by exact_mod_cast le_trans (Nat.totient_le r) (Finset.mem_Icc.mp hr).2
    have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) ≤
        (Nat.totient r : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ r)) (·.IsPrimitive)
      have h2 : (Finset.univ : Finset (DirichletCharacter ℂ r)).card = Nat.totient r := by
        have : NeZero r := ⟨hrpos.ne'⟩
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
      exact_mod_cast h1.trans_eq h2
    have hsum_ψ : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
        (Nat.totient r : ℝ) * ((Nat.totient r : ℝ) *
          (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb)) := by
      calc ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
          ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ((Nat.totient r : ℝ) * tau k * (L_A : ℝ) * L1 ^ 20 * Lnegb) * ((L_B : ℝ) * L1 ^ 10) := by
            refine Finset.sum_le_sum fun ψ hψ => mul_le_mul
              (hLow r hr ψ (Finset.mem_filter.mp hψ).2) (hB_norm r ψ)
              (norm_nonneg _) (by unfold tau; positivity)
        _ = (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) *
              ((Nat.totient r : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
        _ ≤ (Nat.totient r : ℝ) * ((Nat.totient r : ℝ) *
              (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb)) :=
            mul_le_mul_of_nonneg_right hcard (by unfold tau; positivity)
    calc (tau r ^ 2 / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
        ≤ (tau r ^ 2 / (Nat.totient r : ℝ)) *
            ((Nat.totient r : ℝ) * ((Nat.totient r : ℝ) *
              (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb))) :=
          mul_le_mul_of_nonneg_left hsum_ψ (div_nonneg (sq_nonneg _) hφpos.le)
      _ = tau r ^ 2 * (Nat.totient r : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb) := by
          field_simp
      _ ≤ tau r ^ 2 * (R_cut : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφle (sq_nonneg _))
            (by unfold tau; positivity)
  have hτ2_R : ∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2 ≤ (R_cut : ℝ) * L1 ^ 3 := by
    have hsub : Finset.Icc 2 R_cut ⊆ Finset.Icc 1 R_cut := fun r hr =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
    have hlogR : 1 + Real.log R_cut ≤ L1 := by
      rw [hL1_def]; linarith only [Real.log_le_log (by exact_mod_cast hR1 : (0 : ℝ) < R_cut) hRN]
    calc ∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2
        ≤ ∑ r ∈ Finset.Icc 1 R_cut, tau r ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ ∑ r ∈ Finset.Icc 1 R_cut, (divK 4 r : ℝ) :=
          Finset.sum_le_sum fun r _ => tau_pow_le_divK (by decide : 1 ≤ 2) r
      _ ≤ (R_cut : ℝ) * (1 + Real.log R_cut) ^ 3 := sum_divK_le 3 R_cut
      _ ≤ (R_cut : ℝ) * L1 ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R_cut; linarith) hlogR 3)
            (Nat.cast_nonneg _)
  calc ∑ r ∈ Finset.Icc 2 R_cut, (tau r ^ 2 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
      ≤ ∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2 * (R_cut : ℝ) *
          (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lnegb) := Finset.sum_le_sum hr_bound
    _ = (∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2) * (R_cut : ℝ) *
          (tau k * ((L_A : ℝ) * (L_B : ℝ)) * L1 ^ 30 * Lnegb) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ((R_cut : ℝ) * L1 ^ 3) * (R_cut : ℝ) *
          (tau k * (2 ^ 14 * (N : ℝ)) * L1 ^ 30 * Lnegb) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hτ2_R (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLprod (by unfold tau; positivity)) (pow_nonneg hL1_nn 30)) hLnegb_nn)
          (by unfold tau; positivity) (by positivity)
    _ = tau k * (2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lnegb := by ring

open Classical in
private theorem typeII_high_k_gen {N D R_cut M_A L_A M_B L_B k : ℕ} {Lhi : ℝ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hR1 : 1 ≤ R_cut) (hR_le_D : R_cut ≤ D)
    (hLhi_pos : 0 < Lhi) (hRpow : Lhi / 2 ≤ (R_cut : ℝ) ^ (1 - (1 / 100 : ℝ)))
    {sA sB : Finset ℕ} {a b : ℕ → ℝ}
    (hsA : sA ⊆ Finset.Ico M_A (M_A + L_A)) (hsB : sB ⊆ Finset.Ico M_B (M_B + L_B))
    (hLA_ub : (L_A : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLB_ub : (L_B : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLprod : (L_A : ℝ) * (L_B : ℝ) ≤ 2 ^ 14 * (N : ℝ))
    (hL2A : ∑ u ∈ sA, (a u) ^ 2 ≤ (L_A : ℝ) * (1 + Real.log N) ^ 40)
    (hL2B : ∑ v ∈ sB, (b v) ^ 2 ≤ (L_B : ℝ) * (1 + Real.log N) ^ 40) :
    ∑ r ∈ Finset.Ioc R_cut D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
    2 * WP57.divD 2 (1 / 100) * (1 + Real.log N) ^ 41 *
      (2 ^ 16 * (N : ℝ) / Lhi + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 10) (le_trans deepN0_ge_ten hN)
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  clear hN
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  have hD_le_rpow : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
  have hD_le_N : (D : ℝ) ≤ (N : ℝ) := by
    calc (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := hD_le_rpow
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlog2D : ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 2 * L1 := by
    have hDpos : 0 < D := lt_of_lt_of_le hR1 hR_le_D
    have h2 : (2 : ℝ) ^ (Nat.log 2 D) ≤ (D : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hDpos.ne'
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hnd : (Nat.log 2 D : ℝ) * Real.log 2 ≤ Real.log N := by
      have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 D) ≤ Real.log N :=
        Real.log_le_log (by positivity) (le_trans h2 hD_le_N)
      rwa [Real.log_pow] at h3
    rw [hL1_def]; push_cast; nlinarith only [hlog2, hnd, hLpos]
  have hprod_sq : Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) ≤ 2 ^ 7 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    calc Real.sqrt ((L_A : ℝ) * (L_B : ℝ))
        ≤ Real.sqrt ((2 ^ 7) ^ 2 * (N : ℝ)) := by apply Real.sqrt_le_sqrt; linarith only [hLprod]
      _ = 2 ^ 7 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqAB : Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2) ≤
      2 ^ 7 * Real.sqrt (N : ℝ) * L1 ^ 40 := by
    have hA : Real.sqrt (∑ u ∈ sA, (a u) ^ 2) ≤ Real.sqrt (L_A : ℝ) * L1 ^ 20 := by
      calc Real.sqrt (∑ u ∈ sA, (a u) ^ 2)
          ≤ Real.sqrt ((L_A : ℝ) * (L1 ^ 20) ^ 2) := by
            apply Real.sqrt_le_sqrt; linarith only [hL2A, show (L_A : ℝ) * (L1 ^ 20) ^ 2 = (L_A : ℝ) * L1 ^ 40 by ring]
        _ = Real.sqrt (L_A : ℝ) * L1 ^ 20 := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (pow_nonneg hL1_nn 20)]
    have hB : Real.sqrt (∑ v ∈ sB, (b v) ^ 2) ≤ Real.sqrt (L_B : ℝ) * L1 ^ 20 := by
      calc Real.sqrt (∑ v ∈ sB, (b v) ^ 2)
          ≤ Real.sqrt ((L_B : ℝ) * (L1 ^ 20) ^ 2) := by
            apply Real.sqrt_le_sqrt; linarith only [hL2B, show (L_B : ℝ) * (L1 ^ 20) ^ 2 = (L_B : ℝ) * L1 ^ 40 by ring]
        _ = Real.sqrt (L_B : ℝ) * L1 ^ 20 := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (pow_nonneg hL1_nn 20)]
    calc Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2)
        ≤ (Real.sqrt (L_A : ℝ) * L1 ^ 20) * (Real.sqrt (L_B : ℝ) * L1 ^ 20) :=
          mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ)) * L1 ^ 40 := by ring
      _ ≤ (2 ^ 7 * Real.sqrt (N : ℝ)) * L1 ^ 40 := mul_le_mul_of_nonneg_right hprod_sq (pow_nonneg hL1_nn 40)
  have hdivD_nn : 0 ≤ WP57.divD 2 (1 / 100) := (divD_pos (by norm_num) (by norm_num)).le
  have hls := highConductors_ls_bound (R_cut := R_cut) (D := D) (k := k)
    hR1 hR_le_D hsA hsB a b (e_tau := 1 / 100) (by norm_num) (by norm_num)
  set Br : ℝ := 2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - (1 / 100 : ℝ)) +
    4 * (D : ℝ) ^ (1 / 100 : ℝ) * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) +
    8 * (D : ℝ) ^ (1 + (1 / 100 : ℝ)) with hBr_def
  have hBr_nn : 0 ≤ Br := by rw [hBr_def]; positivity
  have hBr_mul : Br * (2 ^ 7 * Real.sqrt (N : ℝ)) ≤
      2 ^ 16 * (N : ℝ) / Lhi + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ) := by
    have hT1 : 2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - (1 / 100 : ℝ)) *
          (2 ^ 7 * Real.sqrt (N : ℝ)) ≤ 2 ^ 16 * (N : ℝ) / Lhi := by
      have h1 : 2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) ≤ 2 ^ 8 * Real.sqrt (N : ℝ) := by linarith only [hprod_sq]
      have h2 := div_le_div₀ (by positivity) h1 (div_pos hLhi_pos (by norm_num)) hRpow
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 ^ 7 * Real.sqrt (N : ℝ) by positivity)
      have h4 : 2 ^ 8 * Real.sqrt (N : ℝ) / (Lhi / 2) * (2 ^ 7 * Real.sqrt (N : ℝ)) = 2 ^ 16 * (N : ℝ) / Lhi := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        have hne : Lhi ≠ 0 := hLhi_pos.ne'
        field_simp; nlinarith only [hsq]
      linarith only [h3, h4]
    have hDe : (D : ℝ) ^ (1 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_N (by norm_num)
    have hsq_aux : ∀ L : ℕ, (L : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ) →
        Real.sqrt (L : ℝ) ≤ 2 ^ 3 * (N : ℝ) ^ (345 / 1000 : ℝ) := fun L hL => by
      calc Real.sqrt (L : ℝ) ≤ Real.sqrt (2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ)) := Real.sqrt_le_sqrt hL
        _ = 2 ^ 3 * (N : ℝ) ^ (345 / 1000 : ℝ) := by
            rw [Real.sqrt_mul (by positivity),
              show Real.sqrt ((2 : ℝ) ^ 6) = 2 ^ 3 by
                rw [show (2 : ℝ) ^ 6 = ((2 : ℝ) ^ 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
    have hsqA := hsq_aux L_A hLA_ub
    have hsqB := hsq_aux L_B hLB_ub
    have hD1e : (D : ℝ) ^ (1 + (1 / 100 : ℝ)) ≤ (N : ℝ) ^ (33 / 100 : ℝ) := by
      calc (D : ℝ) ^ (1 + (1 / 100 : ℝ))
          ≤ ((N : ℝ) ^ (32 / 100 : ℝ)) ^ (1 + (1 / 100 : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_rpow (by norm_num)
        _ = (N : ℝ) ^ (3232 / 10000 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (N : ℝ) ^ (33 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hp1 : (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (345 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hp2 : (N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hsum1 : 4 * (D : ℝ) ^ (1 / 100 : ℝ) * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) *
          (2 ^ 7 * Real.sqrt (N : ℝ)) ≤ 2 ^ 13 * (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow (N : ℝ)]
      calc 4 * (D : ℝ) ^ (1 / 100 : ℝ) * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ))
          ≤ 4 * (N : ℝ) ^ (1 / 100 : ℝ) * (2 ^ 4 * (N : ℝ) ^ (345 / 1000 : ℝ)) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hDe (by norm_num))
              (by linarith only [hsqA, hsqB]) (by positivity) (by positivity)) (by positivity)
        _ = 2 ^ 13 * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (345 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 2 ^ 13 * (N : ℝ) ^ (86 / 100 : ℝ) := mul_le_mul_of_nonneg_left hp1 (by norm_num)
    have hsum2 : 8 * (D : ℝ) ^ (1 + (1 / 100 : ℝ)) * (2 ^ 7 * Real.sqrt (N : ℝ)) ≤ 2 ^ 10 * (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow (N : ℝ)]
      calc 8 * (D : ℝ) ^ (1 + (1 / 100 : ℝ)) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ))
          ≤ 8 * (N : ℝ) ^ (33 / 100 : ℝ) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1e (by norm_num)) (by positivity)
        _ = 2 ^ 10 * ((N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 2 ^ 10 * (N : ℝ) ^ (86 / 100 : ℝ) := mul_le_mul_of_nonneg_left hp2 (by norm_num)
    have hN86 : 0 ≤ (N : ℝ) ^ (86 / 100 : ℝ) := by positivity
    rw [hBr_def]; linarith only [hT1, hsum1, hsum2, hN86]
  calc ∑ r ∈ Finset.Ioc R_cut D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
      ≤ ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 (1 / 100) * Br *
          (Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2)) := by
        linarith only [hls, show ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 (1 / 100) * Br *
          Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2) =
          ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 (1 / 100) * Br *
          (Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2)) by ring]
    _ ≤ (2 * L1) * WP57.divD 2 (1 / 100) * (Br * (2 ^ 7 * Real.sqrt (N : ℝ) * L1 ^ 40)) := by
        have hm1 := mul_le_mul_of_nonneg_right hlog2D hdivD_nn
        have hm2 := mul_le_mul hm1 (mul_le_mul_of_nonneg_left hsqAB hBr_nn) (by positivity) (by positivity)
        linarith only [hm2]
    _ = 2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (Br * (2 ^ 7 * Real.sqrt (N : ℝ))) := by ring
    _ ≤ 2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / Lhi + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hBr_mul (by positivity)

private theorem typeII_terms_dom_gen {N out_exp : ℕ} {F : ℝ}
    (hN : deepColumn.N₀ ≤ N) (hFpos : 0 < F) (hlogF : Real.log F ≤ (E 2 13008 : ℝ))
    (hout_le : out_exp ≤ 35_000_000) :
    F * 2 ^ 14 * (N : ℝ) * (1 + Real.log N) ^ 49 / (Real.log N) ^ ((out_exp + 100 : ℕ) : ℝ) +
    F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * (1 + Real.log N) ^ 49 / (Real.log N) ^ ((out_exp + 100 : ℕ) : ℝ) +
    F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * (1 + Real.log N) ^ 49 ≤
      (N : ℝ) / (Real.log N) ^ (out_exp : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  set Lhi : ℝ := (Real.log N) ^ ((out_exp + 100 : ℕ) : ℝ) with hLhi_def
  set Lout : ℝ := (Real.log N) ^ (out_exp : ℝ) with hLout_def
  have hLhi_pos : 0 < Lhi := Real.rpow_pos_of_pos hLpos _
  have hLout_pos : 0 < Lout := Real.rpow_pos_of_pos hLpos _
  have hC_log := log_const_divD_le_E2_13015 hFpos hlogF
  have hd1 : 1 ≤ WP57.divD 2 (1 / 100) := by
    have := WP57.tau_rpow_le (c := 2) (e := 1 / 100) (by norm_num) (by norm_num) (by decide : 1 ≠ 0)
    simp only [tau, Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at this
    exact this
  have hDom100 : 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) * L1 ^ 49 ≤ (Real.log N) ^ (100 : ℕ) := by
    rw [hL1_def]
    exact deep_log_dominates hN (by positivity) hC_log (by omega) (by norm_num)
  have hLhi_eq : Lhi = (Real.log N) ^ (100 : ℕ) * Lout := by
    rw [hLhi_def, hLout_def, ← Real.rpow_natCast, ← Real.rpow_add hLpos]
    congr 1; push_cast; ring
  have hBnd1 : F * 2 ^ 14 * (N : ℝ) * L1 ^ 49 / Lhi ≤ (N : ℝ) / (3 * Lout) := by
    rw [div_le_div_iff₀ hLhi_pos (by positivity), hLhi_eq]
    have hle : 3 * F * 2 ^ 14 * L1 ^ 49 ≤ 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) * L1 ^ 49 := by
      have : 3 * F * 2 ^ 14 ≤ 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) := by nlinarith only [hd1, hFpos]
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hL1_nn 49)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans hle hDom100) hNpos.le) hLout_pos.le
    linarith only [hm]
  have hBnd2 : F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * L1 ^ 49 / Lhi ≤ (N : ℝ) / (3 * Lout) := by
    rw [div_le_div_iff₀ hLhi_pos (by positivity), hLhi_eq]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDom100 hNpos.le) hLout_pos.le
    linarith only [hm]
  have hBnd49 : out_exp + 49 ≤ 10 ^ 8 := by clear hN; omega
  have hDom3 : 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) * L1 ^ (out_exp + 49) ≤ (N : ℝ) ^ (14 / 100 : ℝ) := by
    rw [hL1_def]
    refine deep_rpow_dominates hN (by positivity) hC_log hBnd49 ?_
    have h10 : (10 : ℝ) ≤ (E 1 330 : ℝ) := by
      have : 10 ≤ E 1 330 := by
        rw [E_one]; exact le_trans (by norm_num : 10 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) h10
    linarith only [this]
  have hBnd3 : F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * L1 ^ 49 ≤ (N : ℝ) / (3 * Lout) := by
    rw [le_div_iff₀ (by positivity)]
    have hLout_le : Lout ≤ L1 ^ out_exp := by
      rw [hLout_def, Real.rpow_natCast, hL1_def]
      exact pow_le_pow_left₀ hLpos.le (by linarith) out_exp
    have hN14 : (N : ℝ) ^ (14 / 100 : ℝ) * (N : ℝ) ^ (86 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h1 : L1 ^ 49 * Lout ≤ L1 ^ (out_exp + 49) := by
      rw [add_comm, pow_add]
      exact mul_le_mul_of_nonneg_left hLout_le (pow_nonneg hL1_nn 49)
    have h2 : F * 2 ^ 16 * WP57.divD 2 (1 / 100) * 3 ≤ 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) := by
      have : 0 ≤ F * WP57.divD 2 (1 / 100) := by positivity
      linarith only [this]
    have h3 := mul_le_mul h2 h1 (mul_nonneg (pow_nonneg hL1_nn 49) hLout_pos.le) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (N : ℝ) ^ (86 / 100 : ℝ) by positivity)
    have h5 := mul_le_mul_of_nonneg_right hDom3 (show 0 ≤ (N : ℝ) ^ (86 / 100 : ℝ) by positivity)
    linarith only [h4, h5, hN14, show F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) *
      L1 ^ 49 * (3 * Lout) = F * 2 ^ 16 * WP57.divD 2 (1 / 100) * 3 * (L1 ^ 49 * Lout) * (N : ℝ) ^ (86 / 100 : ℝ) by ring]
  have hthird : (N : ℝ) / (3 * Lout) + (N : ℝ) / (3 * Lout) + (N : ℝ) / (3 * Lout) = (N : ℝ) / Lout := by ring
  linarith only [hBnd1, hBnd2, hBnd3, hthird]

open Classical in
/-- Parameterized Type II bilinear box bound: splits conductors at `R_cut = ⌊L^R_exp⌋₊`,
using `hLow` (exponent `b_exp`) for `2 ≤ r ≤ R_cut` and `highConductors_ls_bound` for `r > R_cut`. -/
theorem typeII_bilinear_box_bound_gen {N D M_A L_A M_B L_B R_exp b_exp out_exp : ℕ} {F : ℝ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hFpos : 0 < F) (hlogF : Real.log F ≤ (E 2 13008 : ℝ))
    (hR1 : 1 ≤ R_exp) (hR_le : R_exp ≤ 35_000_000) (hout_le : out_exp ≤ 35_000_000)
    (hhi_margin : 100 * (out_exp + 100) ≤ 99 * R_exp)
    (hlo_margin : 2 * R_exp + out_exp + 100 ≤ b_exp)
    {lam a b : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    {sA sB : Finset ℕ}
    (hsA : sA ⊆ Finset.Ico M_A (M_A + L_A)) (hsB : sB ⊆ Finset.Ico M_B (M_B + L_B))
    (hLA_ub : (L_A : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLB_ub : (L_B : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLprod : (L_A : ℝ) * (L_B : ℝ) ≤ 2 ^ 14 * (N : ℝ))
    (hL2A : ∑ u ∈ sA, (a u) ^ 2 ≤ (L_A : ℝ) * (1 + Real.log N) ^ 40)
    (hL2B : ∑ v ∈ sB, (b v) ^ 2 ≤ (L_B : ℝ) * (1 + Real.log N) ^ 40)
    (hL1B : ∑ v ∈ sB, |b v| ≤ (L_B : ℝ) * (1 + Real.log N) ^ 10)
    (hLow : ∀ k ∈ Finset.Icc 1 D, ∀ r ∈ Finset.Icc 2 ⌊(Real.log N) ^ (R_exp : ℝ)⌋₊,
      ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
        ‖charSum sA a k ψ‖ ≤
          (Nat.totient r : ℝ) * tau k * (L_A : ℝ) * (1 + Real.log N) ^ 20 *
            (Real.log N) ^ (-(b_exp : ℝ))) :
    |bilinearError N D lam sA sB a b| ≤ (N : ℝ) / (Real.log N) ^ (out_exp : ℝ) := by
  have hFnn : 0 ≤ F := hFpos.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 10) (le_trans deepN0_ge_ten hN)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hD_le_rpow : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
  have hD_le_N : (D : ℝ) ≤ (N : ℝ) := by
    calc (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := hD_le_rpow
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlogD : 1 + Real.log D ≤ L1 := by
    rw [hL1_def]
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · simp; exact Real.log_natCast_nonneg N
    · linarith only [Real.log_le_log (by exact_mod_cast hDpos) hD_le_N]
  have hlogD_nn : 0 ≤ 1 + Real.log D := by have := Real.log_natCast_nonneg D; linarith
  set LR : ℝ := (Real.log N) ^ (R_exp : ℝ) with hLR_def
  set Lhi : ℝ := (Real.log N) ^ ((out_exp + 100 : ℕ) : ℝ) with hLhi_def
  set Lb : ℝ := (Real.log N) ^ (b_exp : ℝ) with hLb_def
  set Lnegb : ℝ := (Real.log N) ^ (-(b_exp : ℝ)) with hLnegb_def
  have hLR_pos : 0 < LR := Real.rpow_pos_of_pos hLpos _
  have hLhi_pos : 0 < Lhi := Real.rpow_pos_of_pos hLpos _
  have hLb_pos : 0 < Lb := Real.rpow_pos_of_pos hLpos _
  have hLnegb_pos : 0 < Lnegb := Real.rpow_pos_of_pos hLpos _
  set R_cut := ⌊LR⌋₊
  have hLR_ge2 : (2 : ℝ) ≤ LR := by
    calc (2 : ℝ) ≤ (Real.log N) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hL1000]
      _ ≤ LR := Real.rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hR1)
  have hR_ge_half : LR / 2 ≤ (R_cut : ℝ) := by
    have hlt := Nat.lt_floor_add_one LR; linarith only [hlt, hLR_ge2]
  have hRcut1 : 1 ≤ R_cut := by
    have h1 : (1 : ℝ) ≤ (R_cut : ℝ) := by linarith only [hR_ge_half, hLR_ge2]
    exact_mod_cast h1
  have hR_le_108 : R_exp ≤ 10 ^ 8 := by clear hN; omega
  have hR_le_D : R_cut ≤ D := by
    have hdom : (1 : ℝ) * (1 + Real.log N) ^ R_exp ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by
      refine deep_rpow_dominates hN one_pos (by rw [Real.log_one]; exact Nat.cast_nonneg _)
        hR_le_108 ?_
      have h4 : (4 : ℝ) ≤ (E 1 330 : ℝ) := by
        have : 4 ≤ E 1 330 := by
          rw [E_one]; exact le_trans (by norm_num : 4 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by omega))
        exact_mod_cast this
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
      linarith only [this]
    have hpow : LR ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by
      have hcast : LR = (Real.log N) ^ R_exp := by rw [hLR_def, Real.rpow_natCast]
      have h1 : (Real.log N) ^ R_exp ≤ (1 + Real.log N) ^ R_exp := pow_le_pow_left₀ hLpos.le (by linarith) R_exp
      rw [hcast]; linarith only [h1, hdom]
    rw [hD]; exact Nat.floor_mono hpow
  have hR_le_N : (R_cut : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast hR_le_D) hD_le_N
  have hR_ub : (R_cut : ℝ) ≤ LR := Nat.floor_le hLR_pos.le
  have hRpow : Lhi / 2 ≤ (R_cut : ℝ) ^ (1 - (1 / 100 : ℝ)) := by
    have h2le : (2 : ℝ) ^ (99 / 100 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h1 : (LR / 2) ^ (99 / 100 : ℝ) ≤ (R_cut : ℝ) ^ (99 / 100 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg hLR_pos.le (by norm_num)) hR_ge_half (by norm_num)
    have h2 : (LR / 2) ^ (99 / 100 : ℝ) = (Real.log N) ^ ((R_exp : ℝ) * (99 / 100)) / (2 : ℝ) ^ (99 / 100 : ℝ) := by
      rw [Real.div_rpow hLR_pos.le (by norm_num), hLR_def, ← Real.rpow_mul hLpos.le]
    have hexp : ((out_exp + 100 : ℕ) : ℝ) ≤ (R_exp : ℝ) * (99 / 100) := by
      have hnat : (100 * (out_exp + 100) : ℝ) ≤ (99 * R_exp : ℝ) := by exact_mod_cast hhi_margin
      push_cast at hnat ⊢
      linarith only [hnat]
    have h3 : Lhi ≤ (Real.log N) ^ ((R_exp : ℝ) * (99 / 100)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hexp
    have h4 : Lhi / 2 ≤ (Real.log N) ^ ((R_exp : ℝ) * (99 / 100)) / (2 : ℝ) ^ (99 / 100 : ℝ) :=
      div_le_div₀ (by positivity) h3 (Real.rpow_pos_of_pos (by norm_num) _) h2le
    rw [show (1 - (1 / 100 : ℝ)) = 99 / 100 by norm_num]; linarith only [h1, h2, h4]
  have hcond := bilinearError_le_conductor_sum (N := N) (D := D) hFnn hlam sA sB a b
  have hsum_k_low : ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) * tau k ≤ L1 ^ 16 := by
    have heq : ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) * tau k =
        ∑ k ∈ Finset.Icc 1 D, tau k ^ 3 / (Nat.totient k : ℝ) := Finset.sum_congr rfl fun k _ => by ring
    rw [heq]; exact le_trans (sum_tau_cube_div_totient_log_le D) (pow_le_pow_left₀ hlogD_nn hlogD 16)
  have hsum_k_high : ∑ k ∈ Finset.Icc 1 D, tau k ^ 2 / (Nat.totient k : ℝ) ≤ L1 ^ 8 :=
    le_trans (sum_tau_sq_div_totient_log_le D) (pow_le_pow_left₀ hlogD_nn hlogD 8)
  have hR2_L : (R_cut : ℝ) ^ 2 * Lnegb ≤ 1 / Lhi := by
    have hsq : (R_cut : ℝ) ^ 2 ≤ (Real.log N) ^ ((2 * R_exp : ℕ) : ℝ) := by
      have h1 : (R_cut : ℝ) ^ 2 ≤ LR ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_ub 2
      have h2 : LR ^ 2 = (Real.log N) ^ ((2 * R_exp : ℕ) : ℝ) := by
        rw [hLR_def, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      rwa [h2] at h1
    have hle_b : (Real.log N) ^ ((2 * R_exp : ℕ) : ℝ) * Lhi ≤ Lb := by
      rw [hLhi_def, hLb_def, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hlo_margin)
    rw [hLnegb_def, Real.rpow_neg hLpos.le, ← hLb_def, ← one_div, mul_one_div,
      div_le_div_iff₀ hLb_pos hLhi_pos, one_mul]
    calc (R_cut : ℝ) ^ 2 * Lhi ≤ (Real.log N) ^ ((2 * R_exp : ℕ) : ℝ) * Lhi :=
          mul_le_mul_of_nonneg_right hsq hLhi_pos.le
      _ ≤ Lb := hle_b
  have hdivD_nn : 0 ≤ WP57.divD 2 (1 / 100) := (divD_pos (by norm_num) (by norm_num)).le
  have hunion : Finset.Icc 2 D = Finset.Icc 2 R_cut ∪ Finset.Ioc R_cut D := by
    clear hN; ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 2 R_cut) (Finset.Ioc R_cut D) := by
    clear hN; rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsplit : ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) *
        ∑ r ∈ Finset.Icc 2 D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
      L1 ^ 16 * ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lnegb) +
      L1 ^ 8 * (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / Lhi + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ))) := by
    calc ∑ k ∈ Finset.Icc 1 D, _
        ≤ ∑ k ∈ Finset.Icc 1 D, (((tau k ^ 2 / (Nat.totient k : ℝ)) * tau k) *
            ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lnegb) +
          (tau k ^ 2 / (Nat.totient k : ℝ)) *
            (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / Lhi + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [hunion, Finset.sum_union hdisj, mul_add]
          have hlo := typeII_low_k_gen hN hRcut1 hR_le_N hLprod hL1B (hLow k hk)
          have hhi := typeII_high_k_gen (k := k) hN hD hRcut1 hR_le_D hLhi_pos hRpow
            hsA hsB hLA_ub hLB_ub hLprod hL2A hL2B
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hhi (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
          have hm := mul_le_mul_of_nonneg_left hlo (div_nonneg (sq_nonneg (tau k)) (Nat.cast_nonneg (Nat.totient k)))
          linarith only [hm]
      _ = (∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) * tau k) *
            ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lnegb) +
          (∑ k ∈ Finset.Icc 1 D, tau k ^ 2 / (Nat.totient k : ℝ)) *
            (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / Lhi + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsum_k_low (by positivity))
          (mul_le_mul_of_nonneg_right hsum_k_high (by positivity))
  have hlow_fin : L1 ^ 16 * ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lnegb) ≤
      2 ^ 14 * (N : ℝ) * L1 ^ 49 / Lhi := by
    have hm := mul_le_mul_of_nonneg_left hR2_L (show 0 ≤ 2 ^ 14 * (N : ℝ) * L1 ^ 49 by positivity)
    linarith only [hm, show 2 ^ 14 * (N : ℝ) * L1 ^ 49 * ((R_cut : ℝ) ^ 2 * Lnegb) =
      L1 ^ 16 * ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lnegb) by ring,
      show 2 ^ 14 * (N : ℝ) * L1 ^ 49 * (1 / Lhi) = 2 ^ 14 * (N : ℝ) * L1 ^ 49 / Lhi by ring]
  have htotal : |bilinearError N D lam sA sB a b| ≤
      F * 2 ^ 14 * (N : ℝ) * L1 ^ 49 / Lhi +
      F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * L1 ^ 49 / Lhi +
      F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * L1 ^ 49 := by
    have hfin := mul_le_mul_of_nonneg_left (le_trans hsplit (add_le_add hlow_fin le_rfl)) hFnn
    have hle := le_trans hcond hfin
    linarith only [hle, show F * (2 ^ 14 * (N : ℝ) * L1 ^ 49 / Lhi +
      L1 ^ 8 * (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / Lhi + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)))) =
      F * 2 ^ 14 * (N : ℝ) * L1 ^ 49 / Lhi +
      F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * L1 ^ 49 / Lhi +
      F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * L1 ^ 49 by ring]
  exact le_trans htotal (typeII_terms_dom_gen hN hFpos hlogF hout_le)

end GoldbachBelowTwo.Distribution.TransferPP
