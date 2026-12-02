import GoldbachBelowTwo.Upper170.RestUpperKernel
import GoldbachBelowTwo.Upper170.RestUpper.Bridge
import GoldbachBelowTwo.Upper170.RestUpper.ValidA
import GoldbachBelowTwo.Upper170.RestUpper.ValidB
import GoldbachBelowTwo.External.Pos170Premises

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 512

open Real Finset

namespace GoldbachBelowTwo.Upper170.RestUpper

open Pos170 SignedWeight RestUpperKernel
open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.Elementary

private theorem mem_primesNT {N p : ℕ} (h : p ∈ primesNT N) : p.Prime ∧ p < N := by
  unfold primesNT at h
  simp only [Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.2.1, h.1⟩

private theorem posPats_valid : ∀ e ∈ posPats,
    e.b.Pairwise (· ≤ ·) ∧ 3 ≤ e.b.length ∧ sumBs e.b < bandDen ∧ bandDen < sumBe e.b := by
  have hall : posPats.all (fun e => isValidPatK e.b) = true := by
    simp only [posPats, List.all_append, chunk01_valid, chunk02_valid, chunk03_valid,
      chunk04_valid, chunk05_valid, chunk06_valid, chunk07_valid, chunk08_valid, chunk09_valid,
      chunk10_valid, chunk11_valid, chunk12_valid, chunk13_valid, chunk14_valid, chunk15_valid,
      chunk16_valid, chunk17_valid, chunk18_valid, chunk19_valid, chunk20_valid, Bool.and_self]
  intro e he
  exact isValidPatK_spec e.b (List.all_eq_true.mp hall e he)

private theorem posPats_length : posPats.length = 15629 := by
  simp only [posPats, List.length_append, chunk01_len, chunk02_len, chunk03_len, chunk04_len,
    chunk05_len, chunk06_len, chunk07_len, chunk08_len, chunk09_len, chunk10_len, chunk11_len,
    chunk12_len, chunk13_len, chunk14_len, chunk15_len, chunk16_len, chunk17_len, chunk18_len,
    chunk19_len, chunk20_len]

/-- **Completeness of `Pos170.posPats` (pigeonhole over `genAll`)**:
every sorted valid angular pattern over `0..24` with length `≥ 3`, `sumBs < bandDen < sumBe`,
and not listed in `posPats.map PosPat.b` has nonpositive `patternUnits`. -/
theorem patternUnits_le_zero_of_not_mem_posPats (l : List ℕ)
    (hpw : l.Pairwise (· ≤ ·)) (hlt : ∀ x ∈ l, x < 25)
    (hlen : 3 ≤ l.length) (hs : sumBs l < bandDen) (he : bandDen < sumBe l)
    (hnot : l ∉ posPats.map PosPat.b) :
    SignedWeight.patternUnits l ≤ 0 := by
  set S : Finset (List ℕ) := (genAll.filter (fun x => decide (0 < unitsFastK x))).toFinset
  set P : Finset (List ℕ) := (posPats.map PosPat.b).toFinset
  have hsub : P ⊆ S := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hU, hW, hlt_e⟩ := posPats_spec e he_mem
    obtain ⟨hpw_e, hlen_e, hs_e, he_e⟩ := posPats_valid e he_mem
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_genAll e.b hpw_e hlt_e hlen_e hs_e he_e, ?_⟩
    rw [← patternUnits_eq_unitsFastK e.b hpw_e, hU]
    exact hW
  have hPcard : P.card = 15629 := by
    rw [List.toFinset_card_of_nodup posPats_b_nodup, List.length_map, posPats_length]
  have hScard : S.card ≤ 15629 := by
    calc S.card ≤ (genAll.filter (fun x => decide (0 < unitsFastK x))).length :=
            List.toFinset_card_le _
      _ = genAll.countP (fun x => decide (0 < unitsFastK x)) := List.countP_eq_length_filter.symm
      _ = 15629 := genAll_countP_pos
  have hPS : P = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  by_contra hpos
  push Not at hpos
  have hlS : l ∈ S := by
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_genAll l hpw hlt hlen hs he, ?_⟩
    rw [← patternUnits_eq_unitsFastK l hpw]
    exact hpos
  rw [← hPS, List.mem_toFinset] at hlS
  exact hnot hlS


section Analytic
open scoped Classical

private theorem card_rough_squarefree_sumBe_le (N : ℕ) (hN : 1 < N) (hlog1 : 1 ≤ Real.log N) :
    (((primesNT N).filter (fun p =>
        IsRough N (N - p) ∧ Squarefree (N - p) ∧ sumBe (sortedLabels N (N - p)) ≤ bandDen)).card : ℝ)
      ≤ 9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3 := by
  set S := (primesNT N).filter (fun p =>
      IsRough N (N - p) ∧ Squarefree (N - p) ∧ sumBe (sortedLabels N (N - p)) ≤ bandDen)
  set Pats := ((Finset.Icc 3 11).biUnion listsOver25).filter (fun l => 3 ≤ l.length ∧ l.length < 12 ∧ sumBe l ≤ bandDen)
  have hPats_card : (Pats.card : ℝ) ≤ 9 * (25 : ℝ) ^ 11 := by
    have h1 : Pats.card ≤ ((Finset.Icc 3 11).biUnion listsOver25).card := Finset.card_filter_le _ _
    have h2 : ((Finset.Icc 3 11).biUnion listsOver25).card ≤ ∑ k ∈ Finset.Icc 3 11, (listsOver25 k).card :=
      Finset.card_biUnion_le
    have h3 : ∑ k ∈ Finset.Icc 3 11, (listsOver25 k).card ≤ ∑ _k ∈ Finset.Icc 3 11, 25 ^ 11 := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact le_trans (card_listsOver25_le k) (Nat.pow_le_pow_right (by norm_num) hk.2)
    have h4 : (∑ _k ∈ Finset.Icc 3 11, 25 ^ 11) = 9 * 25 ^ 11 := by
      rw [Finset.sum_const, Nat.card_Icc]; norm_num
    exact_mod_cast le_trans h1 (le_trans h2 (le_trans h3 h4.le))
  have hS_sub : S ⊆ Pats.biUnion (fun l =>
      (Finset.Ico 1 N).filter (fun p =>
        Squarefree (N - p) ∧ IsRough N (N - p) ∧ sortedLabels N (N - p) = l)) := by
    intro p hp
    have hp_and : p ∈ primesNT N ∧ (IsRough N (N - p) ∧ Squarefree (N - p) ∧
        sumBe (sortedLabels N (N - p)) ≤ bandDen) := Finset.mem_filter.mp hp
    have hpNT : p ∈ primesNT N := hp_and.1
    have hR : IsRough N (N - p) := hp_and.2.1
    have hsq : Squarefree (N - p) := hp_and.2.2.1
    have hbe : sumBe (sortedLabels N (N - p)) ≤ bandDen := hp_and.2.2.2
    have hp_lt : p < N := (mem_primesNT hpNT).2
    have hp_pos : 1 ≤ p := (mem_primesNT hpNT).1.one_le
    have hnt : ¬ TwoFactor (N - p) := by
      unfold primesNT at hpNT; simp only [Finset.mem_filter] at hpNT; exact hpNT.2.2
    have hmN : N - p < N := by omega
    have hlen3 : 3 ≤ (sortedLabels N (N - p)).length :=
      sortedLabelsK_length_ge_3_of_squarefree N (N - p) hN hR hsq hnt
    have hlen12 : (sortedLabels N (N - p)).length < 12 :=
      sortedLabelsK_length_lt_12 N (N - p) hN hmN hR
    have hlt25 : ∀ x ∈ sortedLabels N (N - p), x < 25 := by
      intro x hx
      change x ∈ sortedLabelsK N (N - p) at hx
      rw [sortedLabelsK_eq_map_sort N (N - p) hN, List.mem_map] at hx
      obtain ⟨q, _, rfl⟩ := hx
      exact bandLabel_lt_25 N q
    rw [Finset.mem_biUnion]
    refine ⟨sortedLabels N (N - p), ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_pos, hp_lt⟩, hsq, hR, rfl⟩⟩
    simp only [Pats, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨⟨(sortedLabels N (N - p)).length, ⟨hlen3, by omega⟩,
      mem_listsOver25 _ _ rfl hlt25⟩, hlen3, hlen12, hbe⟩
  have hfiber : ∀ l ∈ Pats,
      (((Finset.Ico 1 N).filter (fun p =>
          Squarefree (N - p) ∧ IsRough N (N - p) ∧ sortedLabels N (N - p) = l)).card : ℝ)
        ≤ (16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3 := by
    intro l hl
    simp only [Pats, Finset.mem_filter] at hl
    obtain ⟨_, hlen3, hlen12, hbe⟩ := hl
    set Fp := (Finset.Ico 1 N).filter (fun p =>
        Squarefree (N - p) ∧ IsRough N (N - p) ∧ sortedLabels N (N - p) = l)
    set Fm := (Finset.range N).filter (fun m =>
        Squarefree m ∧ IsRough N m ∧ sortedLabels N m = l)
    have hinj : Set.InjOn (fun p => N - p) (Fp : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Fp, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
      omega
    have himg : Fp.image (fun p => N - p) ⊆ Fm := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      simp only [Fp, Finset.mem_filter, Finset.mem_Ico] at hp
      simp only [Fm, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.2⟩
    have hcard_le : (Fp.card : ℝ) ≤ (Fm.card : ℝ) := by
      rw [← Finset.card_image_of_injOn hinj]
      exact_mod_cast Finset.card_le_card himg
    exact le_trans hcard_le (card_squarefree_of_pattern_le N hN hlog1 l hlen3 hlen12 hbe)
  have h1 : (S.card : ℝ) ≤ ∑ l ∈ Pats,
      (((Finset.Ico 1 N).filter (fun p =>
          Squarefree (N - p) ∧ IsRough N (N - p) ∧ sortedLabels N (N - p) = l)).card : ℝ) := by
    calc (S.card : ℝ)
        ≤ ((Pats.biUnion (fun l => (Finset.Ico 1 N).filter (fun p =>
            Squarefree (N - p) ∧ IsRough N (N - p) ∧ sortedLabels N (N - p) = l))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hS_sub
      _ ≤ ∑ l ∈ Pats, (((Finset.Ico 1 N).filter (fun p =>
            Squarefree (N - p) ∧ IsRough N (N - p) ∧ sortedLabels N (N - p) = l)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
  calc (S.card : ℝ)
      ≤ ∑ _l ∈ Pats, ((16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3) :=
        le_trans h1 (Finset.sum_le_sum hfiber)
    _ = (Pats.card : ℝ) * ((16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * (25 : ℝ) ^ 11) * ((16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3) :=
        mul_le_mul_of_nonneg_right hPats_card (by positivity)
    _ = 9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3 := by ring

/-! ### Part 6: Main theorem `restSum_le` (`Pos170Premises.rest_upper`) -/

private theorem log_gt_ten_pow_200 {N : ℕ} (hN : E 7 14000 ≤ N) :
    (10 : ℝ) ^ 200 < Real.log N := by
  have h1 : (10 : ℝ) ^ 200 < (10 : ℝ) ^ 700 :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by omega : 200 < 700)
  exact lt_of_lt_of_le h1 (log_ge_of_E7 hN)

/-- **Proof of `Pos170Premises.rest_upper` (zero external premises).**
For every even `N ≥ E 7 14000`, `Pos170.restSum N ≤ 10⁻¹⁰⁰ · H N`. -/
theorem restSum_le (N : ℕ) (_hN : Even N) (hN0 : E 7 14000 ≤ N) :
    Pos170.restSum N ≤ (1 / 10 ^ 100 : ℝ) * H N := by
  have hN2 : 2 ≤ N := le_trans Pos170Premises.two_le_E7 hN0
  have hL10000 : (10000 : ℝ) ≤ Real.log N := log_ge_10000_of_E7 hN0
  have hlog200 : (10 : ℝ) ^ 200 < Real.log N := log_gt_ten_pow_200 hN0
  have hexc := unit_nonsquarefree_exception_of_E7 hN0
  clear hN0
  have hN1 : 1 < N := by omega
  have hlog1 : 1 ≤ Real.log N := le_trans (one_le_pow₀ (by norm_num)) hlog200.le
  have hlog_pos : 0 < Real.log N := by linarith
  have hH_pos : 0 < H N := H_pos hN2
  -- Pointwise bound on each summand of `restSum N`:
  -- split into non-squarefree indicator + squarefree `sumBe ≤ bandDen` indicator;
  -- all remaining squarefree terms with `bandDen < sumBe` have `patternUnits ≤ 0`!
  set Bad1 := (Finset.range N).filter (fun p => IsRough N (N - p) ∧ ¬ Squarefree (N - p))
  set Bad2 := (primesNT N).filter (fun p =>
      IsRough N (N - p) ∧ Squarefree (N - p) ∧ sumBe (sortedLabels N (N - p)) ≤ bandDen)
  have hpt : ∀ p ∈ primesNT N,
      (if IsRough N (N - p) ∧ sortedLabels N (N - p) ∉ posPats.map PosPat.b
        then max (signedWeight N (N - p)) 0 else 0)
      ≤ (if p ∈ Bad1 then (10 ^ 6 : ℝ) else 0) + (if p ∈ Bad2 then (10 ^ 6 : ℝ) else 0) := by
    intro p hp
    have hp_info := mem_primesNT hp
    have hp_lt : p < N := hp_info.2
    have hmN : N - p < N := by have := hp_info.1.pos; omega
    have hnt : ¬ TwoFactor (N - p) := by
      unfold primesNT at hp; simp only [Finset.mem_filter] at hp; exact hp.2.2
    by_cases hcond : IsRough N (N - p) ∧ sortedLabels N (N - p) ∉ posPats.map PosPat.b
    · rw [ite_eq_left hcond]
      obtain ⟨hR, hnot⟩ := hcond
      have hlen12 : (sortedLabels N (N - p)).length < 12 :=
        sortedLabelsK_length_lt_12 N (N - p) hN1 hmN hR
      have hw : max (signedWeight N (N - p)) 0 ≤ (10 ^ 6 : ℝ) :=
        max_signedWeight_le N (N - p) hlen12
      by_cases hsq : Squarefree (N - p)
      · by_cases hbe : sumBe (sortedLabels N (N - p)) ≤ bandDen
        · have hp2 : p ∈ Bad2 := Finset.mem_filter.mpr ⟨hp, hR, hsq, hbe⟩
          have hnn : (0 : ℝ) ≤ if p ∈ Bad1 then (10 ^ 6 : ℝ) else 0 := by split_ifs <;> positivity
          rw [ite_eq_left hp2]; linarith
        · push Not at hbe
          -- Case 4: valid angular pattern not in posPats => patternUnits ≤ 0!
          have hpw : (sortedLabels N (N - p)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
          have hlt25 : ∀ x ∈ sortedLabels N (N - p), x < 25 := by
            intro x hx
            change x ∈ sortedLabelsK N (N - p) at hx
            rw [sortedLabelsK_eq_map_sort N (N - p) hN1, List.mem_map] at hx
            obtain ⟨q, _, rfl⟩ := hx
            exact bandLabel_lt_25 N q
          have hlen3 : 3 ≤ (sortedLabels N (N - p)).length :=
            sortedLabelsK_length_ge_3_of_squarefree N (N - p) hN1 hR hsq hnt
          have hs : sumBs (sortedLabels N (N - p)) < bandDen :=
            sumBs_sortedLabelsK_lt N (N - p) hN1 hmN hR
          have hle0 : SignedWeight.patternUnits (sortedLabels N (N - p)) ≤ 0 :=
            patternUnits_le_zero_of_not_mem_posPats _ hpw hlt25 hlen3 hs hbe hnot
          have hsw0 : signedWeight N (N - p) ≤ 0 := by
            unfold signedWeight
            rw [ite_eq_left hR, patternUnits_sort]
            apply div_nonpos_of_nonpos_of_nonneg
            · exact_mod_cast hle0
            · unfold weightDen; positivity
          have hmax0 : max (signedWeight N (N - p)) 0 = 0 := max_eq_right hsw0
          rw [hmax0]
          have h1 : (0 : ℝ) ≤ if p ∈ Bad1 then (10 ^ 6 : ℝ) else 0 := by split_ifs <;> positivity
          have h2 : (0 : ℝ) ≤ if p ∈ Bad2 then (10 ^ 6 : ℝ) else 0 := by split_ifs <;> positivity
          linarith
      · have hp1 : p ∈ Bad1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hR, hsq⟩
        have hnn : (0 : ℝ) ≤ if p ∈ Bad2 then (10 ^ 6 : ℝ) else 0 := by split_ifs <;> positivity
        rw [ite_eq_left hp1]; linarith
    · rw [ite_eq_right hcond]
      have h1 : (0 : ℝ) ≤ if p ∈ Bad1 then (10 ^ 6 : ℝ) else 0 := by split_ifs <;> positivity
      have h2 : (0 : ℝ) ≤ if p ∈ Bad2 then (10 ^ 6 : ℝ) else 0 := by split_ifs <;> positivity
      linarith
  have hsum_le : Pos170.restSum N ≤
      (10 ^ 6 : ℝ) * (Bad1.card : ℝ) + (10 ^ 6 : ℝ) * (Bad2.card : ℝ) := by
    unfold Pos170.restSum
    calc ∑ p ∈ primesNT N,
          (if IsRough N (N - p) ∧ sortedLabels N (N - p) ∉ posPats.map PosPat.b
            then max (signedWeight N (N - p)) 0 else 0)
        ≤ ∑ p ∈ primesNT N,
          ((if p ∈ Bad1 then (10 ^ 6 : ℝ) else 0) + (if p ∈ Bad2 then (10 ^ 6 : ℝ) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (∑ p ∈ primesNT N, if p ∈ Bad1 then (10 ^ 6 : ℝ) else 0) +
          (∑ p ∈ primesNT N, if p ∈ Bad2 then (10 ^ 6 : ℝ) else 0) := Finset.sum_add_distrib
      _ ≤ (10 ^ 6 : ℝ) * (Bad1.card : ℝ) + (10 ^ 6 : ℝ) * (Bad2.card : ℝ) := by
          gcongr
          · rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (by positivity)
          · rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (by positivity)
  -- Bound Term 1 (non-squarefree) ≤ (1/2) · 10⁻¹⁰⁰ · H N
  have hterm1 : (10 ^ 6 : ℝ) * (Bad1.card : ℝ) ≤ (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) * H N := by
    have hbad1 := card_rough_nonsquarefree_le N hN2 hL10000
    have hratio : (N : ℝ) / ((N : ℝ) ^ (417 / 5000 : ℝ) - 1) ≤ (1 / (10 : ℝ) ^ 300) * H N := by
      have hpos_den : 0 < (N : ℝ) ^ (417 / 5000 : ℝ) - 1 := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        rw [Real.rpow_def_of_pos hNpos]
        have h1 : (1 : ℝ) < Real.log N * (417 / 5000) := by linarith
        have h2 := Real.exp_one_gt_d9
        linarith [Real.exp_le_exp.mpr h1.le]
      have hterm_le : (N : ℝ) / ((N : ℝ) ^ (417 / 5000 : ℝ) - 1) ≤
          59 * (N : ℝ) / (4 * ((N : ℝ) ^ (417 / 5000 : ℝ) - 1)) := by
        rw [div_le_div_iff₀ hpos_den (by positivity)]
        have : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) ^ (417 / 5000 : ℝ) - 1) := by positivity
        linarith
      exact le_trans (le_trans hterm_le (le_add_of_nonneg_left zero_le_one)) hexc.le
    have hc : (10 ^ 6 : ℝ) * (1 / (10 : ℝ) ^ 300) ≤ (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) := by
      have hpow : (2 : ℝ) * (10 : ℝ) ^ 6 * (10 : ℝ) ^ 100 ≤ (10 : ℝ) ^ 300 := by
        have h1 : (2 : ℝ) ≤ (10 : ℝ) ^ 1 := by norm_num
        calc (2 : ℝ) * (10 : ℝ) ^ 6 * (10 : ℝ) ^ 100
            ≤ (10 : ℝ) ^ 1 * (10 : ℝ) ^ 6 * (10 : ℝ) ^ 100 := by gcongr
          _ = (10 : ℝ) ^ (1 + 6 + 100) := by rw [← pow_add, ← pow_add]
          _ ≤ (10 : ℝ) ^ 300 := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [mul_one_div, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hpow
    calc (10 ^ 6 : ℝ) * (Bad1.card : ℝ)
        ≤ (10 ^ 6 : ℝ) * ((N : ℝ) / ((N : ℝ) ^ (417 / 5000 : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hbad1 (by positivity)
      _ ≤ (10 ^ 6 : ℝ) * ((1 / (10 : ℝ) ^ 300) * H N) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((10 ^ 6 : ℝ) * (1 / (10 : ℝ) ^ 300)) * H N := by ring
      _ ≤ ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) * H N :=
          mul_le_mul_of_nonneg_right hc hH_pos.le
  -- Bound Term 2 (squarefree with sumBe ≤ bandDen) ≤ (1/2) · 10⁻¹⁰⁰ · H N
  have hterm2 : (10 ^ 6 : ℝ) * (Bad2.card : ℝ) ≤ (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) * H N := by
    have hbad2 := card_rough_squarefree_sumBe_le N hN1 hlog1
    have hHge : (N : ℝ) / (2 * (Real.log N) ^ 2) ≤ H N := H_ge N
    have hconst : (10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 4 ≤ (10 : ℝ) ^ 100 := by
      have hsmall : (10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 4 ≤ (10 : ℝ) ^ 40 := by
        norm_num
      exact le_trans hsmall (pow_le_pow_right₀ (by norm_num) (by omega))
    have hdiv : (10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 2 / Real.log N
        ≤ (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) := by
      rw [div_le_iff₀ hlog_pos]
      have hpow200 : (10 : ℝ) ^ 100 * (10 : ℝ) ^ 100 ≤ Real.log N := by
        rw [← pow_add]; exact hlog200.le
      have hstep : (10 : ℝ) ^ 100 ≤ (1 / (10 : ℝ) ^ 100) * Real.log N := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact hpow200
      have hhalf : (10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 2
          ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by
        have : (10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 2 =
            (1 / 2 : ℝ) * ((10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 4) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hconst (by positivity)
      calc (10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 2
          ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := hhalf
        _ ≤ (1 / 2 : ℝ) * ((1 / (10 : ℝ) ^ 100) * Real.log N) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) * Real.log N := by ring
    calc (10 ^ 6 : ℝ) * (Bad2.card : ℝ)
        ≤ (10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3) :=
          mul_le_mul_of_nonneg_left hbad2 (by positivity)
      _ = ((10 ^ 6 : ℝ) * (9 * (25 : ℝ) ^ 11 * (16 : ℝ) ^ 11) * 2 / Real.log N) *
            ((N : ℝ) / (2 * (Real.log N) ^ 2)) := by
          field_simp
      _ ≤ ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) * ((N : ℝ) / (2 * (Real.log N) ^ 2)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ ≤ ((1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100)) * H N :=
          mul_le_mul_of_nonneg_left hHge (by positivity)
  calc Pos170.restSum N
      ≤ (10 ^ 6 : ℝ) * (Bad1.card : ℝ) + (10 ^ 6 : ℝ) * (Bad2.card : ℝ) := hsum_le
    _ ≤ (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) * H N + (1 / 2 : ℝ) * (1 / (10 : ℝ) ^ 100) * H N :=
        add_le_add hterm1 hterm2
    _ = (1 / 10 ^ 100 : ℝ) * H N := by ring

end Analytic

end GoldbachBelowTwo.Upper170.RestUpper

