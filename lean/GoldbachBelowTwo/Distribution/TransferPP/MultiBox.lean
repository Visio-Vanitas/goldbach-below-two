import GoldbachBelowTwo.Distribution.TransferPP.MultiBoxBdry
import GoldbachBelowTwo.Distribution.PrimeInterval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Multi-prime (`2 ≤ C.k ≤ 20900`) case of `TransferPPStatement deepColumn`

Layer 3b-2:
* `multi_greedy_split`: partitions `Fin k` into nonempty `S` and `Sᶜ` with
  `N^{0.33} ≤ ∏_{i ∈ S} fineLo (g i) < N^{0.67}` whenever every `fineLo (g i) < N^{0.67}`
  and `N^{0.99} ≤ ∏_i fineLo (g i)`.
* `multi_caseA_box_bound`: Case A interior box (`∀ i, fineLo (g i) < N^{0.67}`) bound
  `≤ N / L^{2_140_000}` via `PrimeInterval.primeAux_of_zeroTheorem` + `charSum_prod_box_eq`
  + `FineGrid.typeII_bilinear_box_bound_gen`.
* `multi_caseB_box_bound`: Case B interior box (`∃ i₀, fineLo (g i₀) ≥ N^{0.67}`) bound
  `≤ N / L^{2_140_000}` via `PrimeSeqHB.prime_mul_seq_error_bound`.
* `transferPP_deep_multi`: assembles `MultiBoxBdry` + Case A + Case B to prove
  `|C.error N| ≤ N / (Real.log N)^10` for every admissible deep chart with `2 ≤ C.k ≤ 20900`.
-/

open Finset Real
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Greedy subset partition for Case A interior boxes -/

private theorem multi_greedy_split {k : ℕ} {X : ℝ} (hX1 : 1 < X) {u : Fin k → ℝ}
    (hu_lo : ∀ i, 1 ≤ u i) (hu_hi : ∀ i, u i < X ^ (67 / 100 : ℝ))
    (hprod : X ^ (99 / 100 : ℝ) ≤ ∏ i : Fin k, u i) :
    ∃ S : Finset (Fin k), S.Nonempty ∧
      X ^ (33 / 100 : ℝ) ≤ ∏ i ∈ S, u i ∧ ∏ i ∈ S, u i < X ^ (67 / 100 : ℝ) := by
  have hXpos : 0 < X := lt_trans zero_lt_one hX1
  by_cases hex : ∃ i₀ : Fin k, X ^ (33 / 100 : ℝ) ≤ u i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨{i₀}, Finset.singleton_nonempty i₀, ?_, ?_⟩
    · rw [Finset.prod_singleton]; exact hi₀
    · rw [Finset.prod_singleton]; exact hu_hi i₀
  · push Not at hex
    have hstep : ∀ n : ℕ, ∀ S : Finset (Fin k),
        (Finset.univ \ S).card = n → ∏ i ∈ S, u i < X ^ (67 / 100 : ℝ) →
        ∃ T : Finset (Fin k),
          X ^ (33 / 100 : ℝ) ≤ ∏ i ∈ T, u i ∧ ∏ i ∈ T, u i < X ^ (67 / 100 : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro S hcard hlt
        have hS_univ : S = Finset.univ := by
          have h0 : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hcard
          ext i; simp only [Finset.mem_univ, iff_true]
          by_contra hnot
          have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
          rw [h0] at this; exact Finset.notMem_empty i this
        have hge : X ^ (33 / 100 : ℝ) ≤ ∏ i ∈ S, u i := by
          rw [hS_univ]
          exact le_trans (Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)) hprod
        exact ⟨S, hge, hlt⟩
      | succ n ih =>
        intro S hcard hlt
        by_cases hge : X ^ (33 / 100 : ℝ) ≤ ∏ i ∈ S, u i
        · exact ⟨S, hge, hlt⟩
        · push Not at hge
          have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i, hi⟩ := hne
          have hi_not : i ∉ S := (Finset.mem_sdiff.mp hi).2
          let S' := insert i S
          have hcard' : (Finset.univ \ S').card = n := by
            have heq : Finset.univ \ S' = (Finset.univ \ S).erase i := by
              ext x; simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.mem_insert, not_or, Finset.mem_erase]
            rw [heq, Finset.card_erase_of_mem hi, hcard]; omega
          have hprod' : ∏ j ∈ S', u j < X ^ (67 / 100 : ℝ) := by
            rw [Finset.prod_insert hi_not]
            have hnn : 0 ≤ ∏ j ∈ S, u j := Finset.prod_nonneg fun j _ => le_trans zero_le_one (hu_lo j)
            have hmul : u i * ∏ j ∈ S, u j < X ^ (33 / 100 : ℝ) * X ^ (33 / 100 : ℝ) :=
              mul_lt_mul'' (hex i) hge (le_trans zero_le_one (hu_lo i)) hnn
            have hadd : X ^ (33 / 100 : ℝ) * X ^ (33 / 100 : ℝ) = X ^ (66 / 100 : ℝ) := by
              rw [← Real.rpow_add hXpos]; norm_num
            have h66 : X ^ (66 / 100 : ℝ) ≤ X ^ (67 / 100 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
            linarith only [hmul, hadd, h66]
          exact ih S' hcard' hprod'
    have hlt0 : (∏ i ∈ (∅ : Finset (Fin k)), u i) < X ^ (67 / 100 : ℝ) := by
      rw [Finset.prod_empty]; exact Real.one_lt_rpow hX1 (by norm_num)
    obtain ⟨S, hlo, hhi⟩ := hstep _ ∅ rfl hlt0
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.prod_empty] at hlo
      have := Real.one_lt_rpow hX1 (by norm_num : (0 : ℝ) < 33 / 100)
      linarith only [hlo, this]
    exact ⟨S, hSne, hlo, hhi⟩

/-! ### Helper: `charSum` on prime-filtered fine cell via `PrimeInterval.primeAux_of_zeroTheorem` -/

open Classical in
private theorem prime_cell_charSum_bound {N e j T k q : ℕ}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hgrid : (e, j) ∈ fineGrid N T)
    (he_lo : (N : ℝ) ^ deepColumn.α / 2 ≤ ((2 ^ e : ℕ) : ℝ))
    (he_hi : ((2 ^ e : ℕ) : ℝ) ≤ (N : ℝ))
    (hk : 0 < k) (hq : 2 ≤ q) [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) :
    ‖charSum ((fineCell e j T).filter Nat.Prime) (fun _ => 1) k ψ‖ ≤
      (Nat.totient q : ℝ) * ((2 ^ e : ℕ) : ℝ) * tau k * (Real.log N) ^ (-(6_700_000 : ℝ)) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    have hcond1 : ψ.conductor = 1 := ψ.eq_one_iff_conductor_eq_one.mp h1
    have hprim := hψ; rw [DirichletCharacter.IsPrimitive, hcond1] at hprim; clear hN; omega
  have hjT : j < T := Finset.mem_range.mp (Finset.mem_product.mp hgrid).2
  have hα_ge : (1 : ℝ) / (E 1 330 : ℝ) ≤ deepColumn.α := by
    rw [deepColumn_alpha_eq_inv_E1]
    exact one_div_le_one_div_of_le (E1_pos 320) (E1_mono (by decide))
  set U : ℝ := ((2 ^ e : ℕ) : ℝ)
  have hU_lo : 4 * (10 : ℝ) ^ (20 : ℕ) ≤ U := by
    have hdom : (8 * (10 : ℝ) ^ (20 : ℕ)) * (1 + Real.log N) ^ 0 ≤ (N : ℝ) ^ deepColumn.α := by
      refine deep_rpow_dominates hN (by positivity) ?_ (by decide) hα_ge
      have h1 : Real.log (8 * (10 : ℝ) ^ (20 : ℕ)) ≤ 8 * (10 : ℝ) ^ (20 : ℕ) := by
        linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 8 * (10 : ℝ) ^ (20 : ℕ))]
      have hE : 8 * (10 : ℝ) ^ (20 : ℕ) ≤ (E 2 13015 : ℝ) := by
        have : 8 * 10 ^ 20 ≤ E 2 13015 :=
          le_trans (by rw [E_one]; norm_num : 8 * 10 ^ 20 ≤ E 1 21)
            (le_trans (E_mono_index (by decide) 21) (E_strictMono 2 (by decide)).le)
        exact_mod_cast this
      linarith only [h1, hE]
    rw [pow_zero, mul_one] at hdom
    linarith only [hdom, he_lo]
  have hdiv_pt : (Real.log N) ^ (2 * (6_700_000 : ℝ) + 8) ≤ Real.sqrt U := by
    obtain ⟨m134, hm134⟩ : ∃ m : ℕ, m = 13_400_008 := ⟨_, rfl⟩
    obtain ⟨m268, hm268⟩ : ∃ m : ℕ, m = 26_800_016 := ⟨_, rfl⟩
    have hdom : (2 : ℝ) * (1 + Real.log N) ^ m268 ≤ (N : ℝ) ^ deepColumn.α := by
      refine deep_rpow_dominates hN (by norm_num) ?_ (by rw [hm268]; decide) hα_ge
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have hE : (2 : ℝ) ≤ (E 2 13015 : ℝ) := by
        have : 2 ≤ E 2 13015 := le_trans (by rw [E_one]; norm_num : 2 ≤ E 1 1)
          (le_trans (E_mono_index (by decide) 1) (E_strictMono 2 (by decide)).le)
        exact_mod_cast this
      linarith only [h1, hE]
    have hsq_le : ((Real.log N) ^ m134) ^ 2 ≤ U := by
      rw [← pow_mul, show m134 * 2 = m268 by rw [hm134, hm268]]
      have hLle : (Real.log N) ^ m268 ≤ (1 + Real.log N) ^ m268 :=
        pow_le_pow_left₀ hLpos.le (by linarith only [hLpos]) m268
      linarith only [hLle, hdom, he_lo]
    have hcast : (Real.log N) ^ (2 * (6_700_000 : ℝ) + 8) = (Real.log N) ^ m134 := by
      rw [← Real.rpow_natCast, hm134]; norm_num
    rw [hcast, ← Real.sqrt_sq (pow_nonneg hLpos.le m134)]
    exact Real.sqrt_le_sqrt hsq_le
  have haux := primeAux_of_zeroTheorem hZ (6_700_000 : ℝ) (N : ℝ) U
    (fineLo e j T) (fineHi e j T) (by norm_num) hU_lo he_hi
    (by dsimp only [U]; exact_mod_cast two_pow_le_fineLo e j T)
    (by
      have h1 : (fineHi e j T : ℝ) ≤ ((2 ^ (e + 1) : ℕ) : ℝ) := by exact_mod_cast fineHi_le_two_pow_succ hjT
      have h2 : ((2 ^ (e + 1) : ℕ) : ℝ) = 2 * U := by dsimp only [U]; rw [pow_succ']; push_cast; ring
      linarith only [h1, h2])
    hdiv_pt
  -- Identify `charSum ((fineCell e j T).filter Nat.Prime) (fun _ => 1) k ψ` with `charSum (fineCell e j T) primeInd k ψ`
  have hchar_eq : charSum ((fineCell e j T).filter Nat.Prime) (fun _ => 1) k ψ =
      charSum (fineCell e j T) primeInd k ψ := by
    unfold charSum primeInd
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · simp [hp]
    · simp [hp]
  rw [hchar_eq]
  have hcs := charSum_norm_le_of_apDisc (fineCell e j T) primeInd k hψ_ne1
    (M := U * tau k * (Real.log N) ^ (-(6_700_000 : ℝ)))
    (fun h hh => haux q h k (by clear hN; omega) hk (Finset.mem_filter.mp hh).2 trivial)
  linarith only [hcs,
    show (Nat.totient q : ℝ) * (U * tau k * (Real.log N) ^ (-(6_700_000 : ℝ))) =
      (Nat.totient q : ℝ) * U * tau k * (Real.log N) ^ (-(6_700_000 : ℝ)) by ring]

/-! ### Case A interior box bound (`∀ i, fineLo (g i) < N^{0.67}`) -/

open Classical in
/-- Case A interior box bound: when every `fineLo (g i) < N^{0.67}`, greedy splitting +
`prime_cell_charSum_bound` + `typeII_bilinear_box_bound_gen` gives `≤ N / L^{2_140_000}`. -/
theorem multi_caseA_box_bound {N D T : ℕ} {C : PPChart}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hT_lo : (Real.log N) ^ (100 : ℝ) ≤ (T : ℝ))
    (hkmax : C.k ≤ deepColumn.kmax)
    (hmin : ∀ t : Fin C.k → ℕ, C.region.mem N t → ∀ i, (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ))
    (hlam : ∀ d, |C.lam d| ≤ deepColumn.F * tau d ^ 2)
    {g : Fin C.k → ℕ × ℕ}
    (hg_grid : ∀ i, g i ∈ fineGrid N T)
    (hg_ne : ∀ i, ((fineCell (g i).1 (g i).2 T).filter Nat.Prime).Nonempty)
    (hg_mem : ∀ t ∈ Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime), C.region.mem N t)
    (hg_hi : ∏ i, (fineHi (g i).1 (g i).2 T - 1) < N)
    (hg_lo : (N : ℝ) / (Real.log N) ^ (108 : ℝ) ≤ ((∏ i, fineLo (g i).1 (g i).2 T : ℕ) : ℝ))
    (hg_caseA : ∀ i, (fineLo (g i).1 (g i).2 T : ℝ) < (N : ℝ) ^ (67 / 100 : ℝ)) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime),
          apDiscTerm N d (∏ i, t i)| ≤
      (N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ) := by
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1_ge1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (Real.log N) ^ (100 : ℝ) := Real.one_le_rpow hL1_ge1 (by norm_num)
    exact_mod_cast le_trans this hT_lo
  have hg_lt_T : ∀ i, (g i).2 < T := fun i => Finset.mem_range.mp (Finset.mem_product.mp (hg_grid i)).2
  have hlo_lt_hi : ∀ i, fineLo (g i).1 (g i).2 T < fineHi (g i).1 (g i).2 T := fun i => by
    obtain ⟨p, hp⟩ := hg_ne i
    have hcell := (Finset.mem_filter.mp hp).1
    exact lt_of_le_of_lt (Finset.mem_Ico.mp hcell).1 (Finset.mem_Ico.mp hcell).2
  -- Every coordinate satisfies `2^{(g i).1} ≥ N^α / 2` and `∏ fineLo < N`
  have h2e_lo : ∀ i, (N : ℝ) ^ deepColumn.α / 2 ≤ ((2 ^ (g i).1 : ℕ) : ℝ) := by
    choose t₀ ht₀ using hg_ne
    have ht₀_box : t₀ ∈ Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime) :=
      Fintype.mem_piFinset.mpr ht₀
    have hreg := hg_mem t₀ ht₀_box
    intro i
    have h1 := hmin t₀ hreg i
    have h2 : t₀ i < 2 ^ ((g i).1 + 1) :=
      lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht₀ i)).1).2 (fineHi_le_two_pow_succ (hg_lt_T i))
    have h2R : (t₀ i : ℝ) ≤ 2 * ((2 ^ (g i).1 : ℕ) : ℝ) := by
      have : ((2 ^ ((g i).1 + 1) : ℕ) : ℝ) = 2 * ((2 ^ (g i).1 : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
      linarith only [this, (Nat.cast_le.mpr h2.le : (t₀ i : ℝ) ≤ ((2 ^ ((g i).1 + 1) : ℕ) : ℝ))]
    linarith only [h1, h2R]
  have hprod_lo_lt_N : ∏ i : Fin C.k, fineLo (g i).1 (g i).2 T < N := by
    have h1 : ∏ i, fineLo (g i).1 (g i).2 T ≤ ∏ i, (fineHi (g i).1 (g i).2 T - 1) :=
      Finset.prod_le_prod fun i _ => by have := hlo_lt_hi i; clear hN; omega
    exact lt_of_le_of_lt h1 hg_hi
  have h2e_le_N : ∀ i, ((2 ^ (g i).1 : ℕ) : ℝ) ≤ (N : ℝ) := fun i => by
    have h1 : 2 ^ (g i).1 ≤ fineLo (g i).1 (g i).2 T := two_pow_le_fineLo _ _ _
    have h2 : fineLo (g i).1 (g i).2 T ≤ ∏ j, fineLo (g j).1 (g j).2 T :=
      Nat.le_of_dvd (Finset.prod_pos fun j _ =>
        lt_of_lt_of_le (Nat.pow_pos (show (0 : ℕ) < 2 by decide)) (two_pow_le_fineLo _ _ _))
        (Finset.dvd_prod_of_mem (fun j => fineLo (g j).1 (g j).2 T) (Finset.mem_univ i))
    exact_mod_cast le_trans h1 (le_trans h2 hprod_lo_lt_N.le)
  -- `N^{0.99} ≤ ∏ fineLo (g i)` so `multi_greedy_split` produces nonempty `S` with `N^{0.33} ≤ M_A < N^{0.67}`
  have hprod_ge99 : (N : ℝ) ^ (99 / 100 : ℝ) ≤ ∏ i : Fin C.k, (fineLo (g i).1 (g i).2 T : ℝ) := by
    rw [← Nat.cast_prod]
    refine le_trans ?_ hg_lo
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    obtain ⟨m108, hm108⟩ : ∃ m : ℕ, m = 108 := ⟨_, rfl⟩
    have hdom : (1 : ℝ) * (1 + Real.log N) ^ m108 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
      refine deep_rpow_dominates hN zero_lt_one ?_ (by rw [hm108]; decide) ?_
      · rw [Real.log_one]; exact Nat.cast_nonneg _
      · have h100 : (100 : ℝ) ≤ (E 1 330 : ℝ) := by
          have : 100 ≤ E 1 330 := by
            rw [E_one]; exact le_trans (by norm_num : 100 ≤ 10 ^ 2) (nat_pow_le_ten_pow (by decide))
          exact_mod_cast this
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) h100
    rw [one_mul] at hdom
    have hL108 : (Real.log N) ^ (108 : ℝ) ≤ (1 + Real.log N) ^ m108 := by
      rw [show (108 : ℝ) = (m108 : ℝ) by rw [hm108]; norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hLpos.le (by linarith only [hLpos]) m108
    have hN100 : (N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc (N : ℝ) ^ (99 / 100 : ℝ) * (Real.log N) ^ (108 : ℝ)
        ≤ (N : ℝ) ^ (99 / 100 : ℝ) * (1 + Real.log N) ^ m108 :=
          mul_le_mul_of_nonneg_left hL108 (Real.rpow_nonneg hNpos.le _)
      _ ≤ (N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hdom (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := hN100
  obtain ⟨S, hSne, hSA_lo, hSA_hi⟩ := multi_greedy_split hN1
    (u := fun i : Fin C.k => (fineLo (g i).1 (g i).2 T : ℝ))
    (fun i => by exact_mod_cast le_trans (Nat.one_le_pow _ 2 (by decide)) (two_pow_le_fineLo _ _ _))
    hg_caseA hprod_ge99
  -- Set up bilinear decomposition along `S` and `Sᶜ`
  let ιA := {i : Fin C.k // i ∈ S}
  let ιB := {i : Fin C.k // i ∉ S}
  let I_cell : Fin C.k → Finset ℕ := fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime
  let boxA := Fintype.piFinset (fun i : ιA => I_cell i.1)
  let boxB := Fintype.piFinset (fun i : ιB => I_cell i.1)
  let sA := boxA.image (fun xA => ∏ i : ιA, xA i)
  let sB := boxB.image (fun xB => ∏ i : ιB, xB i)
  let a : ℕ → ℝ := fun u => ∑ _xA ∈ boxA.filter (fun xA => ∏ i : ιA, xA i = u), (1 : ℝ)
  let b : ℕ → ℝ := fun v => ∑ _xB ∈ boxB.filter (fun xB => ∏ i : ιB, xB i = v), (1 : ℝ)
  -- Identify LHS with `bilinearError N D C.lam sA sB a b`
  have hbilin_eq :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ Fintype.piFinset I_cell, apDiscTerm N d (∏ i, t i) =
      bilinearError N D C.lam sA sB a b := by
    unfold bilinearError
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have hmapsA : ∀ xA ∈ boxA, (∏ i : ιA, xA i) ∈ sA := fun x hx => Finset.mem_image_of_mem _ hx
    have hmapsB : ∀ xB ∈ boxB, (∏ i : ιB, xB i) ∈ sB := fun x hx => Finset.mem_image_of_mem _ hx
    have hRHS : ∑ u ∈ sA, ∑ v ∈ sB, a u * b v * apDiscTerm N d (u * v) =
        ∑ xA ∈ boxA, ∑ xB ∈ boxB, apDiscTerm N d ((∏ i : ιA, xA i) * (∏ i : ιB, xB i)) := by
      have h1 : ∀ u ∈ sA, ∑ v ∈ sB, a u * b v * apDiscTerm N d (u * v) =
          ∑ xB ∈ boxB, a u * apDiscTerm N d (u * ∏ i : ιB, xB i) := by
        intro u _
        have h1' : ∀ v ∈ sB, a u * b v * apDiscTerm N d (u * v) =
            ∑ xB ∈ boxB.filter (fun xB => ∏ i : ιB, xB i = v), a u * apDiscTerm N d (u * ∏ i : ιB, xB i) := by
          intro v _
          dsimp only [b]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xB hxB => by rw [(Finset.mem_filter.mp hxB).2, mul_one]
        rw [Finset.sum_congr rfl h1']
        exact Finset.sum_fiberwise_of_maps_to (g := fun xB : ιB → ℕ => ∏ i : ιB, xB i) hmapsB _
      rw [Finset.sum_congr rfl h1]
      have h2 : ∀ u ∈ sA, ∑ xB ∈ boxB, a u * apDiscTerm N d (u * ∏ i : ιB, xB i) =
          ∑ xA ∈ boxA.filter (fun xA => ∏ i : ιA, xA i = u), ∑ xB ∈ boxB,
            apDiscTerm N d ((∏ i : ιA, xA i) * (∏ i : ιB, xB i)) := by
        intro u _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xB _ => ?_
        dsimp only [a]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun xA hxA => by rw [(Finset.mem_filter.mp hxA).2, one_mul]
      rw [Finset.sum_congr rfl h2]
      exact Finset.sum_fiberwise_of_maps_to (g := fun xA : ιA → ℕ => ∏ i : ιA, xA i) hmapsA _
    change _ = ∑ u ∈ sA, ∑ v ∈ sB, a u * b v * apDiscTerm N d (u * v)
    rw [hRHS, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun t => (fun i : ιA => t i.1, fun i : ιB => t i.1))
      (fun xy i => if h : i ∈ S then xy.1 ⟨i, h⟩ else xy.2 ⟨i, h⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ht i.1,
         Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ht i.1⟩
    · intro xy hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      refine Fintype.mem_piFinset.mpr fun i => ?_
      split_ifs with h
      · exact Fintype.mem_piFinset.mp hx ⟨i, h⟩
      · exact Fintype.mem_piFinset.mp hy ⟨i, h⟩
    · intro t _; funext i; dsimp only; split_ifs <;> rfl
    · intro xy _; ext1 <;> (funext i; simp [i.2])
    · intro t _
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S) t]
      congr 1
      · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
      · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
  change |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
      ∑ t ∈ Fintype.piFinset I_cell, apDiscTerm N d (∏ i, t i)| ≤ _
  rw [hbilin_eq]
  -- Interval bounds `M_A = L_A = ∏_{i ∈ S} fineLo (g i)`, `M_B = L_B = ∏_{i ∉ S} fineLo (g i)`
  set M_A : ℕ := ∏ i : ιA, fineLo (g i.1).1 (g i.1).2 T
  set M_B : ℕ := ∏ i : ιB, fineLo (g i.1).1 (g i.1).2 T
  have hMA_eq : (M_A : ℝ) = ∏ i ∈ S, (fineLo (g i).1 (g i).2 T : ℝ) := by
    dsimp only [M_A]; rw [Nat.cast_prod]
    exact (Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => (fineLo (g i).1 (g i).2 T : ℝ))).symm
  have hMAMB_eq : M_A * M_B = ∏ i : Fin C.k, fineLo (g i).1 (g i).2 T := by
    dsimp only [M_A, M_B]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S) (fun i => fineLo (g i).1 (g i).2 T)]
    congr 1
    · refine Finset.prod_bij (fun r _ => r.1) (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun r _ => r.1) (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
  have hMAMB_lt_N : (M_A : ℝ) * (M_B : ℝ) ≤ (N : ℝ) := by
    rw [← Nat.cast_mul, hMAMB_eq]; exact_mod_cast hprod_lo_lt_N.le
  have hMA_lo : (N : ℝ) ^ (33 / 100 : ℝ) ≤ (M_A : ℝ) := hMA_eq ▸ hSA_lo
  have hMA_hi : (M_A : ℝ) < (N : ℝ) ^ (67 / 100 : ℝ) := hMA_eq ▸ hSA_hi
  have hMB_hi : (M_B : ℝ) ≤ (N : ℝ) ^ (67 / 100 : ℝ) := by
    have hMA_pos : (0 : ℝ) < (M_A : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hMA_lo
    have h1 : (M_B : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ (33 / 100 : ℝ) :=
      le_trans ((le_div_iff₀' hMA_pos).mpr hMAMB_lt_N)
        (div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hNpos _) hMA_lo)
    have h2 : (N : ℝ) / (N : ℝ) ^ (33 / 100 : ℝ) = (N : ℝ) ^ (67 / 100 : ℝ) := by
      have hadd : (N : ℝ) ^ (67 / 100 : ℝ) * (N : ℝ) ^ (33 / 100 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne']; exact hadd.symm
    linarith only [h1, h2]
  have hrat_lt2 : ∀ m : ℕ, m ≤ C.k → (1 + 2 / (T : ℝ)) ^ m < 2 := fun m hm =>
    (multi_fine_ratio_pow_bounds hN hT_lo (le_trans hm hkmax)).2.1
  have hsA_sub : sA ⊆ Finset.Ico M_A (M_A + M_A) := by
    intro u hu
    obtain ⟨xA, hxA, rfl⟩ := Finset.mem_image.mp hu
    have hlo : M_A ≤ ∏ i : ιA, xA i := Finset.prod_le_prod fun i _ =>
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hxA i)).1).1
    have hhi_R : ((∏ i : ιA, xA i : ℕ) : ℝ) < 2 * (M_A : ℝ) := by
      have hlo_mem : ∀ i : ιA, fineLo (g i.1).1 (g i.1).2 T ∈ fineCell (g i.1).1 (g i.1).2 T := fun i =>
        Finset.mem_Ico.mpr ⟨le_rfl, hlo_lt_hi i.1⟩
      have h1 : ((∏ i : ιA, xA i : ℕ) : ℝ) ≤ (1 + 2 / (T : ℝ)) ^ (Fintype.card ιA) * (M_A : ℝ) := by
        have hpow : (1 + 2 / (T : ℝ)) ^ (Fintype.card ιA) = ∏ _i : ιA, (1 + 2 / (T : ℝ)) := by simp
        dsimp only [M_A]; rw [Nat.cast_prod, Nat.cast_prod, hpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
          fineCell_ratio_le hT1 (hlo_mem i) (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hxA i)).1
      have hcardA : Fintype.card ιA ≤ C.k := by
        calc Fintype.card ιA = S.card := Fintype.card_coe S
          _ ≤ Fintype.card (Fin C.k) := Finset.card_le_univ S
          _ = C.k := Fintype.card_fin C.k
      have hMA_pos : (0 : ℝ) < (M_A : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hMA_lo
      exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right (hrat_lt2 _ hcardA) hMA_pos)
    have hhi : ∏ i : ιA, xA i < M_A + M_A := by
      have h2 : ((M_A + M_A : ℕ) : ℝ) = 2 * (M_A : ℝ) := by push_cast; ring
      rw [← h2] at hhi_R; exact_mod_cast hhi_R
    exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
  have hsB_sub : sB ⊆ Finset.Ico M_B (M_B + M_B) := by
    intro v hv
    obtain ⟨xB, hxB, rfl⟩ := Finset.mem_image.mp hv
    have hlo : M_B ≤ ∏ i : ιB, xB i := Finset.prod_le_prod fun i _ =>
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hxB i)).1).1
    have hhi_R : ((∏ i : ιB, xB i : ℕ) : ℝ) < 2 * (M_B : ℝ) := by
      have hlo_mem : ∀ i : ιB, fineLo (g i.1).1 (g i.1).2 T ∈ fineCell (g i.1).1 (g i.1).2 T := fun i =>
        Finset.mem_Ico.mpr ⟨le_rfl, hlo_lt_hi i.1⟩
      have h1 : ((∏ i : ιB, xB i : ℕ) : ℝ) ≤ (1 + 2 / (T : ℝ)) ^ (Fintype.card ιB) * (M_B : ℝ) := by
        have hpow : (1 + 2 / (T : ℝ)) ^ (Fintype.card ιB) = ∏ _i : ιB, (1 + 2 / (T : ℝ)) := by simp
        dsimp only [M_B]; rw [Nat.cast_prod, Nat.cast_prod, hpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
          fineCell_ratio_le hT1 (hlo_mem i) (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hxB i)).1
      have hcardB : Fintype.card ιB ≤ C.k := by
        dsimp only [ιB]; rw [Fintype.card_subtype_compl, Fintype.card_fin]; clear hN; omega
      have hMB_pos : (0 : ℝ) < (M_B : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ =>
        lt_of_lt_of_le (Nat.pow_pos (show (0 : ℕ) < 2 by decide)) (two_pow_le_fineLo _ _ _))
      exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right (hrat_lt2 _ hcardB) hMB_pos)
    have hhi : ∏ i : ιB, xB i < M_B + M_B := by
      have h2 : ((M_B + M_B : ℕ) : ℝ) = 2 * (M_B : ℝ) := by push_cast; ring
      rw [← h2] at hhi_R; exact_mod_cast hhi_R
    exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
  -- Pointwise multiplicity bounds `|a u| ≤ L1`, `|b v| ≤ L1` via `card_prime_tuples_prod_eq_le`
  have ha_le : ∀ u, |a u| ≤ L1 := fun u => by
    have hnn : 0 ≤ a u := Finset.sum_nonneg fun _ _ => zero_le_one
    rw [abs_of_nonneg hnn]
    dsimp only [a]; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcardA : Fintype.card ιA ≤ C.k := by
      calc Fintype.card ιA = S.card := Fintype.card_coe S
        _ ≤ Fintype.card (Fin C.k) := Finset.card_le_univ S
        _ = C.k := Fintype.card_fin C.k
    let eqv : Fin (Fintype.card ιA) ≃ ιA := (Fintype.equivFin ιA).symm
    let img := (boxA.filter (fun xA => ∏ i : ιA, xA i = u)).image (fun xA j => xA (eqv j))
    have hinj : (boxA.filter (fun xA => ∏ i : ιA, xA i = u)).card ≤ img.card := by
      refine Finset.card_le_card_of_injOn (fun xA j => xA (eqv j)) (fun x hx => Finset.mem_image_of_mem _ hx) ?_
      intro x₁ _ x₂ _ heq; funext i
      have := congrFun heq (eqv.symm i); simpa only [Equiv.apply_symm_apply] using this
    have hfac := card_prime_tuples_prod_eq_le (Fintype.card ιA) u img fun f hf => by
      obtain ⟨xA, hxA, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hxbox, hprod⟩ := Finset.mem_filter.mp hxA
      exact ⟨fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hxbox (eqv j))).2,
        by rw [Equiv.prod_comp eqv xA]; exact hprod⟩
    have hlog := multi_factorial_le_log hN (le_trans hcardA hkmax)
    have h1 : ((boxA.filter (fun xA => ∏ i : ιA, xA i = u)).card : ℝ) ≤ Real.log N :=
      le_trans (Nat.cast_le.mpr (le_trans hinj hfac)) hlog
    rw [hL1_def]; linarith only [h1]
  have hb_le : ∀ v, |b v| ≤ L1 := fun v => by
    have hnn : 0 ≤ b v := Finset.sum_nonneg fun _ _ => zero_le_one
    rw [abs_of_nonneg hnn]
    dsimp only [b]; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcardB : Fintype.card ιB ≤ C.k := by
      dsimp only [ιB]; rw [Fintype.card_subtype_compl, Fintype.card_fin]; clear hN; omega
    let eqv : Fin (Fintype.card ιB) ≃ ιB := (Fintype.equivFin ιB).symm
    let img := (boxB.filter (fun xB => ∏ i : ιB, xB i = v)).image (fun xB j => xB (eqv j))
    have hinj : (boxB.filter (fun xB => ∏ i : ιB, xB i = v)).card ≤ img.card := by
      refine Finset.card_le_card_of_injOn (fun xB j => xB (eqv j)) (fun x hx => Finset.mem_image_of_mem _ hx) ?_
      intro x₁ _ x₂ _ heq; funext i
      have := congrFun heq (eqv.symm i); simpa only [Equiv.apply_symm_apply] using this
    have hfac := card_prime_tuples_prod_eq_le (Fintype.card ιB) v img fun f hf => by
      obtain ⟨xB, hxB, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hxbox, hprod⟩ := Finset.mem_filter.mp hxB
      exact ⟨fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hxbox (eqv j))).2,
        by rw [Equiv.prod_comp eqv xB]; exact hprod⟩
    have hlog := multi_factorial_le_log hN (le_trans hcardB hkmax)
    have h1 : ((boxB.filter (fun xB => ∏ i : ιB, xB i = v)).card : ℝ) ≤ Real.log N :=
      le_trans (Nat.cast_le.mpr (le_trans hinj hfac)) hlog
    rw [hL1_def]; linarith only [h1]
  have hsA_card : (sA.card : ℝ) ≤ (M_A : ℝ) := by
    have h1 := Finset.card_le_card hsA_sub
    rw [Nat.card_Ico, show M_A + M_A - M_A = M_A by clear hN; omega] at h1
    exact_mod_cast h1
  have hsB_card : (sB.card : ℝ) ≤ (M_B : ℝ) := by
    have h1 := Finset.card_le_card hsB_sub
    rw [Nat.card_Ico, show M_B + M_B - M_B = M_B by clear hN; omega] at h1
    exact_mod_cast h1
  have hL1_ge1' : (1 : ℝ) ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  have hL2A : ∑ u ∈ sA, (a u) ^ 2 ≤ (M_A : ℝ) * L1 ^ 40 := by
    calc ∑ u ∈ sA, (a u) ^ 2 ≤ ∑ _u ∈ sA, L1 ^ 2 := Finset.sum_le_sum fun u _ => by
          rw [← sq_abs (a u)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_le u) 2
      _ = (sA.card : ℝ) * L1 ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_A : ℝ) * L1 ^ 40 := mul_le_mul hsA_card (pow_le_pow_right₀ hL1_ge1' (by decide)) (sq_nonneg _) (Nat.cast_nonneg _)
  have hL2B : ∑ v ∈ sB, (b v) ^ 2 ≤ (M_B : ℝ) * L1 ^ 40 := by
    calc ∑ v ∈ sB, (b v) ^ 2 ≤ ∑ _v ∈ sB, L1 ^ 2 := Finset.sum_le_sum fun v _ => by
          rw [← sq_abs (b v)]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_le v) 2
      _ = (sB.card : ℝ) * L1 ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_B : ℝ) * L1 ^ 40 := mul_le_mul hsB_card (pow_le_pow_right₀ hL1_ge1' (by decide)) (sq_nonneg _) (Nat.cast_nonneg _)
  have hL1B : ∑ v ∈ sB, |b v| ≤ (M_B : ℝ) * L1 ^ 10 := by
    calc ∑ v ∈ sB, |b v| ≤ ∑ _v ∈ sB, L1 := Finset.sum_le_sum fun v _ => hb_le v
      _ = (sB.card : ℝ) * L1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_B : ℝ) * L1 ^ 10 := mul_le_mul hsB_card
          (by simpa only [pow_one] using pow_le_pow_right₀ hL1_ge1' (by decide : 1 ≤ 10))
          (le_trans zero_le_one hL1_ge1') (Nat.cast_nonneg _)
  -- Low-conductor `charSum` bound via `charSum_prod_box_eq` + `prime_cell_charSum_bound`
  obtain ⟨i₀, hi₀S⟩ := hSne
  have hLow : ∀ k ∈ Finset.Icc 1 D, ∀ q ∈ Finset.Icc 2 ⌊(Real.log N) ^ (2_200_000 : ℝ)⌋₊,
      ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
        ‖charSum sA a k ψ‖ ≤
          (Nat.totient q : ℝ) * tau k * (M_A : ℝ) * L1 ^ 20 * (Real.log N) ^ (-(6_700_000 : ℝ)) := by
    intro k hk q hq ψ hψ
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    have : NeZero q := ⟨by clear hN; omega⟩
    have htau_nn : 0 ≤ tau k := by unfold tau; positivity
    have hprod_cs : charSum sA a k ψ = ∏ i : ιA, charSum (I_cell i.1) (fun _ => 1) k ψ := by
      have h1 := charSum_prod_box_eq (fun i : ιA => I_cell i.1) (fun _ _ => (1 : ℝ)) k ψ
      dsimp only at h1
      convert h1 using 2
      ext u; dsimp only [a]; refine Finset.sum_congr rfl fun _ _ => (Finset.prod_const_one).symm
    rw [hprod_cs, norm_prod]
    let i₀A : ιA := ⟨i₀, hi₀S⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀A)]
    have h0 : ‖charSum (I_cell i₀) (fun _ => 1) k ψ‖ ≤
        (Nat.totient q : ℝ) * (fineLo (g i₀).1 (g i₀).2 T : ℝ) * tau k * (Real.log N) ^ (-(6_700_000 : ℝ)) := by
      have hcs0 := prime_cell_charSum_bound hZ hN (hg_grid i₀) (h2e_lo i₀) (h2e_le_N i₀) hk_pos hq2 hψ
      have h2e_le_lo : ((2 ^ (g i₀).1 : ℕ) : ℝ) ≤ (fineLo (g i₀).1 (g i₀).2 T : ℝ) := by
        exact_mod_cast two_pow_le_fineLo (g i₀).1 (g i₀).2 T
      refine le_trans hcs0 ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2e_le_lo (Nat.cast_nonneg _)) htau_nn)
        (Real.rpow_nonneg hLpos.le _)
    have hrest : ∏ i ∈ Finset.univ.erase i₀A, ‖charSum (I_cell i.1) (fun _ => 1) k ψ‖ ≤
        ∏ i ∈ Finset.univ.erase i₀A, (fineLo (g i.1).1 (g i.1).2 T : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      unfold charSum
      calc ‖∑ n ∈ I_cell i.1, ((if n.Coprime k then (1 : ℝ) else 0 : ℝ) : ℂ) * ψ (n : ZMod q)‖
          ≤ ∑ n ∈ I_cell i.1, ‖((if n.Coprime k then (1 : ℝ) else 0 : ℝ) : ℂ) * ψ (n : ZMod q)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ I_cell i.1, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |if n.Coprime k then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
            have h2 : ‖ψ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
            calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = ((I_cell i.1).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (fineLo (g i.1).1 (g i.1).2 T : ℝ) := by
            have h1 : (I_cell i.1).card ≤ (fineCell (g i.1).1 (g i.1).2 T).card := Finset.card_filter_le _ _
            have h2 : (fineCell (g i.1).1 (g i.1).2 T).card ≤ fineLo (g i.1).1 (g i.1).2 T := by
              unfold fineCell; rw [Nat.card_Ico]
              have hhi2 := fineHi_le_two_pow_succ (e := (g i.1).1) (hg_lt_T i.1)
              have hlo2 := two_pow_le_fineLo (g i.1).1 (g i.1).2 T
              rw [pow_succ'] at hhi2; clear hN; omega
            exact_mod_cast le_trans h1 h2
    have hprod_lo : (fineLo (g i₀).1 (g i₀).2 T : ℝ) *
        ∏ i ∈ Finset.univ.erase i₀A, (fineLo (g i.1).1 (g i.1).2 T : ℝ) = (M_A : ℝ) := by
      dsimp only [M_A, i₀A]; rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i₀, hi₀S⟩)]
    have h0_nn : 0 ≤ (Nat.totient q : ℝ) * (fineLo (g i₀).1 (g i₀).2 T : ℝ) * tau k * (Real.log N) ^ (-(6_700_000 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) htau_nn) (Real.rpow_nonneg hLpos.le _)
    have hL20_ge1 : (1 : ℝ) ≤ L1 ^ 20 := one_le_pow₀ hL1_ge1'
    calc ‖charSum (I_cell i₀) (fun _ => 1) k ψ‖ *
          ∏ i ∈ Finset.univ.erase i₀A, ‖charSum (I_cell i.1) (fun _ => 1) k ψ‖
        ≤ ((Nat.totient q : ℝ) * (fineLo (g i₀).1 (g i₀).2 T : ℝ) * tau k * (Real.log N) ^ (-(6_700_000 : ℝ))) *
          (∏ i ∈ Finset.univ.erase i₀A, (fineLo (g i.1).1 (g i.1).2 T : ℝ)) :=
          mul_le_mul h0 hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) h0_nn
      _ = (Nat.totient q : ℝ) * tau k *
          ((fineLo (g i₀).1 (g i₀).2 T : ℝ) * ∏ i ∈ Finset.univ.erase i₀A, (fineLo (g i.1).1 (g i.1).2 T : ℝ)) *
          1 * (Real.log N) ^ (-(6_700_000 : ℝ)) := by ring
      _ = (Nat.totient q : ℝ) * tau k * (M_A : ℝ) * 1 * (Real.log N) ^ (-(6_700_000 : ℝ)) := by rw [hprod_lo]
      _ ≤ (Nat.totient q : ℝ) * tau k * (M_A : ℝ) * L1 ^ 20 * (Real.log N) ^ (-(6_700_000 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL20_ge1 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) htau_nn) (Nat.cast_nonneg _)))
            (Real.rpow_nonneg hLpos.le _)
  -- Apply `typeII_bilinear_box_bound_gen` with opaque `F0 = deepColumn.F`
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
  have hFpos : 0 < F0 := by
    rw [hF0, deepColumn_F_eq]; generalize ((10 : ℕ) ^ 13007) = k; exact ten_pow_pos k
  have hlogF : Real.log F0 ≤ (E 2 13008 : ℝ) := by rw [hF0]; exact log_deepF_le_E2_13008
  have hLA_ub : (M_A : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ) := by
    have h1 : (M_A : ℝ) ≤ (N : ℝ) ^ (69 / 100 : ℝ) :=
      le_trans hMA_hi.le (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
    have hnn : 0 ≤ (N : ℝ) ^ (69 / 100 : ℝ) := Real.rpow_nonneg hNpos.le _
    linarith only [h1, hnn]
  have hLB_ub : (M_B : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ) := by
    have h1 : (M_B : ℝ) ≤ (N : ℝ) ^ (69 / 100 : ℝ) :=
      le_trans hMB_hi (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
    have hnn : 0 ≤ (N : ℝ) ^ (69 / 100 : ℝ) := Real.rpow_nonneg hNpos.le _
    linarith only [h1, hnn]
  have hLprod : (M_A : ℝ) * (M_B : ℝ) ≤ 2 ^ 14 * (N : ℝ) := by linarith only [hMAMB_lt_N, hNpos]
  exact typeII_bilinear_box_bound_gen (M_A := M_A) (L_A := M_A) (M_B := M_B) (L_B := M_B)
    (R_exp := 2_200_000) (b_exp := 6_700_000) (out_exp := 2_140_000) (F := F0)
    hN hD hFpos hlogF (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun d => hF0 ▸ hlam d) hsA_sub hsB_sub hLA_ub hLB_ub hLprod hL2A hL2B hL1B hLow

/-! ### Case B interior box bound (`∃ i₀, fineLo (g i₀) ≥ N^{0.67}`) -/

open Classical in
/-- Case B interior box bound: when some coordinate `i₀` satisfies `fineLo (g i₀) ≥ N^{0.67}`,
`PrimeSeqHB.prime_mul_seq_error_bound` gives `≤ N / L^{2_140_000}`. -/
theorem multi_caseB_box_bound {N D T : ℕ} {C : PPChart}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hT_lo : (Real.log N) ^ (100 : ℝ) ≤ (T : ℝ))
    (hkmax : C.k ≤ deepColumn.kmax)
    (hlam : ∀ d, |C.lam d| ≤ deepColumn.F * tau d ^ 2)
    {g : Fin C.k → ℕ × ℕ}
    (hg_grid : ∀ i, g i ∈ fineGrid N T)
    (hg_ne : ∀ i, ((fineCell (g i).1 (g i).2 T).filter Nat.Prime).Nonempty)
    (hg_hi : ∏ i, (fineHi (g i).1 (g i).2 T - 1) < N)
    {i₀ : Fin C.k} (hbig : (N : ℝ) ^ (67 / 100 : ℝ) ≤ (fineLo (g i₀).1 (g i₀).2 T : ℝ)) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime),
          apDiscTerm N d (∏ i, t i)| ≤
      (N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 ≤ N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (Real.log N) ^ (100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    exact_mod_cast le_trans this hT_lo
  have hg_lt_T : ∀ i, (g i).2 < T := fun i => Finset.mem_range.mp (Finset.mem_product.mp (hg_grid i)).2
  have hlo_lt_hi : ∀ i, fineLo (g i).1 (g i).2 T < fineHi (g i).1 (g i).2 T := fun i => by
    obtain ⟨p, hp⟩ := hg_ne i
    have hcell := (Finset.mem_filter.mp hp).1
    exact lt_of_le_of_lt (Finset.mem_Ico.mp hcell).1 (Finset.mem_Ico.mp hcell).2
  -- Split off `i₀`
  let ιM := {i : Fin C.k // i ≠ i₀}
  let I_cell : Fin C.k → Finset ℕ := fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime
  set boxM := Fintype.piFinset (fun i : ιM => I_cell i.1)
  set M : ℕ := ∏ i : ιM, fineLo (g i.1).1 (g i.1).2 T
  set sM := boxM.image (fun y => ∏ i : ιM, y i)
  let β : ℕ → ℝ := fun m => ((boxM.filter (fun y => ∏ i : ιM, y i = m)).card : ℝ)
  set A : ℕ := fineLo (g i₀).1 (g i₀).2 T
  set B : ℕ := fineHi (g i₀).1 (g i₀).2 T
  have heq_sum :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ Fintype.piFinset I_cell, apDiscTerm N d (∏ i, t i) =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ m ∈ sM, β m * ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, apDiscTerm N d (m * p) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have hmaps : ∀ y ∈ boxM, (∏ i : ιM, y i) ∈ sM := fun y hy => Finset.mem_image_of_mem _ hy
    have hRHS : ∑ m ∈ sM, β m * ∑ p ∈ I_cell i₀, apDiscTerm N d (m * p) =
        ∑ y ∈ boxM, ∑ p ∈ I_cell i₀, apDiscTerm N d ((∏ i : ιM, y i) * p) := by
      have h1 : ∀ m ∈ sM, β m * ∑ p ∈ I_cell i₀, apDiscTerm N d (m * p) =
          ∑ y ∈ boxM.filter (fun y => ∏ i : ιM, y i = m), ∑ p ∈ I_cell i₀, apDiscTerm N d ((∏ i : ιM, y i) * p) := by
        intro m _
        dsimp only [β]
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl h1]
      exact Finset.sum_fiberwise_of_maps_to (g := fun y : ιM → ℕ => ∏ i : ιM, y i) hmaps _
    change _ = ∑ m ∈ sM, β m * ∑ p ∈ I_cell i₀, apDiscTerm N d (m * p)
    rw [hRHS, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun t => (fun i : ιM => t i.1, t i₀))
      (fun yp i => if h : i = i₀ then yp.2 else yp.1 ⟨i, h⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ht i.1,
         Fintype.mem_piFinset.mp ht i₀⟩
    · intro yp hyp
      obtain ⟨hy, hp⟩ := Finset.mem_product.mp hyp
      refine Fintype.mem_piFinset.mpr fun i => ?_
      split_ifs with h
      · subst h; exact hp
      · exact Fintype.mem_piFinset.mp hy ⟨i, h⟩
    · intro t _; funext i; dsimp only; split_ifs with h
      · subst h; rfl
      · rfl
    · intro yp _; ext1
      · funext i; simp [i.2]
      · simp
    · intro t _
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i₀), mul_comm]
      congr 1
      refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
  change |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
      ∑ t ∈ Fintype.piFinset I_cell, apDiscTerm N d (∏ i, t i)| ≤ _
  rw [heq_sum]
  -- Verify all hypotheses of `prime_mul_seq_error_bound`
  have hM1 : 1 ≤ M := Finset.one_le_prod fun i _ =>
    le_trans (Nat.one_le_pow _ 2 (by decide)) (two_pow_le_fineLo _ _ _)
  have hMA_prod : M * A = ∏ i : Fin C.k, fineLo (g i).1 (g i).2 T := by
    dsimp only [M, A]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => fineLo (g i).1 (g i).2 T) (Finset.mem_univ i₀), mul_comm]
    congr 1
    refine Finset.prod_bij (fun r _ => r.1) (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hMA_lt_N : M * A < N := by
    rw [hMA_prod]
    exact lt_of_le_of_lt (Finset.prod_le_prod fun i _ => by have := hlo_lt_hi i; clear hN; omega) hg_hi
  have hM_ub : (M : ℝ) ≤ (N : ℝ) ^ (33 / 100 : ℝ) := by
    have hMA_R : (M : ℝ) * (A : ℝ) ≤ (N : ℝ) := by rw [← Nat.cast_mul]; exact_mod_cast hMA_lt_N.le
    have hA_pos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hbig
    have h1 : (M : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ (67 / 100 : ℝ) :=
      le_trans ((le_div_iff₀ hA_pos).mpr hMA_R) (div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hNpos _) hbig)
    have h2 : (N : ℝ) / (N : ℝ) ^ (67 / 100 : ℝ) = (N : ℝ) ^ (33 / 100 : ℝ) := by
      have hadd : (N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (67 / 100 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne']; exact hadd.symm
    linarith only [h1, h2]
  have hsM : ∀ m ∈ sM, M ≤ m ∧ m < 2 * M := by
    intro m hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨Finset.prod_le_prod fun i _ => (Finset.mem_Ico.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1).1, ?_⟩
    have hlo_mem : ∀ i : ιM, fineLo (g i.1).1 (g i.1).2 T ∈ fineCell (g i.1).1 (g i.1).2 T := fun i =>
      Finset.mem_Ico.mpr ⟨le_rfl, hlo_lt_hi i.1⟩
    have hcardM : Fintype.card ιM ≤ 20900 := by
      dsimp only [ιM]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have : C.k ≤ 20900 := hkmax; clear hN; omega
    have h1 : ((∏ i : ιM, y i : ℕ) : ℝ) ≤ (1 + 2 / (T : ℝ)) ^ (Fintype.card ιM) * (M : ℝ) := by
      have hpow : (1 + 2 / (T : ℝ)) ^ (Fintype.card ιM) = ∏ _i : ιM, (1 + 2 / (T : ℝ)) := by simp
      dsimp only [M]; rw [Nat.cast_prod, Nat.cast_prod, hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
        fineCell_ratio_le hT1 (hlo_mem i) (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1
    have hlt2 := (multi_fine_ratio_pow_bounds hN hT_lo hcardM).2.1
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hltR : ((∏ i : ιM, y i : ℕ) : ℝ) < ((2 * M : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hlt2 hMpos)
    exact_mod_cast hltR
  have hβ_pt : ∀ m ∈ sM, |β m| ≤ Real.log N := by
    intro m _
    dsimp only [β]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hcardM : Fintype.card ιM ≤ 20900 := by
      dsimp only [ιM]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have : C.k ≤ 20900 := hkmax; clear hN; omega
    let eqv : Fin (Fintype.card ιM) ≃ ιM := (Fintype.equivFin ιM).symm
    let img := (boxM.filter (fun y => ∏ i : ιM, y i = m)).image (fun y j => y (eqv j))
    have hinj : (boxM.filter (fun y => ∏ i : ιM, y i = m)).card ≤ img.card := by
      refine Finset.card_le_card_of_injOn (fun y j => y (eqv j)) (fun y hy => Finset.mem_image_of_mem _ hy) ?_
      intro y₁ _ y₂ _ heq; funext i
      have := congrFun heq (eqv.symm i); simpa only [Equiv.apply_symm_apply] using this
    have hfac := card_prime_tuples_prod_eq_le (Fintype.card ιM) m img fun f hf => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hybox, hprod⟩ := Finset.mem_filter.mp hy
      exact ⟨fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hybox (eqv j))).2,
        by rw [Equiv.prod_comp eqv y]; exact hprod⟩
    exact le_trans (Nat.cast_le.mpr (le_trans hinj hfac)) (multi_factorial_le_log hN hcardM)
  have hβ_sum : ∑ m ∈ sM, |β m| ≤ 2 * (M : ℝ) := by
    have hsum_eq : ∑ m ∈ sM, |β m| = (boxM.card : ℝ) := by
      have h1 : ∀ m ∈ sM, |β m| = ((boxM.filter (fun y => ∏ i : ιM, y i = m)).card : ℝ) := fun m _ =>
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [Finset.sum_congr rfl h1, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
        (f := fun y : ιM → ℕ => ∏ i : ιM, y i) (fun y hy => Finset.mem_image_of_mem _ hy)]
    rw [hsum_eq]
    have hbox_le_M : boxM.card ≤ M := by
      dsimp only [boxM, M]; rw [Fintype.card_piFinset]
      refine Finset.prod_le_prod fun i _ => ?_
      have h1 : (I_cell i.1).card ≤ (fineCell (g i.1).1 (g i.1).2 T).card := Finset.card_filter_le _ _
      have h2 : (fineCell (g i.1).1 (g i.1).2 T).card ≤ fineLo (g i.1).1 (g i.1).2 T := by
        unfold fineCell; rw [Nat.card_Ico]
        have hhi2 := fineHi_le_two_pow_succ (e := (g i.1).1) (hg_lt_T i.1)
        have hlo2 := two_pow_le_fineLo (g i.1).1 (g i.1).2 T
        rw [pow_succ'] at hhi2; clear hN; omega
      exact le_trans h1 h2
    have hMR : (boxM.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hbox_le_M
    linarith only [hMR, Nat.cast_nonneg (α := ℝ) M]
  have hA_lo : (N : ℝ) ^ (66 / 100 : ℝ) ≤ (A : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) hbig
  have hB_le : B ≤ N := by
    have hge1 : ∀ i : Fin C.k, 1 ≤ fineHi (g i).1 (g i).2 T - 1 := fun i => by
      have h1 : 1 ≤ fineLo (g i).1 (g i).2 T :=
        le_trans (Nat.one_le_pow _ 2 (by decide)) (two_pow_le_fineLo _ _ _)
      have h2 := hlo_lt_hi i; clear hN; omega
    have hdiv : B - 1 ≤ ∏ i, (fineHi (g i).1 (g i).2 T - 1) :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => hge1 i)
        (Finset.dvd_prod_of_mem (fun i => fineHi (g i).1 (g i).2 T - 1) (Finset.mem_univ i₀))
    have hltN : B - 1 < N := lt_of_le_of_lt hdiv hg_hi
    have h1 := hlo_lt_hi i₀
    clear hN; omega
  have hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ) := by
    have hB_le_2A : B ≤ 2 * A := by
      have hhi2 := fineHi_le_two_pow_succ (e := (g i₀).1) (hg_lt_T i₀)
      have hlo2 := two_pow_le_fineLo (g i₀).1 (g i₀).2 T
      rw [pow_succ'] at hhi2; dsimp only [A, B]; clear hN; omega
    have h1 : M * B ≤ 2 * (M * A) := by
      calc M * B ≤ M * (2 * A) := Nat.mul_le_mul_left M hB_le_2A
        _ = 2 * (M * A) := by ring
    exact_mod_cast le_trans h1 (Nat.mul_le_mul_left 2 hMA_lt_N.le)
  have hprod_lt : ∀ m ∈ sM, ∀ n ∈ Finset.Ico A B, m * n < N := by
    intro m hm n hn
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
    have h1 : ∏ i : ιM, y i ≤ ∏ i : ιM, (fineHi (g i.1).1 (g i.1).2 T - 1) :=
      Finset.prod_le_prod fun i _ => by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).1).2; clear hN; omega
    have h2 : n ≤ B - 1 := by have := (Finset.mem_Ico.mp hn).2; clear hN; omega
    have h3 : (∏ i : ιM, (fineHi (g i.1).1 (g i.1).2 T - 1)) * (B - 1) =
        ∏ i : Fin C.k, (fineHi (g i).1 (g i).2 T - 1) := by
      dsimp only [B]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => fineHi (g i).1 (g i).2 T - 1) (Finset.mem_univ i₀), mul_comm]
      congr 1
      refine Finset.prod_bij (fun r _ => r.1) (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    exact lt_of_le_of_lt (by rw [← h3]; exact Nat.mul_le_mul h1 h2) hg_hi
  exact prime_mul_seq_error_bound hZ hN hD hlam hM1 hM_ub hsM hβ_pt hβ_sum hA_lo hB_le hMB hprod_lt

/-! ### Main multi-prime theorem: `transferPP_deep_multi` -/

open Classical in
/-- Multi-prime (`2 ≤ C.k ≤ 20900`) case of `TransferPPStatement deepColumn`, proved
unconditionally from `DirichletZeroTheorem`. -/
theorem transferPP_deep_multi {N : ℕ} {C : PPChart}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hk2 : 2 ≤ C.k) (hkmax : C.k ≤ deepColumn.kmax)
    (hmin : ∀ t : Fin C.k → ℕ, C.region.mem N t → ∀ i, (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ))
    (hwalls : C.region.walls.length ≤ deepColumn.walls)
    (hadm : ∀ a ∈ C.atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hnorm : C.norm ≤ deepColumn.F) :
    |C.error N| ≤ (N : ℝ) / (Real.log N) ^ 10 := by
  set D : ℕ := ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊ with hD_def
  set T : ℕ := ⌈(Real.log N) ^ (100 : ℝ)⌉₊
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hT_lo : (Real.log N) ^ (100 : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (Real.log N) ^ (100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    exact_mod_cast le_trans this hT_lo
  have hlam : ∀ d, |C.lam d| ≤ deepColumn.F * tau d ^ 2 := fun d =>
    le_trans (abs_lam_le_norm_mul_tau_sq C hadm d)
      (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  rw [ppChart_error_eq_sum_D hN hD_def hadm]
  -- Partition `T_set` across `G_all = (fineGrid N T)^k`, dropping empty boxes
  set G_all := Fintype.piFinset (fun _ : Fin C.k => fineGrid N T)
  let boxT : (Fin C.k → ℕ × ℕ) → Finset (Fin C.k → ℕ) := fun g =>
    (Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime)).filter
      (fun t => C.region.mem N t ∧ ∏ i, t i < N)
  have hpart :
      (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
        (fun t => C.region.mem N t ∧ ∏ i, t i < N) = G_all.biUnion boxT := by
    ext t
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_biUnion, boxT, G_all]
    constructor
    · rintro ⟨ht_pi, hmem, hprod⟩
      have hex : ∀ i : Fin C.k, ∃ p ∈ fineGrid N T, t i ∈ fineCell p.1 p.2 T := fun i =>
        exists_mem_fineGrid hT1 (ht_pi i).2.one_le (ht_pi i).1.le
      choose g hg_mem hg_cell using hex
      exact ⟨g, hg_mem, fun i => ⟨hg_cell i, (ht_pi i).2⟩, hmem, hprod⟩
    · rintro ⟨g, _, ht_box, hmem, hprod⟩
      refine ⟨fun i => ⟨?_, (ht_box i).2⟩, hmem, hprod⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd (Finset.prod_pos fun j _ => (ht_box j).2.pos)
        (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) hprod
  have hdisj : Set.PairwiseDisjoint (G_all : Set (Fin C.k → ℕ × ℕ)) boxT := by
    intro g₁ hg₁ g₂ hg₂ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    apply hne; funext i
    have h1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht₁).1 i)).1
    have h2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht₂).1 i)).1
    by_contra hne_i
    exact Finset.disjoint_left.mp (fineCell_pairwiseDisjoint N T
      (Fintype.mem_piFinset.mp hg₁ i) (Fintype.mem_piFinset.mp hg₂ i) hne_i) h1 h2
  -- Restrict to `G_ne` (nonempty prime cells in every coordinate), then split into `G_bdry` and `G_int`
  set G_ne := G_all.filter (fun g => ∀ i, ((fineCell (g i).1 (g i).2 T).filter Nat.Prime).Nonempty)
  let isBdry : (Fin C.k → ℕ × ℕ) → Prop := fun g =>
    (∃ t' ∈ Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime), ¬ C.region.mem N t') ∨
    N ≤ ∏ i, (fineHi (g i).1 (g i).2 T - 1) ∨
    ((∏ i, fineLo (g i).1 (g i).2 T : ℕ) : ℝ) < (N : ℝ) / (Real.log N) ^ (108 : ℝ)
  set G_bdry := G_ne.filter isBdry
  set G_int := G_ne.filter (fun g => ¬ isBdry g)
  have hsplit_sum :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
            (fun t => C.region.mem N t ∧ ∏ i, t i < N), apDiscTerm N d (∏ i, t i) =
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ g ∈ G_bdry, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)) +
      (∑ g ∈ G_int, ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)) := by
    rw [hpart]
    have hinner : ∀ d, ∑ t ∈ G_all.biUnion boxT, apDiscTerm N d (∏ i, t i) =
        (∑ g ∈ G_bdry, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)) +
        (∑ g ∈ G_int, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)) := by
      intro d
      rw [Finset.sum_biUnion hdisj]
      have hdrop : ∑ g ∈ G_all, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i) =
          ∑ g ∈ G_ne, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot => ?_
        have hnot_ne : ¬ ∀ i, ((fineCell (g i).1 (g i).2 T).filter Nat.Prime).Nonempty :=
          fun h => hnot (Finset.mem_filter.mpr ⟨hg, h⟩)
        push Not at hnot_ne
        obtain ⟨i, hi_emp⟩ := hnot_ne
        have hemp : boxT g = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t ht
          have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 i
          rw [hi_emp] at hmem; exact Finset.notMem_empty _ hmem
        rw [hemp, Finset.sum_empty]
      rw [hdrop]
      exact (Finset.sum_filter_add_sum_filter_not G_ne isBdry _).symm
    simp_rw [hinner, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsplit_sum]
  -- Bound 1: boundary boxes (`≤ N / (2 * L^10)`) via `multi_bdry_error_bound`
  have hbdry_le : |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
      ∑ g ∈ G_bdry, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)| ≤
      (N : ℝ) / (2 * (Real.log N) ^ 10) :=
    multi_bdry_error_bound hN hD_def hT_lo (by clear hN; omega) hkmax hmin hwalls hadm hnorm G_bdry
      (fun g hg => ⟨fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1 i,
        (Finset.mem_filter.mp hg).2⟩)
  -- Bound 2: interior boxes (`≤ N / (2 * L^10)`) via Case A + Case B
  have heach_int : ∀ g ∈ G_int,
      |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)| ≤
      (N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ) := by
    intro g hg
    obtain ⟨hg_ne', hnot_bdry⟩ := Finset.mem_filter.mp hg
    obtain ⟨hg_all, hg_ne⟩ := Finset.mem_filter.mp hg_ne'
    have hg_grid : ∀ i, g i ∈ fineGrid N T := fun i => Fintype.mem_piFinset.mp hg_all i
    dsimp only [isBdry] at hnot_bdry
    push Not at hnot_bdry
    obtain ⟨hg_mem, hg_hi, hg_lo⟩ := hnot_bdry
    have hfilt : boxT g = Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime) := by
      dsimp only [boxT]
      refine Finset.filter_true_of_mem fun t ht => ⟨hg_mem t ht, ?_⟩
      exact lt_of_le_of_lt (Finset.prod_le_prod fun i _ => by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1).2; clear hN; omega) hg_hi
    rw [hfilt]
    by_cases hA : ∀ i, (fineLo (g i).1 (g i).2 T : ℝ) < (N : ℝ) ^ (67 / 100 : ℝ)
    · exact multi_caseA_box_bound hZ hN hD_def hT_lo hkmax hmin hlam hg_grid hg_ne hg_mem hg_hi hg_lo hA
    · push Not at hA
      obtain ⟨i₀, hbig⟩ := hA
      exact multi_caseB_box_bound hZ hN hD_def hT_lo hkmax hlam hg_grid hg_ne hg_hi hbig
  -- Count `G_int.card ≤ (Real.log N) ^ (2_110_901 : ℝ)`
  have hcard_int : (G_int.card : ℝ) ≤ (Real.log N) ^ (2_110_901 : ℝ) := by
    have hsub : G_int.card ≤ G_all.card :=
      Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hpi : G_all.card = (fineGrid N T).card ^ C.k := by
      dsimp only [G_all]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfg : ((fineGrid N T).card : ℝ) ≤ 8 * (Real.log N) ^ (101 : ℝ) := by
      have h1 := card_fineGrid_le (N := N) (T := T) (by clear hN; omega)
      have hT_ub : (T : ℝ) ≤ 2 * (Real.log N) ^ (100 : ℝ) := by
        have hceil : (T : ℝ) < (Real.log N) ^ (100 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hge1 : (1 : ℝ) ≤ (Real.log N) ^ (100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        linarith only [hceil, hge1]
      have h2L : 2 * (1 + Real.log N) ≤ 4 * Real.log N := by linarith only [hL1000]
      calc ((fineGrid N T).card : ℝ)
          ≤ 2 * (1 + Real.log N) * (T : ℝ) := h1
        _ ≤ (4 * Real.log N) * (2 * (Real.log N) ^ (100 : ℝ)) :=
            mul_le_mul h2L hT_ub (Nat.cast_nonneg _) (by positivity)
        _ = 8 * ((Real.log N) ^ (1 : ℝ) * (Real.log N) ^ (100 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 8 * (Real.log N) ^ (101 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    have h8k := multi_eight_pow_le_log hN hkmax
    have hLk : ((Real.log N) ^ (101 : ℝ)) ^ C.k ≤ (Real.log N) ^ (2_110_900 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have hkR : (C.k : ℝ) ≤ 20900 := by exact_mod_cast hkmax
      linarith only [hkR]
    calc (G_int.card : ℝ) ≤ ((fineGrid N T).card : ℝ) ^ C.k := by
          rw [← Nat.cast_pow, ← hpi]; exact_mod_cast hsub
      _ ≤ (8 * (Real.log N) ^ (101 : ℝ)) ^ C.k := pow_le_pow_left₀ (Nat.cast_nonneg _) hfg C.k
      _ = (8 : ℝ) ^ C.k * ((Real.log N) ^ (101 : ℝ)) ^ C.k := mul_pow _ _ C.k
      _ ≤ Real.log N * (Real.log N) ^ (2_110_900 : ℝ) := mul_le_mul h8k hLk (by positivity) hLpos.le
      _ = (Real.log N) ^ (2_110_901 : ℝ) := by
          rw [show (2_110_901 : ℝ) = 1 + 2_110_900 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  have hint_le : |∑ g ∈ G_int, ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
      ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)| ≤
      (N : ℝ) / (2 * (Real.log N) ^ 10) := by
    calc |∑ g ∈ G_int, _|
        ≤ ∑ g ∈ G_int, |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
            ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ G_int, (N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ) := Finset.sum_le_sum heach_int
      _ = (G_int.card : ℝ) * ((N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log N) ^ (2_110_901 : ℝ) * ((N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_int (by positivity)
      _ ≤ (N : ℝ) / (2 * (Real.log N) ^ 10) := by
          rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (mul_pos (by norm_num) (real_pow_pos hLpos 10))]
          have hpow : (Real.log N) ^ (2_140_000 : ℝ) =
              (Real.log N) ^ (29_089 : ℝ) * (Real.log N) ^ (2_110_901 : ℝ) * (Real.log N) ^ 10 := by
            rw [← Real.rpow_natCast (Real.log N) 10, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
          have h2le : (2 : ℝ) ≤ (Real.log N) ^ (29_089 : ℝ) := by
            have h1 : (Real.log N) ^ (1 : ℝ) ≤ (Real.log N) ^ (29_089 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
            rw [Real.rpow_one] at h1; linarith only [h1, hL1000]
          rw [hpow]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le hNpos.le)
            (mul_nonneg (Real.rpow_nonneg hLpos.le (2_110_901 : ℝ)) (pow_nonneg hLpos.le 10))
          linarith only [hm,
            show (Real.log N) ^ (2_110_901 : ℝ) * (N : ℝ) * (2 * (Real.log N) ^ 10) =
              2 * (N : ℝ) * ((Real.log N) ^ (2_110_901 : ℝ) * (Real.log N) ^ 10) by ring,
            show (N : ℝ) * ((Real.log N) ^ (29_089 : ℝ) * (Real.log N) ^ (2_110_901 : ℝ) * (Real.log N) ^ 10) =
              (Real.log N) ^ (29_089 : ℝ) * (N : ℝ) * ((Real.log N) ^ (2_110_901 : ℝ) * (Real.log N) ^ 10) by ring]
  have hhalf : (N : ℝ) / (2 * (Real.log N) ^ 10) + (N : ℝ) / (2 * (Real.log N) ^ 10) =
      (N : ℝ) / (Real.log N) ^ 10 := by
    rw [← add_div, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  linarith only [abs_add_le
    (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
      ∑ g ∈ G_bdry, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i))
    (∑ g ∈ G_int, ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
      ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)),
    hbdry_le, hint_le, hhalf]

end GoldbachBelowTwo.Distribution.TransferPP
