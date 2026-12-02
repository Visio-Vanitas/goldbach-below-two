import GoldbachBelowTwo.Distribution.TransferPP.HBTypeI

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Unified Heath–Brown prime-times-sequence progression error bound

Layer 2c: assembles `HBTuple` + `HBTypeI` + `FineGrid.typeII_bilinear_box_bound_gen` into:
* `charSum_prod_box_eq`: general product factoring of `charSum` over a Cartesian product box
  `Fintype.piFinset I` (reused in both `PrimeSeqHB` and `MultiBox`).
* `hb_greedy_split`: greedy subset partition of `{0..m-1}` preserving a distinguished coordinate.
* `hb_typeII_interior_box_bound`: Type II interior fine-grid box bound `≤ N / L^{28_000_000}`.
* `prime_mul_seq_error_bound`: unified bound `≤ N / L^{2_140_000}` for
  `∑_d lam d * ∑_{m ∈ sM} β m * ∑_{p ∈ Ico A B, p.Prime} apDiscTerm N d (m * p)`.
-/

open Finset Real ArithmeticFunction
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### General `charSum` product factoring over a Cartesian box -/

open Classical in
/-- Pushing forward a product weight `∏ r, f r (x r)` on `box = Fintype.piFinset I` along
`x ↦ ∏ r, x r` turns `charSum` into the product of the 1D `charSum`s. -/
theorem charSum_prod_box_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ι → Finset ℕ) (f : ι → ℕ → ℝ) (k : ℕ) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    let box := Fintype.piFinset I
    let sA := box.image (fun x => ∏ r : ι, x r)
    let a : ℕ → ℝ := fun u => ∑ x ∈ box.filter (fun x => ∏ r : ι, x r = u), ∏ r : ι, f r (x r)
    charSum sA a k ψ = ∏ r : ι, charSum (I r) (f r) k ψ := by
  intro box sA a
  unfold charSum
  have hmaps : ∀ x ∈ box, (∏ r : ι, x r) ∈ sA := fun x hx => Finset.mem_image_of_mem _ hx
  have hterm : ∀ u ∈ sA,
      ((if u.Coprime k then a u else 0 : ℝ) : ℂ) * ψ (u : ZMod q) =
      ∑ x ∈ box.filter (fun x => ∏ r : ι, x r = u),
        ((if (∏ r : ι, x r).Coprime k then ∏ r : ι, f r (x r) else 0 : ℝ) : ℂ) *
          ψ ((∏ r : ι, x r : ℕ) : ZMod q) := by
    intro u _
    by_cases hcop : u.Coprime k
    · rw [ite_eq_left hcop]
      dsimp only [a]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxu : ∏ r : ι, x r = u := (Finset.mem_filter.mp hx).2
      rw [hxu, ite_eq_left hcop]
    · rw [ite_eq_right hcop, Complex.ofReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxu : ∏ r : ι, x r = u := (Finset.mem_filter.mp hx).2
      rw [hxu, ite_eq_right hcop, Complex.ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  have hfib : ∑ u ∈ sA, ∑ x ∈ box.filter (fun x => ∏ r : ι, x r = u),
        ((if (∏ r : ι, x r).Coprime k then ∏ r : ι, f r (x r) else 0 : ℝ) : ℂ) *
          ψ ((∏ r : ι, x r : ℕ) : ZMod q) =
      ∑ x ∈ box, ((if (∏ r : ι, x r).Coprime k then ∏ r : ι, f r (x r) else 0 : ℝ) : ℂ) *
          ψ ((∏ r : ι, x r : ℕ) : ZMod q) :=
    Finset.sum_fiberwise_of_maps_to (g := fun x : ι → ℕ => ∏ r : ι, x r) hmaps _
  rw [hfib]
  have hfac : ∀ x ∈ box,
      ((if (∏ r : ι, x r).Coprime k then ∏ r : ι, f r (x r) else 0 : ℝ) : ℂ) *
        ψ ((∏ r : ι, x r : ℕ) : ZMod q) =
      ∏ r : ι, ((if (x r).Coprime k then f r (x r) else 0 : ℝ) : ℂ) * ψ (x r : ZMod q) := by
    intro x _
    rw [Finset.prod_mul_distrib]
    congr 1
    · by_cases hcop : (∏ r : ι, x r).Coprime k
      · have hall : ∀ r : ι, (x r).Coprime k := fun r =>
          (Nat.coprime_prod_left_iff.mp hcop) r (Finset.mem_univ r)
        rw [ite_eq_left hcop, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun r _ => by rw [ite_eq_left (hall r)]
      · rw [ite_eq_right hcop, Complex.ofReal_zero]
        have hex : ∃ r : ι, ¬ (x r).Coprime k := by
          by_contra hall
          push Not at hall
          exact hcop (Nat.coprime_prod_left_iff.mpr fun r _ => hall r)
        obtain ⟨r, hr⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [ite_eq_right hr, Complex.ofReal_zero])
    · rw [Nat.cast_prod, map_prod]
  rw [Finset.sum_congr rfl hfac]
  exact (Finset.prod_univ_sum (t := I) (f := fun r n =>
    ((if n.Coprime k then f r n else 0 : ℝ) : ℂ) * ψ (n : ZMod q))).symm

/-! ### Greedy subset partition for Type II boxes -/

/-- Given `u : Fin m → ℝ` with `1 ≤ u r < X^{0.36}` for all `r`, `X^{0.65} ≤ ∏ r, u r`,
and a distinguished coordinate `r₀`, there exists `S ⊆ univ` with `r₀ ∈ S` and
`X^{0.32} ≤ ∏ r ∈ S, u r < X^{0.68}`. -/
theorem hb_greedy_split {m : ℕ} {X : ℝ} (hX1 : 1 < X) {u : Fin m → ℝ}
    (hu_lo : ∀ r, 1 ≤ u r) (hu_hi : ∀ r, u r < X ^ (36 / 100 : ℝ))
    (hprod : X ^ (65 / 100 : ℝ) ≤ ∏ r : Fin m, u r) (r₀ : Fin m) :
    ∃ S : Finset (Fin m), r₀ ∈ S ∧
      X ^ (32 / 100 : ℝ) ≤ ∏ r ∈ S, u r ∧ ∏ r ∈ S, u r < X ^ (68 / 100 : ℝ) := by
  have hXpos : 0 < X := lt_trans zero_lt_one hX1
  have hstep : ∀ k : ℕ, ∀ S : Finset (Fin m),
      (Finset.univ \ S).card = k → r₀ ∈ S → ∏ r ∈ S, u r < X ^ (68 / 100 : ℝ) →
      ∃ T : Finset (Fin m), r₀ ∈ T ∧
        X ^ (32 / 100 : ℝ) ≤ ∏ r ∈ T, u r ∧ ∏ r ∈ T, u r < X ^ (68 / 100 : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro S hcard hr0 hlt
      have hS_univ : S = Finset.univ := by
        have h0 : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hcard
        ext r; simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        have : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩
        rw [h0] at this; exact Finset.notMem_empty r this
      have hge : X ^ (32 / 100 : ℝ) ≤ ∏ r ∈ S, u r := by
        rw [hS_univ]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)) hprod
      exact ⟨S, hr0, hge, hlt⟩
    | succ k ih =>
      intro S hcard hr0 hlt
      by_cases hge : X ^ (32 / 100 : ℝ) ≤ ∏ r ∈ S, u r
      · exact ⟨S, hr0, hge, hlt⟩
      · push Not at hge
        have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨r, hr⟩ := hne
        have hr_not : r ∉ S := (Finset.mem_sdiff.mp hr).2
        let S' := insert r S
        have hcard' : (Finset.univ \ S').card = k := by
          have heq : Finset.univ \ S' = (Finset.univ \ S).erase r := by
            ext x; simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_insert, not_or, Finset.mem_erase]
          rw [heq, Finset.card_erase_of_mem hr, hcard]; omega
        have hr0' : r₀ ∈ S' := Finset.mem_insert_of_mem hr0
        have hprod' : ∏ i ∈ S', u i < X ^ (68 / 100 : ℝ) := by
          rw [Finset.prod_insert hr_not]
          have hnn : 0 ≤ ∏ i ∈ S, u i := Finset.prod_nonneg fun i _ => le_trans zero_le_one (hu_lo i)
          have hmul : u r * ∏ i ∈ S, u i < X ^ (36 / 100 : ℝ) * X ^ (32 / 100 : ℝ) :=
            mul_lt_mul'' (hu_hi r) hge (le_trans zero_le_one (hu_lo r)) hnn
          have hadd : X ^ (36 / 100 : ℝ) * X ^ (32 / 100 : ℝ) = X ^ (68 / 100 : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          linarith only [hmul, hadd]
        exact ih S' hcard' hr0' hprod'
  have hlt0 : ∏ r ∈ ({r₀} : Finset (Fin m)), u r < X ^ (68 / 100 : ℝ) := by
    rw [Finset.prod_singleton]
    exact lt_of_lt_of_le (hu_hi r₀) (Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num))
  exact hstep _ {r₀} rfl (Finset.mem_singleton_self r₀) hlt0

/-! ### Type II interior fine-grid box bound -/

open Classical in
/-- Single Type II interior fine-grid box bound: `≤ N / L^{28_000_000}`. -/
theorem hb_typeII_interior_box_bound {N D A B t M j T_HB : ℕ}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    {lam β : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ deepColumn.F * tau d ^ 2)
    {sM : Finset ℕ} (hM1 : 1 ≤ M)
    (hsM : ∀ m ∈ sM, M ≤ m ∧ m < 2 * M)
    (hβ_pt : ∀ m ∈ sM, |β m| ≤ Real.log N)
    (hA_lo : (N : ℝ) ^ (66 / 100 : ℝ) ≤ (A : ℝ))
    (htB : t ≤ B) (hB_le : B ≤ N) (hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ))
    {g : Fin (2 * j) → ℕ × ℕ}
    (hg_grid : ∀ r, g r ∈ fineGrid N T_HB)
    (hg_ne : ∀ r, (fineCell (g r).1 (g r).2 T_HB).Nonempty)
    (hg_lo : A ≤ ∏ r, fineLo (g r).1 (g r).2 T_HB)
    (hg_hi : ∏ r, (fineHi (g r).1 (g r).2 T_HB - 1) < t)
    (hg_small : ∀ r, ((2 ^ (g r).1 : ℕ) : ℝ) < (N : ℝ) ^ (36 / 100 : ℝ)) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m *
          ∑ x ∈ Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB),
            (∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
              apDiscTerm N d (m * ∏ r, x r)| ≤
      (N : ℝ) / (Real.log N) ^ (28_000_000 : ℝ) := by
  set Z : ℝ := (2 * N : ℝ) ^ ((1 : ℝ) / 3)
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1_pos : 0 < L1 := by rw [hL1_def]; linarith only [hLpos]
  let e : Fin (2 * j) → ℕ := fun r => (g r).1
  have hg_lt_T : ∀ r, (g r).2 < T_HB := fun r =>
    Finset.mem_range.mp (Finset.mem_product.mp (hg_grid r)).2
  have hlo_lt_hi : ∀ r, fineLo (g r).1 (g r).2 T_HB < fineHi (g r).1 (g r).2 T_HB := fun r => by
    obtain ⟨x, hx⟩ := hg_ne r
    exact lt_of_le_of_lt (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2
  have hhi_le_N : ∀ r, fineHi (g r).1 (g r).2 T_HB ≤ N := fun r => by
    have hge1 : ∀ i : Fin (2 * j), 1 ≤ fineHi (g i).1 (g i).2 T_HB - 1 := fun i => by
      have h1 : 1 ≤ fineLo (g i).1 (g i).2 T_HB :=
        le_trans (Nat.one_le_pow _ 2 (by decide)) (two_pow_le_fineLo _ _ _)
      have h2 := hlo_lt_hi i; clear hN; omega
    have hdiv : fineHi (g r).1 (g r).2 T_HB - 1 ≤ ∏ i, (fineHi (g i).1 (g i).2 T_HB - 1) :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => hge1 i)
        (Finset.dvd_prod_of_mem (fun i => fineHi (g i).1 (g i).2 T_HB - 1) (Finset.mem_univ r))
    have hltN : fineHi (g r).1 (g r).2 T_HB - 1 < N := lt_of_le_of_lt hdiv (lt_of_lt_of_le hg_hi (le_trans htB hB_le))
    have h1 := hlo_lt_hi r
    clear hN; omega
  -- Product of `2^{e r}` satisfies `N^{0.65} ≤ ∏ 2^{e r} < B`
  have h2e_prod_lt_B : (∏ r : Fin (2 * j), 2 ^ (e r)) < B := by
    have h1 : ∏ r, 2 ^ (e r) ≤ ∏ r, (fineHi (g r).1 (g r).2 T_HB - 1) := by
      refine Finset.prod_le_prod fun r _ => ?_
      dsimp only [e]
      have hlo2 := two_pow_le_fineLo (g r).1 (g r).2 T_HB
      have hlt2 := hlo_lt_hi r
      clear hN; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 hg_hi) htB
  have h2e_prod_ge : (N : ℝ) ^ (65 / 100 : ℝ) ≤ ((∏ r : Fin (2 * j), 2 ^ (e r) : ℕ) : ℝ) := by
    have hA_le_2 : (A : ℝ) ≤ 64 * ((∏ r : Fin (2 * j), 2 ^ (e r) : ℕ) : ℝ) := by
      have h1 : A ≤ ∏ r, 2 ^ (e r + 1) := le_trans hg_lo (Finset.prod_le_prod fun r _ =>
        le_trans (fineLo_le_fineHi _ _ _) (fineHi_le_two_pow_succ (hg_lt_T r)))
      have h2 : ∏ r : Fin (2 * j), 2 ^ (e r + 1) = 2 ^ (2 * j) * ∏ r : Fin (2 * j), 2 ^ (e r) := by
        simp_rw [pow_succ', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h3 : 2 ^ (2 * j) ≤ 64 := by
        calc 2 ^ (2 * j) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by clear hN; omega)
          _ = 64 := by decide
      have h4 : A ≤ 64 * ∏ r : Fin (2 * j), 2 ^ (e r) := le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right _ h3)
      exact_mod_cast h4
    have h64_le : (64 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
      have hlog : Real.log 64 ≤ (1 / 100 : ℝ) * Real.log N := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h64eq : Real.log 64 = 6 * Real.log 2 := by
          rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; ring
        linarith only [hlog2, h64eq, hL1000]
      calc (64 : ℝ) = Real.exp (Real.log 64) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log N) := Real.exp_le_exp.mpr hlog
        _ = (N : ℝ) ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
    have hmul : (N : ℝ) ^ (65 / 100 : ℝ) * 64 ≤ (N : ℝ) ^ (66 / 100 : ℝ) := by
      calc (N : ℝ) ^ (65 / 100 : ℝ) * 64
          ≤ (N : ℝ) ^ (65 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left h64_le (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (66 / 100 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    linarith only [hA_lo, hA_le_2, hmul]
  -- Pick `r₀` with `2^{e r₀} ≥ N^{1/10}` (argmax of `2^{e r}`)
  have hr₀_ex : ∃ r₀ : Fin (2 * j), (N : ℝ) ^ (1 / 10 : ℝ) ≤ ((2 ^ (e r₀) : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hprod_lt : ((∏ r : Fin (2 * j), 2 ^ (e r) : ℕ) : ℝ) < ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (2 * j) := by
      rw [Nat.cast_prod]
      let r1 : Fin (2 * j) := ⟨0, by clear hN; omega⟩
      have hpow : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (2 * j) = ∏ _r : Fin (2 * j), (N : ℝ) ^ (1 / 10 : ℝ) := by simp
      rw [hpow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r1),
        ← Finset.mul_prod_erase Finset.univ (fun _ : Fin (2 * j) => (N : ℝ) ^ (1 / 10 : ℝ)) (Finset.mem_univ r1)]
      have hrest : ∏ r ∈ Finset.univ.erase r1, ((2 ^ (e r) : ℕ) : ℝ) ≤
          ∏ _r ∈ Finset.univ.erase r1, (N : ℝ) ^ (1 / 10 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun r _ => (hall r).le)
      have hpos_r : 0 < ∏ _r ∈ Finset.univ.erase r1, (N : ℝ) ^ (1 / 10 : ℝ) :=
        Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hNpos _
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _))
        (mul_lt_mul_of_pos_right (hall r1) hpos_r)
    have hpow_le : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (2 * j) ≤ (N : ℝ) ^ (65 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hN1.le ?_
      have h2j : ((2 * j : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by clear hN; omega : 2 * j ≤ 6)
      linarith only [h2j]
    linarith only [hprod_lt, hpow_le, h2e_prod_ge]
  obtain ⟨r₀, hr₀_big⟩ := hr₀_ex
  -- Greedy subset `S ⊆ Fin (2*j)` with `r₀ ∈ S` and `N^{0.32} ≤ ∏_{r ∈ S} 2^{e r} < N^{0.68}`
  have hsplit := hb_greedy_split hN1 (u := fun r : Fin (2 * j) => ((2 ^ (e r) : ℕ) : ℝ))
    (fun r => by exact_mod_cast Nat.one_le_pow (e r) 2 (by decide))
    hg_small (by rw [← Nat.cast_prod]; exact h2e_prod_ge) r₀
  obtain ⟨S, hr₀S, hSA_lo, hSA_hi⟩ := hsplit
  -- Define bilinear decomposition along `S` and `Sᶜ`
  let ιA := {r : Fin (2 * j) // r ∈ S}
  let ιB := {r : Fin (2 * j) // r ∉ S}
  let boxA := Fintype.piFinset (fun r : ιA => fineCell (g r.1).1 (g r.1).2 T_HB)
  let boxB := Fintype.piFinset (fun r : ιB => fineCell (g r.1).1 (g r.1).2 T_HB)
  let sA := boxA.image (fun xA => ∏ r : ιA, xA r)
  let sB := (sM ×ˢ boxB).image (fun p => p.1 * ∏ r : ιB, p.2 r)
  let a : ℕ → ℝ := fun u => ∑ xA ∈ boxA.filter (fun xA => ∏ r : ιA, xA r = u),
    ∏ r : ιA, hbFactor Z (wDeep N) j r.1 (xA r)
  let b : ℕ → ℝ := fun v => ∑ p ∈ (sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v),
    β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)
  -- Identify the LHS with `|bilinearError N D lam sA sB a b|`
  have hbilin_eq :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m *
          ∑ x ∈ Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB),
            (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) =
      bilinearError N D lam sA sB a b := by
    unfold bilinearError
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    -- Expand `∑ u ∈ sA, ∑ v ∈ sB, a u * b v * apDiscTerm N d (u * v)` via fiberwise collapse
    have hmapsA : ∀ xA ∈ boxA, (∏ r : ιA, xA r) ∈ sA := fun x hx => Finset.mem_image_of_mem _ hx
    have hmapsB : ∀ p ∈ sM ×ˢ boxB, (p.1 * ∏ r : ιB, p.2 r) ∈ sB := fun p hp => Finset.mem_image_of_mem _ hp
    have hRHS : ∑ u ∈ sA, ∑ v ∈ sB, a u * b v * apDiscTerm N d (u * v) =
        ∑ xA ∈ boxA, ∑ p ∈ sM ×ˢ boxB,
          (∏ r : ιA, hbFactor Z (wDeep N) j r.1 (xA r)) *
          (β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)) *
          apDiscTerm N d ((∏ r : ιA, xA r) * (p.1 * ∏ r : ιB, p.2 r)) := by
      have hstep1 : ∀ u ∈ sA, ∑ v ∈ sB, a u * b v * apDiscTerm N d (u * v) =
          ∑ p ∈ sM ×ˢ boxB, a u * (β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)) *
            apDiscTerm N d (u * (p.1 * ∏ r : ιB, p.2 r)) := by
        intro u _
        have h1 : ∀ v ∈ sB, a u * b v * apDiscTerm N d (u * v) =
            ∑ p ∈ (sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v),
              a u * (β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)) *
                apDiscTerm N d (u * (p.1 * ∏ r : ιB, p.2 r)) := by
          intro v _
          dsimp only [b]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
        rw [Finset.sum_congr rfl h1]
        have hfib := Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × (ιB → ℕ) => p.1 * ∏ r : ιB, p.2 r) hmapsB
          (fun p => a u * (β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)) *
            apDiscTerm N d (u * (p.1 * ∏ r : ιB, p.2 r)))
        exact hfib
      rw [Finset.sum_congr rfl hstep1]
      have hstep2 : ∀ u ∈ sA, ∑ p ∈ sM ×ˢ boxB,
            a u * (β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)) *
              apDiscTerm N d (u * (p.1 * ∏ r : ιB, p.2 r)) =
          ∑ xA ∈ boxA.filter (fun xA => ∏ r : ιA, xA r = u), ∑ p ∈ sM ×ˢ boxB,
            (∏ r : ιA, hbFactor Z (wDeep N) j r.1 (xA r)) *
            (β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)) *
            apDiscTerm N d ((∏ r : ιA, xA r) * (p.1 * ∏ r : ιB, p.2 r)) := by
        intro u _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [a]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xA hxA => ?_
        rw [(Finset.mem_filter.mp hxA).2]
      rw [Finset.sum_congr rfl hstep2]
      exact Finset.sum_fiberwise_of_maps_to (g := fun xA : ιA → ℕ => ∏ r : ιA, xA r) hmapsA _
    change _ = ∑ u ∈ sA, ∑ v ∈ sB, a u * b v * apDiscTerm N d (u * v)
    rw [hRHS, Finset.sum_comm]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun x => (fun r : ιA => x r.1, fun r : ιB => x r.1))
      (fun xy r => if h : r ∈ S then xy.1 ⟨r, h⟩ else xy.2 ⟨r, h⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp hx r.1,
         Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp hx r.1⟩
    · intro xy hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      refine Fintype.mem_piFinset.mpr fun r => ?_
      split_ifs with h
      · exact Fintype.mem_piFinset.mp hx ⟨r, h⟩
      · exact Fintype.mem_piFinset.mp hy ⟨r, h⟩
    · intro x _
      funext r; dsimp only; split_ifs <;> rfl
    · intro xy _
      ext1 <;> (funext r; simp [r.2])
    · intro x _
      have hprod_x : ∏ r : Fin (2 * j), x r = (∏ r : ιA, x r.1) * (∏ r : ιB, x r.1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ S) x]
        congr 1
        · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
        · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
      have hprod_f : ∏ r : Fin (2 * j), hbFactor Z (wDeep N) j r (x r) =
          (∏ r : ιA, hbFactor Z (wDeep N) j r.1 (x r.1)) *
          (∏ r : ιB, hbFactor Z (wDeep N) j r.1 (x r.1)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ S)
          (fun r => hbFactor Z (wDeep N) j r (x r))]
        congr 1
        · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
        · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
      rw [hprod_x, hprod_f,
        show m * ((∏ r : ιA, x r.1) * ∏ r : ιB, x r.1) = (∏ r : ιA, x r.1) * (m * ∏ r : ιB, x r.1) by ring]
      ring
  rw [hbilin_eq]
  -- Parameters for `typeII_bilinear_box_bound_gen`
  set U_A : ℕ := ∏ r : ιA, 2 ^ (e r.1)
  set U_B : ℕ := M * ∏ r : ιB, 2 ^ (e r.1)
  set L_A : ℕ := 64 * U_A
  set L_B : ℕ := 64 * U_B
  have hUA_eq : (U_A : ℝ) = ∏ r ∈ S, ((2 ^ (e r) : ℕ) : ℝ) := by
    dsimp only [U_A]; rw [Nat.cast_prod]
    exact (Finset.prod_subtype S (fun _ => Iff.rfl) (fun r => ((2 ^ (e r) : ℕ) : ℝ))).symm
  have hUAUB_eq : U_A * U_B = M * ∏ r : Fin (2 * j), 2 ^ (e r) := by
    dsimp only [U_A, U_B]
    have hprod_e : ∏ r : Fin (2 * j), 2 ^ (e r) = (∏ r : ιA, 2 ^ (e r.1)) * (∏ r : ιB, 2 ^ (e r.1)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ S) (fun r => 2 ^ (e r))]
      congr 1
      · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
      · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ => rfl)
    rw [hprod_e]; ring
  have hUAUB_le : (U_A : ℝ) * (U_B : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 : (U_A : ℝ) * (U_B : ℝ) ≤ (M : ℝ) * (B : ℝ) := by
      rw [← Nat.cast_mul, hUAUB_eq, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2e_prod_lt_B.le) (Nat.cast_nonneg M)
    exact le_trans h1 hMB
  have hUA_lo' : (N : ℝ) ^ (32 / 100 : ℝ) ≤ (U_A : ℝ) := hUA_eq ▸ hSA_lo
  have hUA_hi' : (U_A : ℝ) < (N : ℝ) ^ (68 / 100 : ℝ) := hUA_eq ▸ hSA_hi
  have hUB_hi' : (U_B : ℝ) ≤ (N : ℝ) ^ (69 / 100 : ℝ) := by
    have hUA_pos : (0 : ℝ) < (U_A : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hUA_lo'
    have h1 : (U_B : ℝ) ≤ 2 * (N : ℝ) / (N : ℝ) ^ (32 / 100 : ℝ) := by
      calc (U_B : ℝ) ≤ 2 * (N : ℝ) / (U_A : ℝ) := (le_div_iff₀ hUA_pos).mpr (by linarith only [hUAUB_le])
        _ ≤ 2 * (N : ℝ) / (N : ℝ) ^ (32 / 100 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hUA_lo'
    have h2 : 2 * (N : ℝ) / (N : ℝ) ^ (32 / 100 : ℝ) = 2 * (N : ℝ) ^ (68 / 100 : ℝ) := by
      have hadd : (N : ℝ) ^ (68 / 100 : ℝ) * (N : ℝ) ^ (32 / 100 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne']; linarith only [hadd]
    have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
      have hlog : Real.log 2 ≤ (1 / 100 : ℝ) * Real.log N := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this, hL1000]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log N) := Real.exp_le_exp.mpr hlog
        _ = (N : ℝ) ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
    calc (U_B : ℝ) ≤ 2 * (N : ℝ) ^ (68 / 100 : ℝ) := by linarith only [h1, h2]
      _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (68 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (69 / 100 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  -- Support inclusions `sA ⊆ Ico U_A (U_A + L_A)`, `sB ⊆ Ico U_B (U_B + L_B)` and `≤ L_A, L_B ≤ N`
  have hcard_ιA : Fintype.card ιA ≤ 6 := by
    calc Fintype.card ιA = S.card := Fintype.card_coe S
      _ ≤ Fintype.card (Fin (2 * j)) := Finset.card_le_univ S
      _ = 2 * j := Fintype.card_fin (2 * j)
      _ ≤ 6 := by clear hN; omega
  have hcard_ιB : Fintype.card ιB ≤ 5 := by
    have hcompl : Fintype.card ιB = Fintype.card (Fin (2 * j)) - Fintype.card ιA := by
      dsimp only [ιA, ιB]; exact Fintype.card_subtype_compl (fun r : Fin (2 * j) => r ∈ S)
    have hA1 : 1 ≤ Fintype.card ιA := Fintype.card_pos_iff.mpr ⟨⟨r₀, hr₀S⟩⟩
    rw [Fintype.card_fin] at hcompl
    clear hN; omega
  have hsA_sub : sA ⊆ Finset.Ico U_A (U_A + L_A) := by
    intro u hu
    obtain ⟨xA, hxA, rfl⟩ := Finset.mem_image.mp hu
    have hlo : U_A ≤ ∏ r : ιA, xA r := Finset.prod_le_prod fun r _ =>
      le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxA r)).1
    have hhi : ∏ r : ιA, xA r < 2 ^ (Fintype.card ιA) * U_A := by
      have h1 : ∏ r : ιA, xA r < ∏ r : ιA, 2 ^ (e r.1 + 1) := by
        let r1 : ιA := ⟨r₀, hr₀S⟩
        rw [← Finset.mul_prod_erase Finset.univ xA (Finset.mem_univ r1),
          ← Finset.mul_prod_erase Finset.univ (fun r : ιA => 2 ^ (e r.1 + 1)) (Finset.mem_univ r1)]
        have hlt1 : xA r1 < 2 ^ (e r1.1 + 1) :=
          lt_of_lt_of_le (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxA r1)).2 (fineHi_le_two_pow_succ (hg_lt_T r1.1))
        have hle_rest : ∏ r ∈ Finset.univ.erase r1, xA r ≤ ∏ r ∈ Finset.univ.erase r1, 2 ^ (e r.1 + 1) :=
          Finset.prod_le_prod fun r _ =>
            le_trans (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxA r)).2.le (fineHi_le_two_pow_succ (hg_lt_T r.1))
        have hpos_rest : 0 < ∏ r ∈ Finset.univ.erase r1, 2 ^ (e r.1 + 1) :=
          Finset.prod_pos fun _ _ => Nat.pow_pos (show (0 : ℕ) < 2 by decide)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left (xA r1) hle_rest) (Nat.mul_lt_mul_of_pos_right hlt1 hpos_rest)
      have h2 : ∏ r : ιA, 2 ^ (e r.1 + 1) = 2 ^ (Fintype.card ιA) * U_A := by
        dsimp only [U_A]; simp_rw [pow_succ', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      exact h2 ▸ h1
    have h64 : 2 ^ (Fintype.card ιA) ≤ 64 := le_trans (Nat.pow_le_pow_right (by decide) hcard_ιA) (by decide)
    exact Finset.mem_Ico.mpr ⟨hlo, lt_of_lt_of_le hhi (by dsimp only [L_A]; have := Nat.mul_le_mul_right U_A h64; clear hN; omega)⟩
  have hsB_sub : sB ⊆ Finset.Ico U_B (U_B + L_B) := by
    intro v hv
    obtain ⟨⟨m, xB⟩, hmx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hm, hxB⟩ := Finset.mem_product.mp hmx
    have hlo : U_B ≤ m * ∏ r : ιB, xB r := Nat.mul_le_mul (hsM m hm).1 (Finset.prod_le_prod fun r _ =>
      le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxB r)).1)
    have hhi : m * ∏ r : ιB, xB r < 64 * U_B := by
      have h1 : ∏ r : ιB, xB r ≤ ∏ r : ιB, 2 ^ (e r.1 + 1) := Finset.prod_le_prod fun r _ =>
        le_trans (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxB r)).2.le
          (fineHi_le_two_pow_succ (hg_lt_T r.1))
      have h2 : ∏ r : ιB, 2 ^ (e r.1 + 1) = 2 ^ (Fintype.card ιB) * ∏ r : ιB, 2 ^ (e r.1) := by
        simp_rw [pow_succ', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      have h32 : 2 ^ (Fintype.card ιB) ≤ 32 := le_trans (Nat.pow_le_pow_right (by decide) hcard_ιB) (by decide)
      have hprod_pos : 0 < ∏ r : ιB, 2 ^ (e r.1) := Finset.prod_pos fun r _ => Nat.pow_pos (show (0 : ℕ) < 2 by decide)
      have hmul1 : m * ∏ r : ιB, xB r < (2 * M) * (32 * ∏ r : ιB, 2 ^ (e r.1)) := by
        have hlt1 : m * ∏ r : ιB, xB r < (2 * M) * (∏ r : ιB, 2 ^ (e r.1 + 1)) :=
          lt_of_le_of_lt (Nat.mul_le_mul_left m h1)
            (Nat.mul_lt_mul_of_pos_right (hsM m hm).2 (by rw [h2]; exact Nat.mul_pos (Nat.pow_pos (show (0 : ℕ) < 2 by decide)) hprod_pos))
        exact lt_of_lt_of_le hlt1 (by rw [h2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h32))
      have heq : (2 * M) * (32 * ∏ r : ιB, 2 ^ (e r.1)) = 64 * U_B := by dsimp only [U_B]; ring
      exact heq ▸ hmul1
    exact Finset.mem_Ico.mpr ⟨hlo, lt_of_lt_of_le hhi (by dsimp only [L_B]; clear hN; omega)⟩
  -- `L_A ≤ N` and `L_B ≤ N` (since `64 * N^{0.69} ≤ N`)
  have h64N69_le_N : 64 * (N : ℝ) ^ (69 / 100 : ℝ) ≤ (N : ℝ) := by
    have h64_le : (64 : ℝ) ≤ (N : ℝ) ^ (31 / 100 : ℝ) := by
      have hlog : Real.log 64 ≤ (31 / 100 : ℝ) * Real.log N := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64)
        linarith only [this, hL1000]
      calc (64 : ℝ) = Real.exp (Real.log 64) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((31 / 100 : ℝ) * Real.log N) := Real.exp_le_exp.mpr hlog
        _ = (N : ℝ) ^ (31 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
    calc 64 * (N : ℝ) ^ (69 / 100 : ℝ)
        ≤ (N : ℝ) ^ (31 / 100 : ℝ) * (N : ℝ) ^ (69 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h64_le (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hLA_ub : (L_A : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ) := by
    have h1 : (U_A : ℝ) ≤ (N : ℝ) ^ (69 / 100 : ℝ) :=
      le_trans hUA_hi'.le (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
    dsimp only [L_A]; push_cast; linarith only [h1]
  have hLB_ub : (L_B : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ) := by
    dsimp only [L_B]; push_cast; linarith only [hUB_hi']
  have hLA_le_N : L_A ≤ N := by
    have hR : (L_A : ℝ) ≤ (N : ℝ) := by linarith only [hLA_ub, h64N69_le_N]
    exact_mod_cast hR
  have hLB_le_N : L_B ≤ N := by
    have hR : (L_B : ℝ) ≤ (N : ℝ) := by linarith only [hLB_ub, h64N69_le_N]
    exact_mod_cast hR
  have hLprod : (L_A : ℝ) * (L_B : ℝ) ≤ 2 ^ 14 * (N : ℝ) := by
    dsimp only [L_A, L_B]; push_cast
    have h1 : (64 : ℝ) * (U_A : ℝ) * (64 * (U_B : ℝ)) = 4096 * ((U_A : ℝ) * (U_B : ℝ)) := by ring
    linarith only [h1, hUAUB_le, hNpos]
  -- Pointwise divisor bounds on `|a u|` and `|b v|`
  have ha_pt : ∀ u ∈ sA, 1 ≤ u ∧ u ≤ L_A ∧ |a u| ≤ L1 * (divK 6 u : ℝ) := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans (Finset.one_le_prod fun r _ => Nat.one_le_pow _ 2 (by decide))
      (Finset.mem_Ico.mp (hsA_sub hu)).1
    have huL : u ≤ L_A := by
      obtain ⟨xA, hxA, rfl⟩ := Finset.mem_image.mp hu
      have h1 : ∏ r : ιA, xA r ≤ ∏ r : ιA, 2 ^ (e r.1 + 1) := Finset.prod_le_prod fun r _ =>
        le_trans (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxA r)).2.le (fineHi_le_two_pow_succ (hg_lt_T r.1))
      have h2 : ∏ r : ιA, 2 ^ (e r.1 + 1) = 2 ^ (Fintype.card ιA) * U_A := by
        dsimp only [U_A]; simp_rw [pow_succ', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      have h64 : 2 ^ (Fintype.card ιA) ≤ 64 := le_trans (Nat.pow_le_pow_right (by decide) hcard_ιA) (by decide)
      exact le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right U_A h64)
    have hcard_le : (boxA.filter (fun xA => ∏ r : ιA, xA r = u)).card ≤ divK 6 u := by
      have huN : u ≤ N := le_trans huL hLA_le_N
      have h1 : (boxA.filter (fun xA => ∏ r : ιA, xA r = u)).card ≤ divK (Fintype.card ιA) u := by
        rw [← card_tuples_prod_eq_divK (N := N) hu1 huN]
        let eqv : Fin (Fintype.card ιA) ≃ ιA := (Fintype.equivFin ιA).symm
        refine Finset.card_le_card_of_injOn (fun xA i => xA (eqv i)) ?_ ?_
        · intro xA hxA
          obtain ⟨hxbox, hprod⟩ := Finset.mem_filter.mp hxA
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · exact le_trans (Nat.one_le_pow _ 2 (by decide))
              (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox (eqv i))).1)
          · exact le_trans (Nat.le_of_dvd hu1 (by rw [← hprod]; exact Finset.dvd_prod_of_mem xA (Finset.mem_univ _))) huN
          · rw [Equiv.prod_comp eqv xA]; exact hprod
        · intro x₁ _ x₂ _ heq; funext r
          have := congrFun heq (eqv.symm r)
          simpa only [Equiv.apply_symm_apply] using this
      exact le_trans h1 (divK_mono_left hcard_ιA hu1)
    have hpt_f : ∀ xA ∈ boxA.filter (fun xA => ∏ r : ιA, xA r = u),
        |∏ r : ιA, hbFactor Z (wDeep N) j r.1 (xA r)| ≤ L1 := by
      intro xA hxA
      have hxbox := (Finset.mem_filter.mp hxA).1
      let xext : Fin (2 * j) → ℕ := fun r => if h : r ∈ S then xA ⟨r, h⟩ else 1
      have hpeq : ∏ r : ιA, hbFactor Z (wDeep N) j r.1 (xA r) =
          ∏ r ∈ S, hbFactor Z (wDeep N) j r (xext r) := by
        symm
        refine Finset.prod_bij (fun r hr => ⟨r, hr⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun r _ => ⟨r.1, r.2, rfl⟩)
          (fun r hr => by dsimp only [xext]; simp [hr])
      rw [hpeq]
      refine abs_prod_hbFactor_le S ?_ ?_
      · intro r hr; dsimp only [xext]; simp only [hr, ↓reduceDIte]
        exact le_trans (Nat.one_le_pow _ 2 (by decide))
          (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox ⟨r, hr⟩)).1)
      · intro r hr; dsimp only [xext]; simp only [hr, ↓reduceDIte]
        exact le_trans (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox ⟨r, hr⟩)).2.le (hhi_le_N r)
    refine ⟨hu1, huL, ?_⟩
    calc |a u| ≤ ∑ xA ∈ boxA.filter (fun xA => ∏ r : ιA, xA r = u),
          |∏ r : ιA, hbFactor Z (wDeep N) j r.1 (xA r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _xA ∈ boxA.filter (fun xA => ∏ r : ιA, xA r = u), L1 := Finset.sum_le_sum hpt_f
      _ = ((boxA.filter (fun xA => ∏ r : ιA, xA r = u)).card : ℝ) * L1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (divK 6 u : ℝ) * L1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hL1_pos.le
      _ = L1 * (divK 6 u : ℝ) := mul_comm _ _
  have hb_pt : ∀ v ∈ sB, 1 ≤ v ∧ v ≤ L_B ∧ |b v| ≤ L1 ^ 2 * (divK 6 v : ℝ) := by
    intro v hv
    have hv1 : 1 ≤ v := le_trans (Nat.mul_pos hM1 (Finset.prod_pos fun r _ => Nat.pow_pos (show (0 : ℕ) < 2 by decide)))
      (Finset.mem_Ico.mp (hsB_sub hv)).1
    have hvL : v ≤ L_B := by
      obtain ⟨⟨m, xB⟩, hmx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hm, hxB⟩ := Finset.mem_product.mp hmx
      have h1 : ∏ r : ιB, xB r ≤ ∏ r : ιB, 2 ^ (e r.1 + 1) := Finset.prod_le_prod fun r _ =>
        le_trans (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxB r)).2.le (fineHi_le_two_pow_succ (hg_lt_T r.1))
      have h2 : ∏ r : ιB, 2 ^ (e r.1 + 1) = 2 ^ (Fintype.card ιB) * ∏ r : ιB, 2 ^ (e r.1) := by
        simp_rw [pow_succ', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      have h32 : 2 ^ (Fintype.card ιB) ≤ 32 := le_trans (Nat.pow_le_pow_right (by decide) hcard_ιB) (by decide)
      have hmul : m * ∏ r : ιB, xB r ≤ (2 * M) * (32 * ∏ r : ιB, 2 ^ (e r.1)) :=
        Nat.mul_le_mul (hsM m hm).2.le (le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right _ h32))
      have heq : (2 * M) * (32 * ∏ r : ιB, 2 ^ (e r.1)) = L_B := by dsimp only [L_B, U_B]; ring
      exact heq ▸ hmul
    have hcard_le : ((sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v)).card ≤ divK 6 v := by
      have hvN : v ≤ N := le_trans hvL hLB_le_N
      have h1 : ((sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v)).card ≤ divK (Fintype.card ιB + 1) v := by
        rw [← card_tuples_prod_eq_divK (N := N) hv1 hvN]
        let eqv : Fin (Fintype.card ιB) ≃ ιB := (Fintype.equivFin ιB).symm
        let mapP : ℕ × (ιB → ℕ) → (Fin (Fintype.card ιB + 1) → ℕ) :=
          fun p => Fin.cons p.1 (fun i => p.2 (eqv i))
        refine Finset.card_le_card_of_injOn mapP ?_ ?_
        · intro p hp
          obtain ⟨hpmx, hprod⟩ := Finset.mem_filter.mp hp
          obtain ⟨hm, hxB⟩ := Finset.mem_product.mp hpmx
          have hmap_prod : ∏ i : Fin (Fintype.card ιB + 1), mapP p i = v := by
            dsimp only [mapP]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            simp_rw [Fin.cons_succ]; rw [Equiv.prod_comp eqv p.2]; exact hprod
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmap_prod⟩
          · refine Fin.cases ?_ (fun i => ?_) i
            · dsimp only [mapP]; rw [Fin.cons_zero]; exact le_trans hM1 (hsM p.1 hm).1
            · dsimp only [mapP]; rw [Fin.cons_succ]
              exact le_trans (Nat.one_le_pow _ 2 (by decide))
                (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxB (eqv i))).1)
          · exact le_trans (Nat.le_of_dvd hv1 (by rw [← hmap_prod]; exact Finset.dvd_prod_of_mem (mapP p) (Finset.mem_univ _))) hvN
        · intro p₁ _ p₂ _ heq
          ext1
          · have h0 := congrFun heq 0; simpa only [mapP, Fin.cons_zero] using h0
          · funext r
            have hr := congrFun heq (eqv.symm r).succ
            simpa only [mapP, Fin.cons_succ, Equiv.apply_symm_apply] using hr
      exact le_trans h1 (divK_mono_left (by clear hN; omega) hv1)
    have hpt_f : ∀ p ∈ (sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v),
        |β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)| ≤ L1 ^ 2 := by
      intro p hp
      obtain ⟨hm, hxB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      rw [abs_mul]
      have hβ : |β p.1| ≤ L1 := le_trans (hβ_pt p.1 hm) (by rw [hL1_def]; linarith only [hLpos])
      let xext : Fin (2 * j) → ℕ := fun r => if h : r ∉ S then p.2 ⟨r, h⟩ else 1
      have hpeq : ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r) =
          ∏ r ∈ Finset.univ.filter (fun r => r ∉ S), hbFactor Z (wDeep N) j r (xext r) := by
        symm
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
          (fun r hr => by dsimp only [xext]; simp [(Finset.mem_filter.mp hr).2])
      have hfac : |∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)| ≤ L1 := by
        rw [hpeq]
        refine abs_prod_hbFactor_le _ ?_ ?_
        · intro r hr
          have hnot := (Finset.mem_filter.mp hr).2
          dsimp only [xext]; simp only [hnot]
          exact le_trans (Nat.one_le_pow _ 2 (by decide))
            (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxB ⟨r, hnot⟩)).1)
        · intro r hr
          have hnot := (Finset.mem_filter.mp hr).2
          dsimp only [xext]; simp only [hnot]
          exact le_trans (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxB ⟨r, hnot⟩)).2.le (hhi_le_N r)
      calc |β p.1| * |∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)|
          ≤ L1 * L1 := mul_le_mul hβ hfac (abs_nonneg _) hL1_pos.le
        _ = L1 ^ 2 := (sq L1).symm
    refine ⟨hv1, hvL, ?_⟩
    calc |b v| ≤ ∑ p ∈ (sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v),
          |β p.1 * ∏ r : ιB, hbFactor Z (wDeep N) j r.1 (p.2 r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ (sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v), L1 ^ 2 := Finset.sum_le_sum hpt_f
      _ = (((sM ×ˢ boxB).filter (fun p => p.1 * ∏ r : ιB, p.2 r = v)).card : ℝ) * L1 ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (divK 6 v : ℝ) * L1 ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = L1 ^ 2 * (divK 6 v : ℝ) := mul_comm _ _
  -- `L²` and `L¹` norm bounds
  have hlog_le : ∀ X : ℕ, X ≤ N → 1 + Real.log X ≤ L1 := fun X hXN => by
    rw [hL1_def]
    rcases Nat.eq_zero_or_pos X with rfl | hXpos
    · simp; exact hLpos.le
    · linarith only [Real.log_le_log (Nat.cast_pos.mpr hXpos) (Nat.cast_le.mpr hXN)]
  have hL2A : ∑ u ∈ sA, (a u) ^ 2 ≤ (L_A : ℝ) * L1 ^ 40 := by
    have hsub : sA ⊆ Finset.Icc 1 L_A := fun u hu => Finset.mem_Icc.mpr ⟨(ha_pt u hu).1, (ha_pt u hu).2.1⟩
    calc ∑ u ∈ sA, (a u) ^ 2
        ≤ ∑ u ∈ sA, (L1 * (divK 6 u : ℝ)) ^ 2 := Finset.sum_le_sum fun u hu => by
          rw [← sq_abs (a u)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_pt u hu).2.2 2
      _ = L1 ^ 2 * ∑ u ∈ sA, (divK 6 u : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ L1 ^ 2 * ∑ u ∈ Finset.Icc 1 L_A, (divK 6 u : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ L1 ^ 2 * ((L_A : ℝ) * (1 + Real.log L_A) ^ 35) :=
          mul_le_mul_of_nonneg_left (sum_divK6_sq_le L_A) (sq_nonneg _)
      _ ≤ L1 ^ 2 * ((L_A : ℝ) * L1 ^ 35) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg L_A; linarith) (hlog_le L_A hLA_le_N) 35)
            (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = (L_A : ℝ) * L1 ^ 37 := by ring
      _ ≤ (L_A : ℝ) * L1 ^ 40 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)) (Nat.cast_nonneg _)
  have hL2B : ∑ v ∈ sB, (b v) ^ 2 ≤ (L_B : ℝ) * L1 ^ 40 := by
    have hsub : sB ⊆ Finset.Icc 1 L_B := fun v hv => Finset.mem_Icc.mpr ⟨(hb_pt v hv).1, (hb_pt v hv).2.1⟩
    calc ∑ v ∈ sB, (b v) ^ 2
        ≤ ∑ v ∈ sB, (L1 ^ 2 * (divK 6 v : ℝ)) ^ 2 := Finset.sum_le_sum fun v hv => by
          rw [← sq_abs (b v)]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_pt v hv).2.2 2
      _ = L1 ^ 4 * ∑ v ∈ sB, (divK 6 v : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ L1 ^ 4 * ∑ v ∈ Finset.Icc 1 L_B, (divK 6 v : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (by positivity)
      _ ≤ L1 ^ 4 * ((L_B : ℝ) * (1 + Real.log L_B) ^ 35) :=
          mul_le_mul_of_nonneg_left (sum_divK6_sq_le L_B) (by positivity)
      _ ≤ L1 ^ 4 * ((L_B : ℝ) * L1 ^ 35) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg L_B; linarith) (hlog_le L_B hLB_le_N) 35)
            (Nat.cast_nonneg _)) (by positivity)
      _ = (L_B : ℝ) * L1 ^ 39 := by ring
      _ ≤ (L_B : ℝ) * L1 ^ 40 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)) (Nat.cast_nonneg _)
  have hL1B : ∑ v ∈ sB, |b v| ≤ (L_B : ℝ) * L1 ^ 10 := by
    have hsub : sB ⊆ Finset.Icc 1 L_B := fun v hv => Finset.mem_Icc.mpr ⟨(hb_pt v hv).1, (hb_pt v hv).2.1⟩
    calc ∑ v ∈ sB, |b v|
        ≤ ∑ v ∈ sB, L1 ^ 2 * (divK 6 v : ℝ) := Finset.sum_le_sum fun v hv => (hb_pt v hv).2.2
      _ = L1 ^ 2 * ∑ v ∈ sB, (divK 6 v : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ L1 ^ 2 * ∑ v ∈ Finset.Icc 1 L_B, (divK 6 v : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _) (sq_nonneg _)
      _ ≤ L1 ^ 2 * ((L_B : ℝ) * (1 + Real.log L_B) ^ 5) :=
          mul_le_mul_of_nonneg_left (sum_divK_le 5 L_B) (sq_nonneg _)
      _ ≤ L1 ^ 2 * ((L_B : ℝ) * L1 ^ 5) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg L_B; linarith) (hlog_le L_B hLB_le_N) 5)
            (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = (L_B : ℝ) * L1 ^ 7 := by ring
      _ ≤ (L_B : ℝ) * L1 ^ 10 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)) (Nat.cast_nonneg _)
  -- Low-conductor `charSum` bound via `charSum_prod_box_eq` + `hb_factor_charSum_bound`
  have hLow : ∀ k ∈ Finset.Icc 1 D, ∀ q ∈ Finset.Icc 2 ⌊(Real.log N) ^ (28_500_000 : ℝ)⌋₊,
      ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
        ‖charSum sA a k ψ‖ ≤
          (Nat.totient q : ℝ) * tau k * (L_A : ℝ) * L1 ^ 20 * (Real.log N) ^ (-(86_000_000 : ℝ)) := by
    intro k hk q hq ψ hψ
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    have : NeZero q := ⟨by clear hN; omega⟩
    have htau_nn : 0 ≤ tau k := by unfold tau; positivity
    rw [charSum_prod_box_eq (fun r : ιA => fineCell (g r.1).1 (g r.1).2 T_HB)
      (fun r : ιA => hbFactor Z (wDeep N) j r.1) k ψ, norm_prod]
    let r₀A : ιA := ⟨r₀, hr₀S⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀A)]
    have h0 : ‖charSum (fineCell (g r₀).1 (g r₀).2 T_HB) (hbFactor Z (wDeep N) j r₀) k ψ‖ ≤
        (Nat.totient q : ℝ) * tau k * ((2 ^ (e r₀) : ℕ) : ℝ) * (2 * L1) * (Real.log N) ^ (-(86_000_000 : ℝ)) :=
      hb_factor_charSum_bound hZ hN (b_exp := 86_000_000) (by norm_num) (by positivity)
        hr₀_big (two_pow_le_fineLo _ _ _) (fineHi_le_two_pow_succ (hg_lt_T r₀)) (hhi_le_N r₀)
        hk_pos hq2 hψ r₀
    have hrest : ∏ r ∈ Finset.univ.erase r₀A,
        ‖charSum (fineCell (g r.1).1 (g r.1).2 T_HB) (hbFactor Z (wDeep N) j r.1) k ψ‖ ≤
        (∏ r ∈ Finset.univ.erase r₀A, ((2 ^ (e r.1) : ℕ) : ℝ)) * L1 ^ 5 := by
      have hpt : ∀ r ∈ Finset.univ.erase r₀A,
          ‖charSum (fineCell (g r.1).1 (g r.1).2 T_HB) (hbFactor Z (wDeep N) j r.1) k ψ‖ ≤
          ((2 ^ (e r.1) : ℕ) : ℝ) * L1 := by
        intro r _
        unfold charSum
        calc ‖∑ n ∈ fineCell (g r.1).1 (g r.1).2 T_HB,
              ((if n.Coprime k then hbFactor Z (wDeep N) j r.1 n else 0 : ℝ) : ℂ) * ψ (n : ZMod q)‖
            ≤ ∑ n ∈ fineCell (g r.1).1 (g r.1).2 T_HB,
                ‖((if n.Coprime k then hbFactor Z (wDeep N) j r.1 n else 0 : ℝ) : ℂ) * ψ (n : ZMod q)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n ∈ fineCell (g r.1).1 (g r.1).2 T_HB, L1 := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hψ1 : ‖ψ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
              have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ 2 (by decide))
                (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp hn).1)
              have hnN : n ≤ N := le_trans (Finset.mem_Ico.mp hn).2.le (hhi_le_N r.1)
              have hf : |if n.Coprime k then hbFactor Z (wDeep N) j r.1 n else 0| ≤ L1 := by
                split_ifs
                · have h1 := hbFactor_abs_le (Z := Z) (w := wDeep N) r.1 hn1 hnN
                  split_ifs at h1 <;> rw [hL1_def] <;> linarith only [h1, hLpos]
                · rw [abs_zero]; exact hL1_pos.le
              calc |if n.Coprime k then hbFactor Z (wDeep N) j r.1 n else 0| * ‖ψ (n : ZMod q)‖
                  ≤ L1 * 1 := mul_le_mul hf hψ1 (norm_nonneg _) hL1_pos.le
                _ = L1 := mul_one _
          _ = ((fineCell (g r.1).1 (g r.1).2 T_HB).card : ℝ) * L1 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 ^ (e r.1) : ℕ) : ℝ) * L1 := by
              refine mul_le_mul_of_nonneg_right ?_ hL1_pos.le
              have hsub := fineCell_subset_dyadic (e := (g r.1).1) (j := (g r.1).2) (T := T_HB) (hg_lt_T r.1)
              have hcard := Finset.card_le_card hsub
              rw [Nat.card_Ico, show 2 ^ ((g r.1).1 + 1) - 2 ^ (g r.1).1 = 2 ^ (g r.1).1 by
                rw [pow_succ']; clear hN; omega] at hcard
              exact_mod_cast hcard
      calc ∏ r ∈ Finset.univ.erase r₀A,
            ‖charSum (fineCell (g r.1).1 (g r.1).2 T_HB) (hbFactor Z (wDeep N) j r.1) k ψ‖
          ≤ ∏ r ∈ Finset.univ.erase r₀A, (((2 ^ (e r.1) : ℕ) : ℝ) * L1) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hpt
        _ = (∏ r ∈ Finset.univ.erase r₀A, ((2 ^ (e r.1) : ℕ) : ℝ)) * L1 ^ (Finset.univ.erase r₀A).card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ ≤ (∏ r ∈ Finset.univ.erase r₀A, ((2 ^ (e r.1) : ℕ) : ℝ)) * L1 ^ 5 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) ?_)
              (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            rw [Finset.card_erase_of_mem (Finset.mem_univ r₀A), Finset.card_univ]; clear hN; omega
    have hprod_2e : ((2 ^ (e r₀) : ℕ) : ℝ) * ∏ r ∈ Finset.univ.erase r₀A, ((2 ^ (e r.1) : ℕ) : ℝ) = (U_A : ℝ) := by
      dsimp only [U_A, r₀A]; rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨r₀, hr₀S⟩)]
    have hUA_le_LA : (U_A : ℝ) ≤ (L_A : ℝ) := by dsimp only [L_A]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) U_A]
    have h2L6 : 2 * L1 * L1 ^ 5 ≤ L1 ^ 20 := by
      have hL1_ge2 : (2 : ℝ) ≤ L1 := by rw [hL1_def]; linarith only [hL1000]
      calc 2 * L1 * L1 ^ 5 ≤ L1 * L1 * L1 ^ 5 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hL1_ge2 hL1_pos.le) (pow_nonneg hL1_pos.le 5)
        _ = L1 ^ 7 := by ring
        _ ≤ L1 ^ 20 := pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)
    have h0_rhs_nn : 0 ≤ (Nat.totient q : ℝ) * tau k * ((2 ^ (e r₀) : ℕ) : ℝ) * (2 * L1) * (Real.log N) ^ (-(86_000_000 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) htau_nn) (Nat.cast_nonneg _)) (by positivity))
        (Real.rpow_nonneg hLpos.le _)
    calc ‖charSum (fineCell (g r₀).1 (g r₀).2 T_HB) (hbFactor Z (wDeep N) j r₀) k ψ‖ *
          ∏ r ∈ Finset.univ.erase r₀A, ‖charSum (fineCell (g r.1).1 (g r.1).2 T_HB) (hbFactor Z (wDeep N) j r.1) k ψ‖
        ≤ ((Nat.totient q : ℝ) * tau k * ((2 ^ (e r₀) : ℕ) : ℝ) * (2 * L1) * (Real.log N) ^ (-(86_000_000 : ℝ))) *
          ((∏ r ∈ Finset.univ.erase r₀A, ((2 ^ (e r.1) : ℕ) : ℝ)) * L1 ^ 5) :=
          mul_le_mul h0 hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) h0_rhs_nn
      _ = (Nat.totient q : ℝ) * tau k *
          (((2 ^ (e r₀) : ℕ) : ℝ) * ∏ r ∈ Finset.univ.erase r₀A, ((2 ^ (e r.1) : ℕ) : ℝ)) *
          (2 * L1 * L1 ^ 5) * (Real.log N) ^ (-(86_000_000 : ℝ)) := by ring
      _ = (Nat.totient q : ℝ) * tau k * (U_A : ℝ) * (2 * L1 * L1 ^ 5) * (Real.log N) ^ (-(86_000_000 : ℝ)) := by
          rw [hprod_2e]
      _ ≤ (Nat.totient q : ℝ) * tau k * (L_A : ℝ) * L1 ^ 20 * (Real.log N) ^ (-(86_000_000 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
          have h1 := mul_le_mul hUA_le_LA h2L6 (by positivity) (Nat.cast_nonneg L_A)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg (Nat.totient q)) htau_nn)
          linarith only [h2,
            show (Nat.totient q : ℝ) * tau k * (U_A : ℝ) * (2 * L1 * L1 ^ 5) =
              (Nat.totient q : ℝ) * tau k * ((U_A : ℝ) * (2 * L1 * L1 ^ 5)) by ring,
            show (Nat.totient q : ℝ) * tau k * (L_A : ℝ) * L1 ^ 20 =
              (Nat.totient q : ℝ) * tau k * ((L_A : ℝ) * L1 ^ 20) by ring]
  -- Apply `typeII_bilinear_box_bound_gen` with opaque `F0 = deepColumn.F`
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
  have hFpos : 0 < F0 := by
    rw [hF0, deepColumn_F_eq]; generalize ((10 : ℕ) ^ 13007) = k; exact ten_pow_pos k
  have hlogF : Real.log F0 ≤ (E 2 13008 : ℝ) := by rw [hF0]; exact log_deepF_le_E2_13008
  exact typeII_bilinear_box_bound_gen (M_A := U_A) (L_A := L_A) (M_B := U_B) (L_B := L_B)
    (R_exp := 28_500_000) (b_exp := 86_000_000) (out_exp := 28_000_000) (F := F0)
    hN hD hFpos hlogF (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun d => hF0 ▸ hlam d) hsA_sub hsB_sub hLA_ub hLB_ub hLprod hL2A hL2B hL1B hLow

/-! ### Fixed-`j` Heath–Brown assembly (Type I + Type II boundary + Type II interior) -/

open Classical in
private theorem hb_fixed_j_bound {N D A B t M j : ℕ}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    {lam β : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ deepColumn.F * tau d ^ 2)
    {sM : Finset ℕ} (hM1 : 1 ≤ M) (hM_ub : (M : ℝ) ≤ (N : ℝ) ^ (33 / 100 : ℝ))
    (hsM : ∀ m ∈ sM, M ≤ m ∧ m < 2 * M)
    (hβ_pt : ∀ m ∈ sM, |β m| ≤ Real.log N)
    (hβ_sum : ∑ m ∈ sM, |β m| ≤ 2 * (M : ℝ))
    (hA_lo : (N : ℝ) ^ (66 / 100 : ℝ) ≤ (A : ℝ))
    (hAt : A ≤ t) (htB : t ≤ B) (hB_le : B ≤ N) (hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ))
    (hprod_lt : ∀ m ∈ sM, ∀ n ∈ Finset.Ico A B, m * n < N) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m *
          ∑ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter
              (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
            (∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
              apDiscTerm N d (m * ∏ r, x r)| ≤
      (N : ℝ) / (28 * (Real.log N) ^ (2_140_000 : ℝ)) := by
  set Z : ℝ := (2 * N : ℝ) ^ ((1 : ℝ) / 3)
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 ≤ N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1_ge1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  -- Partition `(Icc 1 N)^{2j}` filtered by `A ≤ ∏ x < t` into dyadic boxes `e ∈ (range (log 2 N + 1))^{2j}`
  set E_all := Fintype.piFinset (fun _ : Fin (2 * j) => Finset.range (Nat.log 2 N + 1))
  let dyadBox : (Fin (2 * j) → ℕ) → Finset (Fin (2 * j) → ℕ) :=
    fun e => (Fintype.piFinset (fun r : Fin (2 * j) => Finset.Ico (2 ^ (e r)) (2 ^ (e r + 1)))).filter
      (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t)
  let boxSum : Finset (Fin (2 * j) → ℕ) → ℝ := fun Xset =>
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
      ∑ m ∈ sM, β m * ∑ x ∈ Xset,
        (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r)
  have hdyad_part :
      (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t) =
      E_all.biUnion dyadBox := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_biUnion, dyadBox, E_all,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      refine ⟨fun r => Nat.log 2 (x r), fun r => ?_, fun r => ?_, hlo, hhi⟩
      · exact Nat.lt_succ_of_le (Nat.log_mono_right (hx r).2)
      · exact ⟨Nat.pow_log_le_self 2 (by have := (hx r).1; clear hN; omega),
          Nat.lt_pow_succ_log_self (by decide) (x r)⟩
    · rintro ⟨e, _, hx, hlo, hhi⟩
      refine ⟨fun r => ⟨?_, ?_⟩, hlo, hhi⟩
      · exact le_trans (Nat.one_le_pow (e r) 2 (by decide)) (hx r).1
      · have hx1 : ∀ i : Fin (2 * j), 1 ≤ x i := fun i =>
          le_trans (Nat.one_le_pow (e i) 2 (by decide)) (hx i).1
        have hdiv : x r ≤ ∏ i, x i :=
          Nat.le_of_dvd (Finset.prod_pos fun i _ => hx1 i) (Finset.dvd_prod_of_mem x (Finset.mem_univ r))
        exact le_trans hdiv (le_trans hhi.le (le_trans htB hB_le))
  have hdyad_disj : Set.PairwiseDisjoint (E_all : Set (Fin (2 * j) → ℕ)) dyadBox := by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne; funext r
    have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₁).1 r)
    have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₂).1 r)
    by_contra hne_r
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · have : 2 ^ (e₁ r + 1) ≤ 2 ^ (e₂ r) := Nat.pow_le_pow_right (by decide) hlt
      clear hN; omega
    · have : 2 ^ (e₂ r + 1) ≤ 2 ^ (e₁ r) := Nat.pow_le_pow_right (by decide) hgt
      clear hN; omega
  have hbox_biUnion : ∀ {α : Type} [DecidableEq α] (S_idx : Finset α) (f_box : α → Finset (Fin (2 * j) → ℕ)),
      Set.PairwiseDisjoint (S_idx : Set α) f_box →
      boxSum (S_idx.biUnion f_box) = ∑ e ∈ S_idx, boxSum (f_box e) := by
    intro α _ S_idx f_box hdisj
    dsimp only [boxSum]
    have hstep1 : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
        lam d * ∑ m ∈ sM, β m * ∑ x ∈ S_idx.biUnion f_box,
          (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) =
        ∑ e ∈ S_idx, lam d * ∑ m ∈ sM, β m * ∑ x ∈ f_box e,
          (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) := by
      intro d _
      rw [← Finset.mul_sum]; congr 1
      have hm : ∀ m ∈ sM,
          β m * ∑ x ∈ S_idx.biUnion f_box,
            (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) =
          ∑ e ∈ S_idx, β m * ∑ x ∈ f_box e,
            (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) := by
        intro m _; rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      rw [Finset.sum_congr rfl hm, Finset.sum_comm]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  -- Split `E_all` into `E_typeI`, `E_muZero`, and `E_typeII`
  set E_typeI := E_all.filter (fun e => ∃ r₀ : Fin (2 * j), j ≤ r₀.1 ∧ (N : ℝ) ^ (36 / 100 : ℝ) ≤ ((2 ^ (e r₀) : ℕ) : ℝ))
  set E_rest := E_all.filter (fun e => ¬ (∃ r₀ : Fin (2 * j), j ≤ r₀.1 ∧ (N : ℝ) ^ (36 / 100 : ℝ) ≤ ((2 ^ (e r₀) : ℕ) : ℝ)))
  set E_typeII := E_rest.filter (fun e => ∀ r : Fin (2 * j), ((2 ^ (e r) : ℕ) : ℝ) < (N : ℝ) ^ (36 / 100 : ℝ))
  set E_muZero := E_rest.filter (fun e => ¬ ∀ r : Fin (2 * j), ((2 ^ (e r) : ℕ) : ℝ) < (N : ℝ) ^ (36 / 100 : ℝ))
  have hE_split : boxSum (E_all.biUnion dyadBox) =
      (∑ e ∈ E_typeI, boxSum (dyadBox e)) + (∑ e ∈ E_muZero, boxSum (dyadBox e)) +
      (∑ e ∈ E_typeII, boxSum (dyadBox e)) := by
    rw [hbox_biUnion E_all dyadBox hdyad_disj]
    have h1 := (Finset.sum_filter_add_sum_filter_not E_all
      (fun e => ∃ r₀ : Fin (2 * j), j ≤ r₀.1 ∧ (N : ℝ) ^ (36 / 100 : ℝ) ≤ ((2 ^ (e r₀) : ℕ) : ℝ))
      (fun e => boxSum (dyadBox e))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not E_rest
      (fun e => ∀ r : Fin (2 * j), ((2 ^ (e r) : ℕ) : ℝ) < (N : ℝ) ^ (36 / 100 : ℝ))
      (fun e => boxSum (dyadBox e))).symm
    dsimp only [E_typeI, E_rest, E_typeII, E_muZero] at h1 h2 ⊢
    linarith only [h1, h2]
  -- 1. `E_muZero` vanishes identically (`Z = (2N)^{1/3} < N^{0.36}`)
  have hmuZero_eq : ∑ e ∈ E_muZero, boxSum (dyadBox e) = 0 := by
    have hZ_lt : Z < (N : ℝ) ^ (36 / 100 : ℝ) := by
      have h2_lt : (2 : ℝ) < (N : ℝ) ^ (8 / 100 : ℝ) := by
        have hlog : Real.log 2 < (8 / 100 : ℝ) * Real.log N := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [this, hL1000]
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ < Real.exp ((8 / 100 : ℝ) * Real.log N) := Real.exp_lt_exp.mpr hlog
          _ = (N : ℝ) ^ (8 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
      have h3 : (2 * (N : ℝ)) ^ ((1 : ℝ) / 3) < ((N : ℝ) ^ (108 / 100 : ℝ)) ^ ((1 : ℝ) / 3) := by
        refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
        calc 2 * (N : ℝ) < (N : ℝ) ^ (8 / 100 : ℝ) * (N : ℝ) := mul_lt_mul_of_pos_right h2_lt hNpos
          _ = (N : ℝ) ^ (8 / 100 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (108 / 100 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      have hpow : ((N : ℝ) ^ (108 / 100 : ℝ)) ^ ((1 : ℝ) / 3) = (N : ℝ) ^ (36 / 100 : ℝ) := by
        rw [← Real.rpow_mul hNpos.le]; norm_num
      exact hpow ▸ h3
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨he_rest, hnot_all⟩ := Finset.mem_filter.mp he
    have hnot_I := (Finset.mem_filter.mp he_rest).2
    push Not at hnot_all
    obtain ⟨r, hr_big⟩ := hnot_all
    have hr_lt_j : r.1 < j := by
      by_contra hge
      exact hnot_I ⟨r, by clear hN; omega, hr_big⟩
    dsimp only [boxSum]
    refine Finset.sum_eq_zero fun d _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx => ?_))
    have hxr : Z < (x r : ℝ) :=
      lt_of_lt_of_le hZ_lt (le_trans hr_big (by exact_mod_cast (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r)).1))
    have hzero : hbFactor Z (wDeep N) j r (x r) = 0 := by
      unfold hbFactor roughSeq
      rw [ite_eq_left hr_lt_j, ite_eq_right (not_le.mpr hxr)]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hzero, zero_mul]
  -- 2. `E_typeI` bound (`≤ N / (84 * L^{2_140_000})`)
  have hTypeI_le : |∑ e ∈ E_typeI, boxSum (dyadBox e)| ≤
      (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by
    have hcard_E : (E_typeI.card : ℝ) ≤ (2 * L1) ^ 6 := by
      have hsub : E_typeI.card ≤ E_all.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hall : E_all.card = (Nat.log 2 N + 1) ^ (2 * j) := by
        dsimp only [E_all]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_range]
      have hlog2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * L1 := by
        have hpow : ((2 ^ (Nat.log 2 N) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by clear hN; omega)
        have hl : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
          have := Real.log_le_log (by positivity) hpow
          rwa [Nat.cast_pow, Real.log_pow] at this
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h2 : (1 : ℝ) < Real.log 4 := by
            have := Real.log_lt_log (Real.exp_pos 1) h4
            rwa [Real.log_exp] at this
          have h4eq : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
          linarith only [h2, h4eq]
        have hnat : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by nlinarith only [hl, hlog2_ge]
        push_cast; rw [hL1_def]; linarith only [hnat]
      calc (E_typeI.card : ℝ) ≤ (E_all.card : ℝ) := by exact_mod_cast hsub
        _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ (2 * j) := by rw [hall]; push_cast; rfl
        _ ≤ (2 * L1) ^ (2 * j) := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog2 _
        _ ≤ (2 * L1) ^ 6 := pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by clear hN; omega)
    calc |∑ e ∈ E_typeI, boxSum (dyadBox e)|
        ≤ ∑ e ∈ E_typeI, |boxSum (dyadBox e)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ E_typeI, (N : ℝ) / (84 * (2 * L1) ^ 6 * (Real.log N) ^ (2_140_000 : ℝ)) := by
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨r₀, hr₀_ge, hr₀_big⟩ := (Finset.mem_filter.mp he).2
          exact hb_dyadic_typeI_bound hN hD hj1 hj3 hlam hβ_sum hAt htB hB_le hMB hr₀_ge hr₀_big
      _ = (E_typeI.card : ℝ) * ((N : ℝ) / (84 * (2 * L1) ^ 6 * (Real.log N) ^ (2_140_000 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L1) ^ 6 * ((N : ℝ) / (84 * (2 * L1) ^ 6 * (Real.log N) ^ (2_140_000 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_E (by positivity)
      _ = (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by
          have hne : (2 * L1) ^ 6 ≠ 0 := by positivity
          have hden : 84 * (2 * L1) ^ 6 * (Real.log N) ^ (2_140_000 : ℝ) =
              (2 * L1) ^ 6 * (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by ring
          rw [hden, mul_div_assoc', mul_div_mul_left _ _ hne]
  -- 3. Refine `E_typeII` onto `fineGrid N T_HB` (`T_HB = ⌈L^{4_300_000}⌉₊`)
  set T_HB : ℕ := ⌈(Real.log N) ^ (4_300_000 : ℝ)⌉₊
  have hTHB_lo : (Real.log N) ^ (4_300_000 : ℝ) ≤ (T_HB : ℝ) := Nat.le_ceil _
  have hTHB1 : 1 ≤ T_HB := by
    have h1 : (1 : ℝ) ≤ (Real.log N) ^ (4_300_000 : ℝ) := Real.one_le_rpow hL1_ge1 (by norm_num)
    exact_mod_cast le_trans h1 hTHB_lo
  set G_all := (Fintype.piFinset (fun _ : Fin (2 * j) => fineGrid N T_HB)).filter
    (fun g => ∀ r : Fin (2 * j), ((2 ^ (g r).1 : ℕ) : ℝ) < (N : ℝ) ^ (36 / 100 : ℝ))
  let fineBox : (Fin (2 * j) → ℕ × ℕ) → Finset (Fin (2 * j) → ℕ) :=
    fun g => (Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB)).filter
      (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t)
  have hfine_disj : Set.PairwiseDisjoint (G_all : Set (Fin (2 * j) → ℕ × ℕ)) fineBox := by
    intro g₁ hg₁ g₂ hg₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne; funext r
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₁).1 r
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₂).1 r
    have hg1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg₁).1 r
    have hg2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg₂).1 r
    by_contra hne_r
    have hd := fineCell_pairwiseDisjoint N T_HB hg1 hg2 hne_r
    exact Finset.disjoint_left.mp hd h1 h2
  have hTypeII_eq_G : E_typeII.biUnion dyadBox = G_all.biUnion fineBox := by
    ext x
    simp only [Finset.mem_biUnion, dyadBox, fineBox, Finset.mem_filter, Fintype.mem_piFinset,
      E_typeII, E_rest, E_all, G_all, Finset.mem_range]
    constructor
    · rintro ⟨e, ⟨⟨he_all, _⟩, he_small⟩, hx_dyad, hlo, hhi⟩
      have hx1 : ∀ r, 1 ≤ x r := fun r => le_trans (Nat.one_le_pow _ 2 (by decide)) (Finset.mem_Ico.mp (hx_dyad r)).1
      have hxN : ∀ r, x r ≤ N := fun r =>
        le_trans (Nat.le_of_dvd (Finset.prod_pos fun i _ => hx1 i) (Finset.dvd_prod_of_mem x (Finset.mem_univ r)))
          (le_trans hhi.le (le_trans htB hB_le))
      have hex : ∀ r : Fin (2 * j), ∃ p ∈ fineGrid N T_HB, x r ∈ fineCell p.1 p.2 T_HB ∧ p.1 = e r := by
        intro r
        obtain ⟨⟨e', k'⟩, hmem, hcell⟩ := exists_mem_fineGrid hTHB1 (hx1 r) (hxN r)
        have hlt : k' < T_HB := Finset.mem_range.mp (Finset.mem_product.mp hmem).2
        have hdy' := fineCell_subset_dyadic hlt hcell
        have heq : e' = e r := by
          have h1 := Finset.mem_Ico.mp hdy'
          dsimp only at h1
          have h2 := Finset.mem_Ico.mp (hx_dyad r)
          by_contra hne_r
          rcases lt_or_gt_of_ne hne_r with hlt' | hgt'
          · have : 2 ^ (e' + 1) ≤ 2 ^ (e r) := Nat.pow_le_pow_right (by decide) hlt'
            clear hN; omega
          · have : 2 ^ (e r + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by decide) hgt'
            clear hN; omega
        exact ⟨(e', k'), hmem, hcell, heq⟩
      choose g hg_mem hg_cell hg_fst using hex
      refine ⟨g, ⟨hg_mem, fun r => by rw [hg_fst r]; exact he_small r⟩, hg_cell, hlo, hhi⟩
    · rintro ⟨g, ⟨hg_mem, hg_small⟩, hx_cell, hlo, hhi⟩
      refine ⟨fun r => (g r).1, ⟨⟨fun r => Finset.mem_range.mp (Finset.mem_product.mp (hg_mem r)).1, ?_⟩, hg_small⟩,
        fun r => fineCell_subset_dyadic (Finset.mem_range.mp (Finset.mem_product.mp (hg_mem r)).2) (hx_cell r), hlo, hhi⟩
      rintro ⟨r₀, _, hbig⟩
      linarith only [hbig, hg_small r₀]
  have hTypeII_sum_eq : ∑ e ∈ E_typeII, boxSum (dyadBox e) = ∑ g ∈ G_all, boxSum (fineBox g) := by
    have h1 := hbox_biUnion E_typeII dyadBox (hdyad_disj.subset (by
      intro e he; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1))
    rw [← h1, hTypeII_eq_G]
    exact hbox_biUnion G_all fineBox hfine_disj
  -- Split `G_all` into `G_bdry` and `G_int`
  set G_bdry := G_all.filter (fun g =>
    ∏ r, fineLo (g r).1 (g r).2 T_HB < A ∨ t ≤ ∏ r, (fineHi (g r).1 (g r).2 T_HB - 1))
  set G_int := G_all.filter (fun g =>
    ¬ (∏ r, fineLo (g r).1 (g r).2 T_HB < A ∨ t ≤ ∏ r, (fineHi (g r).1 (g r).2 T_HB - 1)))
  have hG_split : ∑ g ∈ G_all, boxSum (fineBox g) =
      (∑ g ∈ G_bdry, boxSum (fineBox g)) + (∑ g ∈ G_int, boxSum (fineBox g)) :=
    (Finset.sum_filter_add_sum_filter_not G_all _ _).symm
  -- 3a. `G_bdry` bound via `hb_typeII_bdry_bound` (`≤ N / (84 * L^{2_140_000})`)
  have hG_bdry_le : |∑ g ∈ G_bdry, boxSum (fineBox g)| ≤
      (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by
    have heq : ∑ g ∈ G_bdry, boxSum (fineBox g) =
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
          ∑ m ∈ sM, β m * ∑ g ∈ G_bdry, ∑ x ∈ fineBox g,
            (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) := by
      dsimp only [boxSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
    rw [heq]
    exact hb_typeII_bdry_bound hN hD hj1 hj3 hTHB_lo hlam hM1 hM_ub hsM hβ_pt hAt htB hMB hprod_lt G_bdry
      (fun g hg => ⟨fun r => Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1 r,
        (Finset.mem_filter.mp hg).2⟩)
  -- 3b. `G_int` bound via `hb_typeII_interior_box_bound` (`≤ N / (84 * L^{2_140_000})`)
  have hG_int_le : |∑ g ∈ G_int, boxSum (fineBox g)| ≤
      (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by
    have heach : ∀ g ∈ G_int, |boxSum (fineBox g)| ≤ (N : ℝ) / (Real.log N) ^ (28_000_000 : ℝ) := by
      intro g hg
      obtain ⟨hg_all, hnot_bdry⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg_grid', hg_small⟩ := Finset.mem_filter.mp hg_all
      have hg_grid : ∀ r, g r ∈ fineGrid N T_HB := fun r => Fintype.mem_piFinset.mp hg_grid' r
      push Not at hnot_bdry
      obtain ⟨hg_lo, hg_hi⟩ := hnot_bdry
      by_cases hne : ∀ r, (fineCell (g r).1 (g r).2 T_HB).Nonempty
      · have hfilt : fineBox g = Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB) := by
          dsimp only [fineBox]
          refine Finset.filter_true_of_mem fun x hx => ?_
          have hlo : A ≤ ∏ r, x r := le_trans hg_lo (Finset.prod_le_prod fun r _ =>
            (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx r)).1)
          have hhi : ∏ r, x r < t := lt_of_le_of_lt (Finset.prod_le_prod fun r _ => by
            have := (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx r)).2; clear hN; omega) hg_hi
          exact ⟨hlo, hhi⟩
        rw [hfilt]
        exact hb_typeII_interior_box_bound hZ hN hD hj1 hj3 hlam hM1 hsM hβ_pt hA_lo htB hB_le hMB
          hg_grid hne hg_lo hg_hi hg_small
      · push Not at hne
        obtain ⟨r, hr_emp⟩ := hne
        have hemp : fineBox g = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r
          rw [hr_emp] at hmem; exact Finset.notMem_empty _ hmem
        dsimp only [boxSum]; rw [hemp]; simp [Finset.sum_empty]
        positivity
    -- Bound `G_int.card ≤ (8 * L ^ 4_300_001) ^ 6`
    obtain ⟨m430, hm430⟩ : ∃ m : ℕ, m = 4_300_000 := ⟨_, rfl⟩
    obtain ⟨m430_1, hm430_1⟩ : ∃ m : ℕ, m = 4_300_001 := ⟨_, rfl⟩
    obtain ⟨m258, hm258⟩ : ∃ m : ℕ, m = 25_800_006 := ⟨_, rfl⟩
    obtain ⟨m280, hm280⟩ : ∃ m : ℕ, m = 28_000_000 := ⟨_, rfl⟩
    obtain ⟨m214, hm214⟩ : ∃ m : ℕ, m = 2_140_000 := ⟨_, rfl⟩
    obtain ⟨m59, hm59⟩ : ∃ m : ℕ, m = 59_994 := ⟨_, rfl⟩
    have hL430_eq : (Real.log N) ^ (4_300_000 : ℝ) = (Real.log N) ^ m430 := by
      rw [← Real.rpow_natCast, hm430]; norm_num
    have hL280_eq : (Real.log N) ^ (28_000_000 : ℝ) = (Real.log N) ^ m280 := by
      rw [← Real.rpow_natCast, hm280]; norm_num
    have hL214_eq : (Real.log N) ^ (2_140_000 : ℝ) = (Real.log N) ^ m214 := by
      rw [← Real.rpow_natCast, hm214]; norm_num
    have hcard_G : (G_int.card : ℝ) ≤ 8 ^ 6 * (Real.log N) ^ m258 := by
      have hsub : G_int.card ≤ (Fintype.piFinset (fun _ : Fin (2 * j) => fineGrid N T_HB)).card :=
        Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hpi : (Fintype.piFinset (fun _ : Fin (2 * j) => fineGrid N T_HB)).card = (fineGrid N T_HB).card ^ (2 * j) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hfg : ((fineGrid N T_HB).card : ℝ) ≤ 8 * (Real.log N) ^ m430_1 := by
        have h1 := card_fineGrid_le (N := N) (T := T_HB) (by clear hN; omega)
        have hT_ub : (T_HB : ℝ) ≤ 2 * (Real.log N) ^ m430 := by
          have hceil : (T_HB : ℝ) < (Real.log N) ^ (4_300_000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          rw [hL430_eq] at hceil
          have hge1 : (1 : ℝ) ≤ (Real.log N) ^ m430 := one_le_pow₀ hL1_ge1
          linarith only [hceil, hge1]
        have h2L : 2 * (1 + Real.log N) ≤ 4 * Real.log N := by linarith only [hL1000]
        calc ((fineGrid N T_HB).card : ℝ)
            ≤ 2 * (1 + Real.log N) * (T_HB : ℝ) := h1
          _ ≤ (4 * Real.log N) * (2 * (Real.log N) ^ m430) := mul_le_mul h2L hT_ub (Nat.cast_nonneg _) (by positivity)
          _ = 8 * (Real.log N * (Real.log N) ^ m430) := by ring
          _ = 8 * (Real.log N) ^ m430_1 := by
              rw [← pow_succ', show m430 + 1 = m430_1 by rw [hm430, hm430_1]]
      have h8ge1 : (1 : ℝ) ≤ 8 * (Real.log N) ^ m430_1 := by
        have : (1 : ℝ) ≤ (Real.log N) ^ m430_1 := one_le_pow₀ hL1_ge1
        linarith only [this]
      calc (G_int.card : ℝ) ≤ ((fineGrid N T_HB).card : ℝ) ^ (2 * j) := by
            rw [← Nat.cast_pow, ← hpi]; exact_mod_cast hsub
        _ ≤ (8 * (Real.log N) ^ m430_1) ^ (2 * j) := pow_le_pow_left₀ (Nat.cast_nonneg _) hfg _
        _ ≤ (8 * (Real.log N) ^ m430_1) ^ 6 := pow_le_pow_right₀ h8ge1 (by clear hN; omega)
        _ = 8 ^ 6 * ((Real.log N) ^ m430_1) ^ 6 := mul_pow _ _ 6
        _ = 8 ^ 6 * (Real.log N) ^ m258 := by
            rw [← pow_mul, show m430_1 * 6 = m258 by rw [hm430_1, hm258]]
    have hconst : (84 : ℝ) * 8 ^ 6 ≤ (Real.log N) ^ m59 := by
      have h3 : (84 : ℝ) * 8 ^ 6 ≤ (Real.log N) ^ 3 := by
        have h1 : (1000 : ℝ) ^ 3 ≤ (Real.log N) ^ 3 := pow_le_pow_left₀ (by norm_num) hL1000.le 3
        linarith only [h1, show (84 : ℝ) * 8 ^ 6 = 22_020_096 by norm_num,
          show (1000 : ℝ) ^ 3 = 1_000_000_000 by norm_num]
      exact le_trans h3 (pow_le_pow_right₀ hL1_ge1 (by rw [hm59]; decide))
    calc |∑ g ∈ G_int, boxSum (fineBox g)|
        ≤ ∑ g ∈ G_int, |boxSum (fineBox g)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ G_int, (N : ℝ) / (Real.log N) ^ (28_000_000 : ℝ) := Finset.sum_le_sum heach
      _ = (G_int.card : ℝ) * ((N : ℝ) / (Real.log N) ^ m280) := by rw [Finset.sum_const, nsmul_eq_mul, hL280_eq]
      _ ≤ 8 ^ 6 * (Real.log N) ^ m258 * ((N : ℝ) / (Real.log N) ^ m280) :=
          mul_le_mul_of_nonneg_right hcard_G (div_nonneg hNpos.le (pow_nonneg hLpos.le _))
      _ ≤ (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by
          rw [hL214_eq, mul_div_assoc', div_le_div_iff₀ (pow_pos hLpos m280) (mul_pos (by norm_num) (pow_pos hLpos m214))]
          have hpow : (Real.log N) ^ m280 = (Real.log N) ^ m59 * (Real.log N) ^ m258 * (Real.log N) ^ m214 := by
            rw [← pow_add, ← pow_add, show m59 + m258 + m214 = m280 by rw [hm59, hm258, hm214, hm280]]
          rw [hpow]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hNpos.le)
            (mul_nonneg (pow_nonneg hLpos.le m258) (pow_nonneg hLpos.le m214))
          linarith only [hm,
            show 8 ^ 6 * (Real.log N) ^ m258 * (N : ℝ) * (84 * (Real.log N) ^ m214) =
              84 * 8 ^ 6 * (N : ℝ) * ((Real.log N) ^ m258 * (Real.log N) ^ m214) by ring,
            show (N : ℝ) * ((Real.log N) ^ m59 * (Real.log N) ^ m258 * (Real.log N) ^ m214) =
              (Real.log N) ^ m59 * (N : ℝ) * ((Real.log N) ^ m258 * (Real.log N) ^ m214) by ring]
  -- Combine `Type I + Type II bdry + Type II int ≤ 3 / 84 = 1 / 28`
  change |boxSum ((Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter
    (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t))| ≤ _
  rw [hdyad_part, hE_split, hmuZero_eq, add_zero, hTypeII_sum_eq, hG_split]
  have htri1 := abs_add_le (∑ e ∈ E_typeI, boxSum (dyadBox e))
    ((∑ g ∈ G_bdry, boxSum (fineBox g)) + (∑ g ∈ G_int, boxSum (fineBox g)))
  have htri2 := abs_add_le (∑ g ∈ G_bdry, boxSum (fineBox g)) (∑ g ∈ G_int, boxSum (fineBox g))
  have h3 : (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) +
      (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) +
      (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) =
      (N : ℝ) / (28 * (Real.log N) ^ (2_140_000 : ℝ)) := by
    rw [← add_div, ← add_div, show (N : ℝ) + (N : ℝ) + (N : ℝ) = 3 * (N : ℝ) by ring,
      show 84 * (Real.log N) ^ (2_140_000 : ℝ) = 3 * (28 * (Real.log N) ^ (2_140_000 : ℝ)) by ring,
      mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]
  linarith only [htri1, htri2, hTypeI_le, hG_bdry_le, hG_int_le, h3]

/-! ### Main unified theorem: `prime_mul_seq_error_bound` -/

open Classical in
/-- Unified progression error bound for `∑_{m ∈ sM} β m * ∑_{p ∈ Ico A B, p.Prime} apDiscTerm N d (m * p)`:
under `M ≤ N^{0.33}`, `A ≥ N^{0.66}`, `M * B ≤ 2 N`, and `m * n < N`, the error is `≤ N / L^{2_140_000}`. -/
theorem prime_mul_seq_error_bound {N D A B M : ℕ}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    {lam β : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ deepColumn.F * tau d ^ 2)
    {sM : Finset ℕ} (hM1 : 1 ≤ M) (hM_ub : (M : ℝ) ≤ (N : ℝ) ^ (33 / 100 : ℝ))
    (hsM : ∀ m ∈ sM, M ≤ m ∧ m < 2 * M)
    (hβ_pt : ∀ m ∈ sM, |β m| ≤ Real.log N)
    (hβ_sum : ∑ m ∈ sM, |β m| ≤ 2 * (M : ℝ))
    (hA_lo : (N : ℝ) ^ (66 / 100 : ℝ) ≤ (A : ℝ))
    (hB_le : B ≤ N) (hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ))
    (hprod_lt : ∀ m ∈ sM, ∀ n ∈ Finset.Ico A B, m * n < N) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m * ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, apDiscTerm N d (m * p)| ≤
      (N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  by_cases hAB : A < B
  · -- Step 1: Prime-power reduction via `prime_mul_seq_prime_powers_le`
    have hpp := prime_mul_seq_prime_powers_le hN hD hlam hM1 hM_ub hsM hβ_pt hA_lo hB_le hMB hprod_lt
    -- Step 2: Abel summation on `Ico A B` with weight `1 / log n`
    have hlogA_ge1 : (1 : ℝ) ≤ Real.log A := by
      have h1 : (66 / 100 : ℝ) * Real.log N ≤ Real.log A := by
        have h2 := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hA_lo
        rwa [Real.log_rpow hNpos] at h2
      linarith only [h1, hL1000]
    have hA1 : 1 ≤ A := by
      have h1 : (1 : ℝ) < (A : ℝ) := lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast (by clear hN; omega : 1 < N)) (by norm_num)) hA_lo
      exact_mod_cast h1.le
    let innerA : ℕ → ℝ := fun n =>
      (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) *
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
          ∑ m ∈ sM, β m * apDiscTerm N d (m * n)
    have hreord :
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
          ∑ m ∈ sM, β m * ∑ n ∈ Finset.Ico A B,
            (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n) =
        ∑ n ∈ Finset.Ico A B, (1 / Real.log n) * innerA n := by
      dsimp only [innerA]
      trans (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
          ∑ n ∈ Finset.Ico A B, ∑ m ∈ sM,
            lam d * (β m * ((1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n))))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hm : ∀ m ∈ sM,
            β m * ∑ n ∈ Finset.Ico A B,
              (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n) =
            ∑ n ∈ Finset.Ico A B,
              β m * ((1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n)) :=
          fun m _ => Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl hm, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    -- Partial sum bound on `Ico A t` for any `t ∈ Icc A B`
    have hpart : ∀ t ∈ Finset.Icc A B, |∑ n ∈ Finset.Ico A t, innerA n| ≤
        (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) := by
      intro t ht
      obtain ⟨hAt, htB⟩ := Finset.mem_Icc.mp ht
      -- Reorder `∑_{n ∈ Ico A t} innerA n` back to `∑_d lam d * ∑_m β m * ∑_{n ∈ Ico A t} ...`
      have hrev : ∑ n ∈ Finset.Ico A t, innerA n =
          ∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (j - 1) * (Nat.choose 3 j : ℝ) *
            ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
              ∑ m ∈ sM, β m *
                ∑ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter
                    (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
                  (∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
                    apDiscTerm N d (m * ∏ r, x r) := by
        have hexp : ∑ n ∈ Finset.Ico A t, innerA n =
            ∑ n ∈ Finset.Ico A t, ∑ j ∈ Finset.Icc 1 3,
              ((-1 : ℝ) ^ (j - 1) * (Nat.choose 3 j : ℝ)) *
                ((∑ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter (fun x => ∏ r, x r = n),
                    ∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
                  ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
                    ∑ m ∈ sM, β m * apDiscTerm N d (m * n)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := le_trans hA1 (Finset.mem_Ico.mp hn).1
          have hnN : n ≤ N := le_trans (Finset.mem_Ico.mp hn).2.le (le_trans htB hB_le)
          dsimp only [innerA]
          rw [rough_vonMangoldt_eq_hb_sum (N := N) (wDeep N) hn1 hnN, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]; congr 1
        have hfib_n : ∑ n ∈ Finset.Ico A t,
              (∑ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter (fun x => ∏ r, x r = n),
                  ∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
                (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
                  ∑ m ∈ sM, β m * apDiscTerm N d (m * n)) =
            ∑ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter
                (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
              (∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
                (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
                  ∑ m ∈ sM, β m * apDiscTerm N d (m * ∏ r, x r)) := by
          have hmaps : ∀ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter
              (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t), (∏ r, x r) ∈ Finset.Ico A t := fun x hx =>
            Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
          have h1 := Finset.sum_fiberwise_of_maps_to (g := fun x : Fin (2 * j) → ℕ => ∏ r, x r) hmaps
            (fun x => (∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
              (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
                ∑ m ∈ sM, β m * apDiscTerm N d (m * ∏ r, x r)))
          rw [← h1]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr ?_ fun x hx => by rw [(Finset.mem_filter.mp hx).2]
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
          constructor
          · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hn⟩, rfl⟩
          · rintro ⟨⟨hx, _⟩, hpeq⟩; exact ⟨hx, hpeq⟩
        rw [hfib_n]
        trans (∑ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter
            (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
            ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
              lam d * ∑ m ∈ sM, β m *
                ((∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r)))
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [mul_left_comm, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum]
      rw [hrev]
      calc |∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (j - 1) * (Nat.choose 3 j : ℝ) * _|
          ≤ ∑ j ∈ Finset.Icc 1 3, (Nat.choose 3 j : ℝ) *
              ((N : ℝ) / (28 * (Real.log N) ^ (2_140_000 : ℝ))) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              (hb_fixed_j_bound hZ hN hD (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
                hlam hM1 hM_ub hsM hβ_pt hβ_sum hA_lo hAt htB hB_le hMB hprod_lt)
              (Nat.cast_nonneg _)
        _ = (∑ j ∈ Finset.Icc 1 3, (Nat.choose 3 j : ℝ)) *
              ((N : ℝ) / (28 * (Real.log N) ^ (2_140_000 : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ = (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) := by
            have hsum7 : ∑ j ∈ Finset.Icc 1 3, (Nat.choose 3 j : ℝ) = 7 := by
              have h1 : Finset.Icc 1 3 = {1, 2, 3} := by decide
              rw [h1]; norm_num
            rw [hsum7, mul_div_assoc',
              show 28 * (Real.log N) ^ (2_140_000 : ℝ) = 7 * (4 * (Real.log N) ^ (2_140_000 : ℝ)) by ring,
              mul_div_mul_left _ _ (by norm_num : (7 : ℝ) ≠ 0)]
    have habel := abs_sum_mul_antitone_Ico_le (A := A) (B := B) (f := fun n => 1 / Real.log n) (a := innerA)
      (fun n hn => div_nonneg zero_le_one (Real.log_natCast_nonneg n))
      (fun x y hAx hxy _ => by
        have hxpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one
          (le_trans hlogA_ge1 (Real.log_le_log (Nat.cast_pos.mpr hA1) (Nat.cast_le.mpr hAx)))
        exact one_div_le_one_div_of_le hxpos
          (Real.log_le_log (Nat.cast_pos.mpr (le_trans hA1 hAx)) (Nat.cast_le.mpr hxy)))
      hpart
    rw [ite_eq_left hAB] at habel
    have hinvA : 1 / Real.log A ≤ 1 := div_le_one_of_le₀ hlogA_ge1 (by linarith only [hlogA_ge1])
    have hmain : |∑ n ∈ Finset.Ico A B, (1 / Real.log n) * innerA n| ≤
        (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) :=
      le_trans habel (by
        have hm := mul_le_mul_of_nonneg_right hinvA
          (show 0 ≤ (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) by positivity)
        linarith only [hm])
    rw [← hreord] at hmain
    have htri := abs_sub_le
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m * ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, apDiscTerm N d (m * p))
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m * ∑ n ∈ Finset.Ico A B,
          (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n))
      0
    rw [sub_zero, sub_zero] at htri
    have hhalf : (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) +
        (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) ≤
        (N : ℝ) / (Real.log N) ^ (2_140_000 : ℝ) := by
      rw [← add_div, div_le_div_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _))
        (Real.rpow_pos_of_pos hLpos _)]
      have hpos : 0 ≤ (N : ℝ) * (Real.log N) ^ (2_140_000 : ℝ) := by positivity
      linarith only [hpos,
        show ((N : ℝ) + (N : ℝ)) * (Real.log N) ^ (2_140_000 : ℝ) = 2 * ((N : ℝ) * (Real.log N) ^ (2_140_000 : ℝ)) by ring,
        show (N : ℝ) * (4 * (Real.log N) ^ (2_140_000 : ℝ)) = 4 * ((N : ℝ) * (Real.log N) ^ (2_140_000 : ℝ)) by ring]
    linarith only [htri, hpp, hmain, hhalf]
  · rw [Finset.Ico_eq_empty hAB]
    simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity

end GoldbachBelowTwo.Distribution.TransferPP
