import GoldbachBelowTwo.Distribution.TransferPP.FineGrid
import GoldbachBelowTwo.Distribution.WP57.HeathBrown

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Order-3 Heath–Brown tuple expansion, prime-power removal, and factor character sums

Layer 2a supporting `PrimeSeqHB.lean`:
* `arithProd_apply_eq_sum_tuples`: `m`-fold Dirichlet convolution as a sum over `Fin m → Icc 1 N`.
* `card_tuples_prod_eq_divK`: cardinality of `{x : Fin m → Icc 1 N | ∏ r, x r = n}` equals `divK m n`.
* `hbFactor`, `rough_vonMangoldt_eq_hb_sum`: order-3 Heath–Brown identity on `w`-rough integers.
* `prime_mul_seq_prime_powers_le`: replaces `1_{p.Prime}` by `vonMangoldt n * roughInd / log n`
  with error `≤ N / (4 * (log N)^{2_140_000})`.
* `hb_factor_charSum_bound`: bounds `‖charSum I (hbFactor Z (wDeep N) j r) k ψ‖` on any fine cell
  `I ⊆ [2^e, 2^{e+1})` with `N^{1/10} ≤ 2^e` via `RoughSWLemma` + Abel summation.
-/

open Finset Real ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### `m`-fold Dirichlet convolution and `divK` tuple counts -/

/-- `m`-fold Dirichlet convolution evaluated at `n ∈ [1, N]` equals the tuple sum over `Fin m → Icc 1 N`. -/
theorem arithProd_apply_eq_sum_tuples {m N : ℕ} (f : Fin m → ArithmeticFunction ℝ)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (∏ r : Fin m, f r) n =
      ∑ x ∈ (Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 N)).filter (fun x => ∏ r, x r = n),
        ∏ r : Fin m, f r (x r) := by
  induction m generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ArithmeticFunction.one_apply]
    by_cases h1 : n = 1
    · subst h1
      simp
    · have hemp : (Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 N)).filter
          (fun _ => (1 : ℕ) = n) = ∅ := by
        ext x; simp [Ne.symm h1]
      rw [hemp, Finset.sum_empty, ite_eq_right h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply]
    have hinner : ∀ ab ∈ n.divisorsAntidiagonal,
        f 0 ab.1 * (∏ i : Fin m, f i.succ) ab.2 =
        ∑ y ∈ (Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 N)).filter (fun y => ∏ i, y i = ab.2),
          f 0 ab.1 * ∏ i : Fin m, f i.succ (y i) := by
      intro ab hab
      have hmem := Nat.mem_divisorsAntidiagonal.mp hab
      have hab2_pos : 1 ≤ ab.2 := Nat.pos_of_ne_zero fun h0 => hmem.2 (by rw [← hmem.1, h0, mul_zero])
      have hab1_pos : 1 ≤ ab.1 := Nat.pos_of_ne_zero fun h0 => hmem.2 (by rw [← hmem.1, h0, zero_mul])
      have hab2_le : ab.2 ≤ N := le_trans (Nat.le_mul_of_pos_left _ hab1_pos) (by rw [hmem.1]; exact hnN)
      rw [ih (fun i => f i.succ) hab2_pos hab2_le, Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => Fin.cons p.1.1 p.2)
      (fun x => ⟨(x 0, ∏ i : Fin m, x i.succ), fun i => x i.succ⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_Icc] at hp
      have hab1_pos : 1 ≤ p.1.1 := Nat.pos_of_ne_zero fun h0 => hp.1.2 (by rw [← hp.1.1, h0, zero_mul])
      have hab2_pos : 1 ≤ p.1.2 := Nat.pos_of_ne_zero fun h0 => hp.1.2 (by rw [← hp.1.1, h0, mul_zero])
      have hab1_le : p.1.1 ≤ N := le_trans (Nat.le_mul_of_pos_right _ hab2_pos) (by rw [hp.1.1]; exact hnN)
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_, ?_⟩
      · refine Fin.cases ?_ ?_ r
        · exact Finset.mem_Icc.mpr ⟨hab1_pos, hab1_le⟩
        · intro i; exact Finset.mem_Icc.mpr (hp.2.1 i)
      · rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hp.2.2, hp.1.1]
    · intro x hx
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      refine Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, by omega⟩,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hx.1 i.succ), rfl⟩⟩
      rw [← Fin.prod_univ_succ]; exact hx.2
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp
      ext1
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact Prod.ext rfl hp.2.2
      · simp only [Fin.cons_succ, heq_eq_eq]
    · intro x _
      funext r
      refine Fin.cases rfl (fun _ => rfl) r
    · intro p _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

/-- Cardinality of `{x : Fin m → Icc 1 N | ∏ r, x r = n}` equals `divK m n` (for `1 ≤ n ≤ N`). -/
theorem card_tuples_prod_eq_divK {m N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ((Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 N)).filter (fun x => ∏ r, x r = n)).card =
      divK m n := by
  have hζ : ∀ r : ℕ, ∀ k : ℕ, ((ζ : ArithmeticFunction ℝ) ^ r) k = (divK r k : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro k
      simp [ArithmeticFunction.one_apply, divK_zero_eq]
    | succ r ih =>
      intro k
      rw [pow_succ', ArithmeticFunction.mul_apply, divK_succ_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have h1 : ab.1 ≠ 0 := fun h0 => (Nat.mem_divisorsAntidiagonal.mp hab).2
        (by rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, h0, zero_mul])
      simp [ArithmeticFunction.zeta_apply, h1, ih ab.2]
  have hR : (((Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 N)).filter (fun x => ∏ r, x r = n)).card : ℝ) =
      (divK m n : ℝ) := by
    rw [← hζ m n]
    have hprod := arithProd_apply_eq_sum_tuples (N := N) (f := fun _ : Fin m => (ζ : ArithmeticFunction ℝ)) hn1 hnN
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    rw [hprod]
    have h1 : ∀ x ∈ (Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 N)).filter (fun x => ∏ r, x r = n),
        ∏ r : Fin m, (ζ : ArithmeticFunction ℝ) (x r) = 1 := by
      intro x hx
      refine Finset.prod_eq_one fun r _ => ?_
      have hr := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r)).1
      simp [ArithmeticFunction.zeta_apply, show x r ≠ 0 by omega]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hR

/-! ### Order-3 Heath–Brown rough tuple expansion -/

open Classical in
/-- The `r`-th factor function in the `j`-th term (`1 ≤ j ≤ 3`) of the `w`-rough order-3
Heath–Brown identity with cutoff `Z`. -/
noncomputable def hbFactor (Z w : ℝ) (j : ℕ) (r : Fin (2 * j)) (n : ℕ) : ℝ :=
  if r.1 < j then (if (n : ℝ) ≤ Z then roughSeq (fun m => (μ m : ℝ)) w n else 0)
  else if r.1 + 1 < 2 * j then roughSeq (fun _ => 1) w n
  else Real.log n * roughSeq (fun _ => 1) w n

theorem hbFactor_abs_le {Z w : ℝ} {j N : ℕ} (r : Fin (2 * j)) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |hbFactor Z w j r n| ≤ if r.1 + 1 = 2 * j then Real.log N else 1 := by
  unfold hbFactor roughSeq
  by_cases h1 : r.1 < j
  · have hne : ¬ (r.1 + 1 = 2 * j) := by omega
    simp only [h1, ↓reduceIte, hne]
    split_ifs
    · have := ArithmeticFunction.abs_moebius_le_one (n := n); exact_mod_cast this
    · norm_num
    · norm_num
  · by_cases h2 : r.1 + 1 < 2 * j
    · have hne : ¬ (r.1 + 1 = 2 * j) := by omega
      simp only [h1, h2, ↓reduceIte, hne]
      split_ifs <;> norm_num
    · have heq : r.1 + 1 = 2 * j := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [ite_eq_left heq]
      have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have hlog_le : Real.log n ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
      split_ifs
      · rw [mul_one, abs_of_nonneg hlog_nn]; exact hlog_le
      · rw [mul_zero, abs_zero]; exact Real.log_natCast_nonneg N

theorem roughAbove_prod_iff {m : ℕ} {w : ℝ} {x : Fin m → ℕ} (hx : ∀ r, 1 ≤ x r) :
    RoughAbove w (∏ r, x r) ↔ ∀ r, RoughAbove w (x r) := by
  have hprod_ne : (∏ r, x r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => by have := hx r; omega
  constructor
  · intro h r p hp
    have hmem := Nat.mem_primeFactors.mp hp
    refine h p (Nat.mem_primeFactors.mpr ⟨hmem.1, ?_, hprod_ne⟩)
    exact dvd_trans hmem.2.1 (Finset.dvd_prod_of_mem x (Finset.mem_univ r))
  · intro h p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have hpf : ∀ (s : Finset (Fin m)), p ∣ ∏ r ∈ s, x r → ∃ r ∈ s, p ∣ x r := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro hdvd
        simp only [Finset.prod_empty] at hdvd
        exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (not_le.mpr hmem.1.one_lt)
      | @insert a s ha ih =>
        intro hdvd
        rw [Finset.prod_insert ha] at hdvd
        rcases hmem.1.dvd_mul.mp hdvd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨r, hr, hpr⟩ := ih h2
          exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
    obtain ⟨r, _, hpr⟩ := hpf Finset.univ hmem.2.1
    exact h r p (Nat.mem_primeFactors.mpr ⟨hmem.1, hpr, by have := hx r; omega⟩)

open Classical in
/-- Exact `w`-rough order-3 Heath–Brown tuple expansion for `1 ≤ n ≤ N` (`Z = (2N)^{1/3}`). -/
theorem rough_vonMangoldt_eq_hb_sum {N n : ℕ} (w : ℝ) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    roughSeq (fun _ => 1) w n * vonMangoldt n =
      ∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (j - 1) * (Nat.choose 3 j : ℝ) *
        ∑ x ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Finset.Icc 1 N)).filter (fun x => ∏ r, x r = n),
          ∏ r : Fin (2 * j), hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) w j r (x r) := by
  set Z : ℝ := (2 * N : ℝ) ^ ((1 : ℝ) / 3)
  rw [WP57.heathBrown3_of_le_two_mul (by omega : n ≤ 2 * N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [← mul_assoc, mul_comm (roughSeq (fun _ => 1) w n), mul_assoc]
  congr 1
  -- Define the un-roughed arithmetic functions matching `(muLe Z)^j * ζ^{j-1} * log`
  let f : Fin (2 * j) → ArithmeticFunction ℝ := fun r =>
    if r.1 < j then WP57.muLe Z
    else if r.1 + 1 < 2 * j then (ζ : ArithmeticFunction ℝ)
    else ArithmeticFunction.log
  have hprod_eq : (∏ r : Fin (2 * j), f r) =
      WP57.muLe Z ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) * ArithmeticFunction.log := by
    have hsplit : (Finset.univ : Finset (Fin (2 * j))) =
        Finset.univ.filter (fun r : Fin (2 * j) => r.1 < j) ∪
        (Finset.univ.filter (fun r : Fin (2 * j) => j ≤ r.1 ∧ r.1 + 1 < 2 * j) ∪
          {⟨2 * j - 1, by omega⟩}) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff, Fin.ext_iff]; omega
    have hd1 : Disjoint (Finset.univ.filter (fun r : Fin (2 * j) => r.1 < j))
        (Finset.univ.filter (fun r : Fin (2 * j) => j ≤ r.1 ∧ r.1 + 1 < 2 * j) ∪
          {⟨2 * j - 1, by omega⟩}) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
    have hd2 : Disjoint (Finset.univ.filter (fun r : Fin (2 * j) => j ≤ r.1 ∧ r.1 + 1 < 2 * j))
        {⟨2 * j - 1, by omega⟩} := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at h1 h2; omega
    rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
    have hA : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * j) => r.1 < j), f r = WP57.muLe Z ^ j := by
      have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * j) => r.1 < j), f r = WP57.muLe Z := by
        intro r hr; dsimp only [f]; rw [ite_eq_left (Finset.mem_filter.mp hr).2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun r : Fin (2 * j) => r.1 < j)).card = j := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_ |>.trans (Finset.card_range j)
        · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro k hk; have hk' := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      exact hcard
    have hB : ∏ r ∈ Finset.univ.filter (fun r : Fin (2 * j) => j ≤ r.1 ∧ r.1 + 1 < 2 * j), f r =
        (ζ : ArithmeticFunction ℝ) ^ (j - 1) := by
      have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * j) => j ≤ r.1 ∧ r.1 + 1 < 2 * j),
          f r = (ζ : ArithmeticFunction ℝ) := by
        intro r hr
        have h := (Finset.mem_filter.mp hr).2
        dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_left h.2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
      congr 1
      refine Finset.card_bij (fun r _ => r.1 - j) ?_ ?_ ?_ |>.trans (Finset.card_range (j - 1))
      · intro r hr; have h := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
        exact Fin.ext (by omega)
      · intro k hk; have hk' := Finset.mem_range.mp hk
        exact ⟨⟨j + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          by dsimp only; omega⟩
    have hC : f ⟨2 * j - 1, by omega⟩ = ArithmeticFunction.log := by
      dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hA, hB, hC, mul_assoc]
  rw [← hprod_eq, arithProd_apply_eq_sum_tuples f hn1 hnN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : ∀ r, 1 ≤ x r := fun r => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 r)).1
  have hprod_x : ∏ r, x r = n := (Finset.mem_filter.mp hx).2
  have hfac_eq : ∀ r : Fin (2 * j), hbFactor Z w j r (x r) = roughSeq (fun _ => 1) w (x r) * f r (x r) := by
    intro r
    have hxr0 : x r ≠ 0 := by have := hx1 r; omega
    unfold hbFactor roughSeq
    dsimp only [f]
    by_cases h1 : r.1 < j
    · simp only [h1, ↓reduceIte, WP57.muLe_apply]; split_ifs <;> ring
    · by_cases h2 : r.1 + 1 < 2 * j
      · simp only [h1, h2, ↓reduceIte]
        have hζ1 : ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) (x r) = 1 := by
          simp [ArithmeticFunction.zeta_apply, hxr0]
        rw [hζ1]; split_ifs <;> ring
      · simp only [h1, h2, ↓reduceIte, ArithmeticFunction.log_apply]; split_ifs <;> ring
  simp_rw [hfac_eq]
  rw [Finset.prod_mul_distrib]
  congr 1
  have hrough_prod : ∏ r : Fin (2 * j), roughSeq (fun _ => 1) w (x r) =
      roughSeq (fun _ => 1) w (∏ r, x r) := by
    unfold roughSeq
    by_cases h : ∀ r, RoughAbove w (x r)
    · rw [ite_eq_left ((roughAbove_prod_iff hx1).mpr h)]
      exact Finset.prod_eq_one fun r _ => ite_eq_left (h r)
    · rw [ite_eq_right (fun h' => h ((roughAbove_prod_iff hx1).mp h'))]
      push Not at h
      obtain ⟨r₀, hr₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
  rw [hrough_prod, hprod_x]

/-! ### Prime-power removal on `Ico A B` with short sequence `(sM, β)` -/

/-- Number of proper prime powers `p^r < B` (`r ≥ 2`) is at most `√B * (Nat.log 2 B + 1)`. -/
theorem card_prime_powers_le (B : ℕ) :
    (((Finset.range B).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℝ) ≤
      Real.sqrt (B : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) := by
  set S := (Finset.range B).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  set P := (Finset.Icc 2 (Nat.sqrt B)) ×ˢ (Finset.Icc 2 (Nat.log 2 B + 1))
  have hsub : S ⊆ P.image (fun pr => pr.1 ^ pr.2) := by
    intro n hn
    obtain ⟨hnB, hn_not_p, hn_pp⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range] at hnB
    obtain ⟨p, k, hp, hk, rfl⟩ := hn_pp
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hlt | hge
      · have hk1 : k = 1 := by omega
        subst hk1; simp at hn_not_p; exact absurd hp_nat hn_not_p
      · exact hge
    have hp2 : 2 ≤ p := hp_nat.two_le
    have hpsq : p * p ≤ B := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp_nat.pos hk2
        _ ≤ B := hnB.le
    have hp_sqrt : p ≤ Nat.sqrt B := Nat.le_sqrt.mpr hpsq
    have hk_log : k ≤ Nat.log 2 B + 1 := by
      have h2k : 2 ^ k ≤ B := le_trans (Nat.pow_le_pow_left hp2 k) hnB.le
      have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hnB
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2k
      omega
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp2, hp_sqrt⟩, Finset.mem_Icc.mpr ⟨hk2, hk_log⟩⟩, rfl⟩
  have hcard : S.card ≤ Nat.sqrt B * (Nat.log 2 B + 1) := by
    calc S.card ≤ (P.image (fun pr => pr.1 ^ pr.2)).card := Finset.card_le_card hsub
      _ ≤ P.card := Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt B)).card * (Finset.Icc 2 (Nat.log 2 B + 1)).card := Finset.card_product _ _
      _ ≤ Nat.sqrt B * (Nat.log 2 B + 1) := by
          simp only [Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
  have hsqrtR : (Nat.sqrt B : ℝ) ≤ Real.sqrt (B : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le B
  calc (S.card : ℝ) ≤ ((Nat.sqrt B * (Nat.log 2 B + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (Nat.sqrt B : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Real.sqrt (B : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrtR (Nat.cast_nonneg _)

private theorem prime_powers_dom {N S_card : ℕ}
    (hN : deepColumn.N₀ ≤ N)
    (hScard : (S_card : ℝ) ≤ 8 * (1 + Real.log N) * (N : ℝ) ^ (67 / 100 : ℝ)) :
    deepColumn.F * Real.log N * (Real.sqrt (S_card : ℝ) *
      Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 1295) *
        Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) +
      Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 35) *
        (1 + Real.log N) ^ 8) ≤
      (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_ge1 : (1 : ℝ) ≤ L1 := by rw [hL1_def]; linarith only [hL1000]
  have hL1_nn : 0 ≤ L1 := by linarith only [hL1_ge1]
  obtain ⟨m1295, hm1295⟩ : ∃ m : ℕ, m = 1295 := ⟨_, rfl⟩
  obtain ⟨m4095, hm4095⟩ : ∃ m : ℕ, m = 4095 := ⟨_, rfl⟩
  obtain ⟨m1350, hm1350⟩ : ∃ m : ℕ, m = 1350 := ⟨_, rfl⟩
  obtain ⟨m1351, hm1351⟩ : ∃ m : ℕ, m = 1351 := ⟨_, rfl⟩
  obtain ⟨m1353, hm1353⟩ : ∃ m : ℕ, m = 1353 := ⟨_, rfl⟩
  obtain ⟨m214, hm214⟩ : ∃ m : ℕ, m = 2_140_000 := ⟨_, rfl⟩
  obtain ⟨mtot, hmtot⟩ : ∃ m : ℕ, m = 2_141_353 := ⟨_, rfl⟩
  rw [← hm1295, ← hm4095]
  have hsqrtS : Real.sqrt (S_card : ℝ) ≤ 3 * L1 * (N : ℝ) ^ (335 / 1000 : ℝ) := by
    calc Real.sqrt (S_card : ℝ)
        ≤ Real.sqrt (9 * L1 ^ 2 * (N : ℝ) ^ (67 / 100 : ℝ)) := by
          apply Real.sqrt_le_sqrt
          have hLsq : L1 ≤ L1 ^ 2 := by nlinarith only [hL1_ge1]
          have hpos : 0 ≤ (N : ℝ) ^ (67 / 100 : ℝ) := by positivity
          nlinarith only [hScard, hLsq, hpos, hL1_ge1]
      _ = 3 * L1 * (N : ℝ) ^ (335 / 1000 : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            show Real.sqrt (9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_sq hL1_nn, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
  have hfac1 : Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m1295) * Real.sqrt ((N : ℝ) * L1 ^ m4095)) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ m1350 := by
    have hLpow : L1 ^ m1295 * L1 ^ m4095 ≤ (L1 ^ m1350) ^ 4 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ hL1_ge1 (by rw [hm1295, hm4095, hm1350]; decide)
    have hA3_nn : 0 ≤ L1 ^ m1350 := pow_nonneg hL1_nn m1350
    have hmul_eq : (N : ℝ) * L1 ^ m1295 * ((N : ℝ) * L1 ^ m4095) = (N : ℝ) ^ 2 * (L1 ^ m1295 * L1 ^ m4095) := by
      rw [mul_mul_mul_comm, ← sq]
    have hpow4 : (L1 ^ m1350) ^ 4 = ((L1 ^ m1350) ^ 2) ^ 2 := by ring
    have hinner : Real.sqrt ((N : ℝ) * L1 ^ m1295) * Real.sqrt ((N : ℝ) * L1 ^ m4095) ≤ (N : ℝ) * (L1 ^ m1350) ^ 2 := by
      rw [← Real.sqrt_mul (by positivity), hmul_eq]
      calc Real.sqrt ((N : ℝ) ^ 2 * (L1 ^ m1295 * L1 ^ m4095))
          ≤ Real.sqrt ((N : ℝ) ^ 2 * (L1 ^ m1350) ^ 4) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLpow (sq_nonneg _))
        _ = (N : ℝ) * (L1 ^ m1350) ^ 2 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le, hpow4, Real.sqrt_sq (sq_nonneg _)]
    calc Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m1295) * Real.sqrt ((N : ℝ) * L1 ^ m4095))
        ≤ Real.sqrt ((N : ℝ) * (L1 ^ m1350) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ m1350 := by
          rw [Real.sqrt_mul hNpos.le, Real.sqrt_eq_rpow, Real.sqrt_sq hA3_nn]
  have hfac2 : Real.sqrt ((N : ℝ) * L1 ^ 35) * L1 ^ 8 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ m1350 := by
    have h1 : Real.sqrt ((N : ℝ) * L1 ^ 35) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 18 := by
      calc Real.sqrt ((N : ℝ) * L1 ^ 35)
          ≤ Real.sqrt ((N : ℝ) * (L1 ^ 18) ^ 2) := by
            apply Real.sqrt_le_sqrt; apply mul_le_mul_of_nonneg_left _ hNpos.le
            rw [← pow_mul]; exact pow_le_pow_right₀ hL1_ge1 (by decide)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 18 := by
            rw [Real.sqrt_mul hNpos.le, Real.sqrt_eq_rpow, Real.sqrt_sq (pow_nonneg hL1_nn 18)]
    calc Real.sqrt ((N : ℝ) * L1 ^ 35) * L1 ^ 8
        ≤ ((N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 18) * L1 ^ 8 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hL1_nn 8)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 26 := by rw [mul_assoc, ← pow_add]
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ m1350 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1_ge1 (by rw [hm1350]; decide)) (by positivity)
  have hF_le : deepColumn.F ≤ Real.log N := by
    obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
    rw [← hF0]
    have hFpos : 0 < F0 := by
      rw [hF0, deepColumn_F_eq]; generalize ((10 : ℕ) ^ 13007) = k; exact ten_pow_pos k
    have hE : (E 2 13008 : ℝ) ≤ (E 2 13015 : ℝ) :=
      Nat.cast_le.mpr (E_strictMono 2 (by decide : 13008 < 13015)).le
    have hlogF : Real.log F0 ≤ (E 2 13015 : ℝ) := by
      rw [hF0]; exact le_trans log_deepF_le_E2_13008 hE
    exact deep_const_le_log hN hFpos hlogF
  have hcomb : deepColumn.F * Real.log N * (Real.sqrt (S_card : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m1295) * Real.sqrt ((N : ℝ) * L1 ^ m4095)) +
      Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 35) * L1 ^ 8) ≤
      6 * L1 ^ m1353 * (N : ℝ) ^ (835 / 1000 : ℝ) := by
    have hFL : deepColumn.F * Real.log N ≤ L1 ^ 2 := by
      have hL_le : Real.log N ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
      have hF_le1 : deepColumn.F ≤ L1 := le_trans hF_le hL_le
      rw [sq]
      exact mul_le_mul hF_le1 hL_le hLpos.le hL1_nn
    have hsum : Real.sqrt (S_card : ℝ) * Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m1295) * Real.sqrt ((N : ℝ) * L1 ^ m4095)) +
        Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 35) * L1 ^ 8 ≤
        6 * L1 ^ m1351 * (N : ℝ) ^ (835 / 1000 : ℝ) := by
      have h1 : Real.sqrt (S_card : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ m1350) ≤
          3 * L1 ^ m1351 * (N : ℝ) ^ (835 / 1000 : ℝ) := by
        calc Real.sqrt (S_card : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ m1350)
            ≤ (3 * L1 * (N : ℝ) ^ (335 / 1000 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ) * L1 ^ m1350) :=
              mul_le_mul_of_nonneg_right hsqrtS (mul_nonneg (by positivity) (pow_nonneg hL1_nn m1350))
          _ = 3 * (L1 * L1 ^ m1350) * ((N : ℝ) ^ (335 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = 3 * L1 ^ m1351 * (N : ℝ) ^ (835 / 1000 : ℝ) := by
              rw [← pow_succ', show m1350 + 1 = m1351 by rw [hm1350, hm1351], ← Real.rpow_add hNpos]; norm_num
      have h2 := le_trans (mul_le_mul_of_nonneg_left hfac1 (Real.sqrt_nonneg (S_card : ℝ))) h1
      have h3 : Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 35) * L1 ^ 8 ≤
          3 * L1 ^ m1351 * (N : ℝ) ^ (835 / 1000 : ℝ) := by
        rw [mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left hfac2 (Real.sqrt_nonneg (S_card : ℝ))) h1
      linarith only [h2, h3]
    have hsum_nn : 0 ≤ Real.sqrt (S_card : ℝ) *
          Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m1295) * Real.sqrt ((N : ℝ) * L1 ^ m4095)) +
        Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 35) * L1 ^ 8 :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hL1_nn 8))
    calc deepColumn.F * Real.log N * _
        ≤ L1 ^ 2 * (6 * L1 ^ m1351 * (N : ℝ) ^ (835 / 1000 : ℝ)) :=
          mul_le_mul hFL hsum hsum_nn (sq_nonneg L1)
      _ = 6 * (L1 ^ 2 * L1 ^ m1351) * (N : ℝ) ^ (835 / 1000 : ℝ) := by ring
      _ = 6 * L1 ^ m1353 * (N : ℝ) ^ (835 / 1000 : ℝ) := by
          rw [← pow_add, show 2 + m1351 = m1353 by rw [hm1351, hm1353]]
  refine le_trans hcomb ?_
  rw [le_div_iff₀ (by positivity)]
  have hdom : (24 : ℝ) * L1 ^ mtot ≤ (N : ℝ) ^ (165 / 1000 : ℝ) := by
    rw [hL1_def]
    refine deep_rpow_dominates hN (by norm_num) ?_ (by rw [hmtot]; decide) ?_
    · have h24 : Real.log 24 ≤ 24 := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24)
        linarith only [h1]
      have hE : (24 : ℝ) ≤ (E 2 13015 : ℝ) := by
        have : 24 ≤ E 2 13015 := le_trans (by rw [E_one]; norm_num : 24 ≤ E 1 2)
          (le_trans (E_mono_index (by decide) 2) (E_strictMono 2 (by decide)).le)
        exact_mod_cast this
      linarith only [h24, hE]
    · have h10 : (10 : ℝ) ≤ (E 1 330 : ℝ) := by
        have : 10 ≤ E 1 330 := by
          rw [E_one]; exact le_trans (by norm_num : 10 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by decide))
        exact_mod_cast this
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) h10
      linarith only [this]
  have hLpow : (Real.log N) ^ (2_140_000 : ℝ) ≤ L1 ^ m214 := by
    have hcast : (Real.log N) ^ (2_140_000 : ℝ) = (Real.log N) ^ m214 := by
      rw [← Real.rpow_natCast, hm214]; norm_num
    rw [hcast, hL1_def]
    exact pow_le_pow_left₀ hLpos.le (by linarith only [hLpos]) m214
  have hN165 : (N : ℝ) ^ (165 / 1000 : ℝ) * (N : ℝ) ^ (835 / 1000 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hmul : 24 * L1 ^ m1353 * (Real.log N) ^ (2_140_000 : ℝ) ≤ (N : ℝ) ^ (165 / 1000 : ℝ) := by
    calc 24 * L1 ^ m1353 * (Real.log N) ^ (2_140_000 : ℝ)
        ≤ 24 * L1 ^ m1353 * L1 ^ m214 :=
          mul_le_mul_of_nonneg_left hLpow (mul_nonneg (by norm_num) (pow_nonneg hL1_nn m1353))
      _ = 24 * L1 ^ mtot := by rw [mul_assoc, ← pow_add, show m1353 + m214 = mtot by rw [hm1353, hm214, hmtot]]
      _ ≤ (N : ℝ) ^ (165 / 1000 : ℝ) := hdom
  have hfin := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (N : ℝ) ^ (835 / 1000 : ℝ) by positivity)
  linarith only [hfin, hN165, show 6 * L1 ^ m1353 * (N : ℝ) ^ (835 / 1000 : ℝ) * (4 * (Real.log N) ^ (2_140_000 : ℝ)) =
    24 * L1 ^ m1353 * (Real.log N) ^ (2_140_000 : ℝ) * (N : ℝ) ^ (835 / 1000 : ℝ) by ring]

open Classical in
/-- Replacing `1_{p.Prime}` by `vonMangoldt n * roughSeq 1 (wDeep N) n / log n` on `Ico A B`
(with `A ≥ N^{0.66}`, `M ≤ N^{0.33}`, `M * B ≤ 2 N`) incurs error `≤ N / (4 * L^{2_140_000})`. -/
theorem prime_mul_seq_prime_powers_le {N D A B M : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    {lam β : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ deepColumn.F * tau d ^ 2)
    {sM : Finset ℕ} (hM1 : 1 ≤ M) (hM_ub : (M : ℝ) ≤ (N : ℝ) ^ (33 / 100 : ℝ))
    (hsM : ∀ m ∈ sM, M ≤ m ∧ m < 2 * M)
    (hβ_pt : ∀ m ∈ sM, |β m| ≤ Real.log N)
    (hA_lo : (N : ℝ) ^ (66 / 100 : ℝ) ≤ (A : ℝ))
    (hB_le : B ≤ N) (hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ))
    (hprod_lt : ∀ m ∈ sM, ∀ n ∈ Finset.Ico A B, m * n < N) :
    |(∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m * ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, apDiscTerm N d (m * p)) -
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m * ∑ n ∈ Finset.Ico A B,
          (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n))| ≤
      (N : ℝ) / (4 * (Real.log N) ^ (2_140_000 : ℝ)) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast le_trans h1 h2
  -- Show `wDeep N < A` (since `wDeep N < N^α ≤ N^{0.66} ≤ A`)
  have hw_lt_A : wDeep N < (A : ℝ) := by
    have h1 := wDeep_lt_N_rpow_alpha hN
    have hα_le : deepColumn.α ≤ 66 / 100 := by
      rw [deepColumn_alpha_eq_inv_E1]
      have h100 : (100 : ℝ) ≤ (E 1 320 : ℝ) := by
        have : 100 ≤ E 1 320 := by
          rw [E_one]; exact le_trans (by norm_num : 100 ≤ 10 ^ 2) (nat_pow_le_ten_pow (by omega))
        exact_mod_cast this
      have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) h100
      linarith only [h3]
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (Real.rpow_le_rpow_of_exponent_le hN1 hα_le)) hA_lo
  -- On `n ∈ Ico A B`, `1_{n.Prime} - (1/log n) * rough * Λ(n)` vanishes except on proper prime powers!
  set Pbad := (Finset.Ico A B).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  let δ : ℕ → ℝ := fun n =>
    (if n.Prime then (1 : ℝ) else 0) - (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n)
  have hδ_supp : ∀ n ∈ Finset.Ico A B, n ∉ Pbad → δ n = 0 := by
    intro n hn hnbad
    have hnA : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hwn : wDeep N < (n : ℝ) := lt_of_lt_of_le hw_lt_A hnA
    dsimp only [δ]
    by_cases hp : n.Prime
    · have hrough : RoughAbove (wDeep N) n := by
        intro q hq
        have hqeq : q = n := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
          (Nat.dvd_of_mem_primeFactors hq)
        rw [hqeq]; exact hwn
      have hlog_ne : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ↓reduceIte, roughSeq, hrough, vonMangoldt_apply_prime hp, one_mul]
      field_simp; ring
    · have hnotpp : ¬ IsPrimePow n := fun hpp => hnbad (Finset.mem_filter.mpr ⟨hn, hp, hpp⟩)
      simp only [hp, ↓reduceIte, vonMangoldt_eq_zero_iff.mpr hnotpp, mul_zero, sub_zero]
  have hδ_abs : ∀ n ∈ Pbad, |δ n| ≤ 1 := by
    intro n hn
    obtain ⟨hnI, hnotp, hpp⟩ := Finset.mem_filter.mp hn
    dsimp only [δ]
    rw [ite_eq_right hnotp, zero_sub, abs_neg]
    have hnA : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnI).1
    have h2n : (2 : ℝ) ≤ (n : ℝ) := le_trans (two_le_wDeep hN) (le_trans hw_lt_A.le hnA)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith only [h2n])
    have hΛ_le : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
    have hΛ_nn : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    unfold roughSeq
    split_ifs
    · rw [one_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
      exact (div_le_one hlog_pos).mpr hΛ_le
    · simp
  -- Collapse into a 1D sum over `S = (sM ×ˢ Pbad).image (fun p => p.1 * p.2)`
  set S := (sM ×ˢ Pbad).image (fun p => p.1 * p.2)
  let w : ℕ → ℝ := fun x => ∑ p ∈ (sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x), β p.1 * δ p.2
  have hdiff_eq : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m * ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, apDiscTerm N d (m * p)) -
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m * ∑ n ∈ Finset.Ico A B,
          (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n)) =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d * ∑ x ∈ S, w x * apDiscTerm N d x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ m ∈ sM,
        β m * ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, apDiscTerm N d (m * p) -
        β m * ∑ n ∈ Finset.Ico A B,
          (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n) =
        ∑ n ∈ Pbad, β m * δ n * apDiscTerm N d (m * n) := by
      intro m _
      rw [← mul_sub, Finset.sum_filter, ← Finset.sum_sub_distrib]
      have hpt : ∀ n ∈ Finset.Ico A B,
          (if n.Prime then apDiscTerm N d (m * n) else 0) -
          (1 / Real.log n) * (roughSeq (fun _ => 1) (wDeep N) n * vonMangoldt n) * apDiscTerm N d (m * n) =
          δ n * apDiscTerm N d (m * n) := fun n _ => by dsimp only [δ]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.mul_sum]
      have hassoc : ∀ n : ℕ, β m * (δ n * apDiscTerm N d (m * n)) = β m * δ n * apDiscTerm N d (m * n) :=
        fun n => by ring
      simp_rw [hassoc]
      exact (Finset.sum_subset (f := fun n => β m * δ n * apDiscTerm N d (m * n))
        (Finset.filter_subset (fun n => ¬ n.Prime ∧ IsPrimePow n) (Finset.Ico A B))
        fun n hn hnbad => by rw [hδ_supp n hn hnbad, mul_zero, zero_mul]).symm
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to (s := sM ×ˢ Pbad) (t := S)
      (g := fun p => p.1 * p.2) (fun p hp => Finset.mem_image_of_mem _ hp)
      (fun p => β p.1 * δ p.2 * apDiscTerm N d (p.1 * p.2))
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [w]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hdiff_eq]
  have hS_bounds : ∀ x ∈ S, 1 ≤ x ∧ x < N := by
    intro x hx
    obtain ⟨⟨m, n⟩, hmn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
    have hnI := (Finset.mem_filter.mp hn).1
    have hm1 : 1 ≤ m := le_trans hM1 (hsM m hm).1
    have hn1 : 1 ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := le_trans (two_le_wDeep hN)
        (le_trans hw_lt_A.le (by exact_mod_cast (Finset.mem_Ico.mp hnI).1))
      exact_mod_cast (by linarith only [this] : (1 : ℝ) ≤ n)
    exact ⟨Nat.mul_pos hm1 hn1, hprod_lt m hm n hnI⟩
  have hw_bound : ∀ x ∈ S, |w x| ≤ Real.log N * (divK 6 x : ℝ) := by
    intro x hx
    have hx1 := (hS_bounds x hx).1
    dsimp only [w]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ p ∈ (sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x), |β p.1 * δ p.2| ≤ Real.log N := by
      intro p hp
      obtain ⟨hmn, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
      rw [abs_mul]
      calc |β p.1| * |δ p.2| ≤ Real.log N * 1 := mul_le_mul (hβ_pt p.1 hm) (hδ_abs p.2 hn) (abs_nonneg _) hLpos.le
        _ = Real.log N := mul_one _
    have hsub : (sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x) ⊆ x.divisorsAntidiagonal := by
      intro p hp; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hp).2, by omega⟩
    have hcard_le : (((sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x)).card : ℝ) ≤ (divK 6 x : ℝ) := by
      have h1 : ((sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x)).card ≤ x.divisorsAntidiagonal.card :=
        Finset.card_le_card hsub
      rw [card_divisorsAntidiagonal_eq, ← divK_two_eq] at h1
      have h2 : divK 2 x ≤ divK 6 x := by
        have h1' : 1 ≤ divK 3 x := by
          have : divK 1 x = 1 := by rw [divK_one_eq, ite_eq_right (by omega)]
          have hadd := divK_add 1 2 x
          rw [show (1 + 2 : ℕ) = 3 by decide] at hadd
          rw [hadd]
          have hmem : (1, x) ∈ x.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul x, by omega⟩
          have hle := Finset.single_le_sum (f := fun ab => divK 1 ab.1 * divK 2 ab.2) (fun _ _ => Nat.zero_le _) hmem
          dsimp only at hle
          rw [divK_one_eq, ite_eq_right (by decide), one_mul, divK_two_eq] at hle
          have hcard1 : 1 ≤ x.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          exact le_trans hcard1 hle
        calc divK 2 x = divK 2 x * 1 := (mul_one _).symm
          _ ≤ divK 2 x * divK 3 x := Nat.mul_le_mul_left _ h1'
          _ ≤ divK (2 * 3) x := divK_mul_le 2 3 x
      exact_mod_cast le_trans h1 h2
    calc ∑ p ∈ (sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x), |β p.1 * δ p.2|
        ≤ ∑ _p ∈ (sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x), Real.log N := Finset.sum_le_sum hterm
      _ = (((sM ×ˢ Pbad).filter (fun p => p.1 * p.2 = x)).card : ℝ) * Real.log N := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (divK 6 x : ℝ) * Real.log N := mul_le_mul_of_nonneg_right hcard_le hLpos.le
      _ = Real.log N * (divK 6 x : ℝ) := mul_comm _ _
  -- Bound `S.card ≤ 4 * (1 + L) * N^{0.67}`
  have hScard : (S.card : ℝ) ≤ 8 * (1 + Real.log N) * (N : ℝ) ^ (67 / 100 : ℝ) := by
    have hsM_card : (sM.card : ℝ) ≤ (M : ℝ) := by
      have hsub : sM ⊆ Finset.Ico M (2 * M) := fun m hm => Finset.mem_Ico.mpr (hsM m hm)
      have h1 : sM.card ≤ (Finset.Ico M (2 * M)).card := Finset.card_le_card hsub
      rw [Nat.card_Ico, show 2 * M - M = M by omega] at h1
      exact_mod_cast h1
    have hPbad_card : (Pbad.card : ℝ) ≤ Real.sqrt (B : ℝ) * (2 * (1 + Real.log N)) := by
      have hsub : Pbad ⊆ (Finset.range B).filter (fun n => ¬ n.Prime ∧ IsPrimePow n) := by
        intro n hn
        obtain ⟨hnI, hnp, hpp⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hnI).2, hnp, hpp⟩
      have h1 : (Pbad.card : ℝ) ≤ Real.sqrt (B : ℝ) * ((Nat.log 2 B + 1 : ℕ) : ℝ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_prime_powers_le B)
      have hlog2B : ((Nat.log 2 B + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log N) := by
        rcases Nat.eq_zero_or_pos B with rfl | hBpos
        · simp; linarith only [hLpos]
        · have h2 : (2 : ℝ) ^ (Nat.log 2 B) ≤ (B : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hBpos.ne'
          have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
          have hnd : (Nat.log 2 B : ℝ) * Real.log 2 ≤ Real.log N := by
            have h3 := Real.log_le_log (by positivity) (le_trans h2 (by exact_mod_cast hB_le : (B : ℝ) ≤ N))
            rwa [Real.log_pow] at h3
          push_cast; nlinarith only [hlog2, hnd, hLpos]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hlog2B (Real.sqrt_nonneg _))
    have hcard_prod : (S.card : ℝ) ≤ (sM.card : ℝ) * (Pbad.card : ℝ) := by
      have h1 : S.card ≤ (sM ×ˢ Pbad).card := Finset.card_image_le
      rw [Finset.card_product] at h1
      exact_mod_cast h1
    have hMsqrtB : (M : ℝ) * Real.sqrt (B : ℝ) ≤ 2 * (N : ℝ) ^ (67 / 100 : ℝ) := by
      have hsq : ((M : ℝ) * Real.sqrt (B : ℝ)) ^ 2 ≤ (2 * (N : ℝ) ^ (67 / 100 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg B), mul_pow, ← Real.rpow_mul_natCast hNpos.le]
        have h1 : (M : ℝ) ^ 2 * (B : ℝ) = (M : ℝ) * ((M : ℝ) * (B : ℝ)) := by ring
        rw [h1]
        calc (M : ℝ) * ((M : ℝ) * (B : ℝ))
            ≤ (N : ℝ) ^ (33 / 100 : ℝ) * (2 * (N : ℝ)) :=
              mul_le_mul hM_ub hMB (by positivity) (by positivity)
          _ = 2 * ((N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 2 * (N : ℝ) ^ (133 / 100 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ 2 ^ 2 * (N : ℝ) ^ (67 / 100 * (2 : ℕ) : ℝ) := by
              have hle := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (133 / 100 : ℝ) ≤ 67 / 100 * (2 : ℕ))
              have hpos := Real.rpow_pos_of_pos hNpos (133 / 100 : ℝ)
              nlinarith only [hle, hpos]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
    calc (S.card : ℝ) ≤ (sM.card : ℝ) * (Pbad.card : ℝ) := hcard_prod
      _ ≤ (M : ℝ) * (Real.sqrt (B : ℝ) * (2 * (1 + Real.log N))) :=
          mul_le_mul hsM_card hPbad_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ((M : ℝ) * Real.sqrt (B : ℝ)) * (2 * (1 + Real.log N)) := by ring
      _ ≤ (2 * (N : ℝ) ^ (67 / 100 : ℝ)) * (2 * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_right hMsqrtB (by positivity)
      _ ≤ 8 * (1 + Real.log N) * (N : ℝ) ^ (67 / 100 : ℝ) := by
          have : 0 ≤ (1 + Real.log N) * (N : ℝ) ^ (67 / 100 : ℝ) := by positivity
          linarith only [this]
  -- Apply `sum_disc_divK6_subset_le` and dominate via `prime_powers_dom`
  have hdisc := sum_disc_divK6_subset_le (N := N) (D := D) (F := deepColumn.F) (M := Real.log N)
    deepF_nonneg hLpos.le hD_le_N hlam hS_bounds hw_bound
  exact le_trans hdisc (prime_powers_dom hN hScard)

/-! ### Character sum bound for a single Heath–Brown factor on a fine cell -/

open Classical in
/-- For any Heath–Brown factor `hbFactor Z (wDeep N) j r` on a fine cell `I = Ico a b ⊆ [2^e, 2^{e+1})`
with `N^{1/10} ≤ 2^e` and `0 ≤ b_exp ≤ 10^8`, `RoughSWLemma` gives
`‖charSum I (hbFactor Z (wDeep N) j r) k ψ‖ ≤ φ(q) * tau k * (2^e) * (2*(1 + log N)) * (log N)^{-b_exp}`. -/
theorem hb_factor_charSum_bound {N j a b e k q b_exp : ℕ} {Z : ℝ}
    (hZ : DirichletZeroTheorem) (hN : deepColumn.N₀ ≤ N)
    (hb8 : (b_exp : ℝ) ≤ 10 ^ 8) (hZnn : 0 ≤ Z)
    (he_lo : (N : ℝ) ^ (1 / 10 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ))
    (ha : 2 ^ e ≤ a) (hb : b ≤ 2 ^ (e + 1)) (hbN : b ≤ N)
    (hk : 0 < k) (hq : 2 ≤ q) [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) (r : Fin (2 * j)) :
    ‖charSum (Finset.Ico a b) (hbFactor Z (wDeep N) j r) k ψ‖ ≤
      (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (2 * (1 + Real.log N)) *
        (Real.log N) ^ (-(b_exp : ℝ)) := by
  have hSW := RoughSWProof.Perron.roughSWLemma_of_dirichletZeroTheorem hZ
  have hqpos : 0 < q := by omega
  have hψ_ne1 : ψ ≠ 1 := by
    intro h1
    have hcond1 : ψ.conductor = 1 := ψ.eq_one_iff_conductor_eq_one.mp h1
    have hprim := hψ
    rw [DirichletCharacter.IsPrimitive, hcond1] at hprim
    omega
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  have hU_nn : (0 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA_ge : ((2 ^ e : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hB_le : (b : ℝ) ≤ 2 * ((2 ^ e : ℕ) : ℝ) + 1 := by
    have h1 : (b : ℝ) ≤ ((2 ^ (e + 1) : ℕ) : ℝ) := by exact_mod_cast hb
    have h2 : ((2 ^ (e + 1) : ℕ) : ℝ) = 2 * ((2 ^ e : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    linarith only [h1, h2]
  have hSW_Ico : ∀ (t : ℕ) (g : ℕ → ℝ), t ≤ b → IsSWWeight g →
      ‖charSum (Finset.Ico a t) (roughSeq g (wDeep N)) k ψ‖ ≤
        (Nat.totient q : ℝ) * (tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ))) := by
    intro t g htb hg
    have ht_le : (t : ℝ) ≤ 2 * ((2 ^ e : ℕ) : ℝ) + 1 := le_trans (by exact_mod_cast htb) hB_le
    have hhyp := roughSWHyp_deep_gen (A := a) (B := t) (U := ((2 ^ e : ℕ) : ℝ)) (b := (b_exp : ℝ))
      hN (Nat.cast_nonneg _) hb8 he_lo hA_ge ht_le
    have haux := hSW (1 / 10) (b_exp : ℝ) (N : ℝ) ((2 ^ e : ℕ) : ℝ) (wDeep N) a t g hhyp hg
    refine charSum_norm_le_of_apDisc (Finset.Ico a t) (roughSeq g (wDeep N)) k hψ_ne1 fun h hh => ?_
    have hhc : h.Coprime q := (Finset.mem_filter.mp hh).2
    have hbound := haux q h k hqpos hk hhc trivial
    linarith only [hbound, show ((2 ^ e : ℕ) : ℝ) * tau k * (Real.log N) ^ (-(b_exp : ℝ)) =
      tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ)) by ring]
  have h1le2L : (1 : ℝ) ≤ 2 * (1 + Real.log N) := by linarith only [hLpos]
  unfold hbFactor
  by_cases h1 : r.1 < j
  · simp only [h1, ↓reduceIte]
    -- Restrict `Ico a b` to `n ≤ Z`, i.e., `Ico a (min b (⌊Z⌋₊ + 1))`
    set b' := min b (⌊Z⌋₊ + 1)
    have hchar_eq : charSum (Finset.Ico a b)
          (fun n => if (n : ℝ) ≤ Z then roughSeq (fun m => (μ m : ℝ)) (wDeep N) n else 0) k ψ =
        charSum (Finset.Ico a b') (roughSeq (fun m => (μ m : ℝ)) (wDeep N)) k ψ := by
      unfold charSum
      have hsub : Finset.Ico a b' ⊆ Finset.Ico a b := Finset.Ico_subset_Ico_right (min_le_left _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn_lt : n < ⌊Z⌋₊ + 1 := lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 (min_le_right _ _)
        have hnZ : (n : ℝ) ≤ Z := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hn_lt) (Nat.floor_le hZnn)
        simp only [hnZ, ↓reduceIte]
      · intro n hn hnot
        have hgt : ¬ ((n : ℝ) ≤ Z) := by
          intro hle
          have hfl : n ≤ ⌊Z⌋₊ := Nat.le_floor hle
          apply hnot
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1,
            lt_min (Finset.mem_Ico.mp hn).2 (Nat.lt_succ_of_le hfl)⟩
        simp [hgt]
    rw [hchar_eq]
    have hsw := hSW_Ico b' (fun m => (μ m : ℝ)) (min_le_left _ _) (Or.inr rfl)
    have hnn : 0 ≤ (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ)) := by
      unfold tau; positivity
    calc ‖charSum (Finset.Ico a b') (roughSeq (fun m => (μ m : ℝ)) (wDeep N)) k ψ‖
        ≤ (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ)) * 1 := by
          linarith only [hsw]
      _ ≤ (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ)) * (2 * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_left h1le2L hnn
      _ = (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (2 * (1 + Real.log N)) * (Real.log N) ^ (-(b_exp : ℝ)) := by ring
  · by_cases h2 : r.1 + 1 < 2 * j
    · simp only [h1, h2, ↓reduceIte]
      have hsw := hSW_Ico b (fun _ => 1) le_rfl (Or.inl rfl)
      have hnn : 0 ≤ (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ)) := by
        unfold tau; positivity
      calc ‖charSum (Finset.Ico a b) (roughSeq (fun _ => 1) (wDeep N)) k ψ‖
          ≤ (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ)) * 1 := by
            linarith only [hsw]
        _ ≤ (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ)) * (2 * (1 + Real.log N)) :=
            mul_le_mul_of_nonneg_left h1le2L hnn
        _ = (Nat.totient q : ℝ) * tau k * ((2 ^ e : ℕ) : ℝ) * (2 * (1 + Real.log N)) * (Real.log N) ^ (-(b_exp : ℝ)) := by ring
    · simp only [h1, h2, ↓reduceIte]
      -- Use `norm_charSum_mul_monotone_le` with `f n = Real.log n ≤ 1 + Real.log N`
      have ha1 : 1 ≤ a := le_trans (Nat.one_le_pow e 2 (by decide)) ha
      have habel := norm_charSum_mul_monotone_le (A := a) (B := b) (k := k) (ψ := ψ)
        (f := fun n => Real.log n) (a := roughSeq (fun _ => 1) (wDeep N))
        (K := 1 + Real.log N) (M := (Nat.totient q : ℝ) * (tau k * ((2 ^ e : ℕ) : ℝ) * (Real.log N) ^ (-(b_exp : ℝ))))
        (by linarith only [hLpos]) (by unfold tau; positivity)
        (fun n hn => ⟨Real.log_natCast_nonneg n, by
          have hn1 : 1 ≤ n := le_trans ha1 (Finset.mem_Ico.mp hn).1
          have hnN : n ≤ N := le_trans (Finset.mem_Ico.mp hn).2.le hbN
          have hn0R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by clear hN; omega))
          have hnNR : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
          have := Real.log_le_log hn0R hnNR
          linarith only [this]⟩)
        (fun x y hax hxy _ => Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hxy))
        (fun t ht => hSW_Ico t (fun _ => 1) (Finset.mem_Icc.mp ht).2 (Or.inl rfl))
      linarith only [habel]

end GoldbachBelowTwo.Distribution.TransferPP
