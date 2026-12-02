import GoldbachBelowTwo.AllEvenExcl.SpecialCells.OneDimDenom
import GoldbachBelowTwo.AllEvenExcl.SpecialCells.CharacterSums
import GoldbachBelowTwo.AllEvenExcl.SpecialCells.ContinuousIntegral
import GoldbachBelowTwo.AllEvenExcl.Count
import GoldbachBelowTwo.External.AllEvenCellPremises

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Selberg-square exclusion bound for the two special cells `[228, 230]` and `[315, 320]`

Proves `AllEvenCellPremises.selberg_square` (`specialCells_selberg_of_lit`) from the three
cited literature bounds in `SpecialCellLitPremises` (`rs36`, `lee_theta_char`, `schoenfeld_pi_li`),
strictly following `paper/global-details.tex` §4.1 ("Two cells with prime input in both variables",
lines 227–299).
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

open GoldbachBelowTwo.AllEvenCells

/-! ### Kernel check identifying the two special cells -/

private def isSpecialCellValid (C : Cell) : Bool :=
  !C.special ||
    (((C.a == 228 && C.c == 230 && C.t == 87 / 4) ||
      (C.a == 315 && C.c == 320 && C.t == 30)) &&
     !C.quad)

private lemma cells01_special : cells01.all isSpecialCellValid = true := by decide +kernel
private lemma cells02_special : cells02.all isSpecialCellValid = true := by decide +kernel
private lemma cells03_special : cells03.all isSpecialCellValid = true := by decide +kernel
private lemma cells04_special : cells04.all isSpecialCellValid = true := by decide +kernel
private lemma cells05_special : cells05.all isSpecialCellValid = true := by decide +kernel
private lemma cells06_special : cells06.all isSpecialCellValid = true := by decide +kernel
private lemma cells07_special : cells07.all isSpecialCellValid = true := by decide +kernel
private lemma cells08_special : cells08.all isSpecialCellValid = true := by decide +kernel
private lemma cells09_special : cells09.all isSpecialCellValid = true := by decide +kernel
private lemma cells10_special : cells10.all isSpecialCellValid = true := by decide +kernel
private lemma cells11_special : cells11.all isSpecialCellValid = true := by decide +kernel
private lemma cells12_special : cells12.all isSpecialCellValid = true := by decide +kernel
private lemma cells13_special : cells13.all isSpecialCellValid = true := by decide +kernel
private lemma cells14_special : cells14.all isSpecialCellValid = true := by decide +kernel
private lemma cells15_special : cells15.all isSpecialCellValid = true := by decide +kernel
private lemma cells16_special : cells16.all isSpecialCellValid = true := by decide +kernel

private lemma allCells_special_valid : allCells.all isSpecialCellValid = true := by
  simp only [allCells, List.all_append,
    cells01_special, cells02_special, cells03_special, cells04_special,
    cells05_special, cells06_special, cells07_special, cells08_special,
    cells09_special, cells10_special, cells11_special, cells12_special,
    cells13_special, cells14_special, cells15_special, cells16_special,
    Bool.and_self]

private lemma special_cell_params {C : Cell} (hC : C ∈ allCells) (hsp : C.special = true) :
    (228 ≤ (C.a : ℝ) ∧ (C.c : ℝ) ≤ 320 ∧ 21 ≤ (C.t : ℝ)) ∧ C.quad = false := by
  have hv := List.all_eq_true.mp allCells_special_valid C hC
  unfold isSpecialCellValid at hv
  rw [hsp] at hv
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hv
  obtain ⟨hcases, hquad⟩ := hv
  refine ⟨?_, hquad⟩
  rcases hcases with ⟨⟨ha, hc⟩, ht⟩ | ⟨⟨ha, hc⟩, ht⟩
  · rw [ha, hc, ht]; norm_num
  · rw [ha, hc, ht]; norm_num

/-! ### Relating `vProd` / `VN` to `vz` / `VNz` -/

private lemma oddPrimesUpTo_eq_Icc (z : ℝ) :
    oddPrimesUpTo z = (Icc 3 ⌊z⌋₊).filter Nat.Prime := by
  ext ℓ
  simp only [oddPrimesUpTo, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, by omega⟩

private lemma vProd_eq_vz (z : ℝ) : vProd z = vz z := by
  unfold vProd vz; rw [oddPrimesUpTo_eq_Icc]

private lemma VN_eq_VNz (N : ℕ) (z : ℝ) : VN N z = VNz N z := by
  unfold VN VNz; rw [oddPrimesUpTo_eq_Icc]

private lemma vz_pos (z : ℝ) : 0 < vz z := by
  unfold vz
  refine prod_pos fun ℓ hℓ => ?_
  have h := (mem_Icc.mp (mem_filter.mp hℓ).1).1
  have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h
  exact div_pos (by linarith) (by linarith)

private lemma one_le_VNz_div_vz {N : ℕ} (hN : N ≠ 0) (z : ℝ) :
    1 ≤ VNz N z / vz z := by
  have hv := vz_pos z
  rw [one_le_div hv, vz_eq hN z]
  have hprod_le : ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ ≤ 1 := by
    rw [← Finset.prod_const_one]
    refine Finset.prod_le_prod₀ (fun ℓ hℓ => (locRatio_pos (oddPF_mem.mp (mem_filter.mp hℓ).1).2.2.2).le)
      (fun ℓ hℓ => ?_)
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (oddPF_mem.mp (mem_filter.mp hℓ).1).2.2.2
    unfold locRatio
    rw [div_le_one (by linarith)]; linarith
  have hV0 : 0 ≤ VNz N z := by
    unfold VNz
    refine prod_nonneg fun ℓ hℓ => ?_
    have h := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hℓ).1).1).1
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h
    exact div_nonneg (by linarith) (by linarith)
  nlinarith only [hprod_le, hV0]

/-! ### Elementary numerical bounds for `[228, 320]` -/

private lemma five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  exact h

private lemma exp_30_ge : (111546435 : ℝ) ≤ Real.exp 30 := by
  have h1 : (5 / 2 : ℝ) ^ 30 ≤ Real.exp 1 ^ 30 :=
    pow_le_pow_left₀ (by norm_num) five_halves_le_exp_one 30
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1 ⊢
  linarith

private lemma exp_50_ge : (12 * 320 ^ 2 * 10000 * 10 ^ 7 : ℝ) ≤ Real.exp 50 := by
  have h1 : (5 / 2 : ℝ) ^ 50 ≤ Real.exp 1 ^ 50 :=
    pow_le_pow_left₀ (by norm_num) five_halves_le_exp_one 50
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1 ⊢
  linarith

private lemma exp_tenth_le_two : Real.exp (1 / 10 : ℝ) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

/-! ### Tail bounds: `p ≤ Z` and `r < N^{0.47}` -/

private lemma excl_smallP_le {N : ℕ} {a c L : ℝ} (hN : 0 < N) (haL : a ≤ L) (hLc : L ≤ c)
    (hL : L = Real.log N) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p < N ∧ p.Prime) :
    let Z := Real.exp (14 / 100 * L)
    ∑ p ∈ E.filter (fun p : ℕ => (p : ℝ) ≤ Z), Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (N / 2 : ℝ) * (2 * c * Real.exp (-(86 / 100) * a)) := by
  dsimp only
  set Z := Real.exp (14 / 100 * L)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNexp : (N : ℝ) = Real.exp L := by rw [hL, Real.exp_log hN0]
  have hterm : ∀ p ∈ E.filter (fun p : ℕ => (p : ℝ) ≤ Z),
      Real.log p * (((N - p : ℕ) : ℝ) / N) ≤ c := by
    intro p hp
    have hpE := hE p (mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpE.2.pos
    have hlogp : Real.log p ≤ c := by
      have : Real.log p ≤ L := by rw [hL]; exact Real.log_le_log hp_pos (by exact_mod_cast hpE.1.le)
      linarith
    have hfrac : ((N - p : ℕ) : ℝ) / N ≤ 1 := by
      rw [div_le_one hN0]; exact_mod_cast Nat.sub_le N p
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpE.2.one_lt.le)
    nlinarith only [hlogp, hfrac, hlog0]
  have hcard : ((E.filter (fun p : ℕ => (p : ℝ) ≤ Z)).card : ℝ) ≤ Z := by
    have hsub : E.filter (fun p : ℕ => (p : ℝ) ≤ Z) ⊆ Icc 1 ⌊Z⌋₊ := fun p hp => by
      have hpE := hE p (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨hpE.2.one_lt.le, Nat.le_floor (mem_filter.mp hp).2⟩
    have hc : (E.filter (fun p : ℕ => (p : ℝ) ≤ Z)).card ≤ ⌊Z⌋₊ := by simpa using card_le_card hsub
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (Real.exp_pos _).le)
  have hZeq : Z = (N : ℝ) * Real.exp (-(86 / 100) * L) := by
    change Real.exp (14 / 100 * L) = (N : ℝ) * Real.exp (-(86 / 100) * L)
    rw [hNexp, ← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-(86 / 100) * L) ≤ Real.exp (-(86 / 100) * a) :=
    Real.exp_le_exp.mpr (by linarith)
  have hc0 : 0 ≤ c := by
    have : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by exact_mod_cast hN)
    linarith
  calc ∑ p ∈ E.filter (fun p : ℕ => (p : ℝ) ≤ Z), Real.log p * (((N - p : ℕ) : ℝ) / N)
      ≤ ∑ _p ∈ E.filter (fun p : ℕ => (p : ℝ) ≤ Z), c := sum_le_sum hterm
    _ = ((E.filter (fun p : ℕ => (p : ℝ) ≤ Z)).card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Z * c := mul_le_mul_of_nonneg_right hcard hc0
    _ = (N : ℝ) * Real.exp (-(86 / 100) * L) * c := by rw [hZeq]
    _ ≤ (N : ℝ) * Real.exp (-(86 / 100) * a) * c := by
        have := mul_le_mul_of_nonneg_left hexp_le hN0.le
        exact mul_le_mul_of_nonneg_right this hc0
    _ = (N / 2 : ℝ) * (2 * c * Real.exp (-(86 / 100) * a)) := by ring

private lemma excl_smallR_le (P : SpecialCellLitPremises) {N : ℕ} {a L : ℝ}
    (ha : 228 ≤ a) (haL : a ≤ L) (hL : L = Real.log N)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf bAll (N - p)) :
    let R0 := Real.exp (47 / 100 * L)
    ∑ p ∈ E.filter (fun p => ((N - p).minFac : ℝ) < R0),
        Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (N / 2 : ℝ) * (15 / a * Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * a)) := by
  dsimp only
  set R0 := Real.exp (47 / 100 * L) with hR0def
  set Q0 := Real.exp (47 / 100 / bAll * L) with hQ0def
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hL; linarith
    · exact h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNexp : (N : ℝ) = Real.exp L := by rw [hL, Real.exp_log hN0]
  have hb_eq : bAll = 2499 / 2500 := rfl
  have hb_pos : 0 < bAll := by rw [hb_eq]; norm_num
  set F := E.filter (fun p => ((N - p).minFac : ℝ) < R0)
  have hRQ_bound : ∀ p ∈ F,
      (N - p).minFac ∈ Nat.primesLE ⌊R0⌋₊ ∧
      (N - p) / (N - p).minFac ∈ Nat.primesLE ⌊Q0⌋₊ ∧
      Real.log p * (((N - p : ℕ) : ℝ) / N) ≤ L * (R0 * Q0 / N) := by
    intro p hp
    have hpE := hE p (mem_filter.mp hp).1
    have hrlt : ((N - p).minFac : ℝ) < R0 := (mem_filter.mp hp).2
    obtain ⟨hr, hq, _, hmul, hqb⟩ := excl_decomp hpE.2.2
    have hq_lt : (((N - p) / (N - p).minFac : ℕ) : ℝ) < Q0 := by
      have h1 : (((N - p) / (N - p).minFac : ℕ) : ℝ) =
          ((((N - p) / (N - p).minFac : ℕ) : ℝ) ^ bAll) ^ (1 / bAll) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hb_pos.ne', Real.rpow_one]
      rw [h1]
      have h2 : ((((N - p) / (N - p).minFac : ℕ) : ℝ) ^ bAll) ^ (1 / bAll) < R0 ^ (1 / bAll) :=
        Real.rpow_lt_rpow (by positivity) (lt_trans hqb hrlt) (by positivity)
      have h3 : R0 ^ (1 / bAll) = Q0 := by
        rw [hR0def, hQ0def, ← Real.exp_mul]; congr 1; ring
      exact h3 ▸ h2
    refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hrlt.le, hr⟩,
      Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_lt.le, hq⟩, ?_⟩
    have hlogp : Real.log p ≤ L := by
      rw [hL]; exact Real.log_le_log (by exact_mod_cast hpE.2.1.pos) (by exact_mod_cast hpE.1.le)
    have hNp : ((N - p : ℕ) : ℝ) ≤ R0 * Q0 := by
      have : ((N - p : ℕ) : ℝ) = ((N - p).minFac : ℝ) * (((N - p) / (N - p).minFac : ℕ) : ℝ) := by
        exact_mod_cast hmul.symm
      rw [this]
      exact mul_le_mul hrlt.le hq_lt.le (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hfrac : ((N - p : ℕ) : ℝ) / N ≤ R0 * Q0 / N := div_le_div_of_nonneg_right hNp hN0.le
    exact mul_le_mul hlogp hfrac (by positivity) hLpos.le
  have hcard : F.card ≤ Nat.primeCounting ⌊R0⌋₊ * Nat.primeCounting ⌊Q0⌋₊ := by
    have hmaps : Set.MapsTo (fun p => ((N - p).minFac, (N - p) / (N - p).minFac))
        (F : Set ℕ) (↑(Nat.primesLE ⌊R0⌋₊ ×ˢ Nat.primesLE ⌊Q0⌋₊) : Set (ℕ × ℕ)) := fun p hp => by
      have h := hRQ_bound p hp
      simp only [coe_product, Set.mem_prod, mem_coe]
      exact ⟨h.1, h.2.1⟩
    have hinj : Set.InjOn (fun p => ((N - p).minFac, (N - p) / (N - p).minFac)) (F : Set ℕ) := by
      intro p hp p' hp' heq
      simp only [Prod.mk.injEq] at heq
      have h1 := hE p (mem_filter.mp hp).1
      have h2 := hE p' (mem_filter.mp hp').1
      have e1 := (excl_decomp h1.2.2).2.2.2.1
      have e2 := (excl_decomp h2.2.2).2.2.2.1
      rw [heq.2, heq.1] at e1
      omega
    have hc := card_le_card_of_injOn _ hmaps hinj
    simpa [card_product, Nat.primesLE_card_eq_primeCounting] using hc
  have hR0_gt1 : 1 < R0 := Real.one_lt_exp_iff.mpr (by linarith)
  have hQ0_gt1 : 1 < Q0 := Real.one_lt_exp_iff.mpr (by rw [hb_eq]; linarith)
  have hpiR := P.rs36 R0 hR0_gt1
  have hpiQ := P.rs36 Q0 hQ0_gt1
  rw [hR0def, Real.log_exp] at hpiR
  rw [hQ0def, Real.log_exp] at hpiQ
  have hpiQ' : (Nat.primeCounting ⌊Q0⌋₊ : ℝ) ≤ 125506 / 100000 * Q0 / (47 / 100 * L) := by
    refine hpiQ.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hb_eq]; linarith
  have hcardR : (F.card : ℝ) ≤
      (125506 / 100000) ^ 2 * (R0 * Q0) / ((47 / 100) ^ 2 * L ^ 2) := by
    have hcR : (F.card : ℝ) ≤ (Nat.primeCounting ⌊R0⌋₊ : ℝ) * (Nat.primeCounting ⌊Q0⌋₊ : ℝ) := by
      exact_mod_cast hcard
    calc (F.card : ℝ) ≤ (125506 / 100000 * R0 / (47 / 100 * L)) *
            (125506 / 100000 * Q0 / (47 / 100 * L)) :=
          hcR.trans (mul_le_mul hpiR hpiQ' (Nat.cast_nonneg _) (by positivity))
      _ = (125506 / 100000) ^ 2 * (R0 * Q0) / ((47 / 100) ^ 2 * L ^ 2) := by ring
  have hsum : ∑ p ∈ F, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (F.card : ℝ) * (L * (R0 * Q0 / N)) := by
    calc ∑ p ∈ F, Real.log p * (((N - p : ℕ) : ℝ) / N)
        ≤ ∑ _p ∈ F, L * (R0 * Q0 / N) := sum_le_sum fun p hp => (hRQ_bound p hp).2.2
      _ = (F.card : ℝ) * (L * (R0 * Q0 / N)) := by rw [sum_const, nsmul_eq_mul]
  have hconst : 2 * (125506 / 100000 : ℝ) ^ 2 / (47 / 100) ^ 2 ≤ 15 := by norm_num
  have hRQ_exp : (R0 * Q0 / N) ^ 2 = Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * L) := by
    rw [hR0def, hQ0def, hNexp, ← Real.exp_add, ← Real.exp_sub, sq, ← Real.exp_add]
    congr 1; ring
  have hexp_mono : Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * L) ≤
      Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * a) := by
    apply Real.exp_le_exp.mpr
    have hcoeff : (0 : ℝ) < 1 - 47 / 100 * (1 + 1 / bAll) := by rw [hb_eq]; norm_num
    nlinarith only [hcoeff, haL]
  have hinvL : 1 / L ≤ 1 / a := one_div_le_one_div_of_le (by linarith) haL
  calc ∑ p ∈ F, Real.log p * (((N - p : ℕ) : ℝ) / N)
      ≤ ((125506 / 100000) ^ 2 * (R0 * Q0) / ((47 / 100) ^ 2 * L ^ 2)) * (L * (R0 * Q0 / N)) :=
        hsum.trans (mul_le_mul_of_nonneg_right hcardR (by positivity))
    _ = (N / 2 : ℝ) * (2 * (125506 / 100000) ^ 2 / (47 / 100) ^ 2) * (1 / L) * (R0 * Q0 / N) ^ 2 := by
        field_simp [hN0.ne', hLpos.ne']
    _ ≤ (N / 2 : ℝ) * 15 * (1 / a) * Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * a) := by
        rw [hRQ_exp]
        have h1 : (N / 2 : ℝ) * (2 * (125506 / 100000) ^ 2 / (47 / 100) ^ 2) * (1 / L) ≤
            (N / 2 : ℝ) * 15 * (1 / a) := by
          have ha1 : (N / 2 : ℝ) * (2 * (125506 / 100000) ^ 2 / (47 / 100) ^ 2) ≤ (N / 2 : ℝ) * 15 :=
            mul_le_mul_of_nonneg_left hconst (by positivity)
          exact mul_le_mul ha1 hinvL (by positivity) (by positivity)
        exact mul_le_mul h1 hexp_mono (Real.exp_pos _).le (by positivity)
    _ = (N / 2 : ℝ) * (15 / a * Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * a)) := by ring

/-! ### Per-block Selberg + Schoenfeld + Lee bound -/

private lemma excl_main_block_le (P : SpecialCellLitPremises)
    {N : ℕ} {a c L Δ : ℝ} {M k : ℕ}
    (ha : 228 ≤ a) (haL : a ≤ L) (hLc : L ≤ c) (hc : c ≤ 320)
    (hL : L = Real.log N) (hNpos : 0 < N)
    (hM1 : 1 ≤ M) (hkM : k < M)
    (hΔdef : Δ = 3 / 100 * L / (M : ℝ))
    (hΔ_le : Δ ≤ 1 / 10000) (hΔ_ge : (1 / 10000 : ℝ) / 2 ≤ Δ)
    (hGN1_pos : 0 < GN1 N (Real.exp (14 / 100 * L)))
    (E : Finset ℕ) (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf bAll (N - p)) :
    let h : ℝ := 1 / 10000
    let Z := Real.exp (14 / 100 * L)
    let Rk := Real.exp (47 / 100 * L + (k : ℝ) * Δ)
    let Yk := Real.exp (47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ)
    let Uk := min ((N : ℝ) / Rk) (Yk ^ (1 / bAll))
    let Emain := (E.filter (fun p : ℕ => Z < (p : ℝ))).filter
      (fun p => Real.exp (47 / 100 * L) ≤ ((N - p).minFac : ℝ))
    ∑ p ∈ Emain.filter (fun p => Rk ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Yk),
        Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (1 / GN1 N Z) * (1 + 1 / 10 ^ 7) ^ 2 *
        (L * ((Yk / N) * (∫ r in Rk..Yk, 1 / Real.log r) * (∫ q in Rk..Uk, q / Real.log q))) +
      (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * c ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * a)) := by
  dsimp only
  set h : ℝ := 1 / 10000 with hhdef
  set Z := Real.exp (14 / 100 * L) with hZdef
  set xk := 47 / 100 * L + (k : ℝ) * Δ with hxk_def
  set xk1 := 47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ with hxk1_def
  set Rk := Real.exp xk
  set Yk := Real.exp xk1
  set Uk := min ((N : ℝ) / Rk) (Yk ^ (1 / bAll))
  set Emain := (E.filter (fun p : ℕ => Z < (p : ℝ))).filter
    (fun p => Real.exp (47 / 100 * L) ≤ ((N - p).minFac : ℝ))
  have hLpos : 0 < L := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNexp : (N : ℝ) = Real.exp L := by rw [hL, Real.exp_log hN0]
  have hb_eq : bAll = 2499 / 2500 := rfl
  have hb_pos : 0 < bAll := by rw [hb_eq]; norm_num
  have hh_pos : 0 < h := by rw [hhdef]; norm_num
  have hh_le1 : h ≤ 1 := by rw [hhdef]; norm_num
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hΔpos : 0 < Δ := by linarith
  have hZ1 : 1 ≤ Z := Real.one_le_exp (by linarith)
  have hZ2 : Z ^ 2 ≤ Real.exp 100 := by
    rw [hZdef, sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hxk_lo : 47 / 100 * L ≤ xk := by
    rw [hxk_def]
    have : 0 ≤ (k : ℝ) * Δ := by positivity
    linarith
  have hxk1_eq : xk1 = xk + Δ := by rw [hxk_def, hxk1_def]; push_cast; ring
  have hxk1_hi : xk1 ≤ 1 / 2 * L := by
    have hk1M : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    have hmul : ((k + 1 : ℕ) : ℝ) * Δ ≤ 3 / 100 * L := by
      rw [hΔdef, mul_div_assoc', div_le_iff₀ hMpos]; nlinarith only [hk1M, hLpos]
    rw [hxk1_def]; linarith
  have hR_ge_exp107 : Real.exp (47 / 100 * L) ≤ Rk := Real.exp_le_exp.mpr hxk_lo
  have hR_pos : 0 < Rk := Real.exp_pos _
  have hY_pos : 0 < Yk := Real.exp_pos _
  have hU_pos : 0 < Uk := lt_min (div_pos hN0 hR_pos) (Real.rpow_pos_of_pos hY_pos _)
  have hlogU_eq : Real.log Uk = min (L - xk) (xk1 / bAll) := by
    have h1 : Real.log ((N : ℝ) / Rk) = L - xk := by
      rw [Real.log_div hN0.ne' hR_pos.ne', ← hL, Real.log_exp]
    have h2 : Real.log (Yk ^ (1 / bAll)) = xk1 / bAll := by
      rw [Real.log_rpow hY_pos, Real.log_exp]; ring
    rw [← h1, ← h2]
    rcases le_total ((N : ℝ) / Rk) (Yk ^ (1 / bAll)) with hle | hle
    · simp only [Uk]; rw [min_eq_left hle, min_eq_left (Real.log_le_log (div_pos hN0 hR_pos) hle)]
    · simp only [Uk]; rw [min_eq_right hle, min_eq_right (Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hle)]
  have hRU_width : Δ ≤ Real.log Uk - Real.log Rk := by
    rw [hlogU_eq, Real.log_exp]
    refine le_sub_iff_add_le.mpr (le_min (by linarith) ?_)
    rw [le_div_iff₀ hb_pos, hb_eq]
    nlinarith only [hxk_lo, hxk1_eq, hΔpos, hLpos]
  have hRU : Rk ≤ Uk := by
    rw [← Real.exp_log hU_pos, ← Real.exp_log hR_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hRY : Rk ≤ Yk := Real.exp_le_exp.mpr (by linarith)
  have hU2R : Uk ≤ 2 * Rk := by
    have hlog_ratio : Real.log (Uk / Rk) ≤ 1 / 10 := by
      rw [Real.log_div hU_pos.ne' hR_pos.ne', hlogU_eq, Real.log_exp]
      have hmin : min (L - xk) (xk1 / bAll) ≤ xk1 / bAll := min_le_right _ _
      have hcalc : xk1 / bAll - xk ≤ 1 / 10 := by
        rw [hxk1_eq, hb_eq]
        have h1 : (xk + Δ) / (2499 / 2500 : ℝ) - xk = xk / 2499 + Δ * 2500 / 2499 := by ring
        rw [h1]
        have hΔh : Δ ≤ 1 / 10000 := by rw [← hhdef]; exact hΔ_le
        linarith only [hxk1_hi, hxk1_eq, hLc, hc, hΔh]
      linarith
    have hratio : Uk / Rk ≤ 2 := by
      rw [← Real.exp_log (div_pos hU_pos hR_pos)]
      exact (Real.exp_le_exp.mpr hlog_ratio).trans exp_tenth_le_two
    exact (div_le_iff₀ hR_pos).mp hratio
  set n₀ := Nat.ceil Rk - 1
  set n₁ := Nat.ceil Yk - 1
  set n₂ := ⌊Uk⌋₊
  have hR_ge_exp101 : Real.exp 101 ≤ Rk :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hR_ge_exp107
  have hR_ge_2658 : 2658 ≤ Rk := by
    have h1 : (2658 : ℝ) ≤ Real.exp 30 := by linarith [exp_30_ge]
    exact h1.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hR_ge_exp101)
  have hceilR_pos : 1 ≤ Nat.ceil Rk := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_ceil Rk; rw [h0] at this; norm_num at this; linarith)
  have hceilY_pos : 1 ≤ Nat.ceil Yk := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_ceil Yk; rw [h0] at this; norm_num at this; linarith)
  have hn0_lo : Rk - 1 ≤ n₀ := by
    have hsub : (n₀ : ℝ) = (Nat.ceil Rk : ℝ) - 1 := by
      rw [Nat.cast_sub hceilR_pos, Nat.cast_one]
    rw [hsub]; linarith [Nat.le_ceil Rk]
  have hn0_hi : (n₀ : ℝ) ≤ Rk := by
    have hsub : (n₀ : ℝ) = (Nat.ceil Rk : ℝ) - 1 := by
      rw [Nat.cast_sub hceilR_pos, Nat.cast_one]
    rw [hsub]; linarith [Nat.ceil_lt_add_one hR_pos.le]
  have hn0_exp : Real.exp 100 ≤ n₀ := by
    have hexp101 : Real.exp 100 + 1 ≤ Real.exp 101 := by
      have h1 : Real.exp 101 = Real.exp 100 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [five_halves_le_exp_one]
      have h3 : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
      nlinarith only [h1, h2, h3]
    linarith
  have hn0_succ : Rk ≤ ((n₀ + 1 : ℕ) : ℝ) := by
    have h1 : n₀ + 1 = Nat.ceil Rk := Nat.sub_add_cancel hceilR_pos
    rw [h1]; exact Nat.le_ceil Rk
  have hlog0 : 47 / 100 * L ≤ Real.log ((n₀ + 1 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) (hR_ge_exp107.trans hn0_succ)
    rwa [Real.log_exp] at h1
  have hn1_le_Y : (n₁ : ℝ) ≤ Yk := by
    have hsub : (n₁ : ℝ) = (Nat.ceil Yk : ℝ) - 1 := by
      rw [Nat.cast_sub hceilY_pos, Nat.cast_one]
    rw [hsub]; linarith [Nat.ceil_lt_add_one hY_pos.le]
  have hn2_le_U : (n₂ : ℝ) ≤ Uk := Nat.floor_le hU_pos.le
  have hYN : Real.log Yk ≤ L := by rw [Real.log_exp]; linarith
  have hUN : Real.log Uk ≤ L := by
    rw [hlogU_eq]; exact le_trans (min_le_left _ _) (by linarith)
  have hZ_lt_R : Z < Rk :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hR_ge_exp107
  have hR_gt_Z : ∀ r ∈ primesIn n₀ n₁, Z < (r : ℝ) := fun r hr => by
    have h1 : n₀ + 1 ≤ r := (mem_Ioc.mp (mem_filter.mp hr).1).1
    exact lt_of_lt_of_le hZ_lt_R (hn0_succ.trans (by exact_mod_cast h1))
  have hQ_gt_Z : ∀ q ∈ primesIn n₀ n₂, Z < (q : ℝ) := fun q hq => by
    have h1 : n₀ + 1 ≤ q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    exact lt_of_lt_of_le hZ_lt_R (hn0_succ.trans (by exact_mod_cast h1))
  set Ek := Emain.filter (fun p => Rk ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Yk)
  set Sgood := (primesIn n₀ n₁ ×ˢ primesIn n₀ n₂).filter (fun rq =>
    rq.1 * rq.2 < N ∧ (N - rq.1 * rq.2).Prime ∧ Z < ((N - rq.1 * rq.2 : ℕ) : ℝ))
  have hEk_le : ∑ p ∈ Ek, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      L * (Yk / N) * ∑ rq ∈ Sgood, (rq.2 : ℝ) := by
    let f : ℕ → ℕ × ℕ := fun p => ((N - p).minFac, (N - p) / (N - p).minFac)
    have hmaps : ∀ p ∈ Ek, f p ∈ Sgood := by
      intro p hp
      have hp_main := (mem_filter.mp hp).1
      obtain ⟨hr_lo, hr_hi⟩ := (mem_filter.mp hp).2
      have hp_Z : Z < (p : ℝ) := (mem_filter.mp (mem_filter.mp hp_main).1).2
      have hpE := hE p (mem_filter.mp (mem_filter.mp hp_main).1).1
      obtain ⟨hr, hq, hrq, hmul, hqb⟩ := excl_decomp hpE.2.2
      have hNp_eq : N - (N - p).minFac * ((N - p) / (N - p).minFac) = p := by omega
      have hr_in : (N - p).minFac ∈ primesIn n₀ n₁ := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hr⟩
        · have h1 : Nat.ceil Rk ≤ (N - p).minFac := Nat.ceil_le.mpr hr_lo
          omega
        · have h1 : (N - p).minFac < Nat.ceil Yk := Nat.lt_ceil.mpr hr_hi
          omega
      have hq_le_U : (((N - p) / (N - p).minFac : ℕ) : ℝ) ≤ Uk := by
        refine le_min ?_ ?_
        · rw [le_div_iff₀ hR_pos]
          have h1 : (((N - p) / (N - p).minFac : ℕ) : ℝ) * ((N - p).minFac : ℝ) ≤ N := by
            have : ((N - p) / (N - p).minFac) * (N - p).minFac ≤ N := by rw [mul_comm, hmul]; omega
            exact_mod_cast this
          exact le_trans (mul_le_mul_of_nonneg_left hr_lo (Nat.cast_nonneg _)) h1
        · have h1 : (((N - p) / (N - p).minFac : ℕ) : ℝ) =
              ((((N - p) / (N - p).minFac : ℕ) : ℝ) ^ bAll) ^ (1 / bAll) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hb_pos.ne', Real.rpow_one]
          rw [h1]
          exact Real.rpow_le_rpow (by positivity) (hqb.le.trans hr_hi.le) (by positivity)
      have hq_in : (N - p) / (N - p).minFac ∈ primesIn n₀ n₂ := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor hq_le_U⟩, hq⟩
        have h1 : Nat.ceil Rk ≤ (N - p).minFac := Nat.ceil_le.mpr hr_lo
        omega
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hr_in, hq_in⟩, ?_, ?_, ?_⟩
      · dsimp only [f]; rw [hmul]; have := hpE.1; have := hpE.2.1.pos; omega
      · dsimp only [f]; rw [hNp_eq]; exact hpE.2.1
      · dsimp only [f]; rw [hNp_eq]; exact hp_Z
    have hinj : Set.InjOn f (Ek : Set ℕ) := by
      intro p hp p' hp' heq
      simp only [f, Prod.mk.injEq] at heq
      have hpE := hE p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have hpE' := hE p' (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
      have e1 := (excl_decomp hpE.2.2).2.2.2.1
      have e2 := (excl_decomp hpE'.2.2).2.2.2.1
      rw [heq.2, heq.1] at e1
      omega
    have hpt : ∀ p ∈ Ek, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
        L * (Yk / N) * ((f p).2 : ℝ) := by
      intro p hp
      have hr_hi : ((N - p).minFac : ℝ) < Yk := (mem_filter.mp hp).2.2
      have hpE := hE p (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have hmul := (excl_decomp hpE.2.2).2.2.2.1
      have hlogp : Real.log p ≤ L := by
        rw [hL]; exact Real.log_le_log (by exact_mod_cast hpE.2.1.pos) (by exact_mod_cast hpE.1.le)
      have hNp : ((N - p : ℕ) : ℝ) = ((N - p).minFac : ℝ) * ((f p).2 : ℝ) := by
        exact_mod_cast hmul.symm
      rw [hNp]
      have h1 : ((N - p).minFac : ℝ) * ((f p).2 : ℝ) / N ≤ Yk / N * ((f p).2 : ℝ) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr_hi.le hN0.le)
          (Nat.cast_nonneg _)
      calc Real.log p * (((N - p).minFac : ℝ) * ((f p).2 : ℝ) / N)
          ≤ L * (Yk / N * ((f p).2 : ℝ)) := mul_le_mul hlogp h1 (by positivity) hLpos.le
        _ = L * (Yk / N) * ((f p).2 : ℝ) := by ring
    calc ∑ p ∈ Ek, Real.log p * (((N - p : ℕ) : ℝ) / N)
        ≤ ∑ p ∈ Ek, L * (Yk / N) * ((f p).2 : ℝ) := sum_le_sum hpt
      _ = L * (Yk / N) * ∑ p ∈ Ek, ((f p).2 : ℝ) := by rw [← mul_sum]
      _ = L * (Yk / N) * ∑ rq ∈ Ek.image f, (rq.2 : ℝ) := by rw [sum_image hinj]
      _ ≤ L * (Yk / N) * ∑ rq ∈ Sgood, (rq.2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; exact hmaps p hp)
            (fun _ _ _ => Nat.cast_nonneg _)
  have hselb := selberg_rectangle_bound (N := N) P hLpos hZ1 hZ2 hU_pos hn0_exp hlog0
    hn1_le_Y hYN hn2_le_U hUN hR_gt_Z hQ_gt_Z
  have hrel_of : ∀ B : ℝ, Rk ≤ B → 12 * L ^ 2 / (h * Real.sqrt B) ≤ 1 / 10 ^ 7 := fun B hRB => by
    have hrtB : Real.exp 50 ≤ Real.sqrt B := by
      have h1 : Real.exp 100 ≤ B := le_trans (Real.exp_le_exp.mpr (by norm_num)) (hR_ge_exp101.trans hRB)
      rw [Real.le_sqrt (Real.exp_pos _).le (le_trans (Real.exp_pos _).le h1), sq, ← Real.exp_add]
      norm_num; exact h1
    have hrt_pos : 0 < Real.sqrt B := lt_of_lt_of_le (Real.exp_pos 50) hrtB
    rw [div_le_div_iff₀ (mul_pos hh_pos hrt_pos) (by norm_num), hhdef]
    have hL2 : L ^ 2 ≤ 320 ^ 2 := by nlinarith only [hLpos, hLc, hc]
    have h1 : 12 * L ^ 2 * 10 ^ 7 ≤ 12 * 320 ^ 2 * 10 ^ 7 := by nlinarith only [hL2]
    have h2 := exp_50_ge
    nlinarith only [h1, h2, hrtB]
  have hschoen1 := card_primesIn_le_li_mul P hR_ge_2658 hRY hh_pos hh_le1
    (by rw [Real.log_exp, Real.log_exp]; linarith) hYN hn0_lo hn0_hi hn1_le_Y (hrel_of Yk hRY)
  have hschoen2 := sum_primesIn_le_li_mul P hR_ge_2658 hRU hU2R hh_pos hh_le1
    (hΔ_ge.trans hRU_width) hUN hn0_lo hn0_hi hn2_le_U (hrel_of Uk hRU)
  have hGN1_nonneg : 0 ≤ 1 / GN1 N Z := div_nonneg zero_le_one hGN1_pos.le
  have herr_k : L * (Yk / N) * (Z ^ 2 * (7 * L * Real.sqrt Yk) * (7 * L * Uk * Real.sqrt Uk)) ≤
      (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * c ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * a)) := by
    have hYU : Yk * Uk ≤ Real.exp h * N := by
      have hU_le : Uk ≤ (N : ℝ) / Rk := min_le_left _ _
      calc Yk * Uk ≤ Yk * ((N : ℝ) / Rk) := mul_le_mul_of_nonneg_left hU_le hY_pos.le
        _ = (Yk / Rk) * N := by ring
        _ = Real.exp Δ * N := by
            congr 1; simp only [Rk, Yk, ← Real.exp_sub]; congr 1; linarith
        _ ≤ Real.exp h * N := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hΔ_le) hN0.le
    have hrtYU : Real.sqrt Yk * Real.sqrt Uk ≤ Real.exp (h / 2) * Real.sqrt N := by
      rw [← Real.sqrt_mul hY_pos.le]
      calc Real.sqrt (Yk * Uk) ≤ Real.sqrt (Real.exp h * N) := Real.sqrt_le_sqrt hYU
        _ = Real.sqrt (Real.exp h) * Real.sqrt N := Real.sqrt_mul (Real.exp_pos _).le N
        _ = Real.exp (h / 2) * Real.sqrt N := by rw [← Real.exp_half]
    have hprod_YU : (Yk * Uk) * (Real.sqrt Yk * Real.sqrt Uk) / N ≤
        Real.exp (3 * h / 2) * Real.sqrt N := by
      have h1 : (Yk * Uk) * (Real.sqrt Yk * Real.sqrt Uk) ≤
          (Real.exp h * N) * (Real.exp (h / 2) * Real.sqrt N) :=
        mul_le_mul hYU hrtYU (by positivity) (by positivity)
      have h2 : (Real.exp h * N) * (Real.exp (h / 2) * Real.sqrt N) / N =
          Real.exp (3 * h / 2) * Real.sqrt N := by
        have he : Real.exp h * Real.exp (h / 2) = Real.exp (3 * h / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← he]; field_simp [hN0.ne']
      exact (div_le_div_of_nonneg_right h1 hN0.le).trans_eq h2
    have hrtN_Z2 : Z ^ 2 * Real.sqrt N = (N : ℝ) * Real.exp (-(1 / 2 - 28 / 100) * L) := by
      rw [hZdef, hNexp, ← Real.exp_half, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hL3 : L ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hLpos.le hLc 3
    have hexp_a : Real.exp (-(1 / 2 - 28 / 100) * L) ≤ Real.exp (-(1 / 2 - 28 / 100) * a) :=
      Real.exp_le_exp.mpr (by linarith)
    calc L * (Yk / N) * (Z ^ 2 * (7 * L * Real.sqrt Yk) * (7 * L * Uk * Real.sqrt Uk))
        = 49 * L ^ 3 * Z ^ 2 * ((Yk * Uk) * (Real.sqrt Yk * Real.sqrt Uk) / N) := by ring
      _ ≤ 49 * L ^ 3 * Z ^ 2 * (Real.exp (3 * h / 2) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hprod_YU (by positivity)
      _ = 49 * Real.exp (3 * h / 2) * L ^ 3 * (Z ^ 2 * Real.sqrt N) := by ring
      _ = (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * L ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * L)) := by
          rw [hrtN_Z2]; ring
      _ ≤ (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * c ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * a)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 : 98 * Real.exp (3 * h / 2) * L ^ 3 ≤ 98 * Real.exp (3 * h / 2) * c ^ 3 :=
            mul_le_mul_of_nonneg_left hL3 (by positivity)
          have hc0 : 0 ≤ c := by linarith
          exact mul_le_mul h1 hexp_a (Real.exp_pos _).le (by positivity)
  have hmass_prod : ((primesIn n₀ n₁).card : ℝ) * ∑ q ∈ primesIn n₀ n₂, (q : ℝ) ≤
      (1 + 1 / 10 ^ 7) ^ 2 * ((∫ r in Rk..Yk, 1 / Real.log r) * (∫ q in Rk..Uk, q / Real.log q)) := by
    have h1 := mul_le_mul hschoen1 hschoen2
      (sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hschoen1)
    exact h1.trans_eq (by ring)
  refine hEk_le.trans ?_
  calc L * (Yk / N) * ∑ rq ∈ Sgood, (rq.2 : ℝ)
      ≤ L * (Yk / N) *
          ((1 / GN1 N Z) * (((primesIn n₀ n₁).card : ℝ) * ∑ q ∈ primesIn n₀ n₂, (q : ℝ)) +
            Z ^ 2 * (7 * L * Real.sqrt Yk) * (7 * L * Uk * Real.sqrt Uk)) :=
        mul_le_mul_of_nonneg_left hselb (by positivity)
    _ = (1 / GN1 N Z) * (L * (Yk / N)) *
          (((primesIn n₀ n₁).card : ℝ) * ∑ q ∈ primesIn n₀ n₂, (q : ℝ)) +
        L * (Yk / N) * (Z ^ 2 * (7 * L * Real.sqrt Yk) * (7 * L * Uk * Real.sqrt Uk)) := by ring
    _ ≤ (1 / GN1 N Z) * (L * (Yk / N)) *
          ((1 + 1 / 10 ^ 7) ^ 2 *
            ((∫ r in Rk..Yk, 1 / Real.log r) * (∫ q in Rk..Uk, q / Real.log q))) +
        (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * c ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * a)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmass_prod (by positivity)) herr_k
    _ = (1 / GN1 N Z) * (1 + 1 / 10 ^ 7) ^ 2 *
          (L * ((Yk / N) * (∫ r in Rk..Yk, 1 / Real.log r) * (∫ q in Rk..Uk, q / Real.log q))) +
        (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * c ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * a)) := by ring

/-! ### Main range `p > Z`, `r ≥ N^{0.47}` via Selberg square and continuous integral -/

private lemma excl_main_le (P : SpecialCellLitPremises) {N : ℕ} {a c t L : ℝ}
    (ha : 228 ≤ a) (haL : a ≤ L) (hLc : L ≤ c) (hc : c ≤ 320) (ht : 21 ≤ t)
    (hL : L = Real.log N)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf bAll (N - p)) :
    let z := Real.exp t
    let h : ℝ := 1 / 10000
    let Z := Real.exp (14 / 100 * L)
    let Emain := (E.filter (fun p : ℕ => Z < (p : ℝ))).filter
      (fun p => Real.exp (47 / 100 * L) ≤ ((N - p).minFac : ℝ))
    ∑ p ∈ Emain, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (N / 2 : ℝ) * (VNz N z / vz z) *
        (Real.exp (c / ((z - 2) * Real.log z)) * (1 + 1 / 10 ^ 7) ^ 2 * Real.exp (3 * h) *
            (1 + 1 / (188 / 100 * a)) /
            (15 / 10 * ((14 / 100 * a - 1 / 2) / 2 + 45 / 100)) *
            ((1 - bAll) / bAll + 6 * h / (94 / 100 * a))) +
      (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * (1 + 3 / 100 * c / h) * c ^ 3 *
        Real.exp (-(1 / 2 - 28 / 100) * a)) := by
  dsimp only
  set z := Real.exp t with hzdef
  set h : ℝ := 1 / 10000 with hhdef
  set Z := Real.exp (14 / 100 * L) with hZdef
  set Emain := (E.filter (fun p : ℕ => Z < (p : ℝ))).filter
    (fun p => Real.exp (47 / 100 * L) ≤ ((N - p).minFac : ℝ))
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hn
    · simp at hL; linarith
    · exact hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNexp : (N : ℝ) = Real.exp L := by rw [hL, Real.exp_log hN0]
  have hb_eq : bAll = 2499 / 2500 := rfl
  have hh_pos : 0 < h := by rw [hhdef]; norm_num
  have hh_le : h ≤ 1 / 10000 := by rw [hhdef]
  set M : ℕ := Nat.ceil (3 / 100 * L / h) with hMdef
  have hratio_ge : (1 : ℝ) ≤ 3 / 100 * L / h := by rw [hhdef]; linarith
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.le_ceil (3 / 100 * L / h); rw [← hMdef, h0] at this; norm_num at this; linarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hM_ge : 3 / 100 * L / h ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 1 + 3 / 100 * c / h := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 / 100 * L / h by positivity)
    rw [← hMdef] at hlt
    have hmono : 3 / 100 * L / h ≤ 3 / 100 * c / h :=
      div_le_div_of_nonneg_right (by linarith) hh_pos.le
    linarith
  set Δ := 3 / 100 * L / (M : ℝ) with hΔdef
  have hΔ_le : Δ ≤ h := by
    rw [hΔdef, div_le_iff₀ hMpos]
    have := (div_le_iff₀ hh_pos).mp hM_ge
    linarith
  have hΔ_ge : h / 2 ≤ Δ := by
    have hM2 : (M : ℝ) ≤ 2 * (3 / 100 * L / h) := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 / 100 * L / h by positivity)
      rw [← hMdef] at hlt; linarith
    rw [hΔdef, le_div_iff₀ hMpos]
    have hmul := mul_le_mul_of_nonneg_left hM2 (show (0 : ℝ) ≤ h / 2 by positivity)
    have heq : h / 2 * (2 * (3 / 100 * L / h)) = 3 / 100 * L := by field_simp [hh_pos.ne']
    linarith
  set R : ℕ → ℝ := fun k => Real.exp (47 / 100 * L + (k : ℝ) * Δ)
  set Y : ℕ → ℝ := fun k => Real.exp (47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ)
  set U : ℕ → ℝ := fun k => min ((N : ℝ) / R k) ((Y k) ^ (1 / bAll))
  -- Cover `Emain` by blocks `k ∈ range M`
  have hcover : ∀ p ∈ Emain, ∃ k ∈ range M,
      R k ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Y k := by
    intro p hp
    have hp1 := (mem_filter.mp hp).1
    have hr_lo : Real.exp (47 / 100 * L) ≤ ((N - p).minFac : ℝ) := (mem_filter.mp hp).2
    have hpE := hE p (mem_filter.mp hp1).1
    obtain ⟨hr, _, hrq, hmul, _⟩ := excl_decomp hpE.2.2
    have hr_pos : (0 : ℝ) < (N - p).minFac := by exact_mod_cast hr.pos
    have hr_sq : ((N - p).minFac : ℝ) * ((N - p).minFac : ℝ) < N := by
      have hnat : (N - p).minFac * (N - p).minFac < N := by
        have h1 : (N - p).minFac * (N - p).minFac < (N - p).minFac * ((N - p) / (N - p).minFac) :=
          Nat.mul_lt_mul_of_pos_left hrq hr.pos
        omega
      exact_mod_cast hnat
    have hlogr_lo : 47 / 100 * L ≤ Real.log ((N - p).minFac : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hr_lo; rwa [Real.log_exp] at this
    have hlogr_hi : Real.log ((N - p).minFac : ℝ) < 1 / 2 * L := by
      have h1 := Real.log_lt_log (mul_pos hr_pos hr_pos) hr_sq
      rw [Real.log_mul hr_pos.ne' hr_pos.ne', ← hL] at h1; linarith
    have hΔpos : 0 < Δ := by linarith
    set k := ⌊(Real.log ((N - p).minFac : ℝ) - 47 / 100 * L) / Δ⌋₊
    have hk_lt : k < M := by
      rw [Nat.floor_lt (div_nonneg (by linarith) hΔpos.le)]
      rw [div_lt_iff₀ hΔpos]
      have hMΔ : (M : ℝ) * Δ = 3 / 100 * L := by rw [hΔdef]; field_simp [hMpos.ne']
      linarith
    refine ⟨k, mem_range.mpr hk_lt, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ (Real.log ((N - p).minFac : ℝ) - 47 / 100 * L) / Δ :=
        Nat.floor_le (div_nonneg (by linarith) hΔpos.le)
      have h1 : 47 / 100 * L + (k : ℝ) * Δ ≤ Real.log ((N - p).minFac : ℝ) := by
        have := (le_div_iff₀ hΔpos).mp hk_le; linarith
      rw [← Real.exp_log hr_pos]
      exact Real.exp_le_exp.mpr h1
    · have hlt := Nat.lt_floor_add_one ((Real.log ((N - p).minFac : ℝ) - 47 / 100 * L) / Δ)
      have h1 : Real.log ((N - p).minFac : ℝ) < 47 / 100 * L + ((k + 1 : ℕ) : ℝ) * Δ := by
        have := (div_lt_iff₀ hΔpos).mp hlt
        push_cast; linarith
      rw [← Real.exp_log hr_pos]
      exact Real.exp_lt_exp.mpr h1
  -- Denominator bounds
  have hz_gt2 : 2 < z := by
    rw [hzdef]
    exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 21 + 1)
      ((Real.add_one_le_exp 21).trans (Real.exp_le_exp.mpr ht))
  have hZ30 : (111546435 : ℝ) ≤ Z := exp_30_ge.trans (Real.exp_le_exp.mpr (by linarith))
  have hGstar1_lo : (15 / 10 : ℝ) * ((14 / 100 * a - 1 / 2) / 2 + 45 / 100) ≤ Gstar1 Z := by
    have h1 := Gstar1_ge hZ30
    have hlogZ : Real.log Z = 14 / 100 * L := by rw [hZdef, Real.log_exp]
    rw [hlogZ] at h1
    linarith
  have hGstar1_pos : 0 < Gstar1 Z := lt_of_lt_of_le (by linarith) hGstar1_lo
  have hloss := one_div_GN1_le hNpos.ne' (c := c) hz_gt2 (by rw [← hL]; exact hLc) hGstar1_pos (vz_pos z)
  have hblock : ∀ k ∈ range M,
      ∑ p ∈ Emain.filter (fun p => R k ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Y k),
          Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (1 / GN1 N Z) * (1 + 1 / 10 ^ 7) ^ 2 *
        (L * ((Y k / N) * (∫ r in R k..Y k, 1 / Real.log r) * (∫ q in R k..U k, q / Real.log q))) +
      (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * c ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * a)) :=
    fun k hk => excl_main_block_le P ha haL hLc hc hL hNpos hM1 (mem_range.mp hk)
      hΔdef hΔ_le hΔ_ge hloss.1 E hE
  -- Sum over `k ∈ range M`
  have hsum_cover : ∑ p ∈ Emain, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      ∑ k ∈ range M, ∑ p ∈ Emain.filter (fun p => R k ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Y k),
        Real.log p * (((N - p : ℕ) : ℝ) / N) := by
    have h1 : ∀ p ∈ Emain,
        Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
        ∑ k ∈ range M, if R k ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Y k then
          Real.log p * (((N - p : ℕ) : ℝ) / N) else 0 := by
      intro p hp
      obtain ⟨k, hk, h1, h2⟩ := hcover p hp
      have hterm_nn : ∀ j ∈ range M,
          0 ≤ if R j ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Y j then
            Real.log p * (((N - p : ℕ) : ℝ) / N) else 0 := fun j _ => by
        split_ifs
        · have hpE := hE p (mem_filter.mp (mem_filter.mp hp).1).1
          have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpE.2.1.one_lt.le)
          positivity
        · exact le_rfl
      have hle := Finset.single_le_sum hterm_nn hk
      simpa only [h1, h2, and_self, ↓reduceIte] using hle
    calc ∑ p ∈ Emain, Real.log p * (((N - p : ℕ) : ℝ) / N)
        ≤ ∑ p ∈ Emain, ∑ k ∈ range M,
            if R k ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Y k then
              Real.log p * (((N - p : ℕ) : ℝ) / N) else 0 := sum_le_sum h1
      _ = ∑ k ∈ range M, ∑ p ∈ Emain,
            if R k ≤ ((N - p).minFac : ℝ) ∧ ((N - p).minFac : ℝ) < Y k then
              Real.log p * (((N - p : ℕ) : ℝ) / N) else 0 := sum_comm
      _ = _ := sum_congr rfl fun k _ => (sum_filter _ _).symm
  -- Apply continuous integral bound, 1D `(ae:loss)`, and `(ae:oned)`
  have hcont := continuous_integral_sum_le ha haL hh_pos hh_le hb_eq hM1 hΔ_le
  simp only [← hNexp] at hcont
  have hGN1_bound : 1 / GN1 N Z ≤ (VNz N z / vz z) *
      (Real.exp (c / ((z - 2) * Real.log z)) /
        (15 / 10 * ((14 / 100 * a - 1 / 2) / 2 + 45 / 100))) := by
    refine hloss.2.trans ?_
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by
      have := one_le_VNz_div_vz hNpos.ne' z
      have := vz_pos z
      rw [one_le_div this] at *; linarith) (vz_pos z).le)
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hGstar1_lo
  refine hsum_cover.trans ((sum_le_sum hblock).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  apply add_le_add
  · have hstep1 : (1 / GN1 N Z) * (1 + 1 / 10 ^ 7) ^ 2 *
        (L * ∑ k ∈ range M, (Y k / N) * (∫ r in R k..Y k, 1 / Real.log r) *
          (∫ q in R k..U k, q / Real.log q)) ≤
        (1 / GN1 N Z) * (1 + 1 / 10 ^ 7) ^ 2 *
          ((N / 2 : ℝ) * Real.exp (3 * h) * (1 + 1 / (188 / 100 * a)) *
            ((1 - bAll) / bAll + 6 * h / (94 / 100 * a))) :=
      mul_le_mul_of_nonneg_left hcont (div_nonneg zero_le_one hloss.1.le |> fun h' => by positivity)
    refine hstep1.trans ?_
    have hstep2 := mul_le_mul_of_nonneg_right hGN1_bound (show 0 ≤ (1 + 1 / 10 ^ 7 : ℝ) ^ 2 *
      ((N / 2 : ℝ) * Real.exp (3 * h) * (1 + 1 / (188 / 100 * a)) *
        ((1 - bAll) / bAll + 6 * h / (94 / 100 * a))) by rw [hb_eq]; positivity)
    have hL_eq : (1 / GN1 N Z) * (1 + 1 / 10 ^ 7) ^ 2 *
          ((N / 2 : ℝ) * Real.exp (3 * h) * (1 + 1 / (188 / 100 * a)) *
            ((1 - bAll) / bAll + 6 * h / (94 / 100 * a))) =
        (1 / GN1 N Z) * ((1 + 1 / 10 ^ 7) ^ 2 *
          ((N / 2 : ℝ) * Real.exp (3 * h) * (1 + 1 / (188 / 100 * a)) *
            ((1 - bAll) / bAll + 6 * h / (94 / 100 * a)))) := by ring
    rw [hL_eq]
    refine hstep2.trans_eq ?_
    ring
  · have hc0 : 0 ≤ c := by linarith
    have hM_mul := mul_le_mul_of_nonneg_right hM_le
      (show 0 ≤ (N / 2 : ℝ) * (98 * Real.exp (3 * h / 2) * c ^ 3 *
        Real.exp (-(1 / 2 - 28 / 100) * a)) by positivity)
    exact hM_mul.trans_eq (by ring)

/-! ### Main exported theorem: `AllEvenCellPremises.selberg_square` -/

/-- Proves `AllEvenCellPremises.selberg_square` (paper §4.1, "Two cells with prime input
in both variables": `[228, 230]` and `[315, 320]`) from `SpecialCellLitPremises`. -/
theorem specialCells_selberg_of_lit (P : SpecialCellLitPremises) :
    ∀ C ∈ allCells, C.special = true → ∀ N : ℕ, Even N →
      (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
      exclSum bAll N (cellWeight C.quad) ≤
        N / 2 * (VN N (Real.exp C.t) / vProd (Real.exp C.t)) * colBound C := by
  classical
  intro C hC hsp N _hNe haL hLc
  obtain ⟨⟨ha, hc, ht⟩, hquad⟩ := special_cell_params hC hsp
  set a : ℝ := (C.a : ℝ)
  set c : ℝ := (C.c : ℝ)
  set t : ℝ := (C.t : ℝ)
  set z : ℝ := Real.exp t
  set L : ℝ := Real.log N with hLdef
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hn
    · simp [hLdef] at haL; linarith
    · exact hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- Unfold `exclSum` and `cellWeight false`
  unfold exclSum weightedCount
  simp only [hquad, cellWeight, Bool.false_eq_true, ↓reduceIte]
  set E : Finset ℕ := (range N).filter (fun p => p.Prime ∧ ExclSqf bAll (N - p))
  have hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf bAll (N - p) := fun p hp => by
    have h := mem_filter.mp hp; exact ⟨mem_range.mp h.1, h.2.1, h.2.2⟩
  -- Split `E` into `p ≤ Z`, `p > Z ∧ r < N^{0.47}`, and `p > Z ∧ r ≥ N^{0.47}`
  set Z : ℝ := Real.exp (14 / 100 * L)
  set R0 : ℝ := Real.exp (47 / 100 * L)
  set E1 := E.filter (fun p : ℕ => (p : ℝ) ≤ Z)
  set E' := E.filter (fun p : ℕ => Z < (p : ℝ))
  set E2 := E'.filter (fun p : ℕ => ((N - p).minFac : ℝ) < R0)
  set E3 := E'.filter (fun p : ℕ => R0 ≤ ((N - p).minFac : ℝ))
  have hsplit1 : ∑ p ∈ E, Real.log p * (((N - p : ℕ) : ℝ) / N) =
      ∑ p ∈ E1, Real.log p * (((N - p : ℕ) : ℝ) / N) +
      ∑ p ∈ E', Real.log p * (((N - p : ℕ) : ℝ) / N) := by
    have heq : E' = E.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z) := by
      ext p; simp only [E', mem_filter, not_le]
    rw [heq, sum_filter_add_sum_filter_not]
  have hsplit2 : ∑ p ∈ E', Real.log p * (((N - p : ℕ) : ℝ) / N) =
      ∑ p ∈ E2, Real.log p * (((N - p : ℕ) : ℝ) / N) +
      ∑ p ∈ E3, Real.log p * (((N - p : ℕ) : ℝ) / N) := by
    have heq : E3 = E'.filter (fun p : ℕ => ¬ ((N - p).minFac : ℝ) < R0) := by
      ext p; simp only [E3, mem_filter, not_lt]
    rw [heq, sum_filter_add_sum_filter_not]
  -- Apply the 3 part bounds
  have hpart1 := excl_smallP_le hNpos haL hLc hLdef E (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩)
  have hpart2 : ∑ p ∈ E2, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (N / 2 : ℝ) * (15 / a * Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * a)) := by
    have hsub : E2 ⊆ E.filter (fun p => ((N - p).minFac : ℝ) < R0) := fun p hp => by
      have h1 := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp h1.1).1, h1.2⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log p * (((N - p : ℕ) : ℝ) / N))
      hsub fun p hp _ => by
      have hpE := hE p (mem_filter.mp hp).1
      have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpE.2.1.one_lt.le)
      positivity
    exact hle.trans (excl_smallR_le P ha haL hLdef E hE)
  have hpart3 := excl_main_le P ha haL hLc hc ht hLdef E hE
  -- Retain errors in full since `1 ≤ VN N z / vProd z`
  have hratio : 1 ≤ VNz N z / vz z := one_le_VNz_div_vz hNpos.ne' z
  rw [VN_eq_VNz, vProd_eq_vz]
  unfold colBound
  set h : ℝ := 1 / 10000
  set T1 : ℝ := Real.exp (c / ((z - 2) * Real.log z)) * (1 + 1 / 10 ^ 7) ^ 2 * Real.exp (3 * h) *
      (1 + 1 / (188 / 100 * a)) / (15 / 10 * ((14 / 100 * a - 1 / 2) / 2 + 45 / 100)) *
      ((1 - bAll) / bAll + 6 * h / (94 / 100 * a))
  set T2 : ℝ := 98 * Real.exp (3 * h / 2) * (1 + 3 / 100 * c / h) * c ^ 3 *
      Real.exp (-(1 / 2 - 28 / 100) * a)
  set T3 : ℝ := 15 / a * Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * a)
  set T4 : ℝ := 2 * c * Real.exp (-(86 / 100) * a)
  have ha0 : 0 ≤ a := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hT234 : 0 ≤ T2 + T3 + T4 := by
    have h2 : 0 ≤ T2 := by positivity
    have h3 : 0 ≤ T3 := by positivity
    have h4 : 0 ≤ T4 := by positivity
    linarith
  have hscale : (N / 2 : ℝ) * (T2 + T3 + T4) ≤ (N / 2 : ℝ) * (VNz N z / vz z) * (T2 + T3 + T4) := by
    have h1 : (N / 2 : ℝ) ≤ (N / 2 : ℝ) * (VNz N z / vz z) :=
      le_mul_of_one_le_right (by positivity) hratio
    exact mul_le_mul_of_nonneg_right h1 hT234
  dsimp only at hpart1 hpart3
  rw [hsplit1, hsplit2]
  change ∑ p ∈ E1, Real.log p * (((N - p : ℕ) : ℝ) / N) +
      (∑ p ∈ E2, Real.log p * (((N - p : ℕ) : ℝ) / N) +
       ∑ p ∈ E3, Real.log p * (((N - p : ℕ) : ℝ) / N)) ≤
    (N : ℝ) / 2 * (VNz N z / vz z) * (T1 + T2 + T3 + T4)
  have hpart1' : ∑ p ∈ E1, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤ (N : ℝ) / 2 * T4 := hpart1
  have hpart2' : ∑ p ∈ E2, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤ (N : ℝ) / 2 * T3 := hpart2
  have hpart3' : ∑ p ∈ E3, Real.log p * (((N - p : ℕ) : ℝ) / N) ≤
      (N : ℝ) / 2 * (VNz N z / vz z) * T1 + (N : ℝ) / 2 * T2 := hpart3
  linarith

end GoldbachBelowTwo.AllEvenExcl
