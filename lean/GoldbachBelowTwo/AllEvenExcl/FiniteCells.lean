import GoldbachBelowTwo.AllEvenExcl.FiniteCells.LengthsAndRem
import GoldbachBelowTwo.Certificates.AllEvenCells.All
import GoldbachBelowTwo.Analytic.AllEvenGrouping

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Finite-cell exclusion (`AllEvenCellPremises.exclusion`, paper §4.1)

Derives the `exclusion` field of `AllEvenCellPremises` / `AllEvenCellPremisesExcl`:
```lean
∀ C ∈ allCells, C.special = false → ∀ N : ℕ, Even N →
  (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
  exclSum bAll N (cellWeight C.quad) ≤
    N * VN N (Real.exp C.t) * Real.log N * supWeight C.quad * compBound C
```
from ONLY the two explicit A-class literature premises cited in `paper/global-details.tex` §4.1:
1. Rosser–Schoenfeld (1962), (3.6): `π(x) ≤ 1.25506 x / log x` for `x > 1`;
2. Lee–Nosal, Theorem 1.2: `|θ(x) - x| ≤ √x (log x)² / 25` for `x ≥ 2657`.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

open GoldbachBelowTwo.AllEvenCells
open GoldbachBelowTwo.Distribution.WP57

/-! ## Pure-kernel finite invariants over the 1,902 non-special cells of `allCells` -/

/-- Rational invariants required for each non-special cell `C ∈ allCells`. -/
def checkFiniteCellProp (C : Cell) : Bool :=
  if C.special then true
  else
    decide (4283 / 100 ≤ C.a) &&
    decide (C.a ≤ C.c) &&
    decide (C.c ≤ 980) &&
    (!C.quad || decide (C.c ≤ 106)) &&
    decide (4 ≤ C.t) &&
    decide (0 < C.θ) &&
    decide (7 < C.θ * C.a) &&
    decide (2 * C.θ ≤ 1 / 2) &&
    decide (C.θ ≤ 1) &&
    decide (C.θ * (1 + 2500 / 2499) ≤ 1)

private theorem cells01_fcp : cells01.all checkFiniteCellProp = true := by decide +kernel
private theorem cells02_fcp : cells02.all checkFiniteCellProp = true := by decide +kernel
private theorem cells03_fcp : cells03.all checkFiniteCellProp = true := by decide +kernel
private theorem cells04_fcp : cells04.all checkFiniteCellProp = true := by decide +kernel
private theorem cells05_fcp : cells05.all checkFiniteCellProp = true := by decide +kernel
private theorem cells06_fcp : cells06.all checkFiniteCellProp = true := by decide +kernel
private theorem cells07_fcp : cells07.all checkFiniteCellProp = true := by decide +kernel
private theorem cells08_fcp : cells08.all checkFiniteCellProp = true := by decide +kernel
private theorem cells09_fcp : cells09.all checkFiniteCellProp = true := by decide +kernel
private theorem cells10_fcp : cells10.all checkFiniteCellProp = true := by decide +kernel
private theorem cells11_fcp : cells11.all checkFiniteCellProp = true := by decide +kernel
private theorem cells12_fcp : cells12.all checkFiniteCellProp = true := by decide +kernel
private theorem cells13_fcp : cells13.all checkFiniteCellProp = true := by decide +kernel
private theorem cells14_fcp : cells14.all checkFiniteCellProp = true := by decide +kernel
private theorem cells15_fcp : cells15.all checkFiniteCellProp = true := by decide +kernel
private theorem cells16_fcp : cells16.all checkFiniteCellProp = true := by decide +kernel

private theorem allCells_fcp : allCells.all checkFiniteCellProp = true := by
  simp only [allCells, List.all_append, cells01_fcp, cells02_fcp, cells03_fcp, cells04_fcp,
    cells05_fcp, cells06_fcp, cells07_fcp, cells08_fcp, cells09_fcp, cells10_fcp, cells11_fcp,
    cells12_fcp, cells13_fcp, cells14_fcp, cells15_fcp, cells16_fcp, Bool.and_self]

private lemma finiteCellProp_of_mem {C : Cell} (hC : C ∈ allCells) (hsp : C.special = false) :
    (4283 / 100 : ℝ) ≤ (C.a : ℝ) ∧
    (C.a : ℝ) ≤ (C.c : ℝ) ∧
    (C.c : ℝ) ≤ 980 ∧
    (C.quad = true → (C.c : ℝ) ≤ 106) ∧
    (4 : ℝ) ≤ (C.t : ℝ) ∧
    (0 : ℝ) < (C.θ : ℝ) ∧
    (7 : ℝ) < (C.θ : ℝ) * (C.a : ℝ) ∧
    2 * (C.θ : ℝ) ≤ 1 / 2 ∧
    (C.θ : ℝ) ≤ 1 ∧
    (C.θ : ℝ) * (1 + 1 / bAll) ≤ 1 := by
  have h := List.all_eq_true.mp allCells_fcp C hC
  unfold checkFiniteCellProp at h
  rw [hsp] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr h1,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h2,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h3, ?_,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h5,
    by simpa using (Rat.cast_lt (K := ℝ)).mpr h6,
    by simpa using (Rat.cast_lt (K := ℝ)).mpr h7,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h8,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h9, ?_⟩
  · intro hq
    rcases h4 with hqf | hc106
    · exact absurd hq (by simp [hqf])
    · simpa using (Rat.cast_le (K := ℝ)).mpr hc106
  · have h10' : (C.θ : ℝ) * (1 + 2500 / 2499) ≤ 1 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr h10
    have hb : (1 : ℝ) / bAll = 2500 / 2499 := by unfold bAll; norm_num
    rwa [hb]

/-! ## Bridges between `vProd`/`vz`, `VN`/`VNz`, and `Gstar` monotonicity -/

private lemma oddPrimesUpTo_eq (z : ℝ) :
    oddPrimesUpTo z = (Finset.Icc 3 ⌊z⌋₊).filter Nat.Prime := by
  ext ℓ
  simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, by omega⟩

private lemma vProd_eq_vz (z : ℝ) : vProd z = vz z := by
  unfold vProd vz
  rw [oddPrimesUpTo_eq]

private lemma VN_eq_VNz (N : ℕ) (z : ℝ) : VN N z = VNz N z := by
  unfold VN VNz
  rw [oddPrimesUpTo_eq]

private lemma vProd_pos (z : ℝ) : 0 < vProd z := by
  unfold vProd
  refine Finset.prod_pos fun ℓ hℓ => ?_
  have h2 : 2 < ℓ := (Finset.mem_filter.mp hℓ).2.2
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h2
  exact div_pos (by linarith) (by linarith)

private lemma vProd_le_VN {N : ℕ} (hN : N ≠ 0) (z : ℝ) : vProd z ≤ VN N z := by
  rw [vProd_eq_vz, VN_eq_VNz, vz_eq hN z]
  have hV0 : 0 ≤ VNz N z := by
    rw [← VN_eq_VNz]
    unfold VN
    refine Finset.prod_nonneg fun ℓ hℓ => ?_
    have h2 : 2 < ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2.2
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h2
    exact div_nonneg (by linarith) (by linarith)
  have hprod_le : ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ ≤ 1 := by
    have hle1 : ∀ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), 0 ≤ locRatio ℓ ∧ locRatio ℓ ≤ 1 := by
      intro ℓ hℓ
      have h2 : 2 < ℓ := (oddPF_mem.mp (Finset.mem_filter.mp hℓ).1).2.2.2
      have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h2
      refine ⟨(locRatio_pos h2).le, ?_⟩
      unfold locRatio
      rw [div_le_one (by linarith)]; linarith
    calc ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ
        ≤ ∏ _ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun ℓ hℓ => (hle1 ℓ hℓ).1) (fun ℓ hℓ => (hle1 ℓ hℓ).2)
      _ = 1 := Finset.prod_const_one
  calc VNz N z * ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ
      ≤ VNz N z * 1 := mul_le_mul_of_nonneg_left hprod_le hV0
    _ = VNz N z := mul_one _

private lemma Gstar_mono {Q₁ Q₂ : ℝ} (hQ : Q₁ ≤ Q₂) : Gstar Q₁ ≤ Gstar Q₂ := by
  unfold Gstar sqfreeSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => ?_)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.floor_mono hQ)⟩, hq.2⟩
  · exact Finset.prod_nonneg fun p hp => gStar_nonneg p (Nat.prime_of_mem_primeFactors hp)

private lemma Gstar_exp_pos {x : ℝ} (hx : 845 / 1000 < x) : 0 < Gstar (Real.exp x) := by
  have h := Gstar_ge' (Real.exp_pos x) (by rwa [Real.log_exp])
  rw [Real.log_exp] at h
  have hpos : 0 < 3 * ((x - 845 / 1000) ^ 2 / 8 + 45 / 100 * (x - 845 / 1000)) := by
    have : 0 < x - 845 / 1000 := by linarith
    positivity
  linarith

private lemma GN_pos_of_Gstar_pos {N : ℕ} (hN : N ≠ 0) {Q : ℝ} (hG : 0 < Gstar Q) :
    0 < GN N Q := by
  have h1 := GN_ge hN Q
  have h2 : 0 < ∏ ℓ ∈ oddPF N, locRatio ℓ :=
    Finset.prod_pos fun ℓ hℓ => locRatio_pos (oddPF_mem.mp hℓ).2.2.2
  have : 0 < Gstar Q * ∏ ℓ ∈ oddPF N, locRatio ℓ := mul_pos hG h2
  linarith

/-! ## Unified assembly of `(ae:comparison)` for a single cell -/

open Classical in
private lemma exclSum_le_L_mul_wsum (N : ℕ) (quad : Bool) :
    exclSum bAll N (cellWeight quad) ≤
      Real.log N * ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ ExclSqf bAll (N - p)),
        cellWeight quad (((N - p : ℕ) : ℝ) / N) := by
  classical
  unfold exclSum weightedCount
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hmem := Finset.mem_filter.mp hp
  have hpN : p < N := Finset.mem_range.mp hmem.1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hmem.2.1.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.log p ≤ Real.log N := Real.log_le_log hp0 (by exact_mod_cast hpN.le)
  have hx0 : 0 ≤ ((N - p : ℕ) : ℝ) / N := by positivity
  have hx1 : ((N - p : ℕ) : ℝ) / N ≤ 1 := by
    rw [div_le_one hN0]; exact_mod_cast Nat.sub_le N p
  have hf0 : 0 ≤ cellWeight quad (((N - p : ℕ) : ℝ) / N) := by
    cases quad
    · simp only [cellWeight, Bool.false_eq_true, ↓reduceIte]; exact hx0
    · simp only [cellWeight, ↓reduceIte]; nlinarith only [hx0, hx1]
  exact mul_le_mul_of_nonneg_right hlog hf0

/-- **Finite-cell exclusion theorem** (`AllEvenCellPremises.exclusion` /
`AllEvenCellPremisesExcl.exclusion`, paper §4.1 `(ae:comparison)`).

Derived exclusively from Rosser–Schoenfeld (1962) `(3.6)` and Lee–Nosal Theorem 1.2. -/
theorem finiteCells_exclusion_of_rs36_leenosal
    (hrs36 : ∀ x : ℝ, 1 < x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    (hLN : ∀ x : ℝ, 2657 ≤ x →
      |thetaCheb x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / 25) :
    ∀ C ∈ allCells, C.special = false → ∀ N : ℕ, Even N →
      (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
      exclSum bAll N (cellWeight C.quad) ≤
        N * VN N (Real.exp C.t) * Real.log N * supWeight C.quad * compBound C := by
  intro C hC hsp N hNe hLa hLc
  obtain ⟨ha4283, _hac, hc980, hqc106, ht4, hθ0, hθa7, h2θ, hθ1, hθb⟩ :=
    finiteCellProp_of_mem hC hsp
  set L : ℝ := Real.log N with hLdef
  set a : ℝ := (C.a : ℝ) with hadef
  set c : ℝ := (C.c : ℝ) with hcdef
  set θ : ℝ := (C.θ : ℝ) with hθdef
  set z : ℝ := Real.exp C.t with hzdef
  set K : ℝ := Real.exp ((1 - bAll) * c / (2 * bAll)) with hKdef
  have ha0 : 0 < a := by linarith
  have hLpos : 0 < L := by linarith
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp [hLdef] at hLa; linarith
    · exact_mod_cast hpos
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hNne : N ≠ 0 := hNpos.ne'
  have hNexp : (N : ℝ) = Real.exp L := (Real.exp_log hN0).symm
  -- Large-sieve level Q = N^θ = exp(θ L) ≥ exp(θ a) > exp(7) ≥ 1000
  set Q : ℝ := Real.exp (θ * L) with hQdef
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  have hQa : Real.exp (θ * a) ≤ Q := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLa hθ0.le)
  have hQ1000 : 1000 ≤ Q := by
    calc (1000 : ℝ) ≤ Real.exp 7 := exp_7_ge_1000
      _ ≤ Real.exp (θ * a) := Real.exp_le_exp.mpr hθa7.le
      _ ≤ Q := hQa
  have hfl1 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ0
  have hfl2 : (⌊Q ^ (1 / bAll)⌋₊ : ℝ) ≤ Q ^ (1 / bAll) := Nat.floor_le (by positivity)
  have hc1 : 1 + (⌊Q⌋₊ : ℝ) ^ 2 ≤ 1000001 / 1000000 * Q ^ 2 := by
    have : (⌊Q⌋₊ : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl1 2
    nlinarith only [this, hQ1000]
  -- Denominators and (ae:loss)
  have hz2 : 2 < z := by
    have h1 := Real.add_one_le_exp (C.t : ℝ)
    rw [← hzdef] at h1; linarith
  have hvpos : 0 < vProd z := vProd_pos z
  have hvle : vProd z ≤ VN N z := vProd_le_VN hNne z
  have hVNpos : 0 < VN N z := lt_of_lt_of_le hvpos hvle
  have hGa_pos : 0 < Gstar (Real.exp (θ * a)) := Gstar_exp_pos (by linarith)
  have hGa_le : Gstar (Real.exp (θ * a)) ≤ Gstar Q := Gstar_mono hQa
  have hGQ_pos : 0 < Gstar Q := lt_of_lt_of_le hGa_pos hGa_le
  have hGN_pos : 0 < GN N Q := GN_pos_of_Gstar_pos hNne hGQ_pos
  have hLoss : 1 / GN N Q ≤
      VN N z * (Real.exp (c / ((z - 2) * Real.log z)) / (vProd z * Gstar (Real.exp (θ * a)))) := by
    have hae := ae_loss hNne (Q := Q) hz2 hLc hGQ_pos (by rwa [← vProd_eq_vz])
    rw [← VN_eq_VNz, ← vProd_eq_vz] at hae
    have hstep1 : 1 / GN N Q ≤ VN N z * (Real.exp (c / ((z - 2) * Real.log z)) / (Gstar Q * vProd z)) := by
      have hmul := mul_le_mul_of_nonneg_left hae hVNpos.le
      have hLhs : VN N z * (1 / (GN N Q * VN N z)) = 1 / GN N Q := by
        field_simp [hGN_pos.ne', hVNpos.ne']
      rwa [hLhs] at hmul
    have hstep2 : Real.exp (c / ((z - 2) * Real.log z)) / (Gstar Q * vProd z) ≤
        Real.exp (c / ((z - 2) * Real.log z)) / (vProd z * Gstar (Real.exp (θ * a))) := by
      rw [mul_comm (Gstar Q) (vProd z)]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hvpos hGa_pos)
        (mul_le_mul_of_nonneg_left hGa_le hvpos.le)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hVNpos.le)
  -- Small-p and small-r terms: ⌊Q⌋ + ⌊Q⌋⌊Q^{1/b}⌋ ≤ N (e^{-(1-θ)a} + e^{-[1-θ(1+1/b)]a})
  have hsmall : (⌊Q⌋₊ : ℝ) + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊ ≤
      N * (Real.exp (-(1 - θ) * a) + Real.exp (-(1 - θ * (1 + 1 / bAll)) * a)) := by
    have hQeq : Q = N * Real.exp (-(1 - θ) * L) := by
      rw [hNexp, hQdef, ← Real.exp_add]; congr 1; ring
    have hQbeq : Q * Q ^ (1 / bAll) = N * Real.exp (-(1 - θ * (1 + 1 / bAll)) * L) := by
      rw [hQdef, ← Real.exp_mul, hNexp, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-(1 - θ) * L) ≤ Real.exp (-(1 - θ) * a) :=
      Real.exp_le_exp.mpr (by nlinarith only [hθ1, hLa])
    have he2 : Real.exp (-(1 - θ * (1 + 1 / bAll)) * L) ≤ Real.exp (-(1 - θ * (1 + 1 / bAll)) * a) :=
      Real.exp_le_exp.mpr (by nlinarith only [hθb, hLa])
    have hmul : (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊ ≤ Q * Q ^ (1 / bAll) :=
      mul_le_mul hfl1 hfl2 (Nat.cast_nonneg _) hQ0
    nlinarith only [hfl1, hmul, hQeq, hQbeq, he1, he2, hN0]
  -- Remainder exponential factor: √N / L * (1.000001 Q²) ≤ N * (1.000001 / a * e^{(2θ-1/2)a})
  have hremFac : Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2) ≤
      N * (1000001 / 1000000 / a * Real.exp ((2 * θ - 1 / 2) * a)) := by
    have hsq : Real.sqrt N * Q ^ 2 = N * Real.exp ((2 * θ - 1 / 2) * L) := by
      rw [hNexp, ← Real.exp_half, hQdef, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have he : Real.exp ((2 * θ - 1 / 2) * L) ≤ Real.exp ((2 * θ - 1 / 2) * a) :=
      Real.exp_le_exp.mpr (by nlinarith only [h2θ, hLa])
    have hinvL : 1 / L ≤ 1 / a := one_div_le_one_div_of_le ha0 hLa
    calc Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2)
        = (1000001 / 1000000) * (1 / L) * (Real.sqrt N * Q ^ 2) := by ring
      _ = N * ((1000001 / 1000000) * (1 / L) * Real.exp ((2 * θ - 1 / 2) * L)) := by
          rw [hsq]; ring
      _ ≤ N * ((1000001 / 1000000) * (1 / a) * Real.exp ((2 * θ - 1 / 2) * a)) := by
          apply mul_le_mul_of_nonneg_left _ hN0.le
          have h1 : (1 / L) * Real.exp ((2 * θ - 1 / 2) * L) ≤
              (1 / a) * Real.exp ((2 * θ - 1 / 2) * a) :=
            mul_le_mul hinvL he (Real.exp_pos _).le (by positivity)
          nlinarith only [h1]
      _ = N * (1000001 / 1000000 / a * Real.exp ((2 * θ - 1 / 2) * a)) := by ring
  -- Now prove the unified fibre-sum bound depending on C.quad
  set M_in : ℝ := (Dconst C : ℝ) * (1 - bAll) / bAll +
      1000001 / 1000000 * jR C.quad a K / a * Real.exp ((2 * θ - 1 / 2) * a) with hMinDef
  have hmain_step :
      exclSum bAll N (cellWeight C.quad) ≤
        L * (supWeight C.quad * ((⌊Q⌋₊ : ℝ) + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊) +
          (supWeight C.quad * N * M_in) / GN N Q) := by
    classical
    set E := (Finset.range N).filter (fun p => p.Prime ∧ ExclSqf bAll (N - p))
    have hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf bAll (N - p) := fun p hp => by
      have h := Finset.mem_filter.mp hp
      exact ⟨Finset.mem_range.mp h.1, h.2.1, h.2.2⟩
    refine (exclSum_le_L_mul_wsum N C.quad).trans (mul_le_mul_of_nonneg_left ?_ hLpos.le)
    cases hq : C.quad
    · -- Linear case: C.quad = false
      simp only [supWeight, cellWeight, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hw := wsum_linear_excl_le hNe hNpos bAll_pos hQ0 hGN_pos E hE
      have hlen : lenSumW bAll N ≤ (Dconst C : ℝ) * (1 - bAll) / bAll * N := by
        unfold Dconst
        rw [hq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with h65
        · have hL65 : (65 : ℝ) ≤ L := le_trans (by simpa [hadef] using (Rat.cast_le (K := ℝ)).mpr h65) hLa
          simpa using lenSumW_le_of_leenosal_65 hLN hL65
        · simpa using lenSumW_le_of_leenosal_4283 hLN (ha4283.trans hLa)
      have hrem := remSum_linear_le_jR hrs36 hLN ha4283 hLa hLc hc980
      have hrem_nn : 0 ≤ ∑ r ∈ Nat.primesLE (Nat.sqrt N), (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N :=
        Finset.sum_nonneg fun r _ => by
          have : 0 ≤ lenR bAll N r := le_max_left _ _
          positivity
      have hjR_nn : 0 ≤ jR false a K := by
        have hpos : 0 < Real.sqrt N / L := div_pos (Real.sqrt_pos.mpr hN0) hLpos
        have h1 : 0 ≤ jR false a K * (Real.sqrt N / L) := by
          rw [← mul_div_assoc]; exact hrem_nn.trans hrem
        exact nonneg_of_mul_nonneg_left h1 hpos
      have hremProd :
          (∑ r ∈ Nat.primesLE (Nat.sqrt N), (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N) *
            (1 + (⌊Q⌋₊ : ℝ) ^ 2) ≤
          N * (1000001 / 1000000 * jR false a K / a * Real.exp ((2 * θ - 1 / 2) * a)) := by
        calc _ ≤ (jR false a K * Real.sqrt N / L) * (1000001 / 1000000 * Q ^ 2) :=
              mul_le_mul hrem hc1 (by positivity) (hrem_nn.trans hrem)
          _ = jR false a K * (Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2)) := by ring
          _ ≤ jR false a K * (N * (1000001 / 1000000 / a * Real.exp ((2 * θ - 1 / 2) * a))) :=
              mul_le_mul_of_nonneg_left hremFac hjR_nn
          _ = N * (1000001 / 1000000 * jR false a K / a * Real.exp ((2 * θ - 1 / 2) * a)) := by ring
      have hnum : lenSumW bAll N +
          (∑ r ∈ Nat.primesLE (Nat.sqrt N), (r : ℝ) * ((r : ℝ) + lenR bAll N r) / N) *
            (1 + (⌊Q⌋₊ : ℝ) ^ 2) ≤ N * M_in := by
        rw [hMinDef, hq]; linarith
      have hdiv := div_le_div_of_nonneg_right hnum hGN_pos.le
      linarith
    · -- Quadratic case: C.quad = true
      simp only [supWeight, ↓reduceIte]
      have hw := wsum_quad_excl_le hNe hNpos bAll_pos hQ0 hGN_pos E hE
      have hlen : lenSumQ bAll N ≤ (1 / 4 : ℝ) * (Dconst C : ℝ) * (1 - bAll) / bAll * N := by
        unfold Dconst
        rw [hq]
        simp only [↓reduceIte]
        split_ifs with h65
        · have hL65 : (65 : ℝ) ≤ L := le_trans (by simpa [hadef] using (Rat.cast_le (K := ℝ)).mpr h65) hLa
          simpa using lenSumQ_le_of_leenosal_65 hLN hL65
        · simpa using lenSumQ_le_of_leenosal_4283 hLN (ha4283.trans hLa)
      have hrem := remSum_quad_le_jR hrs36 hLN ha4283 hLa hLc (hqc106 hq)
      have hrem_nn : 0 ≤ ∑ r ∈ Nat.primesLE (Nat.sqrt N),
          maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N) := by
        refine Finset.sum_nonneg fun r hr => ?_
        have hr_mem := Nat.mem_primesLE.mp hr
        have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_mem.2.pos
        have hrN : (r : ℝ) * r ≤ N := by
          exact_mod_cast (Nat.mul_self_le_mul_self hr_mem.1).trans (Nat.sqrt_le N)
        have hlen0 : 0 ≤ lenR bAll N r := le_max_left _ _
        refine maxQuadOn_nonneg (by positivity) ?_ ?_
        · rw [div_le_div_iff_of_pos_right hN0]; nlinarith only [hr0, hlen0]
        · rw [div_le_one hN0]
          unfold lenR
          rcases le_total (min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) - r) 0 with h | h
          · rw [max_eq_left h]; linarith
          · rw [max_eq_right h]
            have hmin : min ((r : ℝ) ^ (1 / bAll)) ((N : ℝ) / r) ≤ N / r := min_le_right _ _
            have hmul : (r : ℝ) * (N / r) = N := by field_simp [hr0.ne']
            nlinarith only [hr0, hmin, hmul]
      have hjR_nn : 0 ≤ jR true a K := by
        have hpos : 0 < Real.sqrt N / L := div_pos (Real.sqrt_pos.mpr hN0) hLpos
        have h1 : 0 ≤ (1 / 4 : ℝ) * jR true a K * (Real.sqrt N / L) := by
          rw [← mul_div_assoc]; exact hrem_nn.trans hrem
        have h2 : 0 ≤ (1 / 4 : ℝ) * jR true a K := nonneg_of_mul_nonneg_left h1 hpos
        linarith
      have hremProd :
          (∑ r ∈ Nat.primesLE (Nat.sqrt N),
            maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N)) *
            (1 + (⌊Q⌋₊ : ℝ) ^ 2) ≤
          (1 / 4 : ℝ) * N * (1000001 / 1000000 * jR true a K / a * Real.exp ((2 * θ - 1 / 2) * a)) := by
        calc _ ≤ ((1 / 4 : ℝ) * jR true a K * Real.sqrt N / L) * (1000001 / 1000000 * Q ^ 2) :=
              mul_le_mul hrem hc1 (by positivity) (hrem_nn.trans hrem)
          _ = (1 / 4 : ℝ) * jR true a K * (Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2)) := by ring
          _ ≤ (1 / 4 : ℝ) * jR true a K *
                (N * (1000001 / 1000000 / a * Real.exp ((2 * θ - 1 / 2) * a))) :=
              mul_le_mul_of_nonneg_left hremFac (by linarith)
          _ = (1 / 4 : ℝ) * N *
                (1000001 / 1000000 * jR true a K / a * Real.exp ((2 * θ - 1 / 2) * a)) := by ring
      have hnum : lenSumQ bAll N +
          (∑ r ∈ Nat.primesLE (Nat.sqrt N),
            maxQuadOn ((r : ℝ) ^ 2 / N) ((r : ℝ) * ((r : ℝ) + lenR bAll N r) / N)) *
            (1 + (⌊Q⌋₊ : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * N * M_in := by
        have hlen' : lenSumQ bAll N ≤ (1 / 4 : ℝ) * N * ((Dconst C : ℝ) * (1 - bAll) / bAll) := by
          have heq : (1 / 4 : ℝ) * (Dconst C : ℝ) * (1 - bAll) / bAll * N =
              (1 / 4 : ℝ) * N * ((Dconst C : ℝ) * (1 - bAll) / bAll) := by ring
          linarith
        rw [hMinDef, hq]; linarith
      have hdiv := div_le_div_of_nonneg_right hnum hGN_pos.le
      linarith
  -- Combine with hLoss and hsmall to match compBound C
  have hsup_pos : 0 < supWeight C.quad := by
    cases C.quad <;> simp [supWeight]
  have hMin_nn : 0 ≤ M_in := by
    rw [hMinDef]
    have hD_nn : 0 ≤ (Dconst C : ℝ) := by
      unfold Dconst; split_ifs <;> norm_num
    have h1 : 0 ≤ (Dconst C : ℝ) * (1 - bAll) / bAll := by
      unfold bAll; positivity
    have hjR_nn : 0 ≤ jR C.quad a K := by
      unfold jR
      refine le_min (by norm_num) ?_
      have h1m : 0 < 1 - 9211 / 1000 / a := by
        have : 9211 / 1000 / a ≤ 9211 / 1000 / (4283 / 100) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha4283
        linarith
      have hK1 : 1 ≤ K := by
        have heq : (1 - bAll) * c / (2 * bAll) = c / 4998 := by unfold bAll; ring
        rw [hKdef, heq]; exact Real.one_le_exp (by linarith)
      apply div_nonneg _ h1m.le
      cases C.quad <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    have h2 : 0 ≤ 1000001 / 1000000 * jR C.quad a K / a * Real.exp ((2 * θ - 1 / 2) * a) := by
      positivity
    linarith
  have hTerm1 : (supWeight C.quad * N * M_in) / GN N Q ≤
      N * VN N z * supWeight C.quad *
        (Real.exp (c / ((z - 2) * Real.log z)) / (vProd z * Gstar (Real.exp (θ * a))) * M_in) := by
    calc (supWeight C.quad * N * M_in) / GN N Q
        = (supWeight C.quad * N * M_in) * (1 / GN N Q) := by ring
      _ ≤ (supWeight C.quad * N * M_in) *
            (VN N z * (Real.exp (c / ((z - 2) * Real.log z)) / (vProd z * Gstar (Real.exp (θ * a))))) :=
          mul_le_mul_of_nonneg_left hLoss (by positivity)
      _ = N * VN N z * supWeight C.quad *
            (Real.exp (c / ((z - 2) * Real.log z)) / (vProd z * Gstar (Real.exp (θ * a))) * M_in) := by
          ring
  have hTerm2 : supWeight C.quad * ((⌊Q⌋₊ : ℝ) + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊) ≤
      N * VN N z * supWeight C.quad *
        ((Real.exp (-(1 - θ) * a) + Real.exp (-(1 - θ * (1 + 1 / bAll)) * a)) / vProd z) := by
    have hratio : 1 ≤ VN N z / vProd z := (one_le_div hvpos).mpr hvle
    have hE_nn : 0 ≤ Real.exp (-(1 - θ) * a) + Real.exp (-(1 - θ * (1 + 1 / bAll)) * a) := by
      positivity
    calc supWeight C.quad * ((⌊Q⌋₊ : ℝ) + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊)
        ≤ supWeight C.quad * (N * (Real.exp (-(1 - θ) * a) + Real.exp (-(1 - θ * (1 + 1 / bAll)) * a))) :=
          mul_le_mul_of_nonneg_left hsmall hsup_pos.le
      _ ≤ (supWeight C.quad * (N * (Real.exp (-(1 - θ) * a) +
            Real.exp (-(1 - θ * (1 + 1 / bAll)) * a)))) * (VN N z / vProd z) :=
          le_mul_of_one_le_right (by positivity) hratio
      _ = N * VN N z * supWeight C.quad *
            ((Real.exp (-(1 - θ) * a) + Real.exp (-(1 - θ * (1 + 1 / bAll)) * a)) / vProd z) := by
          ring
  refine hmain_step.trans ?_
  calc L * (supWeight C.quad * ((⌊Q⌋₊ : ℝ) + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊) +
          (supWeight C.quad * N * M_in) / GN N Q)
      ≤ L * (N * VN N z * supWeight C.quad *
            ((Real.exp (-(1 - θ) * a) + Real.exp (-(1 - θ * (1 + 1 / bAll)) * a)) / vProd z) +
          N * VN N z * supWeight C.quad *
            (Real.exp (c / ((z - 2) * Real.log z)) / (vProd z * Gstar (Real.exp (θ * a))) * M_in)) :=
        mul_le_mul_of_nonneg_left (add_le_add hTerm2 hTerm1) hLpos.le
    _ = N * VN N z * L * supWeight C.quad * compBound C := by
        unfold compBound
        dsimp only
        rw [← hzdef, ← hadef, ← hcdef, ← hθdef, ← hKdef, ← hMinDef]
        ring

end GoldbachBelowTwo.AllEvenExcl
