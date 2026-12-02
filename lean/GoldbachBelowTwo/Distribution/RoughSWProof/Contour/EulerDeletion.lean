import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Euler-factor deletion at `p ≤ w` (Lemma `dist-rough-sw`, piece 3)

Paper (`distribution.tex`, proof of Lemma `dist-rough-sw`): "On `Re s = 1 - 1/log w` the factors
for `p ≤ w` and their reciprocals cost at most `(1+log w)^19`, since
`p^{-Re s} ≤ e^2 p^{-1-1/log w}` and `e^2/(1-2^{-3/4}) < 19`."

Proved here (no premise), with `σ = 1 - 1/log w`, `w ≥ e^4`, and the primes `p ≤ w` written as
`(⌊w⌋₊ + 1).primesBelow`:
* `zeta_partial_le` : `∑_{n} n^{-s} ≤ 1 + 1/(s-1)` for real `s > 1`;
* `prod_primesBelow_inv_one_sub_le` : `∏_{p<N} (1-p^{-s})⁻¹ ≤ 1 + 1/(s-1)`;
* `euler_deletion_inv_le` : `∏_{p ≤ w} (1 - p^{-σ})⁻¹ ≤ (1 + log w)^19`;
* `euler_deletion_norm_le` : for any `s : ℂ` with `Re s = σ` and any `c : ℕ → ℂ` with `‖c p‖ ≤ 1`,
  both `‖∏_{p ≤ w} (1 - c p p^{-s})‖` and `‖∏_{p ≤ w} (1 - c p p^{-s})⁻¹‖` are
  `≤ (1 + log w)^19`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Contour

open Finset

noncomputable section

/-- `∑_{n ≥ 0} n^{-s} ≤ 1 + 1/(s-1)` for real `s > 1` (the `n = 0` term is `0`). -/
theorem zeta_partial_le {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrange : ∀ a : ℕ, ∑ n ∈ range (a + 2), (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
    intro a
    have hsplit : ∑ n ∈ range (a + 2), (n : ℝ) ^ (-s) =
        ∑ i ∈ range a, ((1 : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-s) + (1 : ℝ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith)
      rw [h0]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.one_rpow, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring
    rw [hsplit]
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc 1 (1 + a)) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
    have hint := hanti.sum_le_integral
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 (1 + (a : ℝ)) := by
      rw [Set.uIcc_of_le (by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith)]
      intro h; linarith [h.1]
    have hval : ∫ x in (1 : ℝ)..1 + a, x ^ (-s) = (1 - (1 + (a : ℝ)) ^ (1 - s)) / (s - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
      have e : -s + 1 = 1 - s := by ring
      rw [e, Real.one_rpow]
      have : (1 - s) ≠ 0 := by linarith
      field_simp
      ring
    have hpos : 0 ≤ (1 + (a : ℝ)) ^ (1 - s) := Real.rpow_nonneg (by positivity) _
    have hle : (1 - (1 + (a : ℝ)) ^ (1 - s)) / (s - 1) ≤ 1 / (s - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have : ∑ i ∈ range a, ((1 : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-s) ≤ 1 / (s - 1) := by
      refine le_trans ?_ (hval ▸ hint |>.trans hle)
      exact le_rfl
    linarith
  refine Real.tsum_le_of_sum_range_le hnn fun M => ?_
  refine le_trans ?_ (hrange M)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun i _ _ => hnn i)

/-- The completely multiplicative function `n ↦ n^{-s}` on `ℕ`. -/
def natRpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Finite Euler product bound: `∏_{p < N} (1-p^{-s})⁻¹ ≤ 1 + 1/(s-1)` for `s > 1`. -/
theorem prod_primesBelow_inv_one_sub_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹ ≤ 1 + 1 / (s - 1) := by
  have hsum : Summable (natRpowHom s) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hsum N
  simp only [natRpowHom, MonoidHom.coe_mk, OneHom.coe_mk] at h
  rw [h]
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine le_trans ?_ (zeta_partial_le hs)
  exact Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-s)) _ hnn hsum

theorem inv_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 3 / 5) :
    (1 - x)⁻¹ ≤ Real.exp (5 / 2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  have hlog : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  have hbd : (1 - x)⁻¹ - 1 ≤ 5 / 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  calc (1 - x)⁻¹ = Real.exp (Real.log (1 - x)⁻¹) := (Real.exp_log (inv_pos.2 hpos)).symm
    _ ≤ Real.exp (5 / 2 * x) := Real.exp_le_exp.2 (hlog.trans hbd)

theorem exp_le_inv_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ (1 - y)⁻¹ := by
  have hpos : 0 < 1 - y := by linarith
  rw [le_inv_comm₀ (Real.exp_pos _) hpos, ← Real.exp_neg]
  have := Real.add_one_le_exp (-y)
  linarith

/-- `2^{-3/4} ≤ 3/5`. -/
theorem two_rpow_neg_three_quarters_le : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
  rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
  have h : ((5 / 3 : ℝ)) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have h2 := Real.rpow_le_rpow (by norm_num) h (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h2
  norm_num at h2
  simpa using h2

/-- **Piece 3** (real form): `∏_{p ≤ w} (1 - p^{-σ})⁻¹ ≤ (1 + log w)^19` with
`σ = 1 - 1/log w`, `w ≥ e^4`. -/
theorem euler_deletion_inv_le {w : ℝ} (hw : Real.exp 4 ≤ w) :
    ∏ p ∈ (⌊w⌋₊ + 1).primesBelow, (1 - (p : ℝ) ^ (-(1 - 1 / Real.log w)))⁻¹ ≤
      (1 + Real.log w) ^ 19 := by
  set L := Real.log w with hL
  have hw0 : 0 < w := lt_of_lt_of_le (Real.exp_pos 4) hw
  have hL4 : 4 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 4) hw
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  set σ := 1 - 1 / L with hσ
  set s := 1 + 1 / L with hs
  have hs1 : 1 < s := by rw [hs]; have : 0 < 1 / L := by positivity
                         linarith
  have hσ34 : 3 / 4 ≤ σ := by
    rw [hσ]; have : 1 / L ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    linarith
  -- pointwise facts for primes `p ≤ w`
  have hpt : ∀ p ∈ (⌊w⌋₊ + 1).primesBelow,
      0 ≤ (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) ≤ 3 / 5 ∧
        (p : ℝ) ^ (-σ) ≤ Real.exp 2 * (p : ℝ) ^ (-s) := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.1 hp).2
    have hpw : (p : ℝ) ≤ w := by
      have h1 : p < ⌊w⌋₊ + 1 := (Nat.mem_primesBelow.1 hp).1
      have h2 : p ≤ ⌊w⌋₊ := by omega
      exact (Nat.le_floor_iff hw0.le).1 h2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    refine ⟨Real.rpow_nonneg hp0.le _, ?_, ?_⟩
    · calc (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 3 / 5 := two_rpow_neg_three_quarters_le
    · have he : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-s) * (p : ℝ) ^ (2 / L) := by
        rw [← Real.rpow_add hp0]; congr 1; rw [hσ, hs]; ring
      rw [he, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp0.le _)
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.2
      have hlp : Real.log p ≤ L := Real.log_le_log hp0 hpw
      have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      rw [mul_div_assoc', div_le_iff₀ hL0]
      nlinarith
  -- `exp (∑ p^{-s}) ≤ 1 + L`
  set P := (⌊w⌋₊ + 1).primesBelow
  have hys : ∀ p ∈ P, (p : ℝ) ^ (-s) < 1 := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.1 hp).2
    have hp2 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp2 (by linarith)
  have hexpsum : Real.exp (∑ p ∈ P, (p : ℝ) ^ (-s)) ≤ 1 + L := by
    rw [Real.exp_sum]
    calc ∏ p ∈ P, Real.exp ((p : ℝ) ^ (-s)) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ :=
          Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
            (fun p hp => exp_le_inv_one_sub (hys p hp))
      _ ≤ 1 + 1 / (s - 1) := prod_primesBelow_inv_one_sub_le hs1 _
      _ = 1 + L := by rw [hs]; field_simp; ring
  have hc : 5 / 2 * Real.exp 2 ≤ 19 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hsum_nn : 0 ≤ ∑ p ∈ P, (p : ℝ) ^ (-s) :=
    Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ ∏ p ∈ P, Real.exp (5 / 2 * Real.exp 2 * (p : ℝ) ^ (-s)) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have := (hpt p hp).2.1; exact (inv_pos.2 (by linarith)).le
        · obtain ⟨h0, h35, he⟩ := hpt p hp
          refine (inv_one_sub_le_exp h0 h35).trans (Real.exp_le_exp.2 ?_)
          nlinarith
    _ = Real.exp (∑ p ∈ P, (p : ℝ) ^ (-s)) ^ (5 / 2 * Real.exp 2) := by
        rw [← Real.exp_sum, ← Real.exp_mul, ← Finset.mul_sum, mul_comm]
    _ ≤ (1 + L) ^ (5 / 2 * Real.exp 2) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hexpsum (by positivity)
    _ ≤ (1 + L) ^ ((19 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hc)
    _ = (1 + L) ^ 19 := Real.rpow_natCast _ _

/-- **Piece 3** (complex form): on `Re s = 1 - 1/log w`, for coefficients `‖c p‖ ≤ 1`
(e.g. `c = χ`), the deleted Euler factors at `p ≤ w` and their reciprocals cost at most
`(1 + log w)^19`. -/
theorem euler_deletion_norm_le {w : ℝ} (hw : Real.exp 4 ≤ w) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ} (hs : s.re = 1 - 1 / Real.log w) :
    ‖∏ p ∈ (⌊w⌋₊ + 1).primesBelow, (1 - c p * (p : ℂ) ^ (-s))‖ ≤ (1 + Real.log w) ^ 19 ∧
    ‖∏ p ∈ (⌊w⌋₊ + 1).primesBelow, (1 - c p * (p : ℂ) ^ (-s))⁻¹‖ ≤
      (1 + Real.log w) ^ 19 := by
  have hmain := euler_deletion_inv_le hw
  set σ := 1 - 1 / Real.log w
  have hL4 : 4 ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos 4) hw
    rwa [Real.log_exp] at this
  have hx : ∀ p ∈ (⌊w⌋₊ + 1).primesBelow,
      ‖c p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) < 1 := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.1 hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-σ) := by
      have : ((p : ℂ)) = ((p : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re, hs]
    refine ⟨?_, Real.rpow_lt_one_of_one_lt_of_neg hp1 ?_⟩
    · rw [norm_mul, hnorm]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) (hc p)
    · have : 1 / Real.log w ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      show -(1 - 1 / Real.log w) < 0
      linarith
  constructor
  · rw [norm_prod]
    refine le_trans ?_ hmain
    refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p hp => ?_)
    obtain ⟨h1, h2⟩ := hx p hp
    have h0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖c p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + (p : ℝ) ^ (-σ) := by simp only [norm_one]; linarith
      _ ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
          rw [le_inv_comm₀ (by linarith) (by linarith)]
          rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
          nlinarith
  · rw [norm_prod]
    refine le_trans ?_ hmain
    refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p hp => ?_)
    obtain ⟨h1, h2⟩ := hx p hp
    rw [norm_inv]
    have hlow : 1 - (p : ℝ) ^ (-σ) ≤ ‖1 - c p * (p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (c p * (p : ℂ) ^ (-s))
      simp only [norm_one] at this
      linarith
    exact inv_anti₀ (by linarith) hlow

end

end GoldbachBelowTwo.Distribution.RoughSWProof.Contour
