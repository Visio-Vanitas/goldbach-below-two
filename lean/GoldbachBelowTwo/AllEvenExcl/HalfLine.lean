import GoldbachBelowTwo.AllEvenExcl.Count
import GoldbachBelowTwo.AllEvenExcl.CNGN
import GoldbachBelowTwo.Analytic.AllEvenElementary

/-!
# `halfline_exclusion` of `AllEvenCellPremises(Fine)` (paper §4.2)

With `Q = e^{.245 L}`: `#excl ≤ Q + Q^{1+1/b} + (lenSum + π(√N)(1 + Q²))/G_N(Q)`
(`card_excl_le`), `C_N G_N(Q) ≥ C_2 G_*(Q)`, and the two cited inputs
* `rs36` : Rosser–Schoenfeld (1962), (3.6): `π(x) < 1.25506 x / log x` for `x > 1`;
* `lenSum_le` : the summed `q`-interval lengths `∑_{r ≤ √N} (min(r^{1/b}, N/r) - r)_+` are at
  most `.501 (1-b)/b · N` for `L ≥ 4600` (§4.1 "The lengths and the weights", constant
  weight, from `ϑ`-bounds and partial summation).
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

/-- Cited inputs for the unweighted half-line exclusion. -/
structure HalfLineExclPremises : Prop where
  /-- Rosser–Schoenfeld (1962), (3.6). -/
  rs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x
  /-- The constant-weight length sum, `D = .501`. -/
  lenSum_le : ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
    lenSum bAll N ≤ 501 / 1000 * (1 - bAll) / bAll * N

theorem bAll_pos : 0 < bAll := by unfold bAll; norm_num

/-- `π(√N) ≤ 2.51012 √N / L`. -/
theorem pi_sqrt_le
    (rs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x)
    {N : ℕ} (hL : 0 < Real.log N) :
    (Nat.primeCounting (Nat.sqrt N) : ℝ) ≤ 251012 / 100000 * Real.sqrt N / Real.log N := by
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hL
    · exact_mod_cast h
  have h1 : 1 < Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    refine Real.sqrt_lt_sqrt zero_le_one ?_
    by_contra h; push_neg at h
    have := Real.log_le_log hN0 h
    simp at this; linarith
  have h := rs36 _ h1
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.log_sqrt hN0.le] at h
  convert h using 1
  field_simp
  ring

theorem halfline_exclusion_of (P : HalfLineExclPremises) :
    ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
      (countWith N (ExclSqf bAll) : ℝ) ≤ tailBound (501 / 1000) (Real.log N) * H N := by
  intro N hNe hL
  set L := Real.log N with hLdef
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [hLdef] at hL; linarith
    · exact_mod_cast h
  have hNne : N ≠ 0 := by intro h; subst h; simp at hN0
  have hNexp : (N : ℝ) = Real.exp L := (Real.exp_log hN0).symm
  set Q := Real.exp (245 / 1000 * L) with hQdef
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  -- the denominators
  have hGs : 0 < Gstar Q := by
    have hy : (845 / 1000 : ℝ) < Real.log Q := by rw [hQdef, Real.log_exp]; linarith
    have h := Gstar_ge' (Real.exp_pos (245 / 1000 * L)) hy
    rw [← hQdef] at h
    have : 0 < 3 * ((Real.log Q - 845 / 1000) ^ 2 / 8 + 45 / 100 * (Real.log Q - 845 / 1000)) := by
      have : 0 < Real.log Q - 845 / 1000 := by linarith
      positivity
    linarith
  have hCG := C2_Gstar_le_CN_GN hNne Q
  have hC2 := C2_pos
  have hCN := CN_pos N
  have hGN : 0 < GN N Q := by
    by_contra h; push_neg at h
    have : CN N * GN N Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCN.le h
    nlinarith
  -- the count
  have hc : (countWith N (ExclSqf bAll) : ℝ) ≤ ⌊Q⌋₊ + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊ +
      (lenSum bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) / GN N Q := by
    classical
    rw [countWith]
    refine card_excl_le hNe bAll_pos hQ0 hGN _ (fun p hp => ?_)
    have h := mem_filter.mp hp
    exact ⟨mem_range.mp h.1, h.2.1, h.2.2⟩
  -- numerics
  set e1 := Real.exp (-(755 / 1000) * L) with he1
  set e2 := Real.exp (-(1 - 245 / 1000 * (1 + 1 / bAll)) * L) with he2
  have hQe1 : Q = N * e1 := by
    rw [hNexp, hQdef, ← Real.exp_add]; congr 1; ring
  have hQb : Q ^ (1 / bAll) = Real.exp (245 / 1000 * L * (1 / bAll)) := by
    rw [hQdef, ← Real.exp_mul]
  have hQe2 : Q * Q ^ (1 / bAll) = N * e2 := by
    rw [hQb, hNexp, hQdef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfl1 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ0
  have hfl2 : (⌊Q ^ (1 / bAll)⌋₊ : ℝ) ≤ Q ^ (1 / bAll) := Nat.floor_le (by positivity)
  have hsmall : (⌊Q⌋₊ : ℝ) + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊ ≤ N * e1 + N * e2 := by
    rw [← hQe1, ← hQe2]
    have := mul_le_mul hfl1 hfl2 (Nat.cast_nonneg _) hQ0
    linarith
  -- the remainder: π(√N)(1 + ⌊Q⌋²) ≤ 1.000001 · 2.51012 · N e^{-.01L}/L
  have hLpos : 0 < L := by linarith
  have hpi := pi_sqrt_le P.rs36 hLpos
  have hQbig : 1000 ≤ Q := by
    have := Real.add_one_le_exp (245 / 1000 * L)
    rw [← hQdef] at this; linarith
  have hc1 : 1 + (⌊Q⌋₊ : ℝ) ^ 2 ≤ 1000001 / 1000000 * Q ^ 2 := by
    have : (⌊Q⌋₊ : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl1 2
    nlinarith
  have hsq : Real.sqrt N * Q ^ 2 = N * Real.exp (-(1 / 100) * L) := by
    rw [hNexp, ← Real.exp_half, hQdef, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  set A := 501 / 1000 * (1 - bAll) / bAll +
    1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L with hA
  have hnum : lenSum bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)
      ≤ N * A := by
    have hlen := P.lenSum_le N hNe hL
    have hpi0 : (0 : ℝ) ≤ Nat.primeCounting (Nat.sqrt N) := Nat.cast_nonneg _
    have h2 := mul_le_mul hpi hc1 (by positivity) (by positivity)
    have h3 : 251012 / 100000 * Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2) =
        N * (1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L) := by
      calc 251012 / 100000 * Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2)
          = 1000001 / 1000000 * (251012 / 100000) * (Real.sqrt N * Q ^ 2) / L := by ring
        _ = _ := by rw [hsq]; ring
    rw [hA, mul_add]
    have : lenSum bAll N ≤ N * (501 / 1000 * (1 - bAll) / bAll) := by
      rw [mul_comm]; simpa [mul_div_assoc] using hlen
    linarith
  have hA0 : 0 ≤ A := by
    rw [hA]; unfold bAll; positivity
  have hbig : (lenSum bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) /
      GN N Q ≤ A * (CN N * N) / (C2 * Gstar Q) := by
    rw [div_le_div_iff₀ hGN (by positivity)]
    calc (lenSum bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) *
          (C2 * Gstar Q) ≤ (N * A) * (CN N * GN N Q) :=
          mul_le_mul hnum hCG (by positivity) (by positivity)
      _ = A * (CN N * N) * GN N Q := by ring
  -- the target
  have htarget : tailBound (501 / 1000) L * H N =
      A * (CN N * N) / (C2 * Gstar Q) + CN N / C2 * (N * e1 + N * e2) := by
    unfold tailBound H
    rw [← hLdef, ← hQdef, hA, ← he1, ← he2]
    have : L ≠ 0 := hLpos.ne'
    field_simp
  rw [htarget]
  have hratio : 1 ≤ CN N / C2 := (one_le_div hC2).mpr (C2_le_CN N)
  have hpos : 0 ≤ N * e1 + N * e2 := by positivity
  have := le_mul_of_one_le_left hpos hratio
  linarith

end GoldbachBelowTwo.AllEvenExcl
