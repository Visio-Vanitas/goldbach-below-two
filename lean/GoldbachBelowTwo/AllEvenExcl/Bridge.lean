import GoldbachBelowTwo.AllEvenExcl.WeightedCount
import GoldbachBelowTwo.AllEvenExcl.HalfLine

/-!
# `bridge_exclusion` of `AllEvenCellPremises(Fine)` (paper §4.2, `980 ≤ L ≤ 4600`)

`exclSum ≤ L ∑_{p ∈ excl} (N - p)/N` (`log p ≤ L`), then `wsum_excl_le` with `Q = e^{.245 L}`,
`C_N G_N(Q) ≥ C_2 G_*(Q)`, Rosser–Schoenfeld (3.6), and the linear-weight length sum
`lenSumW ≤ .2501 (1-b)/b · N`.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

/-- Cited inputs for the triangular-bridge exclusion. -/
structure BridgeExclPremises : Prop where
  /-- Rosser–Schoenfeld (1962), (3.6). -/
  rs36 : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x
  /-- The linear-weight length sum, `D = .2501` (§4.1, valid from `a = 65`). -/
  lenSumW_le : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
    lenSumW bAll N ≤ 2501 / 10000 * (1 - bAll) / bAll * N

theorem bridge_exclusion_of (P : BridgeExclPremises) :
    ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
      exclSum bAll N (cellWeight false) ≤
        tailBound (2501 / 10000) (Real.log N) * CN N * N / Real.log N := by
  intro N hNe hL hLu
  set L := Real.log N with hLdef
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [hLdef] at hL; linarith
    · exact_mod_cast h
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hNne : N ≠ 0 := hNpos.ne'
  have hNexp : (N : ℝ) = Real.exp L := (Real.exp_log hN0).symm
  set Q := Real.exp (245 / 1000 * L) with hQdef
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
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
  have hLpos : 0 < L := by linarith
  -- exclSum ≤ L ∑ (N-p)/N
  have hw : exclSum bAll N (cellWeight false) ≤
      L * (⌊Q⌋₊ + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊ +
        (lenSumW bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) / GN N Q) := by
    classical
    have key : ∀ F : Finset ℕ, (∀ p ∈ F, p < N ∧ p.Prime ∧ ExclSqf bAll (N - p)) →
        ∑ p ∈ F, Real.log p * cellWeight false (((N - p : ℕ) : ℝ) / N) ≤
        L * (⌊Q⌋₊ + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / bAll)⌋₊ +
          (lenSumW bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) /
            GN N Q) := by
      intro F hF
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (wsum_excl_le hNe hNpos bAll_pos hQ0 hGN F hF) hLpos.le)
      rw [mul_sum]
      refine sum_le_sum (fun p hp => ?_)
      have hpN : (p : ℝ) < N := by exact_mod_cast (hF p hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hF p hp).2.1.pos
      have hlog : Real.log p ≤ L := Real.log_le_log hp0 hpN.le
      simp only [cellWeight, Bool.false_eq_true, if_false]
      have : (0 : ℝ) ≤ ((N - p : ℕ) : ℝ) / N := by positivity
      exact mul_le_mul_of_nonneg_right hlog this
    unfold exclSum
    rw [weightedCount]
    apply key
    intro p hp
    have h := mem_filter.mp hp
    exact ⟨mem_range.mp h.1, h.2.1, h.2.2⟩
  -- numerics (as for the half-line)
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
  have hpi := pi_sqrt_le P.rs36 hLpos
  have hQbig : 1000 ≤ Q := by
    have h1 := Real.add_one_le_exp (245 / 2000 * L)
    have hsq : Q = Real.exp (245 / 2000 * L) ^ 2 := by
      rw [hQdef, sq, ← Real.exp_add]; congr 1; ring
    have h2 : (121 : ℝ) ≤ Real.exp (245 / 2000 * L) := by linarith
    rw [hsq]; nlinarith
  have hc1 : 1 + (⌊Q⌋₊ : ℝ) ^ 2 ≤ 1000001 / 1000000 * Q ^ 2 := by
    have : (⌊Q⌋₊ : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl1 2
    nlinarith
  have hsq : Real.sqrt N * Q ^ 2 = N * Real.exp (-(1 / 100) * L) := by
    rw [hNexp, ← Real.exp_half, hQdef, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  set A := 2501 / 10000 * (1 - bAll) / bAll +
    1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L with hA
  have hnum : lenSumW bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)
      ≤ N * A := by
    have hlen := P.lenSumW_le N hNe hL hLu
    have hpi0 : (0 : ℝ) ≤ Nat.primeCounting (Nat.sqrt N) := Nat.cast_nonneg _
    have h2 := mul_le_mul hpi hc1 (by positivity) (by positivity)
    have h3 : 251012 / 100000 * Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2) =
        N * (1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L) := by
      calc 251012 / 100000 * Real.sqrt N / L * (1000001 / 1000000 * Q ^ 2)
          = 1000001 / 1000000 * (251012 / 100000) * (Real.sqrt N * Q ^ 2) / L := by ring
        _ = _ := by rw [hsq]; ring
    rw [hA, mul_add]
    have : lenSumW bAll N ≤ N * (2501 / 10000 * (1 - bAll) / bAll) := by
      rw [mul_comm]; simpa [mul_div_assoc] using hlen
    linarith
  have hbig : (lenSumW bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) /
      GN N Q ≤ A * (CN N * N) / (C2 * Gstar Q) := by
    rw [div_le_div_iff₀ hGN (by positivity)]
    calc (lenSumW bAll N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) *
          (C2 * Gstar Q) ≤ (N * A) * (CN N * GN N Q) := by
          have hA0 : 0 ≤ A := by rw [hA]; unfold bAll; positivity
          exact mul_le_mul hnum hCG (by positivity) (by positivity)
      _ = A * (CN N * N) * GN N Q := by ring
  have htarget : tailBound (2501 / 10000) L * CN N * N / L =
      L * (A * (CN N * N) / (C2 * Gstar Q) + CN N / C2 * (N * e1 + N * e2)) := by
    unfold tailBound
    rw [← hQdef, hA, ← he1, ← he2]
    have : L ≠ 0 := hLpos.ne'
    field_simp
  rw [htarget]
  have hratio : 1 ≤ CN N / C2 := (one_le_div hC2).mpr (C2_le_CN N)
  have hpos : 0 ≤ N * e1 + N * e2 := by positivity
  have := le_mul_of_one_le_left hpos hratio
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ hLpos.le)
  linarith

end GoldbachBelowTwo.AllEvenExcl
