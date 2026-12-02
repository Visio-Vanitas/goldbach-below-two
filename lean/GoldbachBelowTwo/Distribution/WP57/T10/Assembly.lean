import GoldbachBelowTwo.Distribution.WP57.T10.TwoFormBound

/-!
# T10 (assembly of `TwoFormSelbergDeepPremise` up to the final numerics)

All structural steps (Selberg bound, CRT root count, remainder, Euler/`C_N` comparison,
Markov `J ≥ (2/5)∏(1−g)^{-1}`) are proved; the remaining input is the purely numerical
inequality `TwoFormNumericsStatement` at `z = ⌊N^{α/16}⌋`, `ξ = z⁴`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Distribution.WP57

/-- **Residual numerics** for T10 (to be derived from `DusartMertensUpperPremise`):
with `z = ⌊N^{α/16}⌋₊`, `ξ = z⁴`: `N ≠ 0`, `log z ≥ 7`, and the explicit bound of
`twoForm_bound` is at most `2001 C_N N/(D₁(αL)²)`. -/
def TwoFormNumericsStatement (α : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N D₁ : ℕ, Even N → N₀ ≤ N → 0 < D₁ → (N : ℝ) ^ α ≤ (N : ℝ) / D₁ →
    N ≠ 0 ∧ 7 ≤ Real.log (⌊(N : ℝ) ^ (α / 16)⌋₊ : ℕ) ∧
    (5 / 2) * ((N / D₁ : ℕ) : ℝ) *
          ((∏ p ∈ oddPrimesLE (⌊(N : ℝ) ^ (α / 16)⌋₊ : ℕ), (1 - 1 / (p : ℝ))) ^ 2 *
            (CN N / (1 - 1 / (((⌊(N : ℝ) ^ (α / 16)⌋₊ + 1 : ℕ) : ℝ) - 2)))) +
        2 * (((⌊(N : ℝ) ^ (α / 16)⌋₊ ^ 4) ^ 2 : ℕ) : ℝ) *
          ∏ p ∈ oddPrimesLE (⌊(N : ℝ) ^ (α / 16)⌋₊ : ℕ), (1 + 6 / (p : ℝ)) ≤
      2001 * CN N * N / (D₁ * (α * Real.log N) ^ 2)

open Classical in
theorem twoFormCount_floor (N D₁ : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    twoFormCount N D₁ y = twoFormCount N D₁ (⌊y⌋₊ : ℕ) := by
  unfold twoFormCount
  congr 1
  ext m
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  rw [Nat.cast_le, Nat.le_floor_iff hy]

theorem twoFormSelberg_of_numerics (α : ℝ) (N₀ : ℕ) (h : TwoFormNumericsStatement α N₀) :
    TwoFormSelbergStatement α N₀ := by
  intro N D₁ hE hN hD hα hDf
  obtain ⟨hN0, hz, hnum⟩ := h N D₁ hE hN hD hα
  set y := (N : ℝ) ^ (α / 16) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set z := ⌊y⌋₊ with hzdef
  rw [twoFormCount_floor N D₁ y hy0]
  have hDz : ∀ p ∈ oddPrimesLE z, ¬ p ∣ D₁ := by
    intro p hp hpd
    have hpr := (mem_filter.1 hp).2.1
    have hpz : p ≤ z := by
      have := mem_range.1 (mem_filter.1 hp).1
      rw [Nat.floor_natCast] at this; omega
    have h1 := hDf p (Nat.mem_primeFactors.2 ⟨hpr, hpd, hD.ne'⟩)
    have h2 : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 hpz
    linarith
  have hb := twoForm_bound N D₁ z (z ^ 4) hN0 hz (by push_cast; rfl) hDz
  exact hb.trans hnum

/-- **T10 reduced to numerics.** -/
theorem twoFormSelbergDeep_of_numerics
    (h : DusartMertensUpperPremise → TwoFormNumericsStatement (1 / 10 ^ 320) (E 7 14000)) :
    TwoFormSelbergDeepPremise :=
  fun hD => twoFormSelberg_of_numerics _ _ (h hD)

end GoldbachBelowTwo.Distribution.WP57.T10
