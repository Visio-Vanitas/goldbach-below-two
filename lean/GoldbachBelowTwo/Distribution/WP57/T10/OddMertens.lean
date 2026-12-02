import GoldbachBelowTwo.Distribution.WP57.T10.SelbergApply

/-!
# T10 (odd-prime Mertens product: `∏_{2<p≤z}(1 − 1/p) = 2 ∏_{p≤z}(1 − 1/p)`)

Connects the Euler product of `TwoFormBound.lean` to `DusartMertensUpperPremise`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

theorem oddPrimes_prod_eq (z : ℕ) (hz : 2 ≤ z) :
    ∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ)) =
      2 * ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  have hset : (range (z + 1)).filter Nat.Prime = insert 2 (oddPrimesLE (z : ℝ)) := by
    ext p
    simp only [oddPrimesLE, Nat.floor_natCast, mem_filter, mem_range, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2.two_le.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (rfl | ⟨h1, h2, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨h1, h2⟩
  have h2 : 2 ∉ oddPrimesLE (z : ℝ) := by
    simp [oddPrimesLE]
  rw [hset, prod_insert h2]
  push_cast
  ring

end GoldbachBelowTwo.Distribution.WP57.T10
