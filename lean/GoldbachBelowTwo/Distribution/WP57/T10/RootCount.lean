import Mathlib

/-!
# T10 (CRT root count, prime level)

For a prime `p` with `p ∤ D₁`, the residues `m mod p` with `m (N − D₁ m) ≡ 0` are exactly
`0` and `N / D₁`; hence `ρ(p) = 1` if `p ∣ N` and `ρ(p) = 2` otherwise.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

/-- The roots of `m (N − D m)` in `ZMod p` (`D` a unit) are `{0, N D⁻¹}`. -/
theorem twoForm_roots_eq (p : ℕ) [Fact p.Prime] (N D : ZMod p) (hD : D ≠ 0) :
    (univ.filter (fun m : ZMod p => m * (N - D * m) = 0)) = {0, N * D⁻¹} := by
  ext m
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero,
    sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [h, mul_comm D m, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [h, mul_comm N, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]

/-- `ρ(p)`: the number of roots is `1` if `p ∣ N` and `2` otherwise (for `p ∤ D`). -/
theorem twoForm_root_card (p : ℕ) [Fact p.Prime] (N D : ZMod p) (hD : D ≠ 0) :
    (univ.filter (fun m : ZMod p => m * (N - D * m) = 0)).card = if N = 0 then 1 else 2 := by
  rw [twoForm_roots_eq p N D hD]
  split_ifs with hN
  · simp [hN]
  · have : (0 : ZMod p) ≠ N * D⁻¹ := by
      intro h
      exact hN (by
        have := congrArg (· * D) h
        simpa [mul_assoc, inv_mul_cancel₀ hD] using this.symm)
    rw [card_insert_of_notMem (by simpa using this), card_singleton]

/-- `ρ(p) ∈ {1, 2}`, and `ρ(p) ≤ 2`. -/
theorem twoForm_root_card_le_two (p : ℕ) [Fact p.Prime] (N D : ZMod p) (hD : D ≠ 0) :
    1 ≤ (univ.filter (fun m : ZMod p => m * (N - D * m) = 0)).card ∧
      (univ.filter (fun m : ZMod p => m * (N - D * m) = 0)).card ≤ 2 := by
  rw [twoForm_root_card p N D hD]; split_ifs <;> simp

/-- Natural-number form: for `p ∤ D₁` prime and `D₁ m ≤ N`, `p ∣ m (N − D₁ m)` iff the
residue of `m` is a root in `ZMod p`. -/
theorem dvd_twoForm_iff (p N D₁ m : ℕ) (hm : D₁ * m ≤ N) :
    p ∣ m * (N - D₁ * m) ↔
      ((m : ZMod p) * ((N : ZMod p) - (D₁ : ZMod p) * (m : ZMod p)) = 0) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub hm]
  rfl

end GoldbachBelowTwo.Distribution.WP57.T10
