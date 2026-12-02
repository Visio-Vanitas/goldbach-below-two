import Mathlib

/-!
# T10 (remainder `|R_d| ≤ ρ(d)` for interval counts)

For a modulus `d ≥ 1` and a set `S` of residues mod `d`, the number of `x < b` with
`x mod d ∈ S` differs from `b |S| / d` by at most `|S|`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

/-- One residue class: `|#{x < b : x ≡ v} − b/d| ≤ 1`. -/
theorem count_residue_err (b d v : ℕ) (hd : 0 < d) :
    |((range b).filter (fun x => x % d = v % d)).card - (b : ℝ) / d| ≤ 1 := by
  have h := Nat.count_modEq_card b hd v
  rw [Nat.count_eq_card_filter_range] at h
  have hfe : (range b).filter (fun x => x % d = v % d) = (range b).filter (· ≡ v [MOD d]) := by
    rfl
  rw [hfe, h]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / d := Nat.cast_div_le
  have h2 : (b : ℝ) / d < ((b / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have := Nat.lt_div_mul_add (a := b) hd
    have : (b : ℝ) < ((b / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
    linarith
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- Residue set `S ⊆ [0, d)`: `|#{x < b : x mod d ∈ S} − b|S|/d| ≤ |S|`. -/
theorem count_residueSet_err (b d : ℕ) (hd : 0 < d) (S : Finset ℕ) (hS : ∀ v ∈ S, v < d) :
    |((range b).filter (fun x => x % d ∈ S)).card - (b : ℝ) * S.card / d| ≤ S.card := by
  have hsplit : ((range b).filter (fun x => x % d ∈ S)).card =
      ∑ v ∈ S, ((range b).filter (fun x => x % d = v % d)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x % d) (t := S)]
    · refine sum_congr rfl fun v hv => ?_
      congr 1
      ext x
      simp only [mem_filter, Nat.mod_eq_of_lt (hS v hv)]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hv⟩, h3⟩
    · intro x hx; exact (mem_filter.1 hx).2
  rw [hsplit]
  push_cast
  have : (b : ℝ) * S.card / d = ∑ _v ∈ S, (b : ℝ) / d := by
    rw [sum_const, nsmul_eq_mul]; ring
  rw [this, ← sum_sub_distrib]
  calc |∑ v ∈ S, (((range b).filter (fun x => x % d = v % d)).card - (b : ℝ) / d)|
      ≤ ∑ v ∈ S, |(((range b).filter (fun x => x % d = v % d)).card - (b : ℝ) / d)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ S, (1 : ℝ) := sum_le_sum fun v _ => count_residue_err b d v hd
    _ = S.card := by simp

end GoldbachBelowTwo.Distribution.WP57.T10
