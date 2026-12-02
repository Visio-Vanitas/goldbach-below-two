import GoldbachBelowTwo.Core.Defs

/-!
# `B_b(N)` as a count over excluded prime pairs (proved)

`B_b(N) ≤ #{(r,q) : r ≤ q primes, q^b < r, rq < N, N - rq prime}`: every counted `p` is
`N - rq` for such a pair.
-/

open Finset

namespace GoldbachBelowTwo.Upper170

open Classical in
/-- Ordered excluded prime pairs `r ≤ q`, `q^b < r`, `rq < N`. -/
noncomputable def excludedPairs (b : ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter
    (fun x => x.1.Prime ∧ x.2.Prime ∧ x.1 ≤ x.2 ∧ x.1 * x.2 < N ∧ (x.2 : ℝ) ^ b < x.1)

open Classical in
theorem B_le_pairs (b : ℝ) (N : ℕ) :
    (B b N : ℝ) ≤ ∑ x ∈ excludedPairs b N, (if (N - x.1 * x.2).Prime then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  have hsub : (Finset.range N).filter (fun p => p.Prime ∧ Excluded b (N - p)) ⊆
      ((excludedPairs b N).filter (fun x => (N - x.1 * x.2).Prime)).image
        (fun x => N - x.1 * x.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpN, hpp, r, q, hr, hq, hrq, hm, hb⟩ := hp
    have h2 := hpp.two_le
    have hq1 := hq.one_le
    have hr1 := hr.one_le
    have hrle : r ≤ r * q := Nat.le_mul_of_pos_right r (by omega)
    have hqle : q ≤ r * q := Nat.le_mul_of_pos_left q (by omega)
    refine Finset.mem_image.2 ⟨(r, q), ?_, by simp only; omega⟩
    simp only [excludedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨⟨by omega, by omega⟩, hr, hq, hrq, by omega, hb⟩, ?_⟩
    have : N - r * q = p := by omega
    rw [this]; exact hpp
  unfold B
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

end GoldbachBelowTwo.Upper170
