import GoldbachBelowTwo.Sieve.AbstractSieve
import GoldbachBelowTwo.Distribution.WP57.TruncationStatements

/-!
# T10 (bridge: the two-form count as an abstract sieve count)

Sequence `I = f(M)`, `a n = #{m ∈ M : f m = n}` for `M = [1, N/D₁]`, `f m = m(N − D₁m)`.
Then `sieveMass = |M|`, `sieveDivMass d = #{m ∈ M : d ∣ f m}`, and `twoFormCount` is the sieve
count over the odd primes `≤ z`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Sieve

/-- Fibre-sum identity. -/
theorem sum_image_fiber_card (M : Finset ℕ) (f : ℕ → ℕ) (q : ℕ → Prop) [DecidablePred q] :
    ∑ n ∈ (M.image f).filter q, ((M.filter (fun m => f m = n)).card : ℝ) =
      ((M.filter (fun m => q (f m))).card : ℝ) := by
  rw [card_eq_sum_card_image f (M.filter (fun m => q (f m)))]
  push_cast
  have himg : (M.filter (fun m => q (f m))).image f = (M.image f).filter q := by
    ext n; simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨m, ⟨hm, hq⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, hq⟩
    · rintro ⟨⟨m, hm, rfl⟩, hq⟩; exact ⟨m, ⟨hm, hq⟩, rfl⟩
  rw [himg]
  refine sum_congr rfl fun n hn => ?_
  have hq := (mem_filter.1 hn).2
  congr 2
  ext m; simp only [mem_filter]
  constructor
  · rintro ⟨hm, rfl⟩; exact ⟨⟨hm, hq⟩, rfl⟩
  · rintro ⟨⟨hm, _⟩, rfl⟩; exact ⟨hm, rfl⟩

/-- The two-form sequence. -/
def twoFormF (N D₁ : ℕ) (m : ℕ) : ℕ := m * (N - D₁ * m)

def twoFormM (N D₁ : ℕ) : Finset ℕ := Finset.Icc 1 (N / D₁)

def twoFormI (N D₁ : ℕ) : Finset ℕ := (twoFormM N D₁).image (twoFormF N D₁)

noncomputable def twoFormA (N D₁ : ℕ) (n : ℕ) : ℝ :=
  ((twoFormM N D₁).filter (fun m => twoFormF N D₁ m = n)).card

theorem twoForm_sieveMass (N D₁ : ℕ) :
    sieveMass (twoFormI N D₁) (twoFormA N D₁) = ((N / D₁ : ℕ) : ℝ) := by
  unfold sieveMass twoFormI twoFormA
  have := sum_image_fiber_card (twoFormM N D₁) (twoFormF N D₁) (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial)] at this
  rw [this]
  simp [twoFormM]

theorem twoForm_sieveDivMass (N D₁ d : ℕ) :
    sieveDivMass (twoFormI N D₁) (twoFormA N D₁) d =
      (((twoFormM N D₁).filter (fun m => d ∣ twoFormF N D₁ m)).card : ℝ) := by
  unfold sieveDivMass twoFormI twoFormA
  exact sum_image_fiber_card _ _ (fun n => d ∣ n)

open Classical in
theorem twoForm_sieveCount (N D₁ : ℕ) (z : ℝ) :
    (twoFormCount N D₁ z : ℝ) =
      sieveCount (twoFormI N D₁) (twoFormA N D₁)
        ((Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p)) := by
  unfold sieveCount twoFormI twoFormA
  rw [sum_image_fiber_card]
  unfold twoFormCount twoFormM twoFormF
  congr 2
  apply filter_congr
  intro m _
  constructor
  · intro h p hp
    obtain ⟨hpr, hp2⟩ := (mem_filter.1 hp).2
    have hpz : p ≤ ⌊z⌋₊ := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hp).1)
    by_cases hz : 0 ≤ z
    · exact h p hpr hp2 ((Nat.le_floor_iff hz).1 hpz)
    · have : ⌊z⌋₊ = 0 := Nat.floor_of_nonpos (not_le.1 hz).le
      omega
  · intro h p hpr hp2 hpz
    apply h p
    simp only [mem_filter, mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor hpz), hpr, hp2⟩

end GoldbachBelowTwo.Distribution.WP57.T10
