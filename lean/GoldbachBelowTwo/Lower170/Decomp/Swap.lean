import GoldbachBelowTwo.Lower170.RowValuePrimes

/-!
# Step (1): swapping `Σ_p` with `Σ_S` for a marked row

For a marked key (`MarkedKey key`), the marked prime sets at `N` are
`markedFam key N` : the sets `S` of `|key|` distinct primes `q < N` with
`log q / log N ≥ 100/1149` (rough primes) whose multiset of band labels is `key`.

`rowSum_eq_sum_markedFam` (proved):
`rowSum key N = Σ_{S ∈ markedFam key N} #{p < N prime : N - p rough, ∏ S ∣ N - p}`.
-/

namespace GoldbachBelowTwo.Lower170.Decomp

open GoldbachBelowTwo SignedWeight Finset

/-- Rough primes below `N`. -/
noncomputable def roughPrimesBelow (N : ℕ) : Finset ℕ :=
  (range N).filter (fun q => q.Prime ∧ ((roughExp : ℚ) : ℝ) ≤ logRatio N q)

open Classical in
/-- The marked prime sets of the row `key` at `N`. -/
noncomputable def markedFam (key : List ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  ((roughPrimesBelow N).powersetCard key.length).filter
    (fun S => (key : Multiset ℕ) = S.val.map (bandLabel N))

open Classical in
/-- `#{p < N prime : N - p rough, ∏ S ∣ N - p}`. -/
noncomputable def markedCount (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ p ∈ (range N).filter Nat.Prime, if IsRough N (N - p) ∧ (∏ q ∈ S, q) ∣ N - p then 1 else 0

theorem prod_dvd_iff_subset {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {m : ℕ} (hm : m ≠ 0) :
    (∏ q ∈ S, q) ∣ m ↔ S ⊆ m.primeFactors := by
  constructor
  · intro h q hq
    exact Nat.mem_primeFactors.2 ⟨hS q hq, (Finset.dvd_prod_of_mem _ hq).trans h, hm⟩
  · intro h
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun q => q) h).trans (Nat.prod_primeFactors_dvd m)

/-- Pointwise form of the swap: on a rough `m < N`, the row value counts the marked sets
dividing `m`. -/
theorem rowValueAt_eq_card {key : List ℕ} (hk : MarkedKey key) {N m : ℕ} (hmN : m < N)
    (hm : IsRough N m) :
    (rowValueAt key (labels N m) : ℝ)
      = (((markedFam key N).filter (fun S => (∏ q ∈ S, q) ∣ m)).card : ℝ) := by
  classical
  rw [rowValueAt_labels hk]
  have hm0 : m ≠ 0 := by have := hm.1; omega
  set A : Finset ℕ := m.primeFactors.filter (fun p => bandLabel N p < 16) with hA
  have hAval : m.primeFactors.val.filter (fun p => bandLabel N p < 16) = A.val := rfl
  rw [hAval, ← Finset.map_val_val_powersetCard, Multiset.filter_map, Multiset.card_map]
  have hcard : Multiset.card (Multiset.filter
      ((fun S => (key : Multiset ℕ) = Multiset.map (bandLabel N) S) ∘ Finset.val)
      (A.powersetCard key.length).val)
      = ((A.powersetCard key.length).filter
          (fun S => (key : Multiset ℕ) = S.val.map (bandLabel N))).card := rfl
  push_cast
  rw [hcard]
  congr 1
  apply Finset.card_bij (fun S _ => S)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨hSA, hSc⟩, hSk⟩ := hS
    have hSpf : S ⊆ m.primeFactors := hSA.trans (Finset.filter_subset _ _)
    simp only [markedFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨fun q hq => ?_, hSc⟩, hSk⟩, ?_⟩
    · have hq' := hSpf hq
      have hqm : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq')
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        Nat.prime_of_mem_primeFactors hq', hm.2 q hq'⟩
    · exact (prod_dvd_iff_subset (fun q hq => Nat.prime_of_mem_primeFactors (hSpf hq)) hm0).2 hSpf
  · intro _ _ _ _ h; exact h
  · intro S hS
    simp only [markedFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨⟨hSr, hSc⟩, hSk⟩, hdvd⟩ := hS
    have hSP : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.1 (hSr hq)).2.1
    have hSpf := (prod_dvd_iff_subset hSP hm0).1 hdvd
    refine ⟨S, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun q hq => Finset.mem_filter.2 ⟨hSpf hq, ?_⟩, hSc⟩, hSk⟩
    have hmem : bandLabel N q ∈ (key : Multiset ℕ) := by
      rw [hSk]; exact Multiset.mem_map_of_mem _ hq
    exact hk.2.2.2 _ (by simpa using hmem)

/-- **Step (1)**: `rowSum key N = Σ_{S ∈ markedFam key N} markedCount N S`. -/
theorem rowSum_eq_sum_markedFam {key : List ℕ} (hk : MarkedKey key) (N : ℕ) :
    rowSum key N = ∑ S ∈ markedFam key N, markedCount N S := by
  classical
  unfold rowSum markedCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpN : p < N := Finset.mem_range.1 (Finset.mem_filter.1 hp).1
  have hp2 := (Finset.mem_filter.1 hp).2.two_le
  by_cases hr : IsRough N (N - p)
  · rw [if_pos hr, rowValueAt_eq_card hk (by omega) hr, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hd : (∏ q ∈ S, q) ∣ N - p <;> simp [hr, hd]
  · rw [if_neg hr]
    symm
    exact Finset.sum_eq_zero fun S _ => by simp [hr]

end GoldbachBelowTwo.Lower170.Decomp
