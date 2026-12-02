import GoldbachBelowTwo.Lower170.Decomp.Sifted

/-!
# Step (4): the Buchstab encoding of the Table-1 rows (second Buchstab step)

For a marked set `S` with cofactor sequence `markedI N S` (sifted by `siftPrimes N`), lowering the
cutoff to `w` (paper signed-weights.tex: `S_3(v) = S_3(u) - Σ_{N^u ≤ ℓ < N^v} S_4(log_N ℓ)`):

* `markedI_buchstab` (proved, from `Sieve.buchstab_identity`):
  `S(markedI N S, P) = S(markedI N S, P_{<w}) - Σ_{ℓ ∈ P, ℓ ≥ w} S((markedI N S)_ℓ, P_{<ℓ})`;
* `sieveCount_filter_dvd_eq` (proved): the `ℓ`-th term is the count of the marked set
  `insert ℓ S` (the fourth mark), sifted by `P_{<ℓ}`:
  `S((markedI N S)_ℓ, P_{<ℓ}) = S(markedI N (insert ℓ S), P_{<ℓ})` for `ℓ ∉ S`.
-/

namespace GoldbachBelowTwo.Lower170.Decomp

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170

/-- **Second Buchstab step** on a marked set. -/
theorem markedI_buchstab (N : ℕ) (S : Finset ℕ) (w : ℝ) :
    sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
      = sieveCount (markedI N S) (fun _ => 1) ((siftPrimes N).filter (fun q : ℕ => (q : ℝ) < w))
        - ∑ ℓ ∈ (siftPrimes N).filter (fun q : ℕ => w ≤ (q : ℝ)),
            sieveCount ((markedI N S).filter (fun n => ℓ ∣ n)) (fun _ => 1)
              ((siftPrimes N).filter (fun q => q < ℓ)) := by
  have hsd : siftPrimes N \ (siftPrimes N).filter (fun q : ℕ => (q : ℝ) < w)
      = (siftPrimes N).filter (fun q : ℕ => w ≤ (q : ℝ)) := by
    ext q; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
  have h := buchstab_identity (markedI N S) (fun _ => 1)
    ((siftPrimes N).filter (fun q : ℕ => (q : ℝ) < w)) (siftPrimes N) (Finset.filter_subset _ _)
    (by
      intro p hp q hq
      rw [hsd] at hp
      have h1 := (Finset.mem_filter.1 hp).2
      have h2 := (Finset.mem_filter.1 hq).2
      exact_mod_cast lt_of_lt_of_le h2 h1)
  rw [hsd] at h
  exact h

open Classical in
theorem sieveCount_markedI_filter (N : ℕ) (S : Finset ℕ) (ℓ : ℕ) (P : Finset ℕ) :
    sieveCount ((markedI N S).filter (fun n => ℓ ∣ n)) (fun _ => 1) P
      = ∑ p ∈ shiftedCoprimePrimes N,
          if (∏ q ∈ S, q) ∣ N - p ∧ ℓ ∣ (N - p) / ∏ q ∈ S, q then
            siftInd P ((N - p) / ∏ q ∈ S, q) else 0 := by
  rw [sieveCount_eq_sum_siftInd, Finset.sum_filter, markedI, Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : (∏ q ∈ S, q) ∣ N - p <;> by_cases h2 : ℓ ∣ (N - p) / ∏ q ∈ S, q <;>
      simp [h1, h2]
  · intro p₁ hp₁ p₂ hp₂ he
    have h1 := Finset.mem_filter.1 hp₁
    have h2 := Finset.mem_filter.1 hp₂
    have hN1 : p₁ < N := Finset.mem_range.1 (Finset.mem_filter.1 h1.1).1
    have hN2 : p₂ < N := Finset.mem_range.1 (Finset.mem_filter.1 h2.1).1
    have := (Nat.div_left_inj h1.2 h2.2).1 he
    omega

open Classical in
theorem sieveCount_markedI_eq (N : ℕ) (S : Finset ℕ) (P : Finset ℕ) :
    sieveCount (markedI N S) (fun _ => 1) P
      = ∑ p ∈ shiftedCoprimePrimes N,
          if (∏ q ∈ S, q) ∣ N - p then siftInd P ((N - p) / ∏ q ∈ S, q) else 0 := by
  rw [sieveCount_eq_sum_siftInd, markedI, Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : (∏ q ∈ S, q) ∣ N - p <;> simp [h1]
  · intro p₁ hp₁ p₂ hp₂ he
    have h1 := Finset.mem_filter.1 hp₁
    have h2 := Finset.mem_filter.1 hp₂
    have hN1 : p₁ < N := Finset.mem_range.1 (Finset.mem_filter.1 h1.1).1
    have hN2 : p₂ < N := Finset.mem_range.1 (Finset.mem_filter.1 h2.1).1
    have := (Nat.div_left_inj h1.2 h2.2).1 he
    omega

open Classical in
theorem siftInd_prime_mul {P : Finset ℕ} {ℓ : ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ ℓ) (hℓ : ℓ.Prime)
    (k : ℕ) : siftInd P (ℓ * k) = siftInd P k := by
  unfold siftInd
  have : (∀ q ∈ P, ¬ q ∣ ℓ * k) ↔ (∀ q ∈ P, ¬ q ∣ k) := by
    refine forall₂_congr fun q hq => not_congr ?_
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul (hP q hq).1).1 h with h' | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq (hP q hq).1 hℓ).1 h') (hP q hq).2
      · exact h'
    · intro h; exact Dvd.dvd.mul_left h ℓ
  by_cases h : ∀ q ∈ P, ¬ q ∣ k
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]

/-- **The fourth mark**: the `ℓ`-th Buchstab term is the count of the marked set `insert ℓ S`. -/
theorem sieveCount_filter_dvd_eq (N : ℕ) {S : Finset ℕ} {ℓ : ℕ} (hℓS : ℓ ∉ S) (hℓ : ℓ.Prime)
    {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ ℓ) :
    sieveCount ((markedI N S).filter (fun n => ℓ ∣ n)) (fun _ => 1) P
      = sieveCount (markedI N (insert ℓ S)) (fun _ => 1) P := by
  classical
  rw [sieveCount_markedI_filter, sieveCount_markedI_eq, Finset.prod_insert hℓS]
  refine Finset.sum_congr rfl fun p _ => ?_
  set d := ∏ q ∈ S, q
  have hiff : (d ∣ N - p ∧ ℓ ∣ (N - p) / d) ↔ ℓ * d ∣ N - p := by
    constructor
    · rintro ⟨h1, h2⟩
      rw [mul_comm]; exact Nat.mul_dvd_of_dvd_div h1 h2
    · intro h
      have h1 : d ∣ N - p := (Dvd.intro_left ℓ rfl).trans h
      refine ⟨h1, Nat.dvd_div_of_mul_dvd ?_⟩
      rwa [mul_comm]
  by_cases h : ℓ * d ∣ N - p
  · rw [if_pos (hiff.2 h), if_pos h]
    obtain ⟨k, hk⟩ := h
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [hd, mul_zero]
    have hℓ0 := hℓ.pos
    have e1 : (N - p) / d = ℓ * k := by
      rw [hk, show ℓ * d * k = d * (ℓ * k) by ring, Nat.mul_div_cancel_left _ hd]
    have e2 : (N - p) / (ℓ * d) = k := by
      rw [hk, Nat.mul_div_cancel_left _ (Nat.mul_pos hℓ0 hd)]
    rw [e1, e2, siftInd_prime_mul hP hℓ]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

end GoldbachBelowTwo.Lower170.Decomp
