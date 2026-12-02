import GoldbachBelowTwo.Lower170.Decomp.Swap
import GoldbachBelowTwo.Lower170.LinearSieveHyp

/-!
# Step (2): roughness and a marked divisor ⇔ the cofactor is sifted below `N^{100/1149}`

`siftPrimes N` : primes `q < N`, `q ∤ N`, with `log q / log N < 100/1149`.
For `S ∈ markedFam key N` (`d = ∏ S`) and `p < N` prime with `p ∤ N`:

`rough_and_dvd_iff` : `IsRough N (N-p) ∧ d ∣ N-p ↔ d ∣ N-p ∧ ∀ q ∈ siftPrimes N, q ∤ (N-p)/d`.

The primes `p ∣ N` are kept apart as the explicit term `excSum key N` (at most `ω(N)` primes `p`).

`rowSum_eq_sieveCount` (proved, all `N`):
`rowSum key N = Σ_{S ∈ markedFam key N} sieveCount (markedI N S) 1 (siftPrimes N) + excSum key N`,
with `markedI N S = {(N-p)/d : p < N prime, p ∤ N, d ∣ N-p}`.
-/

namespace GoldbachBelowTwo.Lower170.Decomp

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve

/-- Sifting primes: `q < N` prime, `q ∤ N`, `log q / log N < 100/1149`. -/
noncomputable def siftPrimes (N : ℕ) : Finset ℕ :=
  (range N).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ logRatio N q < ((roughExp : ℚ) : ℝ))

/-- The sifted sequence of the marked set `S`: `(N - p)/∏S` over `p < N` prime, `p ∤ N`,
`∏S ∣ N - p`. -/
def markedI (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((shiftedCoprimePrimes N).filter (fun p => (∏ q ∈ S, q) ∣ N - p)).image
    (fun p => (N - p) / ∏ q ∈ S, q)

open Classical in
/-- Exceptional term: the primes `p ∣ N`. -/
noncomputable def excSum (key : List ℕ) (N : ℕ) : ℝ :=
  ∑ p ∈ (range N).filter (fun p => p.Prime ∧ p ∣ N),
    if IsRough N (N - p) then (rowValueAt key (labels N (N - p)) : ℝ) else 0

theorem mem_markedFam {key : List ℕ} {N : ℕ} {S : Finset ℕ} (hS : S ∈ markedFam key N) :
    (∀ q ∈ S, q < N ∧ q.Prime ∧ ((roughExp : ℚ) : ℝ) ≤ logRatio N q) ∧ S.card = key.length := by
  simp only [markedFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard] at hS
  refine ⟨fun q hq => ?_, hS.1.2⟩
  have := Finset.mem_filter.1 (hS.1.1 hq)
  exact ⟨Finset.mem_range.1 this.1, this.2.1, this.2.2⟩

theorem markedFam_nonempty {key : List ℕ} (hk : MarkedKey key) {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ markedFam key N) : S.Nonempty := by
  rw [← Finset.card_pos, (mem_markedFam hS).2]; exact hk.2.1

theorem empty_not_mem_markedFam {key : List ℕ} (hk : MarkedKey key) (N : ℕ) :
    ∅ ∉ markedFam key N := fun h => by
  simpa using markedFam_nonempty hk h

/-- **Step (2)**. -/
theorem rough_and_dvd_iff {key : List ℕ} (hk : MarkedKey key) {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ markedFam key N) {p : ℕ} (hpN : p < N) (hp : p.Prime) (hpd : ¬ p ∣ N) :
    (IsRough N (N - p) ∧ (∏ q ∈ S, q) ∣ N - p) ↔
      ((∏ q ∈ S, q) ∣ N - p ∧ ∀ q ∈ siftPrimes N, ¬ q ∣ (N - p) / ∏ q ∈ S, q) := by
  obtain ⟨hSq, -⟩ := mem_markedFam hS
  set d := ∏ q ∈ S, q with hd
  have hp2 := hp.two_le
  have hm0 : N - p ≠ 0 := by omega
  constructor
  · rintro ⟨hr, hdv⟩
    refine ⟨hdv, fun q hq hqd => ?_⟩
    obtain ⟨-, hqP, -, hql⟩ := Finset.mem_filter.1 hq
    have hqm : q ∣ N - p := hqd.trans (Nat.div_dvd_of_dvd hdv)
    have := hr.2 q (Nat.mem_primeFactors.2 ⟨hqP, hqm, hm0⟩)
    linarith
  · rintro ⟨hdv, hsift⟩
    refine ⟨⟨?_, fun ℓ hℓ => ?_⟩, hdv⟩
    · obtain ⟨q, hq⟩ := markedFam_nonempty hk hS
      have hq2 := (hSq q hq).2.1.two_le
      have hqd : q ≤ d := Nat.le_of_dvd (Finset.prod_pos fun r hr => (hSq r hr).2.1.pos)
        (Finset.dvd_prod_of_mem _ hq)
      have := Nat.le_of_dvd (by omega) hdv
      omega
    · obtain ⟨hℓP, hℓm, -⟩ := Nat.mem_primeFactors.1 hℓ
      by_cases hℓS : ℓ ∈ S
      · exact (hSq ℓ hℓS).2.2
      by_contra hlt
      push Not at hlt
      have hℓd : ¬ ℓ ∣ d := by
        intro h
        obtain ⟨r, hr, hℓr⟩ := (Prime.dvd_finsetProd_iff hℓP.prime _).1 h
        rw [(Nat.prime_dvd_prime_iff_eq hℓP (hSq r hr).2.1).1 hℓr] at hℓS
        exact hℓS hr
      have hcop : Nat.Coprime ℓ d := (Nat.Prime.coprime_iff_not_dvd hℓP).2 hℓd
      have hdiv : ℓ ∣ (N - p) / d := by
        have he : N - p = d * ((N - p) / d) := (Nat.mul_div_cancel' hdv).symm
        rw [he] at hℓm
        exact hcop.dvd_of_dvd_mul_left hℓm
      have hℓle : ℓ ≤ N - p := Nat.le_of_dvd (by omega) hℓm
      exact hsift ℓ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hℓP,
        not_dvd_of_dvd_sub hpN hp hpd hℓP hℓm, hlt⟩) hdiv

open Classical in
/-- `sieveCount` of `markedI` as a sum over the coprime primes `p`. -/
theorem sieveCount_markedI (N : ℕ) (S : Finset ℕ) (P : Finset ℕ) :
    sieveCount (markedI N S) (fun _ => 1) P
      = ∑ p ∈ shiftedCoprimePrimes N,
          if (∏ q ∈ S, q) ∣ N - p ∧ ∀ q ∈ P, ¬ q ∣ (N - p) / ∏ q ∈ S, q then (1 : ℝ) else 0 := by
  rw [sieveCount_eq_sum_siftInd, markedI, Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun p _ => ?_
    unfold siftInd
    by_cases h1 : (∏ q ∈ S, q) ∣ N - p <;> by_cases h2 : ∀ q ∈ P, ¬ q ∣ (N - p) / ∏ q ∈ S, q <;>
      simp [h1, h2]
  · intro p₁ hp₁ p₂ hp₂ he
    have h1 := Finset.mem_filter.1 hp₁
    have h2 := Finset.mem_filter.1 hp₂
    have hN1 : p₁ < N := Finset.mem_range.1 (Finset.mem_filter.1 h1.1).1
    have hN2 : p₂ < N := Finset.mem_range.1 (Finset.mem_filter.1 h2.1).1
    have := (Nat.div_left_inj h1.2 h2.2).1 he
    omega

open Classical in
/-- Pointwise swap on one `p`. -/
theorem rowTerm_eq {key : List ℕ} (hk : MarkedKey key) {N p : ℕ} (hpN : p < N) (hp : p.Prime) :
    (if IsRough N (N - p) then (rowValueAt key (labels N (N - p)) : ℝ) else 0)
      = ∑ S ∈ markedFam key N,
          if IsRough N (N - p) ∧ (∏ q ∈ S, q) ∣ N - p then (1 : ℝ) else 0 := by
  classical
  have hp2 := hp.two_le
  by_cases hr : IsRough N (N - p)
  · rw [if_pos hr, rowValueAt_eq_card hk (by omega) hr, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hd : (∏ q ∈ S, q) ∣ N - p <;> simp [hr, hd]
  · rw [if_neg hr]
    symm
    exact Finset.sum_eq_zero fun S _ => by simp [hr]

/-- **Decomposition of a marked row** into sifted counts plus the exceptional term. -/
theorem rowSum_eq_sieveCount {key : List ℕ} (hk : MarkedKey key) (N : ℕ) :
    rowSum key N = ∑ S ∈ markedFam key N, sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
      + excSum key N := by
  classical
  unfold rowSum excSum
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun p => p ∣ N), Finset.filter_filter,
    Finset.filter_filter]
  have hcop : (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) = shiftedCoprimePrimes N := rfl
  rw [hcop]
  congr 1
  have hpt : (∑ p ∈ shiftedCoprimePrimes N,
      if IsRough N (N - p) then (rowValueAt key (labels N (N - p)) : ℝ) else 0)
      = ∑ p ∈ shiftedCoprimePrimes N, ∑ S ∈ markedFam key N,
          if IsRough N (N - p) ∧ (∏ q ∈ S, q) ∣ N - p then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.1 hp
    exact rowTerm_eq hk (Finset.mem_range.1 hp'.1) hp'.2.1
  rw [hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [sieveCount_markedI]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpr, hpP, hpd⟩ := Finset.mem_filter.1 hp
  have h := rough_and_dvd_iff hk hS (Finset.mem_range.1 hpr) hpP hpd
  by_cases h1 : (IsRough N (N - p) ∧ (∏ q ∈ S, q) ∣ N - p)
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]

end GoldbachBelowTwo.Lower170.Decomp
