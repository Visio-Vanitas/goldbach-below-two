import GoldbachBelowTwo.Distribution.TransferEuler.Reduction

/-!
# Exact Euler-product identity for `V(z)`

With `S = {p < z prime, p > 2}` and `2 ∣ BN`, `BN ≠ 0`:

`V(z) · C₂ · ∏_{ℓ ∣ BN, ℓ > 2, ℓ ≥ z} (ℓ-1)/(ℓ-2)
   = C_{BN} · ∏_{p ∈ S} (1 - 1/p) · ∏_{p ∈ S} twinFactor p`,

where `V(z) = sieveV gT (siftP B N z) = ∏_{p<z, p∤BN} (1 - 1/(p-1))`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Sieve

/-- Odd primes below `z`. -/
noncomputable def oddPrimesBelow (z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ 2 < p)

theorem one_sub_gT_eq {p : ℕ} (hp : 2 < p) :
    1 - gT p = twinFactor p * (1 - 1 / (p : ℝ)) := by
  unfold gT twinFactor
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem one_sub_gT_mul_ratio {p : ℕ} (hp : 2 < p) :
    (1 - gT p) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
  unfold gT
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

theorem siftP_eq_filter {B N : ℕ} (h2 : 2 ∣ B * N) (z : ℝ) :
    siftP B N z = (oddPrimesBelow z).filter (fun p => ¬ p ∣ B * N) := by
  ext p
  unfold siftP oddPrimesBelow
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, hp, hd⟩
    refine ⟨⟨h1, hp, ?_⟩, hd⟩
    rcases lt_or_eq_of_le hp.two_le with h | h
    · exact h
    · exact absurd (h ▸ h2) hd
  · rintro ⟨⟨h1, hp, _⟩, hd⟩
    exact ⟨h1, hp, hd⟩

theorem primeFactors_low_eq {B N : ℕ} (h0 : B * N ≠ 0) (z : ℝ) :
    ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)).filter (fun ℓ : ℕ => (ℓ : ℝ) < z) =
      (oddPrimesBelow z).filter (fun p => p ∣ B * N) := by
  ext p
  unfold oddPrimesBelow
  simp only [mem_filter, mem_range, Nat.mem_primeFactors, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨⟨hp, hd, _⟩, h2⟩, hz⟩
    exact ⟨⟨hz, hp, h2⟩, hd⟩
  · rintro ⟨⟨hz, hp, h2⟩, hd⟩
    exact ⟨⟨⟨hp, hd, h0⟩, h2⟩, hz⟩

/-- **Exact product identity.** -/
theorem sieveV_product_identity {B N : ℕ} (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0) (z : ℝ) :
    sieveV gT (siftP B N z) * C2 *
        ∏ ℓ ∈ ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)).filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z),
          (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) =
      CN (B * N) * (∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ))) *
        ∏ p ∈ oddPrimesBelow z, twinFactor p := by
  set S := oddPrimesBelow z with hS
  have hSodd : ∀ p ∈ S, 2 < p := fun p hp => (mem_filter.mp hp).2.2
  set Hi := ∏ ℓ ∈ ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)).filter
    (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) with hHi
  set Lo := ∏ ℓ ∈ S.filter (fun p => p ∣ B * N), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) with hLo
  have hCN : CN (B * N) = C2 * Lo * Hi := by
    unfold CN
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)) (fun ℓ : ℕ => (ℓ : ℝ) < z),
      primeFactors_low_eq h0 z]
    ring
  set Sn := ∏ p ∈ S.filter (fun p => ¬ p ∣ B * N), (1 - gT p) with hSn
  set Sd := ∏ p ∈ S.filter (fun p => p ∣ B * N), (1 - gT p) with hSd
  have hV : sieveV gT (siftP B N z) = Sn := by
    unfold sieveV; rw [siftP_eq_filter h2]
  have e1 : Sn * Sd = (∏ p ∈ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ S, twinFactor p := by
    rw [hSn, hSd, mul_comm, Finset.prod_filter_mul_prod_filter_not, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [one_sub_gT_eq (hSodd p hp)]; ring
  have e2 : Sd * Lo = 1 := by
    rw [hSd, hLo, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp =>
      one_sub_gT_mul_ratio (hSodd p (Finset.filter_subset _ _ hp))
  rw [hV, hCN]
  linear_combination (C2 * Hi * Lo) * e1 + (-(C2 * Hi * Sn)) * e2

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
