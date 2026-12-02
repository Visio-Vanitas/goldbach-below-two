import GoldbachBelowTwo.Distribution.WP57.T10.EulerLocal
import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.C2Tail

/-!
# T10 (Euler product bounded by `C_N`)

For `P = {odd primes < K}` (`K ≥ 4`) and `N ≠ 0`:
`∏_{p∈P}(1 − ρ(p)/p) ≤ (∏_{p∈P}(1 − 1/p))² · C_N / (1 − 1/(K − 2))`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Distribution.TransferEuler.Inputs

theorem euler_prod_le_CN (N K : ℕ) (hN : N ≠ 0) (hK : 4 ≤ K) :
    ∏ p ∈ (range K).filter (fun n => n.Prime ∧ 2 < n),
        (1 - (if p ∣ N then (1 : ℝ) else 2) / p) ≤
      (∏ p ∈ (range K).filter (fun n => n.Prime ∧ 2 < n), (1 - 1 / (p : ℝ))) ^ 2 *
        (CN N / (1 - 1 / ((K : ℝ) - 2))) := by
  set P := (range K).filter (fun n => n.Prime ∧ 2 < n) with hPdef
  have hP2 : ∀ p ∈ P, 2 < p := fun p hp => (mem_filter.1 hp).2.2
  rw [euler_prod_eq N P hP2]
  have hK' : (0 : ℝ) < 1 - 1 / ((K : ℝ) - 2) := by
    have : (4 : ℝ) ≤ K := by exact_mod_cast hK
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hT : ∏ p ∈ P, twinFactor p ≤ C2 / (1 - 1 / ((K : ℝ) - 2)) := by
    rw [le_div_iff₀ hK']
    exact partial_mul_le_C2 K (by omega)
  have hTpos : 0 ≤ ∏ p ∈ P, twinFactor p :=
    prod_nonneg fun p hp => (twinFactor_mem p (hP2 p hp)).1.le
  have hQ : ∏ p ∈ P.filter (· ∣ N), (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      ∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      rw [mem_filter] at hp ⊢
      have := (mem_filter.1 hp.1).2
      exact ⟨Nat.mem_primeFactors.2 ⟨this.1, hp.2, hN⟩, this.2⟩
    · intro p hp
      have : (2 : ℝ) < p := by exact_mod_cast hP2 p (mem_filter.1 hp).1
      apply div_nonneg <;> linarith
    · intro p hp _
      have : (2 : ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2
      rw [le_div_iff₀ (by linarith)]; linarith
  have hQpos : 0 ≤ ∏ p ∈ P.filter (· ∣ N), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) < p := by exact_mod_cast hP2 p (mem_filter.1 hp).1
      apply div_nonneg <;> linarith
  have hC2 := C2_pos
  calc (∏ p ∈ P, (1 - 1 / (p : ℝ))) ^ 2 * (∏ p ∈ P, twinFactor p) *
        ∏ p ∈ P.filter (· ∣ N), (((p : ℝ) - 1) / ((p : ℝ) - 2))
      ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))) ^ 2 * (C2 / (1 - 1 / ((K : ℝ) - 2))) *
        ∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hT (sq_nonneg _)) hQ hQpos
        exact mul_nonneg (sq_nonneg _) (div_nonneg hC2.le hK'.le)
    _ = _ := by unfold CN; ring

end GoldbachBelowTwo.Distribution.WP57.T10
