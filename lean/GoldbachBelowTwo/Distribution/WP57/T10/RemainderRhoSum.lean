import GoldbachBelowTwo.Distribution.WP57.T10.RemainderDxi
import GoldbachBelowTwo.Distribution.WP57.T10.RhoBound

/-!
# T10 (weighted remainder sum `∑_{L ∈ D_xi P X} 3^{ω(L)} ρ(L) ≤ X ∏(1 + 6/p)`)
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Sieve

/-- `ρ` as a total function (`0` at `d = 0`). -/
noncomputable def rhoTot (N D d : ℕ) : ℕ :=
  if h : d = 0 then 0 else haveI : NeZero d := ⟨h⟩; rhoTwoForm N D d

theorem mem_D_xi_squarefree (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X L : ℕ)
    (hL : L ∈ D_xi P X) :
    ∃ S ⊆ P, L = ∏ p ∈ S, p := by
  unfold D_xi at hL
  obtain ⟨hL, _⟩ := mem_filter.1 hL
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hL
  exact ⟨S, mem_powerset.1 hS, rfl⟩

theorem rhoTot_le_on_D_xi (N D : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ D)
    (X L : ℕ) (hL : L ∈ D_xi P X) :
    (rhoTot N D L : ℝ) ≤ 2 ^ L.primeFactors.card := by
  obtain ⟨S, hSP, rfl⟩ := mem_D_xi_squarefree P (fun p hp => (hP p hp).1) X _ hL
  have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ D := fun p hp => hP p (hSP hp)
  have hne := prod_primes_ne_zero S fun p hp => (hS p hp).1
  unfold rhoTot
  rw [dif_neg hne, Nat.primeFactors_prod fun p hp => (hS p hp).1]
  exact_mod_cast rhoTwoForm_prod_le N D S hS

/-- **Remainder sum for T10.** -/
theorem remainder_rho_sum_le (N D : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ D)
    (X : ℕ) :
    ∑ L ∈ D_xi P X, (3 : ℝ) ^ L.primeFactors.card * (rhoTot N D L : ℝ) ≤
      (X : ℝ) * ∏ p ∈ P, (1 + 6 / (p : ℝ)) := by
  refine le_trans ?_ (sum_D_xi_pow_le P (fun p hp => (hP p hp).1) X 6 (by norm_num))
  apply sum_le_sum
  intro L hL
  rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_left (rhoTot_le_on_D_xi N D P hP X L hL) (by positivity)

end GoldbachBelowTwo.Distribution.WP57.T10
