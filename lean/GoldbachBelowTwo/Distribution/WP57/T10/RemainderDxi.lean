import GoldbachBelowTwo.Distribution.WP57.T10.RemainderSum
import GoldbachBelowTwo.Sieve.SelbergDiagonalization.Weights

/-!
# T10 (remainder sum over `D_xi P X`)

`∑_{L ∈ D_xi P X} c^{ω(L)} ≤ X ∏_{p∈P}(1 + c/p)` for a set `P` of primes, `c ≥ 0`.
(With `c = 6` and `3^{ω(L)} ρ(L) ≤ 6^{ω(L)}` from `RhoBound.lean` this is the Selberg remainder
bound of T10.)
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Sieve

theorem sum_D_xi_pow_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ L ∈ D_xi P X, c ^ L.primeFactors.card ≤ (X : ℝ) * ∏ p ∈ P, (1 + c / p) := by
  unfold D_xi
  rw [filter_image]
  refine (sum_image_le_of_nonneg (fun _ _ => pow_nonneg hc _)).trans ?_
  have hsub : ∀ S ∈ P.powerset, (∏ p ∈ S, p).primeFactors = S := fun S hS =>
    Nat.primeFactors_prod fun p hp => hP p (mem_powerset.1 hS hp)
  have : ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ≤ X),
        c ^ (∏ p ∈ S, p).primeFactors.card =
      ∑ S ∈ P.powerset.filter (fun S : Finset ℕ => (∏ p ∈ S, (p : ℝ)) ≤ X), c ^ S.card := by
    have hf : P.powerset.filter (fun S => (∏ p ∈ S, p) ≤ X) =
        P.powerset.filter (fun S : Finset ℕ => (∏ p ∈ S, (p : ℝ)) ≤ X) := by
      apply filter_congr
      intro S _
      rw [← Nat.cast_prod, Nat.cast_le]
    rw [hf]
    exact sum_congr rfl fun S hS => by rw [hsub S (mem_filter.1 hS).1]
  rw [this]
  exact sum_powerset_pow_le P (fun p hp => (hP p hp).pos) c X hc (Nat.cast_nonneg _)

end GoldbachBelowTwo.Distribution.WP57.T10
