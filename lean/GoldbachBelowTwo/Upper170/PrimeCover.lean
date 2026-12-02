import Mathlib

/-!
# From a sum over primes `p` to a weighted family of factorizations (generic, proved)

If each `f(N - p)` (`p ∈ S`, primes below `N`) is covered by the weights of the family
elements `a` with `m a = N - p`, then `∑_{p ∈ S} f(N-p) ≤ ∑_a ω_a 1_{N - m a prime}`:
the prime `p = N - m a` is determined by `a`.
-/

open Finset

namespace GoldbachBelowTwo.Upper170

open Classical in
theorem sum_primes_le_family {α : Type*} (N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p < N) (f : ℕ → ℝ) (A : Finset α) (m : α → ℕ) (ω : α → ℝ)
    (hω : ∀ a ∈ A, 0 ≤ ω a)
    (hcov : ∀ p ∈ S, f (N - p) ≤ ∑ a ∈ A.filter (fun a => m a = N - p), ω a) :
    ∑ p ∈ S, f (N - p) ≤ ∑ a ∈ A, ω a * (if (N - m a).Prime then 1 else 0) := by
  calc ∑ p ∈ S, f (N - p) ≤ ∑ p ∈ S, ∑ a ∈ A.filter (fun a => m a = N - p), ω a :=
        Finset.sum_le_sum hcov
    _ = ∑ a ∈ A, ∑ p ∈ S, (if p = N - m a then ω a else 0) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p hp => ?_
        have h2 := (hS p hp).1.two_le
        have h3 := (hS p hp).2
        have hiff : (m a = N - p) ↔ (p = N - m a) := by omega
        simp only [hiff]
    _ ≤ ∑ a ∈ A, ω a * (if (N - m a).Prime then 1 else 0) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.sum_ite_eq']
        by_cases hm : N - m a ∈ S
        · rw [ite_cond_eq_true _ _ (eq_true hm), ite_cond_eq_true _ _ (eq_true (hS _ hm).1), mul_one]
        · rw [ite_cond_eq_false _ _ (eq_false hm)]
          split_ifs
          · rw [mul_one]; exact hω a ha
          · rw [mul_zero]

end GoldbachBelowTwo.Upper170
