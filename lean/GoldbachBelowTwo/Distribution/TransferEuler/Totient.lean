import Mathlib

/-!
# `1/φ` on products of distinct primes

`inv_totient_prod`: for a finite set `R` of primes, `1/φ(∏_R p) = ∏_R 1/(p-1)`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler

theorem totient_prod_primes (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) :
    ((Nat.totient (∏ p ∈ R, p) : ℕ) : ℝ) = ∏ p ∈ R, ((p : ℝ) - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hq : q.Prime := hR q (Finset.mem_insert_self q s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hR p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hs p hp)).mpr (fun h => hqs (h ▸ hp))
    rw [Finset.prod_insert hqs, Nat.totient_mul hcop, Nat.totient_prime hq, Finset.prod_insert hqs,
      Nat.cast_mul, ih hs, Nat.cast_sub hq.one_le, Nat.cast_one]

theorem inv_totient_prod (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) :
    1 / ((Nat.totient (∏ p ∈ R, p) : ℕ) : ℝ) = ∏ p ∈ R, 1 / ((p : ℝ) - 1) := by
  rw [totient_prod_primes R hR, Finset.prod_div_distrib, Finset.prod_const_one]

end GoldbachBelowTwo.Distribution.TransferEuler
