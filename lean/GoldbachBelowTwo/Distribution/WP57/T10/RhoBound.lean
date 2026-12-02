import GoldbachBelowTwo.Distribution.WP57.T10.RhoMult

/-!
# T10 (`ρ(d) ≤ 2^{ω(d)}` on products of distinct primes not dividing `D₁`)
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

theorem rhoTwoForm_congr (N D : ℕ) {d d' : ℕ} [NeZero d] [NeZero d'] (h : d = d') :
    rhoTwoForm N D d = rhoTwoForm N D d' := by
  subst h; rfl

theorem prod_primes_ne_zero (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p) ≠ 0 :=
  prod_ne_zero_iff.2 fun p hp => (hs p hp).ne_zero

/-- `ρ(∏_{p∈s} p) ≤ 2^{|s|}` for a set `s` of primes not dividing `D`. -/
theorem rhoTwoForm_prod_le (N D : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ D) :
    haveI : NeZero (∏ p ∈ s, p) := ⟨prod_primes_ne_zero s fun p hp => (hs p hp).1⟩
    rhoTwoForm N D (∏ p ∈ s, p) ≤ 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    haveI : NeZero (∏ p ∈ (∅ : Finset ℕ), p) := ⟨by simp⟩
    have : rhoTwoForm N D (∏ p ∈ (∅ : Finset ℕ), p) = rhoTwoForm N D 1 :=
      rhoTwoForm_congr N D (by simp)
    show rhoTwoForm N D (∏ p ∈ (∅ : Finset ℕ), p) ≤ 2 ^ (∅ : Finset ℕ).card
    rw [this, rhoTwoForm_one]; simp
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ D := fun p hp => hs p (mem_insert_of_mem hp)
    have hA := hs a (mem_insert_self a s)
    haveI : NeZero a := ⟨hA.1.ne_zero⟩
    haveI : NeZero (∏ p ∈ s, p) := ⟨prod_primes_ne_zero s fun p hp => (hs' p hp).1⟩
    haveI : NeZero (a * ∏ p ∈ s, p) :=
      ⟨Nat.mul_ne_zero hA.1.ne_zero (prod_primes_ne_zero s fun p hp => (hs' p hp).1)⟩
    haveI : NeZero (∏ p ∈ insert a s, p) :=
      ⟨prod_primes_ne_zero _ fun p hp => (hs p hp).1⟩
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hA.1 (hs' q hq).1).2 (fun h => ha (h ▸ hq))
    have h1 : rhoTwoForm N D (∏ p ∈ insert a s, p) = rhoTwoForm N D (a * ∏ p ∈ s, p) :=
      rhoTwoForm_congr N D (prod_insert ha)
    show rhoTwoForm N D (∏ p ∈ insert a s, p) ≤ 2 ^ (insert a s).card
    rw [h1, rhoTwoForm_mul N D a _ hcop, card_insert_of_notMem ha, pow_succ, mul_comm (2 ^ _)]
    exact Nat.mul_le_mul (rhoTwoForm_prime_le_two N D a hA.1 hA.2) (ih hs')

/-- Squarefree form: for squarefree `d` with no prime factor dividing `D`,
`ρ(d) ≤ 2^{ω(d)}`. -/
theorem rhoTwoForm_squarefree_le (N D d : ℕ) [NeZero d] (hd : Squarefree d)
    (hD : ∀ p ∈ d.primeFactors, ¬ p ∣ D) :
    rhoTwoForm N D d ≤ 2 ^ d.primeFactors.card := by
  have hs : ∀ p ∈ d.primeFactors, p.Prime ∧ ¬ p ∣ D :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hD p hp⟩
  haveI : NeZero (∏ p ∈ d.primeFactors, p) :=
    ⟨prod_primes_ne_zero _ fun p hp => (hs p hp).1⟩
  have := rhoTwoForm_prod_le N D d.primeFactors hs
  rwa [rhoTwoForm_congr N D (Nat.prod_primeFactors_of_squarefree hd)] at this

end GoldbachBelowTwo.Distribution.WP57.T10
