import Mathlib

/-!
# WP-7 (T10): elementary Mertens bound `∑_{p ≤ n} log p / p ≤ log n + log 4`

Used for the average logarithm of the random divisor in the two-form Selberg truncation
(`transfer.tex`: "average logarithm at most `2 log(N^{α/16}) + 6`"): with `g(p) ≤ 2/p`,
`∑_{p ≤ z} g(p) log p ≤ 2 log z + 2 log 4 < 2 log z + 6`. No external input.
Proof: Legendre `p^{⌊n/p⌋} ∣ n!`, `n! ≤ n^n` and `θ(n) ≤ n log 4` (Mathlib).
-/

open Real

namespace GoldbachBelowTwo.Distribution.WP57

theorem pow_div_dvd_factorial {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) : p ^ (n / p) ∣ n.factorial := by
  rw [Nat.Prime.pow_dvd_factorial_iff hp (Nat.lt_succ_self (Nat.log p n))]
  have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
    simp only [Finset.mem_Ico, le_refl, true_and]
    have : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
    omega
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

theorem div_sub_one_le_natDiv (n p : ℕ) (hp : 0 < p) : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
  have h := Nat.div_add_mod n p
  have hm := Nat.mod_lt n hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub_one hpR.ne', div_le_iff₀ hpR]
  have : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast h.symm
  have hm' : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hm
  nlinarith

/-- **Elementary Mertens bound (proved).** -/
theorem sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  set F := n.factorial
  -- log n! as a sum over its prime factorization
  have hlogF : Real.log F = ∑ p ∈ F.primeFactors, (F.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    push_cast
    rw [Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)]
    exact Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
  have hsub : Nat.primesLE n ⊆ F.primeFactors := by
    intro p hp
    simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.2, Nat.dvd_factorial hp.2.pos (by omega), hn0⟩
  have hlow : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log F := by
    rw [hlogF]
    calc ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p
        ≤ ∑ p ∈ Nat.primesLE n, (F.factorization p : ℝ) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
          have hpn : p ≤ n := by omega
          have hle : n / p ≤ F.factorization p :=
            (hp.2.pow_dvd_iff_le_factorization hn0).mp (pow_div_dvd_factorial hp.2 hpn)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
            (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          mul_nonneg (by positivity)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  have hF : Real.log F ≤ n * Real.log n := by
    have : (F : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) this
    rwa [Real.log_pow] at this
  have hθ : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p
      ≤ ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have := div_sub_one_le_natDiv n p hp.2.pos
    have e : (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p - 1) * Real.log p + Real.log p := by
      field_simp; ring
    rw [e]
    nlinarith
  have : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left this hnR

end GoldbachBelowTwo.Distribution.WP57
