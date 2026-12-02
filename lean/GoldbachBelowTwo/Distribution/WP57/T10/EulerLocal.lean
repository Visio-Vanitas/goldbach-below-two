import GoldbachBelowTwo.Core.SingularSeries

/-!
# T10 (Euler-product vs `C_N`: local identities)

For `p > 2`: `1 − 2/p = (1 − 1/p)² · twinFactor p`, and
`1 − 1/p = (1 − 1/p)² · twinFactor p · (p−1)/(p−2)`. Hence for a finite set `P` of odd
primes and `ρ(p) = 1` (`p ∣ N`), `2` (`p ∤ N`):
`∏_{p∈P}(1 − ρ(p)/p) = ∏(1 − 1/p)² · ∏ twinFactor p · ∏_{p∈P, p∣N} (p−1)/(p−2)`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo

theorem one_sub_two_div_eq (p : ℕ) (hp : 2 < p) :
    1 - 2 / (p : ℝ) = (1 - 1 / (p : ℝ)) ^ 2 * twinFactor p := by
  unfold twinFactor
  have h1 : (p : ℝ) ≠ 0 := by positivity
  have h2 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) < p := by exact_mod_cast hp
    linarith
  field_simp
  ring

theorem one_sub_one_div_eq (p : ℕ) (hp : 2 < p) :
    1 - 1 / (p : ℝ) =
      (1 - 1 / (p : ℝ)) ^ 2 * twinFactor p * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  rw [← one_sub_two_div_eq p hp]
  have h1 : (p : ℝ) ≠ 0 := by positivity
  have h3 : (p : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < p := by exact_mod_cast hp
    linarith
  field_simp

/-- Local factor with `ρ(p) = if p ∣ N then 1 else 2`. -/
theorem local_factor_eq (N p : ℕ) (hp : 2 < p) :
    1 - (if p ∣ N then (1 : ℝ) else 2) / p =
      (1 - 1 / (p : ℝ)) ^ 2 * twinFactor p *
        (if p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  split_ifs
  · exact one_sub_one_div_eq p hp
  · rw [mul_one]; exact one_sub_two_div_eq p hp

/-- Finite Euler product identity. -/
theorem euler_prod_eq (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p) :
    ∏ p ∈ P, (1 - (if p ∣ N then (1 : ℝ) else 2) / p) =
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) ^ 2 * (∏ p ∈ P, twinFactor p) *
        ∏ p ∈ P.filter (· ∣ N), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  rw [prod_congr rfl fun p hp => local_factor_eq N p (hP p hp), prod_mul_distrib,
    prod_mul_distrib, prod_pow, prod_ite, prod_const_one, mul_one]

/-- `0 < twinFactor p ≤ 1` for `p > 2`. -/
theorem twinFactor_mem (p : ℕ) (hp : 2 < p) : 0 < twinFactor p ∧ twinFactor p ≤ 1 := by
  unfold twinFactor
  have : (2 : ℝ) < p := by exact_mod_cast hp
  have h1 : (1 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
  have h2 : 1 / ((p : ℝ) - 1) ^ 2 < 1 := (div_lt_one (by linarith)).2 h1
  have h3 : 0 < 1 / ((p : ℝ) - 1) ^ 2 := by positivity
  constructor <;> linarith

end GoldbachBelowTwo.Distribution.WP57.T10
