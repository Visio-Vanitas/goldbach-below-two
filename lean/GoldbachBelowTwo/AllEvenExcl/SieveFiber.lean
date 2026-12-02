import GoldbachBelowTwo.Analytic.AllEvenLoss
import GoldbachBelowTwo.Sieve.LargeSieve.ArithmeticLargeSieve

/-!
# One fibre of the exclusion strip under the arithmetic large sieve (paper §4.1)

For a fixed prime `r > Q`, the integers `q` with `q` prime, `q > Q` and `N - r q` prime `> Q`
avoid, modulo every prime `ℓ ≤ Q`, the classes `0` and `N r⁻¹`. These coincide iff `ℓ ∣ N`
(always at `ℓ = 2`, `N` even), so the sieve denominator is exactly `G_N(Q)`.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

/-- Forbidden classes modulo `ℓ`: `0` and `N r⁻¹`. -/
noncomputable def omegaR (N r ℓ : ℕ) : Finset ℕ :=
  {0, ((N : ZMod ℓ) * (r : ZMod ℓ)⁻¹).val}

section
variable {N r ℓ : ℕ}

theorem omegaR_val_eq_zero_iff (hℓ : ℓ.Prime) (hrℓ : ¬ ℓ ∣ r) :
    ((N : ZMod ℓ) * (r : ZMod ℓ)⁻¹).val = 0 ↔ ℓ ∣ N := by
  have := Fact.mk hℓ
  have hr0 : (r : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [ZMod.val_eq_zero, mul_eq_zero, inv_eq_zero, ZMod.natCast_eq_zero_iff]
  simp [hr0]

theorem omegaR_sub (hℓ : ℓ.Prime) : omegaR N r ℓ ⊆ range ℓ := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  intro x hx
  simp only [omegaR, mem_insert, mem_singleton] at hx
  rw [mem_range]
  rcases hx with rfl | rfl
  · exact hℓ.pos
  · exact ZMod.val_lt _

theorem omegaR_card_dvd (hℓ : ℓ.Prime) (hrℓ : ¬ ℓ ∣ r) (hN : ℓ ∣ N) :
    (omegaR N r ℓ).card = 1 := by
  have := (omegaR_val_eq_zero_iff (N := N) hℓ hrℓ).2 hN
  simp [omegaR, this]

theorem omegaR_card_ndvd (hℓ : ℓ.Prime) (hrℓ : ¬ ℓ ∣ r) (hN : ¬ ℓ ∣ N) :
    (omegaR N r ℓ).card = 2 := by
  have h := mt (omegaR_val_eq_zero_iff (N := N) hℓ hrℓ).1 hN
  unfold omegaR
  rw [card_insert_of_notMem (by simpa [eq_comm] using h)]
  simp

theorem localWeight_omegaR (hNe : Even N) (hℓ : ℓ.Prime) (hrℓ : ¬ ℓ ∣ r) :
    Sieve.ArithLS.localWeight (omegaR N r) ℓ = gN N ℓ := by
  unfold Sieve.ArithLS.localWeight gN
  by_cases h2 : ℓ = 2
  · subst h2
    rw [omegaR_card_dvd hℓ hrℓ (even_iff_two_dvd.mp hNe)]
    norm_num
  · rw [if_neg h2]
    by_cases hd : ℓ ∣ N
    · rw [if_pos hd, omegaR_card_dvd hℓ hrℓ hd]; norm_num
    · rw [if_neg hd, omegaR_card_ndvd hℓ hrℓ hd]; norm_num

theorem omegaR_card_lt (hNe : Even N) (hℓ : ℓ.Prime) (hrℓ : ¬ ℓ ∣ r) :
    (omegaR N r ℓ).card < ℓ := by
  by_cases hd : ℓ ∣ N
  · rw [omegaR_card_dvd hℓ hrℓ hd]; exact hℓ.one_lt
  · rw [omegaR_card_ndvd hℓ hrℓ hd]
    have h2 : ℓ ≠ 2 := by rintro rfl; exact hd (even_iff_two_dvd.mp hNe)
    have := hℓ.two_le; omega

end

theorem not_dvd_of_prime_gt {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : r.Prime) (h : ℓ < r) : ¬ ℓ ∣ r := by
  intro hd
  rcases (Nat.prime_dvd_prime_iff_eq hℓ hr).1 hd with rfl
  exact lt_irrefl _ h

/-- The sieve denominator is `G_N(Q)`. -/
theorem sieveDenom_omegaR {N r : ℕ} (hNe : Even N) (hr : r.Prime) {Q : ℝ} (hrQ : Q < r) :
    Sieve.ArithLS.sieveDenom (omegaR N r) ⌊Q⌋₊ = GN N Q := by
  unfold Sieve.ArithLS.sieveDenom GN sqfreeSum Sieve.ArithLS.hWeight
  refine sum_congr rfl (fun q hq => prod_congr rfl (fun ℓ hℓ => ?_))
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have hqQ : q ≤ ⌊Q⌋₊ := (mem_Icc.mp (mem_filter.mp hq).1).2
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hℓq : ℓ ≤ q := Nat.le_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hℓ)
  have hℓr : ℓ < r := by
    have : ℓ ≤ ⌊Q⌋₊ := hℓq.trans hqQ
    have hQ0 : 0 ≤ Q ∨ Q < 0 := le_or_gt 0 Q
    rcases hQ0 with hQ0 | hQ0
    · have h1 : (ℓ : ℝ) ≤ Q := (Nat.cast_le.2 this).trans (Nat.floor_le hQ0)
      exact_mod_cast h1.trans_lt hrQ
    · rw [Nat.floor_of_nonpos hQ0.le] at this
      exact absurd this (by have := hℓp.two_le; omega)
  exact localWeight_omegaR hNe hℓp (not_dvd_of_prime_gt hℓp hr hℓr)

/-- **One fibre.** For a prime `r > Q ≥ 0`, a set `S` of primes `q > Q` with `r q ≤ N` and
`N - r q` a prime `> Q`, lying in `[X, X + H]`, satisfies `|S| G_N(Q) ≤ H + 1 + ⌊Q⌋²`. -/
theorem card_mul_GN_le {N r : ℕ} (hNe : Even N) (hr : r.Prime) {Q : ℝ} (hQ : 0 ≤ Q)
    (hrQ : Q < r) (S : Finset ℕ) (X H : ℝ) (hH : 0 ≤ H)
    (hS : ∀ q ∈ S, X ≤ (q : ℝ) ∧ (q : ℝ) ≤ X + H)
    (hq : ∀ q ∈ S, q.Prime ∧ Q < q ∧ r * q ≤ N ∧ (N - r * q).Prime ∧ Q < ((N - r * q : ℕ) : ℝ)) :
    (S.card : ℝ) * GN N Q ≤ H + 1 + (⌊Q⌋₊ : ℝ) ^ 2 := by
  rw [← sieveDenom_omegaR hNe hr hrQ]
  have hlt : ∀ ℓ : ℕ, ℓ ≤ ⌊Q⌋₊ → ∀ x : ℝ, Q < x → (ℓ : ℝ) < x := fun ℓ h x hx =>
    lt_of_le_of_lt ((Nat.cast_le.2 h).trans (Nat.floor_le hQ)) hx
  refine GoldbachBelowTwo.Sieve.arithmeticLargeSieve_real_interval X H hH ⌊Q⌋₊ (omegaR N r)
    (fun ℓ hℓ hℓQ => ⟨omegaR_sub hℓ, omegaR_card_lt hNe hℓ
      (not_dvd_of_prime_gt hℓ hr (by exact_mod_cast hlt ℓ hℓQ _ hrQ))⟩) S hS ?_
  intro q hqS ℓ hℓ hℓQ hmem
  obtain ⟨hqp, hqQ, hrqN, hpp, hpQ⟩ := hq q hqS
  have := Fact.mk hℓ
  have hrℓ := not_dvd_of_prime_gt hℓ hr (by exact_mod_cast hlt ℓ hℓQ _ hrQ)
  simp only [omegaR, mem_insert, mem_singleton] at hmem
  rcases hmem with h0 | hv
  · exact not_dvd_of_prime_gt hℓ hqp (by exact_mod_cast hlt ℓ hℓQ _ hqQ)
      (Nat.dvd_of_mod_eq_zero h0)
  · have hr0 : (r : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hqz : (q : ZMod ℓ) = (N : ZMod ℓ) * (r : ZMod ℓ)⁻¹ := by
      rw [← ZMod.natCast_mod, hv, ZMod.natCast_zmod_val]
    have hz : ((N - r * q : ℕ) : ZMod ℓ) = 0 := by
      rw [Nat.cast_sub hrqN, Nat.cast_mul, hqz, mul_comm (N : ZMod ℓ), ← mul_assoc,
        mul_inv_cancel₀ hr0, one_mul, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact not_dvd_of_prime_gt hℓ hpp (by exact_mod_cast hlt ℓ hℓQ _ hpQ) hz

end GoldbachBelowTwo.AllEvenExcl
