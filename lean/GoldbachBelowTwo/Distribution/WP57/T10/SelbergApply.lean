import GoldbachBelowTwo.Distribution.WP57.T10.RemainderBridge
import GoldbachBelowTwo.Sieve.SelbergDiagonalization.OptimalBound

/-!
# T10 (Selberg's bound applied to the two-form sequence)

`twoFormCount N D₁ z ≤ (N/D₁)/J(g, P_z, ξ) + 2 ξ² ∏_{p∈P_z}(1 + 6/p)`, with
`P_z` the odd primes `≤ z` (none dividing `D₁`) and `g p = ρ(p)/p`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Sieve

/-- Odd primes `≤ z`. -/
noncomputable def oddPrimesLE (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p)

noncomputable def gTwoForm (N D₁ : ℕ) (p : ℕ) : ℝ := (rhoTot N D₁ p : ℝ) / p

theorem gTwoForm_mem (N D₁ p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hD : ¬ p ∣ D₁) :
    0 < gTwoForm N D₁ p ∧ gTwoForm N D₁ p < 1 ∧ gTwoForm N D₁ p ≤ 2 / p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  unfold gTwoForm
  rw [rhoTot_eq, rhoTwoForm_prime N D₁ p hp hD]
  have : (2 : ℝ) < p := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  split_ifs
  · refine ⟨by positivity, (div_lt_one hp0).2 (by push_cast; linarith), ?_⟩
    push_cast; exact div_le_div_of_nonneg_right (by norm_num) hp0.le
  · refine ⟨by positivity, (div_lt_one hp0).2 (by push_cast; linarith), le_of_eq (by push_cast; rfl)⟩

theorem twoForm_selberg (N D₁ : ℕ) (z : ℝ) (xi : ℕ) (hxi : 1 ≤ xi)
    (hD : ∀ p ∈ oddPrimesLE z, ¬ p ∣ D₁) :
    (twoFormCount N D₁ z : ℝ) ≤
      ((N / D₁ : ℕ) : ℝ) / selbergJ (gTwoForm N D₁) (oddPrimesLE z) xi +
        2 * ((xi ^ 2 : ℕ) : ℝ) * ∏ p ∈ oddPrimesLE z, (1 + 6 / (p : ℝ)) := by
  set P := oddPrimesLE z with hPdef
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2.1
  have hP2 : ∀ p ∈ P, 2 < p := fun p hp => (mem_filter.1 hp).2.2
  have hPD : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ D₁ := fun p hp => ⟨hPp p hp, hD p hp⟩
  have hg : ∀ p ∈ P, 0 < gTwoForm N D₁ p ∧ gTwoForm N D₁ p < 1 := fun p hp =>
    let h := gTwoForm_mem N D₁ p (hPp p hp) (hP2 p hp) (hD p hp); ⟨h.1, h.2.1⟩
  have ha : ∀ n ∈ twoFormI N D₁, 0 ≤ twoFormA N D₁ n := fun n _ => by
    unfold twoFormA; positivity
  have hS := selberg_optimal_upper_bound (twoFormI N D₁) P (twoFormA N D₁) (gTwoForm N D₁) xi
    hPp hg ha hxi
  rw [twoForm_sieveCount N D₁ z]
  refine hS.trans ?_
  rw [twoForm_sieveMass]
  gcongr
  -- remainder sum
  have hrem : ∀ L ∈ D_xi P (xi ^ 2),
      (3 : ℝ) ^ L.primeFactors.card *
          |sieveRem (twoFormI N D₁) (twoFormA N D₁) (gProd (gTwoForm N D₁)) L| ≤
        (3 : ℝ) ^ L.primeFactors.card * (rhoTot N D₁ L : ℝ) +
          (3 : ℝ) ^ L.primeFactors.card := by
    intro L hL
    obtain ⟨S, hSP, rfl⟩ := mem_D_xi_squarefree P hPp _ _ hL
    have := twoForm_sieveRem_le N D₁ S (fun p hp => hPp p (hSP hp))
    have h3 : (0 : ℝ) ≤ 3 ^ (∏ p ∈ S, p).primeFactors.card := by positivity
    have e : gProd (gTwoForm N D₁) = gProd (fun p => (rhoTot N D₁ p : ℝ) / p) := rfl
    rw [e]
    nlinarith
  refine (sum_le_sum hrem).trans ?_
  rw [sum_add_distrib]
  have h1 := remainder_rho_sum_le N D₁ P hPD (xi ^ 2)
  have h2 := sum_D_xi_pow_le P hPp (xi ^ 2) 3 (by norm_num)
  have h3 : ∏ p ∈ P, (1 + 3 / (p : ℝ)) ≤ ∏ p ∈ P, (1 + 6 / (p : ℝ)) := by
    gcongr with p hp <;> norm_num
  have hx : (0 : ℝ) ≤ ((xi ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h3 hx]

end GoldbachBelowTwo.Distribution.WP57.T10
