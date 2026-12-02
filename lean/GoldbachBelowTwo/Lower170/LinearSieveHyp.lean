import GoldbachBelowTwo.Sieve.AbstractSieve

/-!
# The linear (β = 2) sieve as a hypothesis, in weights form

The linear sieve itself is being built under `Sieve/Linear/` (not duplicated here). What the
row bounds of `1 + 1.70` need from it is stated as the hypothesis structures
`LinearSieveLower` / `LinearSieveUpper` (dimension `κ = 1`, `β = 2`, level `D`,
lower function `f` resp. upper function `F`), in the *weights form*: there are sieve weights
`λ_d` (`|λ_d| ≤ 1`, supported on squarefree `d ∣ P(z)`, `d < D`) whose divisor sums minorize
(resp. majorize) the sifted indicator, and whose density `Σ λ_d g(d)` is at least
`V(z)(f(s) - ε)` (resp. at most `V(z)(F(s) + ε)`), `s = log D / log z`. A predicate
`WF` on the weights is carried along so that a well-factorability clause (needed for the
remainder via `TransferPPStatement`) can be plugged in.

Proved here: `sieveCount_ge_of_lowerWeights` / `sieveCount_le_of_upperWeights`, the
standard consequence
`S(A, P) ≥ X·V(f(s) - ε) + Σ_d λ_d r_d` (resp. `≤ X·V(F(s)+ε) + Σ_d λ_d r_d`).
-/

namespace GoldbachBelowTwo.Lower170

open GoldbachBelowTwo.Sieve Finset

/-- The multiplicative extension `g(d) = ∏_{p ∣ d} g(p)` (used on squarefree `d`). -/
noncomputable def gMul (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p

/-- Iwaniec's dimension-one condition `Ω₁(K)` on the sifting primes `P`. -/
def DimOne (g : ℕ → ℝ) (P : Finset ℕ) (K : ℝ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ 0 ≤ g p ∧ g p < 1) ∧
  ∀ w z : ℝ, 2 ≤ w → w ≤ z →
    (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹)
      ≤ Real.log z / Real.log w * (1 + K / Real.log w)

/-- Divisor sum of the weights over the divisors of `∏ P` that divide `n`. -/
noncomputable def wSum (P : Finset ℕ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ (∏ p ∈ P, p).divisors.filter (· ∣ n), lam d

open Classical in
/-- Sifted indicator `1_{(n, ∏P) = 1}`. -/
noncomputable def siftInd (P : Finset ℕ) (n : ℕ) : ℝ := if ∀ p ∈ P, ¬ p ∣ n then 1 else 0

/-- Lower-bound sieve weights of level `D` for `P`. -/
structure LowerWeights (P : Finset ℕ) (D : ℝ) (lam : ℕ → ℝ) : Prop where
  bound : ∀ d, |lam d| ≤ 1
  level : ∀ d ∈ (∏ p ∈ P, p).divisors, lam d ≠ 0 → (d : ℝ) < D
  lower : ∀ n, wSum P lam n ≤ siftInd P n

/-- Upper-bound sieve weights of level `D` for `P`. -/
structure UpperWeights (P : Finset ℕ) (D : ℝ) (lam : ℕ → ℝ) : Prop where
  bound : ∀ d, |lam d| ≤ 1
  level : ∀ d ∈ (∏ p ∈ P, p).divisors, lam d ≠ 0 → (d : ℝ) < D
  upper : ∀ n, siftInd P n ≤ wSum P lam n

/-- Density `Σ_{d ∣ ∏P} λ_d g(d)`. -/
noncomputable def wDensity (P : Finset ℕ) (g : ℕ → ℝ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (∏ p ∈ P, p).divisors, lam d * gMul g d

/-- **Hypothesis: the linear lower-bound sieve** (dimension 1, `β = 2`), with lower function `f`,
error `ε`, dimension constant `K`, minimal level `D₀`, extra weight predicate `WF`.
(Iwaniec, *Rosser's sieve*, Acta Arith. 36 (1980); Friedlander–Iwaniec, *Opera de Cribro*,
Thm 11.13 / §12.7 for the well-factorable form.) -/
def LinearSieveLower (WF : Finset ℕ → ℝ → (ℕ → ℝ) → Prop) (f : ℝ → ℝ) (ε K D₀ : ℝ) : Prop :=
  ∀ (P : Finset ℕ) (g : ℕ → ℝ) (D z : ℝ), DimOne g P K → (∀ p ∈ P, (p : ℝ) < z) →
    2 ≤ z → z ≤ D → D₀ ≤ D →
    ∃ lam : ℕ → ℝ, LowerWeights P D lam ∧ WF P D lam ∧
      eulerProd g P * (f (Real.log D / Real.log z) - ε) ≤ wDensity P g lam

/-- **Hypothesis: the linear upper-bound sieve**, upper function `F`. -/
def LinearSieveUpper (WF : Finset ℕ → ℝ → (ℕ → ℝ) → Prop) (F : ℝ → ℝ) (ε K D₀ : ℝ) : Prop :=
  ∀ (P : Finset ℕ) (g : ℕ → ℝ) (D z : ℝ), DimOne g P K → (∀ p ∈ P, (p : ℝ) < z) →
    2 ≤ z → z ≤ D → D₀ ≤ D →
    ∃ lam : ℕ → ℝ, UpperWeights P D lam ∧ WF P D lam ∧
      wDensity P g lam ≤ eulerProd g P * (F (Real.log D / Real.log z) + ε)

/-- Remainder of the weighted problem with the multiplicative density `gMul g`. -/
noncomputable def wRem (I : Finset ℕ) (a g : ℕ → ℝ) (P : Finset ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (∏ p ∈ P, p).divisors, lam d * sieveRem I a (gMul g) d

theorem sieveCount_eq_sum_siftInd (I : Finset ℕ) (a : ℕ → ℝ) (P : Finset ℕ) :
    sieveCount I a P = ∑ n ∈ I, a n * siftInd P n := by
  classical
  unfold sieveCount siftInd
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

/-- Swapping the weighted divisor sum. -/
theorem sum_wSum (I : Finset ℕ) (a : ℕ → ℝ) (P : Finset ℕ) (lam : ℕ → ℝ) :
    ∑ n ∈ I, a n * wSum P lam n = ∑ d ∈ (∏ p ∈ P, p).divisors, lam d * sieveDivMass I a d := by
  classical
  unfold wSum sieveDivMass
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

theorem sum_divMass_eq (I : Finset ℕ) (a g : ℕ → ℝ) (P : Finset ℕ) (lam : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, lam d * sieveDivMass I a d
      = sieveMass I a * wDensity P g lam + wRem I a g P lam := by
  unfold wDensity wRem
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sieveDivMass_eq_main_add_rem I a (gMul g) d]
  ring

/-- Lower sieve inequality from lower weights: `S ≥ X·Σλg + Σλr`. -/
theorem sieveCount_ge_of_lowerWeights (I : Finset ℕ) (a g : ℕ → ℝ) (P : Finset ℕ) {D : ℝ}
    {lam : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hw : LowerWeights P D lam) :
    sieveMass I a * wDensity P g lam + wRem I a g P lam ≤ sieveCount I a P := by
  rw [← sum_divMass_eq, ← sum_wSum, sieveCount_eq_sum_siftInd]
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hw.lower n) (ha n)

/-- Upper sieve inequality from upper weights: `S ≤ X·Σλg + Σλr`. -/
theorem sieveCount_le_of_upperWeights (I : Finset ℕ) (a g : ℕ → ℝ) (P : Finset ℕ) {D : ℝ}
    {lam : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hw : UpperWeights P D lam) :
    sieveCount I a P ≤ sieveMass I a * wDensity P g lam + wRem I a g P lam := by
  rw [← sum_divMass_eq, ← sum_wSum, sieveCount_eq_sum_siftInd]
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hw.upper n) (ha n)

/-- The linear lower sieve, in remainder form:
`S(A, P) ≥ X·V(z)·(f(s) - ε) + Σ_d λ_d r_d` for the weights it supplies. -/
theorem LinearSieveLower.sieveCount_ge {WF} {f : ℝ → ℝ} {ε K D₀ : ℝ}
    (hL : LinearSieveLower WF f ε K D₀) (I : Finset ℕ) (a g : ℕ → ℝ) (P : Finset ℕ) (D z : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hg : DimOne g P K) (hP : ∀ p ∈ P, (p : ℝ) < z) (hz : 2 ≤ z)
    (hzD : z ≤ D) (hD : D₀ ≤ D) :
    ∃ lam : ℕ → ℝ, LowerWeights P D lam ∧ WF P D lam ∧
      sieveMass I a * (eulerProd g P * (f (Real.log D / Real.log z) - ε)) + wRem I a g P lam
        ≤ sieveCount I a P := by
  obtain ⟨lam, hw, hwf, hd⟩ := hL P g D z hg hP hz hzD hD
  refine ⟨lam, hw, hwf, le_trans ?_ (sieveCount_ge_of_lowerWeights I a g P ha hw)⟩
  have hX : 0 ≤ sieveMass I a := Finset.sum_nonneg fun n _ => ha n
  have := mul_le_mul_of_nonneg_left hd hX
  linarith

/-- The linear upper sieve, in remainder form. -/
theorem LinearSieveUpper.sieveCount_le {WF} {F : ℝ → ℝ} {ε K D₀ : ℝ}
    (hU : LinearSieveUpper WF F ε K D₀) (I : Finset ℕ) (a g : ℕ → ℝ) (P : Finset ℕ) (D z : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hg : DimOne g P K) (hP : ∀ p ∈ P, (p : ℝ) < z) (hz : 2 ≤ z)
    (hzD : z ≤ D) (hD : D₀ ≤ D) :
    ∃ lam : ℕ → ℝ, UpperWeights P D lam ∧ WF P D lam ∧
      sieveCount I a P
        ≤ sieveMass I a * (eulerProd g P * (F (Real.log D / Real.log z) + ε)) + wRem I a g P lam := by
  obtain ⟨lam, hw, hwf, hd⟩ := hU P g D z hg hP hz hzD hD
  refine ⟨lam, hw, hwf, le_trans (sieveCount_le_of_upperWeights I a g P ha hw) ?_⟩
  have hX : 0 ≤ sieveMass I a := Finset.sum_nonneg fun n _ => ha n
  have := mul_le_mul_of_nonneg_left hd hX
  linarith

end GoldbachBelowTwo.Lower170
