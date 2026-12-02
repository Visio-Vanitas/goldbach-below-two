import GoldbachBelowTwo.Sieve.Linear.Weights
import GoldbachBelowTwo.Sieve.Linear.MainTerm

/-!
# The linear (β = 2) sieve for an arbitrary set of sifting primes

`Q` (presieved by full inclusion–exclusion) and `P'` (Rosser–Iwaniec truncation at level `D`)
are arbitrary disjoint finite sets of primes; `P'` lies below `z`; `g` is the sieve density;
`f` is any function which is multiplicative on products of distinct primes of `Q ∪ P'` with
`f(p) = g(p)` (for instance `f = 1/φ`, `g(p) = 1/(p-1)`). The only arithmetic input is the
all-levels Mertens condition `AllLevelsMertensCond g P' (1 + ε)` (dimension one).

* `linear_sieve_upper`: `∑_{d<X} λ⁺_d f(d) ≤ V(Q ∪ P') (F(s) + 25000 ε)`, `s = log D / log z`;
* `linear_sieve_lower`: `∑_{d<X} λ⁻_d f(d) ≥ V(Q ∪ P') (f(s) − 25000 ε)` (`z² ≤ D`);

with `λ± = riLam Q P' (DPlus D / DMinus D)`, which satisfy (`Sieve/Linear/Weights`)
`|λ±| ≤ 1`, the pointwise inequalities `∑_{d∣n} λ⁻ ≤ 1_{(n,Q∪P')=1} ≤ ∑_{d∣n} λ⁺`, and the
support bound `d < (∏ Q) · D`.
-/

open Finset

namespace GoldbachBelowTwo.Sieve.Linear

open GoldbachBelowTwo.Sieve

noncomputable section

variable {Q P' : Finset ℕ}

theorem sieveV_union (h : PrimeSplit Q P') (g : ℕ → ℝ) :
    sieveV g (Q ∪ P') = sieveV g Q * sieveV g P' := by
  unfold sieveV; exact Finset.prod_union h.disj

/-- **Linear sieve, upper bound (main term).** -/
theorem linear_sieve_upper (h : PrimeSplit Q P') (g f : ℕ → ℝ) {z D ε : ℝ} (X : ℕ)
    (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hPz : ∀ p ∈ P', (p : ℝ) < z) (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hgQ : ∀ p ∈ Q, g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε))
    (hX : ∀ S ⊆ Q, ∀ T ⊆ P', DPlus D T → ∏ p ∈ S ∪ T, p < X)
    (hf : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → f (∏ p ∈ R, p) = ∏ p ∈ R, g p) :
    ∑ d ∈ Finset.range X, riLam Q P' (DPlus D) d * f d ≤
      sieveV g (Q ∪ P') * (buchstabF cBuchstab (Real.log D / Real.log z) + 25000 * ε) := by
  rw [riLam_weighted_sum_mul h f g hX hf, sieveV_union h, mul_assoc]
  have hP : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z := fun p hp => ⟨(h.primeP p hp).two_le, hPz p hp⟩
  have hW := WPlus_le_main g P' hz hDz hε0 hε hP hg hCond
  exact mul_le_mul_of_nonneg_left hW (sieveV_nonneg hgQ)

/-- **Linear sieve, lower bound (main term).** -/
theorem linear_sieve_lower (h : PrimeSplit Q P') (g f : ℕ → ℝ) {z D ε : ℝ} (X : ℕ)
    (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hPz : ∀ p ∈ P', (p : ℝ) < z) (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hgQ : ∀ p ∈ Q, g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε))
    (hX : ∀ S ⊆ Q, ∀ T ⊆ P', DMinus D T → ∏ p ∈ S ∪ T, p < X)
    (hf : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → f (∏ p ∈ R, p) = ∏ p ∈ R, g p) :
    sieveV g (Q ∪ P') * (buchstabf cBuchstab (Real.log D / Real.log z) - 25000 * ε) ≤
      ∑ d ∈ Finset.range X, riLam Q P' (DMinus D) d * f d := by
  rw [riLam_weighted_sum_mul h f g hX hf, sieveV_union h, mul_assoc]
  have hP : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z := fun p hp => ⟨(h.primeP p hp).two_le, hPz p hp⟩
  have hW := WMinus_ge_main g P' hz hDz hε0 hε hP hg hCond
  exact mul_le_mul_of_nonneg_left hW (sieveV_nonneg hgQ)

end

end GoldbachBelowTwo.Sieve.Linear
