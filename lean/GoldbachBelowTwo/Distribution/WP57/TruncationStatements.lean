import GoldbachBelowTwo.Distribution.Threshold
import GoldbachBelowTwo.Core.SingularSeries

/-!
# WP-7: statements for T5, T6, T10 (truncation and rough-quotient pieces)

`transfer.tex`, "Here is the finite error when using the rough quotient kernel" (T5, T6) and
"Truncation and distinct prime summands" (T10). Everything here is a `Prop`; the external
inputs are explicit premises with citations. The proved Markov step of T10 is in
`WP57/SelbergJTwoFifths.lean`.
-/

open Real

namespace GoldbachBelowTwo.Distribution.WP57

open GoldbachBelowTwo GoldbachBelowTwo.Distribution

/-- Chebyshev's `θ(x) = ∑_{p ≤ x} log p`. -/
noncomputable def thetaCheb (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p

/-- **External premise (Dusart).** P. Dusart, *Explicit estimates of some functions over
primes*, Ramanujan J. 45 (2018) 227–251, Theorem 5.2: `|θ(x) − x| < 0.2 x / log² x` for
`x ≥ 3 594 641`. (`transfer.tex` uses it only for `x ≥ N^α ≥ 10^12`.) -/
def DusartThetaPremise : Prop :=
  ∀ x : ℝ, 3594641 ≤ x → |thetaCheb x - x| ≤ (2 / 10) * x / Real.log x ^ 2

/-- **External premise (Dusart, upper Mertens product).** Same paper, Theorem 5.9: for
`x ≥ 2973`, `∏_{p ≤ x}(1 − 1/p) < e^{-γ}/log x · (1 + 0.2/log³ x)` (upper half; the lower
half is `GoldbachBelowTwo.DusartMertensPremise`). Used for the Euler product in T10. -/
def DusartMertensUpperPremise : Prop :=
  ∀ x : ℝ, 2973 ≤ x →
    ∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      Real.exp (-eulerMascheroniConstant) / Real.log x * (1 + 1 / (5 * Real.log x ^ 3))

open Classical in
/-- `∑_{N^u < p ≤ N^v, p ∤ M} 1/(p−2)`. -/
noncomputable def recipSum (N M : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊(N : ℝ) ^ v⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u < p ∧ ¬ p ∣ M), 1 / ((p : ℝ) - 2)

/-- **T6 (statement).** If `0 < M`, `log M ≤ 2L`, `N^α ≥ 10^{12}` and `α ≤ u < v ≤ 1`:
`|∑_{N^u<p≤N^v, p∤M} 1/(p−2) − log(v/u)| ≤ .2/(αL)²(log(1/α) + 2/(αL)) + 4/(N^α−1) + 4/(αN^α)`. -/
def RecipPrimeSumStatement : Prop :=
  ∀ (N M : ℕ) (α u v : ℝ), 0 < M → 0 < α → Real.log M ≤ 2 * Real.log N →
    (10 : ℝ) ^ 12 ≤ (N : ℝ) ^ α → α ≤ u → u < v → v ≤ 1 →
    |recipSum N M u v - Real.log (v / u)| ≤
      (2 / 10) / (α * Real.log N) ^ 2 * (Real.log (1 / α) + 2 / (α * Real.log N)) +
        4 / ((N : ℝ) ^ α - 1) + 4 / (α * (N : ℝ) ^ α)

/-- **T6 premise**: the partial-summation derivation of `RecipPrimeSumStatement` from Dusart's
`θ` bound (not yet formalized; pure partial summation, no further external input). -/
def RecipPrimeSumPremise : Prop := DusartThetaPremise → RecipPrimeSumStatement

/-- **T5 (statement), per-interval error of the prime reciprocal measure in Buchstab's
recursion.** For an absolute cutoff `y ≥ N^α` and a quotient bound `X` with
`1 ≤ log X/log y ≤ 2/α`, the prime reciprocal measure of every subinterval
`(N^a, N^b] ⊂ [y, X]` (`p ∤ M`, `0 < M`, `log M ≤ 2L`) is within `10/(αL)² + 2N^{-α}` of
`log(b/a)`. (Deep column `α = 10^{-320}`, `N ≥ E_7(14000)`.) -/
def OmegaIntervalErrorStatement (α : ℝ) (N₀ : ℕ) : Prop :=
  ∀ (N M : ℕ) (a b : ℝ), 0 < M → N₀ ≤ N → Real.log M ≤ 2 * Real.log N → α ≤ a → a < b → b ≤ 1 →
    |recipSum N M a b - Real.log (b / a)| ≤
      10 / (α * Real.log N) ^ 2 + 2 * (N : ℝ) ^ (-α)

/-- **T5 premise** (deep column). -/
def OmegaIntervalErrorDeepPremise : Prop :=
  OmegaIntervalErrorStatement (1 / 10 ^ 320) (E 7 14000)

open Classical in
/-- The two-form sifted count of T10: `#{1 ≤ m ≤ N/D₁ : p ∤ m(N − D₁m) for odd primes
p ≤ z}`. -/
noncomputable def twoFormCount (N D₁ : ℕ) (z : ℝ) : ℕ :=
  ((Finset.Icc 1 (N / D₁)).filter (fun m => ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ z →
    ¬ p ∣ m * (N - D₁ * m))).card

/-- **T10 (statement): two-form Selberg upper bound.** For even `N ≥ N₀`, `D₁ ≥ 1` with
`N/D₁ ≥ N^α` and every prime factor of `D₁` above `N^{α/16}`, the Selberg square at level
`N^{α/4}` (sifting range `N^{α/16}`) gives
`#{m'} ≤ 2001 C_N N/(D₁(αL)²)`. -/
def TwoFormSelbergStatement (α : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N D₁ : ℕ, Even N → N₀ ≤ N → 0 < D₁ → (N : ℝ) ^ α ≤ (N : ℝ) / D₁ →
    (∀ p ∈ D₁.primeFactors, (N : ℝ) ^ (α / 16) < p) →
    (twoFormCount N D₁ ((N : ℝ) ^ (α / 16)) : ℝ) ≤
      2001 * CN N * N / (D₁ * (α * Real.log N) ^ 2)

/-- **T10 premise** (deep column `α = 10^{-320}`). Inputs: `selberg_optimal_upper_bound`
(ported); the Markov step `J ≥ (2/5)∏(1−g)^{-1}` (**proved**: `selbergJ_ge_two_fifths`, with
the elementary `∑_{p≤z} log p/p ≤ log z + log 4`, `sum_log_div_le`); still to formalize: CRT
root counting `ρ(p) ∈ {1,2}` with `|R_d| ≤ ρ(d)`, the remainder sum `≤ ξ²∏(1+6/p)`, the
Euler-product comparison with `C_N` (via `DusartMertensUpperPremise`) and the final numerics. -/
def TwoFormSelbergDeepPremise : Prop :=
  DusartMertensUpperPremise → TwoFormSelbergStatement (1 / 10 ^ 320) (E 7 14000)

end GoldbachBelowTwo.Distribution.WP57
