import Mathlib

/-!
# Dusart's explicit Mertens product (external input for `v(z)`, paper §4.1)

P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018),
227–251, Theorem 5.9 (also arXiv:1002.0442, Theorem 6.12): for `x ≥ 2973`,
```
  ∏_{p ≤ x} (1 - 1/p) > e^{-γ}/log x · (1 - 0.2/log³ x).
```
Only the lower bound (in the weak, non-strict form) is used.
-/

namespace GoldbachBelowTwo

/-- Dusart (2018), Thm 5.9, lower half: `∏_{p ≤ x}(1 - 1/p) ≥ e^{-γ}/log x · (1 - 1/(5 log³ x))`
for `x ≥ 2973`. -/
def DusartMertensPremise : Prop :=
  ∀ x : ℝ, 2973 ≤ x →
    Real.exp (-Real.eulerMascheroniConstant) / Real.log x * (1 - 1 / (5 * Real.log x ^ 3)) ≤
      ∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

end GoldbachBelowTwo
