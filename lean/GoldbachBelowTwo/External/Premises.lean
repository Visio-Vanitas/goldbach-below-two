import GoldbachBelowTwo.Core.SingularSeries
import GoldbachBelowTwo.Certificates.Data
import GoldbachBelowTwo.Arithmetic.ErrorBudget
import GoldbachBelowTwo.Certificates.SignedWeight.Defs

/-!
# External premises (explicit hypotheses, never `axiom`)

Each structure records analytic or computational input that the paper proves on
paper / by external certificate but that is not (yet) formalised. The main theorems
take a value of the structure as an argument, so `#print axioms` stays clean and every
dependency is visible in the statement.

| field | paper | source |
|---|---|---|
| `SignedSievePremises.rows_lower` | §2.6 Table 1, §3 (distribution §3.1, transfer §3.2) | sieve-170, `R` |
| `SignedSievePremises.positive_upper` | §3.5 positive part + subinterval deductions | `positive_cost`, `micro_charge` |
| `SignedSievePremises.excluded_upper` | §3.5 excluded pairs, coefficient 6.633776680679 | `advance-bad-combined.py` |
| `AllEvenPremises.goldbach_verified` | §4 | Oliveira e Silva–Herzog–Pardi 2014 |
| `AllEvenPremises.cells` | §4.1, 1904 cells on `[42.83, 980]` | Li–Shen Prop. 2.1/§4; `Q148-R015` |
| `AllEvenPremises.bridge`, `half_line` | §4.2 | `triangular-bridge.tex`; Li–Shen Prop. 3.1 |
| `ShiftTwoPremises.wu_lower` | §5 (replaces Runbo Li Thm 1.3) | J. Wu, Acta Arith. 114 (2004), Thm 4 |
| `ShiftTwoPremises.wei_upper` | §5 | Wei, §6 (6.1), Table 1 (`K_3`) |
-/

open Real Filter

namespace GoldbachBelowTwo

open Classical in
/-- Sum of a weight `w N (N - p)` over primes `p < N`. -/
noncomputable def primeSum (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter Nat.Prime, w (N - p)

open Classical in
/-- Sum of the positive part of `w N (N - p)` over primes `p < N` whose remainder has
at least three prime factors (or is `≤ 1`), i.e. `¬ TwoFactor (N - p)`. -/
noncomputable def positivePartSum (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ ¬ TwoFactor (N - p)), max (w (N - p)) 0

/-- Premises for Theorem 3.12 (`1 + 1.699998` for even `N ≥ E_7(14000)`).

The signed weight is the concrete `SignedWeight.signedWeight` (§2.6: start 18 on rough
remainders, 190 marked rows, 25 bands); `signedWeight_le_18` is a theorem
(`Certificates/SignedWeight/Bound.lean`), no longer a premise. The twenty band-15
subinterval deductions are not part of the weight; they are charged in `positive_upper`
through `Cert.microCharge` (valid since `max(w,0) ≤ max(w-d,0) + d`). -/
structure SignedSievePremises where
  /-- error of the row lower bound, per unit `H_N`, after division by 18 -/
  eRow : ℝ
  /-- error of the positive-part bound, per unit `H_N`, after division by 18 -/
  ePos : ℝ
  /-- error of the excluded-pair bound, per unit `H_N` -/
  eBad : ℝ
  eRow_le : eRow ≤ eRowBudget
  ePosBad_le : ePos + eBad ≤ ePosBadBudget
  /-- §2.6 Table 1 + §3: the 190 signed rows. -/
  rows_lower : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    (Cert.rowsLower - 18 * eRow) * H N ≤ primeSum N (SignedWeight.signedWeight N)
  /-- §3.5: positive part on remainders with at least three prime factors,
  including the subinterval deductions. -/
  positive_upper : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    positivePartSum N (SignedWeight.signedWeight N) ≤ (Cert.positiveCost + Cert.microCharge + 18 * ePos) * H N
  /-- §3.5: excluded semiprimes `q^b < r ≤ q`, `b = 349999/500000`. -/
  excluded_upper : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    (B b170 N : ℝ) ≤ (Cert.badPrice * Real.log (500000 / 349999) + eBad) * H N

/-- Premises for Theorem 4.1 (`1 + 1.9996` for every even `N ≥ 4`). -/
structure AllEvenPremises : Prop where
  /-- Oliveira e Silva, Herzog, Pardi (2014): binary Goldbach up to `4·10^18`. -/
  goldbach_verified : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4 * 10 ^ 18 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N
  /-- §4.1: the 1904 cells on `42.83 ≤ log N ≤ 980`. -/
  cells : ∀ N : ℕ, Even N → (4283 / 100 : ℝ) ≤ Real.log N → Real.log N ≤ 980 →
    (775972 / 10 ^ 11 : ℝ) * H N < D bAll N
  /-- §4.2: triangular bridge on `980 ≤ log N ≤ 4600`. -/
  bridge : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
    (3944384343 / 10 ^ 12 : ℝ) * H N < D bAll N
  /-- §4.2: unweighted half-line `log N ≥ 4600` (only positivity is used). -/
  half_line : ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
    (4 / 10 ^ 4 : ℝ) * H N < D bAll N

open Classical in
/-- `#{p ≤ x : p prime, p + 2 prime or a product of two primes}`. -/
noncomputable def chenCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ TwoFactor (p + 2))).card

open Classical in
/-- `#{p ≤ x : p prime, p + 2 = r q with primes q^b < r ≤ q}`, `b = bShift = 0.72`. -/
noncomputable def wedgeCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ Excluded bShift (p + 2))).card

/-- The unit `2 C_2 x / (log x)^2` of §5. -/
noncomputable def U (x : ℕ) : ℝ := 2 * C2 * x / (Real.log x) ^ 2

/-- Premises for Corollary 5.2 (shift two), at `b = bShift = 0.72`.

Runbo Li's constant `1.2759` is deliberately not used (user decision 2026-12-02: its
correctness is in doubt). Wu's refereed `π_{1,2}(x) ≥ 1.104 Π(x)`, `Π(x) = 2 C_2 x/(log x)^2`,
suffices for `b = 0.72` since `3.27 · log(25/18) < 3.27 · 0.335 < 1.104`. -/
structure ShiftTwoPremises : Prop where
  /-- J. Wu, *Chen's double sieve, Goldbach's conjecture and the twin prime problem*,
  Acta Arith. 114 (2004), Theorem 4: `π_{1,2}(x) ≥ 1.104 Π(x)` for large `x`. -/
  wu_lower : ∀ᶠ x : ℕ in atTop, (1104 / 1000) * U x ≤ chenCount x
  /-- Wei, §6 (6.1) and Table 1: rank-three upper sieve for the wedge `q^b < r ≤ q`
  (valid for `b/(1+b) > 1/3`). -/
  wei_upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    (wedgeCount x : ℝ) ≤ (327 / 100 * Real.log (1 / bShift) + ε) * U x

end GoldbachBelowTwo
