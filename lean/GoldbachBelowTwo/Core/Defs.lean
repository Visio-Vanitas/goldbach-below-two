import Mathlib

/-!
# Core definitions (paper §1)

Faithful Lean versions of the counting functions of the paper
*An explicit threshold for 1+1.70 in Goldbach's problem and a bound for all even integers*.

* `FactorOK b m`  : `m` is prime, or `m = r*q` with primes `r ≤ q` and `r ≤ q^b`.
* `TwoFactor m`   : `m` is prime or a product of two primes (i.e. `m > 1`, `Ω(m) ≤ 2`).
* `Excluded b m`  : `m = r*q` with primes `r ≤ q` and `q^b < r`.
* `D b N`, `D12 N`, `B b N` : the counts `D_b(N)`, `D_{1,2}(N)`, `B_b(N)` over primes `p < N`.
* `E j t`         : the tower `E_1(t)=10^t`, `E_{j+1}(t)=10^{E_j(t)}`.
-/

open Real

namespace GoldbachBelowTwo

/-- `m` is prime, or `m = r q` with primes `r ≤ q` and `r ≤ q ^ b` (Li–Liu condition, `r = 1` allowed). -/
def FactorOK (b : ℝ) (m : ℕ) : Prop :=
  m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ b

/-- `m` is a prime or a product of two primes. -/
def TwoFactor (m : ℕ) : Prop :=
  m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r * q

/-- `m = r q` with primes `q ^ b < r ≤ q` (the excluded semiprimes counted by `B_b`). -/
def Excluded (b : ℝ) (m : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r * q ∧ (q : ℝ) ^ b < r

open Classical in
/-- `D_b(N)`: number of primes `p < N` with `FactorOK b (N - p)`. -/
noncomputable def D (b : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => p.Prime ∧ FactorOK b (N - p))).card

open Classical in
/-- `D_{1,2}(N)`: number of primes `p < N` with `N - p` prime or a product of two primes. -/
noncomputable def D12 (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => p.Prime ∧ TwoFactor (N - p))).card

open Classical in
/-- `B_b(N)`: number of primes `p < N` with `N - p = r q`, primes `q ^ b < r ≤ q`. -/
noncomputable def B (b : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => p.Prime ∧ Excluded b (N - p))).card

/-- The tower `E_1(t) = 10^t`, `E_{j+1}(t) = 10^{E_j(t)}` (with `E_0(t) = t`). -/
def E : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => 10 ^ E j t

/-- Factor exponent of the explicit-threshold theorem: `b = 0.699998 = 349999/500000`. -/
noncomputable def b170 : ℝ := 349999 / 500000

/-- Factor exponent of the shift-two corollary in this formalization: `b = 18/25 = 0.72`.
The paper's Corollary 5.2 uses `0.699998`, which needs Runbo Li's constant `1.2759`; we
instead use Wu's published constant `1.104` (Acta Arith. 114 (2004), Thm 4). -/
noncomputable def bShift : ℝ := 18 / 25

/-- Factor exponent of the all-even theorem: `b = 2499/2500`. -/
noncomputable def bAll : ℝ := 2499 / 2500

/-- The Li–Liu proposition `1 + (1+b)` for `N`: `N = p + r q` with `FactorOK b (N - p)`. -/
def LiLiu (b : ℝ) (N : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < N ∧ FactorOK b (N - p)

end GoldbachBelowTwo
