import GoldbachBelowTwo.Core.SingularSeries
import GoldbachBelowTwo.Analytic.AllEvenElementary
import GoldbachBelowTwo.Certificates.AllEvenCells.All

/-!
# Fine premises for the finite range of Theorem 4.1 (paper §4.1–§4.2)

This file replaces the coarse fields `AllEvenPremises.cells`, `.bridge`, `.half_line` (which
assert the final coefficients) by the analytic inputs of `global-details.tex`. The numeric
work (1,904 cells, exponentials, the bridge and half-line arithmetic) and the conversion to
distinct primes are proved in `Main/AllEvenCells.lean`.

Notation (paper §4.1): `L = log N`, `b = 2499/2500`,
`v(z) = ∏_{2<ℓ≤z} (ℓ-2)/(ℓ-1)`, `V_N(z) = ∏_{2<ℓ≤z, ℓ∤N} (ℓ-2)/(ℓ-1)`,
`G_*(Q) = ∑_{d ≤ Q squarefree} ∏_{ℓ | d} g(ℓ)` with `g(2) = 1`, `g(ℓ) = 2/(ℓ-2)` (the generic
squarefree large-sieve denominator; with `Ω ℓ` of size `1` at `2` and `2` at odd `ℓ` it is
`ArithLS.sieveDenom Ω ⌊Q⌋` of `Sieve/LargeSieve`).

The weighted counts are over primes `p < N` with weight `(log p) f(1 - p/N)`:
* `availSum N f` : `N - p` prime or a squarefree semiprime `rq`, `r < q`;
* `exclSum b N f`: `N - p = rq`, primes `r < q`, `q^b < r` (the strip `(ae:strip)`).

| field | paper | source |
|---|---|---|
| `avail_first` | §4.1, cell `[42.83, 43]` | Li–Shen Prop. 2.1 (`m = .008`) |
| `avail_lower` | §4.1 "Lower estimates" | Li–Shen §4 + certificate refinements |
| `v_lower` | §4.1 (`Vlo` of the Li–Shen verifier) | Li–Shen §4 records |
| `den_table` | §4.1 "evaluated through min(⌊Q⌋, 1 500 000)" | finite computation |
| `exclusion` | `(ae:comparison)` | Montgomery–Vaughan large sieve, Lee–Nosal, Rosser–Schoenfeld |
| `selberg_square` | §4.1 "Two cells with prime input in both variables" | Lee, Schoenfeld |
| `bridge_lower` | §4.2 | `triangular-bridge.tex` |
| `halfline_lower` | §4.2 | Li–Shen Prop. 3.1 (last subtraction), coefficient `.0127` |
| `tail_exclusion` | §4.2 display | large sieve with `Q = N^{.245}` |
-/

open Real Finset

namespace GoldbachBelowTwo

open AllEvenCells

/-- `m` is a prime or a squarefree semiprime `r q`, `r < q`. -/
def SqfTwo (m : ℕ) : Prop :=
  m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r * q

/-- `m = r q` with primes `r < q`, `q^b < r` (the excluded squarefree semiprimes). -/
def ExclSqf (b : ℝ) (m : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r * q ∧ (q : ℝ) ^ b < r

open Classical in
/-- `∑_{p < N prime, P (N - p)} (log p) f((N-p)/N)`. -/
noncomputable def weightedCount (N : ℕ) (P : ℕ → Prop) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ (range N).filter (fun p => p.Prime ∧ P (N - p)),
    Real.log p * f (((N - p : ℕ) : ℝ) / N)

open Classical in
/-- `#{p < N prime : P (N - p)}` (unweighted). -/
noncomputable def countWith (N : ℕ) (P : ℕ → Prop) : ℕ :=
  ((range N).filter (fun p => p.Prime ∧ P (N - p))).card

/-- The available weighted squarefree count. -/
noncomputable def availSum (N : ℕ) (f : ℝ → ℝ) : ℝ := weightedCount N SqfTwo f

/-- The weighted exclusion (the strip `(ae:strip)`). -/
noncomputable def exclSum (b : ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ := weightedCount N (ExclSqf b) f

/-- The weight: `f(x) = x(1-x)` (quadratic) or `f(x) = x` (linear / triangular). -/
noncomputable def cellWeight (quad : Bool) (x : ℝ) : ℝ := if quad then x * (1 - x) else x

/-- `sup_{[0,1]} f`. -/
noncomputable def supWeight (quad : Bool) : ℝ := if quad then 1 / 4 else 1

/-- Odd primes `ℓ ≤ z`. -/
noncomputable def oddPrimesUpTo (z : ℝ) : Finset ℕ :=
  (range (⌊z⌋₊ + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ)

/-- `v(z) = ∏_{2<ℓ≤z} (ℓ-2)/(ℓ-1)`. -/
noncomputable def vProd (z : ℝ) : ℝ :=
  ∏ ℓ ∈ oddPrimesUpTo z, (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1))

/-- `V_N(z) = ∏_{2<ℓ≤z, ℓ∤N} (ℓ-2)/(ℓ-1)`. -/
noncomputable def VN (N : ℕ) (z : ℝ) : ℝ :=
  ∏ ℓ ∈ (oddPrimesUpTo z).filter (fun ℓ => ¬ ℓ ∣ N), (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1))

/-! `G_*(Q)` is `GoldbachBelowTwo.Gstar` of `Analytic/AllEvenLoss.lean`
(`∑_{d ≤ Q squarefree} ∏_{ℓ ∣ d} g(ℓ)`, `g(2) = 1`, `g(ℓ) = 2/(ℓ-2)`); `(ae:den)` is
`Gstar_ge'` and `C_2 > .65` is `C2_gt_065` there (both proved). -/

/-- `J` (§4.1, remainder prime count in units `√N/L`) as a function of `K`. -/
noncomputable def jR (quad : Bool) (a K : ℝ) : ℝ :=
  min (251012 / 100000)
    (2 * ((if quad then 4 * (K / 3 - 1 / 5) + 65 / 10000 else K / 3 + 11 / 1000) + 12551 / 1000000)
      / (1 - 9211 / 1000 / a))

/-- The right side of `(ae:comparison)` for the cell `C` (`z = e^t`, `K = e^{(1-b)c/(2b)}`,
level `θ`, length constant `D = Dconst C`):
```
 e^{c/((z-2)log z)} / (v(z) G_*(e^{θa})) · [D(1-b)/b + 1.000001 J/a · e^{(2θ-1/2)a}]
   + (e^{-(1-θ)a} + e^{-[1-θ(1+1/b)]a}) / v(z)
``` -/
noncomputable def compBound (C : Cell) : ℝ :=
  let z := Real.exp C.t
  let a : ℝ := C.a
  let c : ℝ := C.c
  let θ : ℝ := C.θ
  Real.exp (c / ((z - 2) * Real.log z)) / (vProd z * Gstar (Real.exp (θ * a))) *
      ((Dconst C : ℝ) * (1 - bAll) / bAll +
        1000001 / 1000000 * jR C.quad a (Real.exp ((1 - bAll) * c / (2 * bAll))) / a *
          Real.exp ((2 * θ - 1 / 2) * a))
    + (Real.exp (-(1 - θ) * a) + Real.exp (-(1 - θ * (1 + 1 / bAll)) * a)) / vProd z

/-- The two-column bound of §4.1 ("Two cells with prime input in both variables"), in
units `N/2` after multiplication by `v(z)/V_N(z)`; `h = .0001`, `Z = N^{.14}`. -/
noncomputable def colBound (C : Cell) : ℝ :=
  let z := Real.exp C.t
  let a : ℝ := C.a
  let c : ℝ := C.c
  let h : ℝ := 1 / 10000
  Real.exp (c / ((z - 2) * Real.log z)) * (1 + 1 / 10 ^ 7) ^ 2 * Real.exp (3 * h) *
      (1 + 1 / (188 / 100 * a)) / (15 / 10 * ((14 / 100 * a - 1 / 2) / 2 + 45 / 100)) *
      ((1 - bAll) / bAll + 6 * h / (94 / 100 * a))
    + 98 * Real.exp (3 * h / 2) * (1 + 3 / 100 * c / h) * c ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * a)
    + 15 / a * Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * a)
    + 2 * c * Real.exp (-(86 / 100) * a)

/-- The upper bound display of §4.2 in units `C_N N / L` (bridge, `D = .2501`) or `H_N`
(half-line, `D = .501`), with `Q = N^{.245}`, written with `G_*(Q)` and `C_2` before the
numerical bounds `G_*(Q) > .372 (log Q)^2` and `C_2 > .65`:
```
 (D(1-b)/b + 1.000001 (2.51012) e^{-.01L}/L) L² / (C_2 G_*(e^{.245 L}))
   + L²/C_2 · (e^{-.755L} + e^{-[1-.245(1+1/b)]L})
``` -/
noncomputable def tailBound (D L : ℝ) : ℝ :=
  (D * (1 - bAll) / bAll + 1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L)
      * L ^ 2 / (C2 * Gstar (Real.exp (245 / 1000 * L)))
    + L ^ 2 / C2 * (Real.exp (-(755 / 1000) * L) + Real.exp (-(1 - 245 / 1000 * (1 + 1 / bAll)) * L))

/-- Lower bound of the triangular bridge (`triangular-bridge.tex`), units `(2e^{-γ}) C_N N/L`. -/
noncomputable def bridgeLower : ℝ :=
  (112273 / 10000 - 903054 / 100000 - 216659 / 100000
    - 25 / 1000 * 980 ^ 2 * Real.exp (301 / 100 - 20 / 1000 * 980)
    - 325 / 100000 - 306 / 100000 - 66 / 100000 - 3 / 1000000 - 1 / 10000000) / 2

/-- Fine premises for `log N ≥ 42.83` in Theorem 4.1 (paper §4.1, §4.2). -/
structure AllEvenCellPremises : Prop where
  /-- Li–Shen Prop. 2.1 (the initial cell `[42.83, 43]`): with `f(x) = x(1-x)`,
  `log z = 4.0625`, the available weighted count is at least `.008 N V_N(z)/6`. -/
  avail_first : ∀ N : ℕ, Even N → (4283 / 100 : ℝ) ≤ Real.log N → Real.log N ≤ 43 →
    (8 / 1000 : ℝ) * N * VN N (Real.exp (65 / 16)) * (1 / 6) ≤ availSum N (cellWeight true)
  /-- §4.1 *Lower estimates*, all other cells: on each closed cell `[a, c]` the available
  weighted count is at least `m N V_N(z)/6` for `f(x) = x(1-x)` or `m N V_N(z)/2` for
  `f(x) = x`, `log z = t` (Li–Shen §4, with the square refund, the auxiliary quadratic margins,
  the first-power recomputations and the switched cell `[310, 315]` of §4.1). -/
  avail_lower : ∀ C ∈ allCells, C.a ≠ 4283 / 100 → ∀ N : ℕ, Even N →
    (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
    (C.m : ℝ) * N * VN N (Real.exp C.t) * (if C.quad then 1 / 6 else 1 / 2) ≤
      availSum N (cellWeight C.quad)
  /-- §4.1: `v(z) ≥ Vlo - 10^{-9}` (Li–Shen verifier's printed lower bound). -/
  v_lower : ∀ C ∈ allCells, (C.v : ℝ) ≤ vProd (Real.exp C.t)
  /-- §4.1: rounded-down table values `G_*(n) ≥ g` (16 entries, `n ≤ 1 500 000`). -/
  den_table : ∀ e ∈ gTable, (e.2 : ℝ) ≤ Gstar e.1
  /-- `(ae:comparison)`: on each ordinary cell the weighted exclusion, divided by
  `N V_N(z) L sup f`, is at most `compBound C` (arithmetic large sieve at `Q = N^θ` with
  `(ae:loss)`, the length term `D(1-b)/b`, the remainder `J`, and the cases `p ≤ Q`, `r ≤ Q`). -/
  exclusion : ∀ C ∈ allCells, C.special = false → ∀ N : ℕ, Even N →
    (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
    exclSum bAll N (cellWeight C.quad) ≤
      N * VN N (Real.exp C.t) * Real.log N * supWeight C.quad * compBound C
  /-- §4.1 *Two cells with prime input in both variables* (`[228,230]`, `[315,320]`,
  `f(x) = x`): the exclusion is at most `(N/2) (V_N(z)/v(z)) colBound C`. -/
  selberg_square : ∀ C ∈ allCells, C.special = true → ∀ N : ℕ, Even N →
    (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
    exclSum bAll N (cellWeight C.quad) ≤ N / 2 * (VN N (Real.exp C.t) / vProd (Real.exp C.t)) * colBound C
  /-- §4.2, `triangular-bridge.tex`: on `980 ≤ L ≤ 4600` the triangular weighted count is at
  least `bridgeLower · (2e^{-γ}) C_N N / L`. -/
  bridge_lower : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
    bridgeLower * (2 * Real.exp (-eulerMascheroniConstant)) * CN N * N / Real.log N ≤
      availSum N (cellWeight false)
  /-- §4.2, Li–Shen Prop. 3.1 (last subtraction): for `L ≥ 4600` the unweighted count of
  primes `p < N` with `N - p` prime or a squarefree semiprime is at least
  `.0127 (2e^{-γ}) H_N`. (The paper's value is `.0420627`; `.0127` is the coefficient reached
  by the Our-Proof Lean development, see `External/OurProof/Bridges.lean`.) -/
  halfline_lower : ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
    127 / 10000 * (2 * Real.exp (-eulerMascheroniConstant)) * H N ≤ countWith N SqfTwo
  /-- §4.2 display, triangular range (`D = .2501`, units `C_N N / L`; weights
  `(log p)(rq/N)`, the factor `log p ≤ L` is included in the display). -/
  bridge_exclusion : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
    exclSum bAll N (cellWeight false) ≤
      tailBound (2501 / 10000) (Real.log N) * CN N * N / Real.log N
  /-- §4.2 display, unweighted range (`D = .501`, units `H_N`). -/
  halfline_exclusion : ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
    (countWith N (ExclSqf bAll) : ℝ) ≤ tailBound (501 / 1000) (Real.log N) * H N

end GoldbachBelowTwo
