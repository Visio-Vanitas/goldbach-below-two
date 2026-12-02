import GoldbachBelowTwo.Certificates.SignedWeight.Data

/-!
# The signed sieve weight of paper §2.6

Faithful transcription of `raw_weight` in `work/below170/weights/advance-replay.py`
(the function the manifest `advance-official-manifest.py` uses for `greatest_good = 18`
over the `actual_good_patterns = 350`), on the rows of `advance-actual-seed.json`
(exported to `Data.lean`).

* `logRatio N p = log p / log N`, `bandLabel N p ∈ {0,…,24}` its band: the number of the
  band starts `e_1 < … < e_24` (`e_24 = .41175`) that are `≤ log p / log N`; so band `i` is
  `[e_i, e_{i+1})` and band 24 is `[.41175, ∞)`.
* `IsRough N m` : `m > 1` and every prime factor `ℓ` has `log ℓ / log N ≥ 100/1149`
  (i.e. `ℓ ≥ N^{100/1149}` for `N > 1`). The weighted sum of §2.6 / (eq:twelve) runs over
  primes `p` with `N - p > 1` rough; a non-rough remainder is not in the sifted set and
  gets weight `0`.
* `patternUnits l` : the weight (times `weightDen = 10^7`) of a label pattern `l`, exactly as
  `raw_weight`: start `18`, subtract the coefficient of row `2001` if label `0` occurs, add
  the coefficient of every unordered subset of `1..4` positions with labels `< 16`, of every
  unordered pair of positions in the coarse partition `par` (keys `100 + par t`), and of every
  single position with label in `[16, 24)`.
* `signedWeight N m` : `patternUnits / 10^7` on the labels of the *distinct* prime factors of a
  rough `m` (paper §2.4 (eq:twelve) counts distinct prime divisors; repeated prime factors go
  to the square-divisor error), and `0` otherwise.

The weight is *signed* (not clipped at `0`) and *does not include* the twenty band-15
subinterval deductions: those are nonnegative and are charged separately (`Cert.microCharge`
in `positive_upper`, via `max (w - d) 0 + d ≥ max w 0`), so the row sum `R = Cert.rowsLower`
is the sum of exactly this weight.
-/

open Real

namespace GoldbachBelowTwo.SignedWeight

/-- The `i`-th band start `e_i` (`e_0 = 100/1149`, …, `e_24 = .41175`). -/
def bandStart (i : ℕ) : ℚ := bandStarts.getD i 0

/-- Roughness cutoff exponent `100/1149` (`= e_0`). -/
def roughExp : ℚ := 100 / 1149

theorem bandStart_zero : bandStart 0 = roughExp := by decide +kernel

theorem bandStart_24 : bandStart 24 = 41175 / 100000 := by decide +kernel

/-- The band starts are strictly increasing. -/
theorem bandStarts_sorted : bandStarts.Pairwise (· < ·) := by decide +kernel

/-- Logarithmic size `log p / log N`. -/
noncomputable def logRatio (N p : ℕ) : ℝ := Real.log p / Real.log N

open Classical in
/-- Band label of `p` (`0..24`): the number of band starts `e_1,…,e_24` below `log p / log N`. -/
noncomputable def bandLabel (N p : ℕ) : ℕ :=
  ((Finset.range 24).filter (fun k => ((bandStart (k + 1) : ℚ) : ℝ) ≤ logRatio N p)).card

/-- `m > 1` and all prime factors of `m` are at least `N ^ (100/1149)` (in `log_N` scale). -/
def IsRough (N m : ℕ) : Prop :=
  1 < m ∧ ∀ ℓ ∈ m.primeFactors, ((roughExp : ℚ) : ℝ) ≤ logRatio N ℓ

/-- Labels of the distinct prime factors of `m`. -/
noncomputable def labels (N m : ℕ) : List ℕ :=
  m.primeFactorsList.dedup.map (bandLabel N)

/-- Signed coefficient (numerator over `weightDen`) of the row with key `key`; rows with
the same key add up (as `Counter` does in the replay); absent keys give `0`. -/
def coeff (key : List ℕ) : ℤ :=
  ((signedRows.filter (fun r => decide (r.1 = key))).map Prod.snd).sum

/-- Coarse partition `par` of the labels `0..15` (`advance-replay.py`). -/
def coarsePar : List ℕ := [0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Coarse label `100 + par t`. -/
def coarseKey (t : ℕ) : ℕ := 100 + coarsePar.getD t 0

/-- The weight of a label pattern, times `weightDen` (= `raw_weight` before `max (·) 0`). -/
def patternUnits (l : List ℕ) : ℤ :=
  let s := l.insertionSort (· ≤ ·)
  let tagged := s.filter (fun x => decide (x < 16))
  18 * (weightDen : ℤ)
    - (if 0 ∈ s then coeff [2001] else 0)
    + ([1, 2, 3, 4].map fun t => ((tagged.sublistsLen t).map coeff).sum).sum
    + (((tagged.map coarseKey).sublistsLen 2).map coeff).sum
    + ((s.filter (fun j => decide (16 ≤ j ∧ j < 24))).map fun j => coeff [j]).sum

open Classical in
/-- The signed sieve weight of §2.6 attached to the remainder `m = N - p`. -/
noncomputable def signedWeight (N m : ℕ) : ℝ :=
  if IsRough N m then (patternUnits (labels N m) : ℝ) / (weightDen : ℝ) else 0

end GoldbachBelowTwo.SignedWeight
