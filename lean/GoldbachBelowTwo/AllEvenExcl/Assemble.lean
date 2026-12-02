import GoldbachBelowTwo.AllEvenExcl.HalfLine
import GoldbachBelowTwo.AllEvenExcl.Bridge
import GoldbachBelowTwo.External.AllEvenCellPremisesFine

/-!
# `AllEvenCellPremisesFine` with `halfline_exclusion` derived

`AllEvenCellPremisesExcl` is `AllEvenCellPremisesFine` with the fields `halfline_exclusion`
and `bridge_exclusion` replaced by the inputs `HalfLineExclPremises` / `BridgeExclPremises`
(Rosser–Schoenfeld (3.6) and the length sums `D = .501` (constant weight) and `D = .2501`
(linear weight)). The large sieve, the `G_N`/`G_*` cancellation and all arithmetic are proved.
-/

namespace GoldbachBelowTwo.AllEvenExcl

open AllEvenCells Real

/-- Fine premises with `halfline_exclusion`, `bridge_exclusion` replaced by their inputs. -/
structure AllEvenCellPremisesExcl : Prop where
  avail_first : ∀ N : ℕ, Even N → (4283 / 100 : ℝ) ≤ Real.log N → Real.log N ≤ 43 →
    (8 / 1000 : ℝ) * N * VN N (Real.exp (65 / 16)) * (1 / 6) ≤ availSum N (cellWeight true)
  avail_lower : ∀ C ∈ allCells, C.a ≠ 4283 / 100 → ∀ N : ℕ, Even N →
    (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
    (C.m : ℝ) * N * VN N (Real.exp C.t) * (if C.quad then 1 / 6 else 1 / 2) ≤
      availSum N (cellWeight C.quad)
  dusart : DusartMertensPremise
  v_band : ∀ C ∈ allCells, 103 / 8 ≤ C.t → C.t ≤ 18 → (C.v : ℝ) ≤ vProd (Real.exp C.t)
  den_table : ∀ e ∈ gTable, (e.2 : ℝ) ≤ Gstar e.1
  exclusion : ∀ C ∈ allCells, C.special = false → ∀ N : ℕ, Even N →
    (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
    exclSum bAll N (cellWeight C.quad) ≤
      N * VN N (Real.exp C.t) * Real.log N * supWeight C.quad * compBound C
  selberg_square : ∀ C ∈ allCells, C.special = true → ∀ N : ℕ, Even N →
    (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
    exclSum bAll N (cellWeight C.quad) ≤ N / 2 * (VN N (Real.exp C.t) / vProd (Real.exp C.t)) * colBound C
  bridge_lower : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
    bridgeLower * (2 * Real.exp (-eulerMascheroniConstant)) * CN N * N / Real.log N ≤
      availSum N (cellWeight false)
  halfline_lower : ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
    127 / 10000 * (2 * Real.exp (-eulerMascheroniConstant)) * H N ≤ countWith N SqfTwo
  /-- Rosser–Schoenfeld (3.6) and the length sum `D = .2501`. -/
  bridge_inputs : BridgeExclPremises
  /-- Rosser–Schoenfeld (3.6) and the length sum `D = .501`. -/
  halfline_inputs : HalfLineExclPremises

/-- The fine premises, with `halfline_exclusion` and `bridge_exclusion` proved. -/
theorem allEvenCellPremisesFine_of_excl (P : AllEvenCellPremisesExcl) :
    AllEvenCellPremisesFine where
  avail_first := P.avail_first
  avail_lower := P.avail_lower
  dusart := P.dusart
  v_band := P.v_band
  den_table := P.den_table
  exclusion := P.exclusion
  selberg_square := P.selberg_square
  bridge_lower := P.bridge_lower
  halfline_lower := P.halfline_lower
  bridge_exclusion := bridge_exclusion_of P.bridge_inputs
  halfline_exclusion := halfline_exclusion_of P.halfline_inputs

end GoldbachBelowTwo.AllEvenExcl
