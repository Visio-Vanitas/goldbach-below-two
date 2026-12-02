import GoldbachBelowTwo.Distribution.TransferPP.Complete
import GoldbachBelowTwo.Lower170.Wire.Complete
import GoldbachBelowTwo.Upper170.Pos170Complete

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# End-to-end assembly of Theorem 3.12 (`1 + 1.70`, `signed_pointwise_complete`)

Assembles the full explicit-threshold theorem
`(3439258 / 10^12) · H N < D b170 N` for every even `N ≥ E 7 14000`
from:
* **Class-A external literature premises**:
  - `DirichletLNonvanishingRightOfHalf` (Dirichlet GRH, discharging `TransferPPStatement deepColumn`
    via `Distribution.TransferPP.transferPP_deep_of_dirichletZeroTheorem`),
  - `DusartBounds` (discharging `angle_field_170` via `Upper170/AngleSum/Final.lean`),
  - `MertensRSPremise` (discharging `TransferEulerDeepPremise` via `TransferEuler/Close/DeepTower.lean`
    and the deep-tower presieve bounds);
* **Class-B numerical certificates**:
  - `RowIntegralCert` + `Rows170PPRealization` (190 rows + `roughCount`),
  - `MicroSubintervalCert` (20 band-15 micro-subintervals),
  - `Pos170ReplayCert` (15,629 positive angular patterns),
  - `ChanOrderedSieveCert` (Chan 8-layer ordered upper sieve matching `Bad170.badPrice_eq`).

`Pos170Premises.rest_upper` (nonpositive-pattern completeness across all 32,044 angular patterns
and the square-divisor exception bound) is discharged unconditionally in Lean with zero external
premises (`Upper170.RestUpper.restSum_le`).
-/

namespace GoldbachBelowTwo

open GoldbachBelowTwo.Distribution
open GoldbachBelowTwo.Distribution.TransferPP
open GoldbachBelowTwo.Distribution.TransferEuler.Inputs
open GoldbachBelowTwo.Lower170.Wire
open GoldbachBelowTwo.Lower170.Wire.Transfer
open GoldbachBelowTwo.Upper170

/-- **Complete Theorem 3.12 (`1 + 1.70` explicit threshold)**:
for every even `N ≥ E 7 14000`, `(3439258 / 10^12) · H N < D b170 N`, assembled from
GRH (`DirichletLNonvanishingRightOfHalf`), `DusartBounds`, `MertensRSPremise`, and the
Class-B numerical certificates (`RowIntegralCert`, `Rows170PPRealization`,
`MicroSubintervalCert`, `Pos170ReplayCert`, `ChanOrderedSieveCert`). -/
theorem signed_pointwise_complete
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hD : DusartBounds)
    (hM : MertensRSPremise)
    (cRow : RowIntegralCert)
    (hRowRem : Rows170PPRealization w₀Deep cRow.θR cRow.θ cRow.θ2001₁ cRow.θ2001₀
      cRow.w₁ cRow.w₂ cRow.D₂ cRow.D₃ cRow.D₄)
    (cMic : MicroSubintervalCert)
    (cPat : Pos170ReplayCert)
    (cEx : ChanOrderedSieveCert)
    (N : ℕ) (hN : Even N) (hN0 : E 7 14000 ≤ N) :
    (3439258 / 10 ^ 12 : ℝ) * H N < D b170 N :=
  let hPP : TransferPPStatement deepColumn := transferPP_deep_of_dirichletZeroTheorem hGRH
  signed_pointwise_of_upper170_certs
    (rows170Premises_of_transfer hM hPP cRow hRowRem)
    (rows170Premises_of_transfer_eRow_le hM hPP cRow hRowRem)
    hD hM hPP cMic cPat cEx N hN hN0

end GoldbachBelowTwo
