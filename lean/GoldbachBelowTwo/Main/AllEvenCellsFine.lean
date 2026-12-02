import GoldbachBelowTwo.External.AllEvenCellPremisesFine
import GoldbachBelowTwo.Main.AllEvenVLowerAll

/-!
# `AllEvenCellPremisesFine → AllEvenCellPremises`

The only change is `v_lower`, proved by `v_lower_of` from `dusart` and `v_band`.
-/

namespace GoldbachBelowTwo

/-- The old fine premises from the narrower ones. -/
theorem allEvenCellPremises_of_fine' (P : AllEvenCellPremisesFine) : AllEvenCellPremises where
  avail_first := P.avail_first
  avail_lower := P.avail_lower
  v_lower := v_lower_all P.dusart P.v_band
  den_table := P.den_table
  exclusion := P.exclusion
  selberg_square := P.selberg_square
  bridge_lower := P.bridge_lower
  halfline_lower := P.halfline_lower
  bridge_exclusion := P.bridge_exclusion
  halfline_exclusion := P.halfline_exclusion

end GoldbachBelowTwo
