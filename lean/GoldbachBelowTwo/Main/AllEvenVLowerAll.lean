import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C01
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C02
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C03
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C04
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C05
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C06
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C07
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C08
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C09
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C10
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C11
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C12
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C13
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C14
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C15
import GoldbachBelowTwo.Main.AllEvenVLowerCheck.C16

/-! All 1,904 cells pass `vCellOK` (16 kernel chunks); `v_lower` from the narrow premises. -/

namespace GoldbachBelowTwo

open AllEvenCells

theorem allCells_vOK : allCells.all vCellOK = true := by
  simp only [allCells, List.all_append, cells01_vOK, cells02_vOK, cells03_vOK, cells04_vOK,
    cells05_vOK, cells06_vOK, cells07_vOK, cells08_vOK, cells09_vOK, cells10_vOK, cells11_vOK,
    cells12_vOK, cells13_vOK, cells14_vOK, cells15_vOK, cells16_vOK, Bool.and_self]

/-- **`v_lower`** for all cells from Dusart's Mertens product and the band `12.875 ≤ log z ≤ 18`. -/
theorem v_lower_all (hD : DusartMertensPremise)
    (hband : ∀ C ∈ allCells, 103 / 8 ≤ C.t → C.t ≤ 18 → (C.v : ℝ) ≤ vProd (Real.exp C.t)) :
    ∀ C ∈ allCells, (C.v : ℝ) ≤ vProd (Real.exp C.t) :=
  v_lower_of hD allCells_vOK hband

end GoldbachBelowTwo
