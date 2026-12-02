import GoldbachBelowTwo.Distribution.TransferPP.CaseOne
import GoldbachBelowTwo.Distribution.TransferPP.MultiBox

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Final assembly of `TransferPPDeepPremise` (Lemma `transfer-pp`, deep column)

Layer 4: assembles `CaseOne.transferPP_deep_caseOne` (`C.k = 1`) and
`MultiBox.transferPP_deep_multi` (`2 ≤ C.k ≤ 20900`) into:
* `transferPP_deep_of_dirichletZeroTheorem : DirichletZeroTheorem → TransferPPStatement deepColumn`
* `transferPPDeepPremise : TransferPPDeepPremise`

Both are proved unconditionally from `DirichletZeroTheorem` alone (with zero extra premises,
zero `sorry`, and standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
-/

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution

/-- **Lemma `transfer-pp` (deep column)** proved unconditionally from `DirichletZeroTheorem`. -/
theorem transferPP_deep_of_dirichletZeroTheorem :
    DirichletZeroTheorem → TransferPPStatement deepColumn := by
  intro hZ N C _hEven hN hk1 hkmax hmin hwalls _hslopes hadm hnorm
  by_cases h1 : C.k = 1
  · exact transferPP_deep_caseOne hZ hN h1 hadm hnorm
  · exact transferPP_deep_multi hZ hN (by clear hN; omega) hkmax hmin hwalls hadm hnorm

/-- Closes `Statements.TransferPPDeepPremise` unconditionally. -/
theorem transferPPDeepPremise : TransferPPDeepPremise :=
  fun hZ _ => transferPP_deep_of_dirichletZeroTheorem hZ

end GoldbachBelowTwo.Distribution.TransferPP
