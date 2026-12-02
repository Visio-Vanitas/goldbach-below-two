import GoldbachBelowTwo.External.AllEvenCellPremises
import GoldbachBelowTwo.External.MertensDusart

/-!
# Narrower fine premises for the finite range of Theorem 4.1 (paper §4.1–§4.2)

Same as `AllEvenCellPremises`, except that `v_lower` (`v(z) ≥ Vlo` on all 1,904 cells) is
replaced by
* `dusart` : Dusart's explicit Mertens product (Ramanujan J. 45 (2018), Thm 5.9), and
* `v_band` : `v(z) ≥ Vlo` only on the 218 cells with `12.875 ≤ log z ≤ 18`, where the Li–Shen
  values come from an exact sieve up to `e^{18}` and are above Dusart's bound.
The other 1,686 cells are proved in `Main/AllEvenVLower.lean` (kernel-checked prime products
for `log z ≤ 10.375`, Dusart + twin product otherwise). See `allEvenCellPremises_of_fine'` in
`Main/AllEvenCellsFine.lean`.
-/

namespace GoldbachBelowTwo

open AllEvenCells Real

/-- Fine premises with `v_lower` narrowed to the band `12.875 ≤ log z ≤ 18`. -/
structure AllEvenCellPremisesFine : Prop where
  avail_first : ∀ N : ℕ, Even N → (4283 / 100 : ℝ) ≤ Real.log N → Real.log N ≤ 43 →
    (8 / 1000 : ℝ) * N * VN N (Real.exp (65 / 16)) * (1 / 6) ≤ availSum N (cellWeight true)
  avail_lower : ∀ C ∈ allCells, C.a ≠ 4283 / 100 → ∀ N : ℕ, Even N →
    (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
    (C.m : ℝ) * N * VN N (Real.exp C.t) * (if C.quad then 1 / 6 else 1 / 2) ≤
      availSum N (cellWeight C.quad)
  /-- Dusart (2018), Theorem 5.9 (lower half). -/
  dusart : DusartMertensPremise
  /-- Li–Shen exact sieve volumes, only for `12.875 ≤ log z ≤ 18` (218 of 1,904 cells). -/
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
  bridge_exclusion : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
    exclSum bAll N (cellWeight false) ≤
      tailBound (2501 / 10000) (Real.log N) * CN N * N / Real.log N
  halfline_exclusion : ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
    (countWith N (ExclSqf bAll) : ℝ) ≤ tailBound (501 / 1000) (Real.log N) * H N

end GoldbachBelowTwo
