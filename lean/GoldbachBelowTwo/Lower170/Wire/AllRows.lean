import GoldbachBelowTwo.Lower170.Wire.AllRows.PresieveLower
import GoldbachBelowTwo.Lower170.Wire.AllRows.RoughCount
import GoldbachBelowTwo.Lower170.Wire.AllRows.Row2001
import GoldbachBelowTwo.Lower170.Wire.AllRows.MarkedRows
import GoldbachBelowTwo.Lower170.Wire.AllRows.CoarseRows
import GoldbachBelowTwo.Lower170.Wire.AllRows.Table1Buchstab

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Master presieved linear-sieve wiring for ALL 190 rows of `Rows170.rows` plus `roughCount`

Extends `Wire/Rows170Three.lean` from rows `[0]`, `[1]`, `[2]` to the entire `1 + 1.70`
certificate:

| Class | Count | Sign | Sieve / reduction |
|---|---:|---:|---|
| `roughCount` | 1 | `+1` | Presieved lower sieve (`w₀ = 2^50`) on `shiftedSet N` (`RoughCount.lean`) |
| `RowClass.markedNeg` | 102 | `-1` | Presieved upper sieve (`w₀ = 2^50`), exact `keyUpperExp` (`MarkedRows.lean`) |
| `RowClass.markedPos` | 76 | `+1` | Presieved lower sieve (`w₀ = 2^50`), zero `exc` cost (`MarkedRows.lean`) |
| `RowClass.table1` | 8 | `+1` | Two-stage Buchstab presieved lower–upper–lower (`Table1Buchstab.lean`) |
| `RowClass.coarsePairPos` | 3 | `+1` | Coarse-pair swap + presieved lower sieve (`CoarseRows.lean`) |
| `RowClass.roughDiff` | 1 | `+1` | Exact `roughCountBand1 - roughCount` presieved difference (`Row2001.lean`) |

All five row-class invariants (signs, `MarkedKey`/`CoarsePairKey`/`[2001]`, Table-1 membership,
exact counts `102 + 76 + 8 + 3 + 1 = 190`, and `keyUpperExp ≤ 379 / 800` on `markedNeg`) are
proved by `decide +kernel`.

`rows170Premises_of_allRows` (and its uniform-`θ` corollary `rows170Premises_of_allRows_uniform`)
reduces `Rows170Premises` completely to `MertensRSPremise`, per-class `remainder` (distribution)
and `mainTerm` (integral transfer) statements, enclosures, and the error budget.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

section Classification

/-- Exhaustive classification of the 190 rows of `Rows170.rows`. -/
inductive RowClass
  | markedNeg
  | markedPos
  | table1
  | coarsePairPos
  | roughDiff
  deriving DecidableEq, Repr

/-- Whether `key` is one of the 8 replaced double-marked keys in `Rows170.table1`. -/
def isTable1Key (key : List ℕ) : Bool :=
  Rows170.table1.any (fun t => decide (t.1 = key))

/-- Computable classifier for every row of `Rows170.rows`. -/
def classifyRow (r : Rows170.Row) : RowClass :=
  if r.1 = [2001] then .roughDiff
  else if r.1.all (fun x => decide (100 ≤ x)) then .coarsePairPos
  else if isTable1Key r.1 then .table1
  else if r.sign = -1 then .markedNeg
  else .markedPos

instance (key : List ℕ) : Decidable (MarkedKey key) := by
  unfold MarkedKey; infer_instance

instance (key : List ℕ) : Decidable (CoarsePairKey key) := by
  unfold CoarsePairKey; infer_instance

/-- All 102 `markedNeg` rows have `sign = -1` and satisfy `MarkedKey`. -/
theorem rows170_markedNeg_spec :
    ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → r.sign = -1 ∧ MarkedKey r.1 := by
  decide +kernel

/-- All 76 `markedPos` rows have `sign = +1` and satisfy `MarkedKey`. -/
theorem rows170_markedPos_spec :
    ∀ r ∈ Rows170.rows, classifyRow r = .markedPos → r.sign = 1 ∧ MarkedKey r.1 := by
  decide +kernel

/-- All 8 `table1` rows have `sign = +1`, satisfy `MarkedKey` with length 2, and belong to
`Rows170.table1`. -/
theorem rows170_table1_spec :
    ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      r.sign = 1 ∧ MarkedKey r.1 ∧ r.1.length = 2 ∧ r.1 ∈ Rows170.table1.map Prod.fst := by
  decide +kernel

/-- All 3 `coarsePairPos` rows have `sign = +1` and satisfy `CoarsePairKey`. -/
theorem rows170_coarsePairPos_spec :
    ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos → r.sign = 1 ∧ CoarsePairKey r.1 := by
  decide +kernel

/-- The unique `roughDiff` row has `sign = +1` and key `[2001]`. -/
theorem rows170_roughDiff_spec :
    ∀ r ∈ Rows170.rows, classifyRow r = .roughDiff → r.sign = 1 ∧ r.1 = [2001] := by
  decide +kernel

/-- Exact maximum band upper-endpoint sum across all 102 negative marked rows (`[1, 2, 10]`). -/
theorem rows170_markedNeg_maxUpperExp :
    ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → keyUpperExp r.1 ≤ 379 / 800 := by
  decide +kernel

theorem rows170_count_markedNeg :
    (Rows170.rows.filter (fun r => decide (classifyRow r = .markedNeg))).length = 102 := by
  decide +kernel

theorem rows170_count_markedPos :
    (Rows170.rows.filter (fun r => decide (classifyRow r = .markedPos))).length = 76 := by
  decide +kernel

theorem rows170_count_table1 :
    (Rows170.rows.filter (fun r => decide (classifyRow r = .table1))).length = 8 := by
  decide +kernel

theorem rows170_count_coarsePairPos :
    (Rows170.rows.filter (fun r => decide (classifyRow r = .coarsePairPos))).length = 3 := by
  decide +kernel

theorem rows170_count_roughDiff :
    (Rows170.rows.filter (fun r => decide (classifyRow r = .roughDiff))).length = 1 := by
  decide +kernel

end Classification

section MasterWiring

/-- Assemble the `hRow` family of `rows170Premises_of_theory` from the 5 row-class families. -/
noncomputable def rowFamily_all {rowIntegral η δ : List ℕ → ℝ}
    (hNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg →
      SieveDecomp (rowSum r.1) (-1) (rowIntegral r.1) (η r.1) (δ r.1))
    (hPos : ∀ r ∈ Rows170.rows, classifyRow r = .markedPos →
      SieveDecomp (rowSum r.1) 1 (rowIntegral r.1) (η r.1) (δ r.1))
    (hTab1 : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      SieveDecomp (rowSum r.1) 1 (rowIntegral r.1) (η r.1) (δ r.1))
    (hCoarse : ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos →
      SieveDecomp (rowSum r.1) 1 (rowIntegral r.1) (η r.1) (δ r.1))
    (h2001 : SieveDecomp (rowSum [2001]) 1 (rowIntegral [2001]) (η [2001]) (δ [2001])) :
    ∀ r ∈ Rows170.rows,
      SieveDecomp (rowSum r.1) (r.sign : ℝ) (rowIntegral r.1) (η r.1) (δ r.1) := by
  intro r hr
  cases hc : classifyRow r with
  | markedNeg =>
    have hs : (r.sign : ℝ) = -1 := by exact_mod_cast (rows170_markedNeg_spec r hr hc).1
    rw [hs]; exact hNeg r hr hc
  | markedPos =>
    have hs : (r.sign : ℝ) = 1 := by exact_mod_cast (rows170_markedPos_spec r hr hc).1
    rw [hs]; exact hPos r hr hc
  | table1 =>
    have hs : (r.sign : ℝ) = 1 := by exact_mod_cast (rows170_table1_spec r hr hc).1
    rw [hs]; exact hTab1 r hr hc
  | coarsePairPos =>
    have hs : (r.sign : ℝ) = 1 := by exact_mod_cast (rows170_coarsePairPos_spec r hr hc).1
    rw [hs]; exact hCoarse r hr hc
  | roughDiff =>
    have hsp := rows170_roughDiff_spec r hr hc
    have hs : (r.sign : ℝ) = 1 := by exact_mod_cast hsp.1
    rw [hs, hsp.2]; exact h2001

/-- **Master wiring theorem for `Rows170Premises`**: covers ALL 190 rows of `Rows170.rows` plus
`roughCount`, reducing `Rows170Premises` to `MertensRSPremise`, level/cutoff admissibility,
per-class `remainder` (distribution) and `mainTerm` (integral transfer) statements, enclosures,
and the error budget. -/
noncomputable def rows170Premises_of_allRows
    (eRow : ℝ) (roughIntegral ηR δR : ℝ) (rowIntegral η δ : List ℕ → ℝ)
    (hM : MertensRSPremise)
    -- Level exponents for `roughCount`, single-stage marked/coarse rows, and row `[2001]`
    (θR : ℝ) (θ : List ℕ → ℝ)
    (hθNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg →
      ((keyUpperExp r.1 : ℚ) : ℝ) + 100 / 1149 ≤ θ r.1)
    (θ2001₁ : ℝ) {θ2001₀ : ℝ} (hθ2001₀ : (100 : ℝ) / 1149 ≤ θ2001₀)
    -- Cutoffs and levels for the 8 Table-1 two-stage Buchstab rows
    (w₁ : List ℕ → ℕ → Finset ℕ → ℝ)
    (w₂ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : List ℕ → ℕ → Finset ℕ → ℝ)
    (D₃ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ)
    (D₄ : List ℕ → ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, 1 < w₁ r.1 N S)
    (hD₂ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, 0 < D₂ r.1 N S)
    (hw₂ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S), 1 < w₂ r.1 N S q)
    (hD₃ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S),
        min (w₂ r.1 N S q) (q : ℝ) ≤ D₃ r.1 N S q)
    (hD₄ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S),
        ∀ ℓ ∈ siftPrimesIco N (w₂ r.1 N S q) q, 0 < D₄ r.1 N S q ℓ)
    -- (1) `roughCount`
    (remRough : ∀ N, InRange N →
      |wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
        (lamRoughLower w₀ (fun n => (n : ℝ) ^ θR) N)| ≤ δR * H N)
    (mainRough : ∀ N, InRange N →
      (roughIntegral - (ηR - ηx)) * H N ≤ mainRoughLower (1 / 1000) (fun n => (n : ℝ) ^ θR) N)
    -- (2) Negative marked rows (102 rows: 16 single + 86 triple)
    (remMarkedNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → ∀ N, InRange N →
      |∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD (θ r.1)) N S)| ≤ δ r.1 * H N)
    (mainMarkedNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → ∀ N, InRange N →
      ∑ S ∈ markedFam r.1 N, mainPre (1 / 1000) (levelD (θ r.1)) N S
        ≤ -((rowIntegral r.1 - (η r.1 - ηx)) * H N))
    -- (3) Positive standard marked rows (76 rows: 75 double + `[0, 0, 0, 1]`)
    (remMarkedPos : ∀ r ∈ Rows170.rows, classifyRow r = .markedPos → ∀ N, InRange N →
      |∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD (θ r.1)) N S)| ≤ δ r.1 * H N)
    (mainMarkedPos : ∀ r ∈ Rows170.rows, classifyRow r = .markedPos → ∀ N, InRange N →
      (rowIntegral r.1 - η r.1) * H N ≤
        ∑ S ∈ markedFam r.1 N, mainPreLower (1 / 1000) (levelD (θ r.1)) N S)
    -- (4) Table-1 double-marked rows (8 rows: second Buchstab step)
    (remTab1 : ∀ r ∈ Rows170.rows, classifyRow r = .table1 → ∀ N, InRange N →
      |∑ S ∈ markedFam r.1 N,
        remTable1 w₀ (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1) N S| ≤ δ r.1 * H N)
    (mainTab1 : ∀ r ∈ Rows170.rows, classifyRow r = .table1 → ∀ N, InRange N →
      (rowIntegral r.1 - η r.1) * H N ≤
        ∑ S ∈ markedFam r.1 N,
          mainTable1 (1 / 1000) (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1) N S)
    -- (5) Coarse-pair rows (3 rows: `[100,101]`, `[101,101]`, `[101,102]`, sign `+1`)
    (remCoarsePos : ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos → ∀ N, InRange N →
      |∑ S ∈ coarseFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD (θ r.1)) N S)| ≤ δ r.1 * H N)
    (mainCoarsePos : ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos → ∀ N, InRange N →
      (rowIntegral r.1 - η r.1) * H N ≤
        ∑ S ∈ coarseFam r.1 N, mainPreLower (1 / 1000) (levelD (θ r.1)) N S)
    -- (6) Roughness-difference row `[2001]`
    (rem2001 : ∀ N, InRange N →
      |rem2001Pre w₀ (fun n => (n : ℝ) ^ θ2001₁) (fun n => (n : ℝ) ^ θ2001₀) N|
        ≤ δ [2001] * H N)
    (main2001 : ∀ N, InRange N →
      (rowIntegral [2001] - (η [2001] - ηx)) * H N ≤
        main2001Pre (1 / 1000) (fun n => (n : ℝ) ^ θ2001₁) (fun n => (n : ℝ) ^ θ2001₀) N)
    -- Enclosures & error budget
    (encRough : (Rows170.roughPrice : ℝ) ≤ roughIntegral)
    (encRow : ∀ r ∈ Rows170.rows, (r.price : ℝ) ≤ rowIntegral r.1)
    (budget : 18 * (ηR + δR) + (Rows170.rows.map fun r => (r.amp : ℝ) * (η r.1 + δ r.1)).sum
      ≤ 18 * eRow) :
    Rows170Premises :=
  rows170Premises_of_theory eRow roughIntegral ηR δR rowIntegral η δ
    (roughPreAt hM θR roughIntegral ηR δR remRough mainRough)
    (rowFamily_all
      (fun r hr hc => rowPreUpperAt r.1 (rows170_markedNeg_spec r hr hc).2 hM
        (hθNeg r hr hc) rowIntegral η δ (remMarkedNeg r hr hc) (mainMarkedNeg r hr hc))
      (fun r hr hc => rowPreLowerAt r.1 (rows170_markedPos_spec r hr hc).2 hM
        (θ r.1) rowIntegral η δ (remMarkedPos r hr hc) (mainMarkedPos r hr hc))
      (fun r hr hc => table1RowPreAt r.1 (rows170_table1_spec r hr hc).2.1 hM
        (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1)
        (hw₁ r hr hc) (hD₂ r hr hc) (hw₂ r hr hc) (hD₃ r hr hc) (hD₄ r hr hc)
        rowIntegral η δ (remTab1 r hr hc) (mainTab1 r hr hc))
      (fun r hr hc => coarseRowPreLowerAt r.1 (rows170_coarsePairPos_spec r hr hc).2 hM
        (θ r.1) rowIntegral η δ (remCoarsePos r hr hc) (mainCoarsePos r hr hc))
      (row2001PreAt hM θ2001₁ hθ2001₀ rowIntegral η δ rem2001 main2001))
    encRough encRow budget

/-- Uniform-`θ` specialization of `rows170Premises_of_allRows`: a single distribution exponent
`θ ≥ 379 / 800 + 100 / 1149` (e.g. `θ = 4 / 7`) automatically discharges all upper-sieve level
conditions across all 102 negative marked rows and row `[2001]`. -/
noncomputable def rows170Premises_of_allRows_uniform
    (eRow : ℝ) (roughIntegral ηR δR : ℝ) (rowIntegral η δ : List ℕ → ℝ)
    (hM : MertensRSPremise) {θ : ℝ} (hθ : (379 : ℝ) / 800 + 100 / 1149 ≤ θ)
    (w₁ : List ℕ → ℕ → Finset ℕ → ℝ)
    (w₂ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : List ℕ → ℕ → Finset ℕ → ℝ)
    (D₃ : List ℕ → ℕ → Finset ℕ → ℕ → ℝ)
    (D₄ : List ℕ → ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, 1 < w₁ r.1 N S)
    (hD₂ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, 0 < D₂ r.1 N S)
    (hw₂ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S), 1 < w₂ r.1 N S q)
    (hD₃ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S),
        min (w₂ r.1 N S q) (q : ℝ) ≤ D₃ r.1 N S q)
    (hD₄ : ∀ r ∈ Rows170.rows, classifyRow r = .table1 →
      ∀ N, InRange N → ∀ S ∈ markedFam r.1 N, ∀ q ∈ siftPrimesGe N (w₁ r.1 N S),
        ∀ ℓ ∈ siftPrimesIco N (w₂ r.1 N S q) q, 0 < D₄ r.1 N S q ℓ)
    (remRough : ∀ N, InRange N →
      |wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
        (lamRoughLower w₀ (fun n => (n : ℝ) ^ θ) N)| ≤ δR * H N)
    (mainRough : ∀ N, InRange N →
      (roughIntegral - (ηR - ηx)) * H N ≤ mainRoughLower (1 / 1000) (fun n => (n : ℝ) ^ θ) N)
    (remMarkedNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → ∀ N, InRange N →
      |∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ r.1 * H N)
    (mainMarkedNeg : ∀ r ∈ Rows170.rows, classifyRow r = .markedNeg → ∀ N, InRange N →
      ∑ S ∈ markedFam r.1 N, mainPre (1 / 1000) (levelD θ) N S
        ≤ -((rowIntegral r.1 - (η r.1 - ηx)) * H N))
    (remMarkedPos : ∀ r ∈ Rows170.rows, classifyRow r = .markedPos → ∀ N, InRange N →
      |∑ S ∈ markedFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD θ) N S)| ≤ δ r.1 * H N)
    (mainMarkedPos : ∀ r ∈ Rows170.rows, classifyRow r = .markedPos → ∀ N, InRange N →
      (rowIntegral r.1 - η r.1) * H N ≤
        ∑ S ∈ markedFam r.1 N, mainPreLower (1 / 1000) (levelD θ) N S)
    (remTab1 : ∀ r ∈ Rows170.rows, classifyRow r = .table1 → ∀ N, InRange N →
      |∑ S ∈ markedFam r.1 N,
        remTable1 w₀ (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1) N S| ≤ δ r.1 * H N)
    (mainTab1 : ∀ r ∈ Rows170.rows, classifyRow r = .table1 → ∀ N, InRange N →
      (rowIntegral r.1 - η r.1) * H N ≤
        ∑ S ∈ markedFam r.1 N,
          mainTable1 (1 / 1000) (w₁ r.1) (w₂ r.1) (D₂ r.1) (D₃ r.1) (D₄ r.1) N S)
    (remCoarsePos : ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos → ∀ N, InRange N →
      |∑ S ∈ coarseFam r.1 N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD θ) N S)| ≤ δ r.1 * H N)
    (mainCoarsePos : ∀ r ∈ Rows170.rows, classifyRow r = .coarsePairPos → ∀ N, InRange N →
      (rowIntegral r.1 - η r.1) * H N ≤
        ∑ S ∈ coarseFam r.1 N, mainPreLower (1 / 1000) (levelD θ) N S)
    (rem2001 : ∀ N, InRange N →
      |rem2001Pre w₀ (fun n => (n : ℝ) ^ θ) (fun n => (n : ℝ) ^ θ) N|
        ≤ δ [2001] * H N)
    (main2001 : ∀ N, InRange N →
      (rowIntegral [2001] - (η [2001] - ηx)) * H N ≤
        main2001Pre (1 / 1000) (fun n => (n : ℝ) ^ θ) (fun n => (n : ℝ) ^ θ) N)
    (encRough : (Rows170.roughPrice : ℝ) ≤ roughIntegral)
    (encRow : ∀ r ∈ Rows170.rows, (r.price : ℝ) ≤ rowIntegral r.1)
    (budget : 18 * (ηR + δR) + (Rows170.rows.map fun r => (r.amp : ℝ) * (η r.1 + δ r.1)).sum
      ≤ 18 * eRow) :
    Rows170Premises :=
  rows170Premises_of_allRows eRow roughIntegral ηR δR rowIntegral η δ hM θ (fun _ => θ)
    (fun r hr hc => by
      have hmax : ((keyUpperExp r.1 : ℚ) : ℝ) ≤ ((379 / 800 : ℚ) : ℝ) :=
        Rat.cast_le.mpr (rows170_markedNeg_maxUpperExp r hr hc)
      push_cast at hmax
      linarith)
    θ (by linarith)
    w₁ w₂ D₂ D₃ D₄ hw₁ hD₂ hw₂ hD₃ hD₄
    remRough mainRough remMarkedNeg mainMarkedNeg remMarkedPos mainMarkedPos
    remTab1 mainTab1 remCoarsePos mainCoarsePos rem2001 main2001
    encRough encRow budget

end MasterWiring

end GoldbachBelowTwo.Lower170.Wire
