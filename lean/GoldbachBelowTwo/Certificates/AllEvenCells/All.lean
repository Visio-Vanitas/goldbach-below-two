import GoldbachBelowTwo.Certificates.AllEvenCells.Data01
import GoldbachBelowTwo.Certificates.AllEvenCells.Data02
import GoldbachBelowTwo.Certificates.AllEvenCells.Data03
import GoldbachBelowTwo.Certificates.AllEvenCells.Data04
import GoldbachBelowTwo.Certificates.AllEvenCells.Data05
import GoldbachBelowTwo.Certificates.AllEvenCells.Data06
import GoldbachBelowTwo.Certificates.AllEvenCells.Data07
import GoldbachBelowTwo.Certificates.AllEvenCells.Data08
import GoldbachBelowTwo.Certificates.AllEvenCells.Data09
import GoldbachBelowTwo.Certificates.AllEvenCells.Data10
import GoldbachBelowTwo.Certificates.AllEvenCells.Data11
import GoldbachBelowTwo.Certificates.AllEvenCells.Data12
import GoldbachBelowTwo.Certificates.AllEvenCells.Data13
import GoldbachBelowTwo.Certificates.AllEvenCells.Data14
import GoldbachBelowTwo.Certificates.AllEvenCells.Data15
import GoldbachBelowTwo.Certificates.AllEvenCells.Data16

/-!
# All 1,904 cells of the all-even comparison, checked

`allCells_ok`: every cell passes `checkCell` (16 kernel-checked chunks, `decide +kernel`).
`allCells_cover`: the cells are consecutive from `42.83` and reach `980`.
-/

namespace GoldbachBelowTwo.AllEvenCells

/-- The 1,904 consecutive cells on `[42.83, 980]`. -/
def allCells : List Cell :=
  cells01 ++ cells02 ++ cells03 ++ cells04 ++ cells05 ++ cells06 ++ cells07 ++ cells08 ++
  cells09 ++ cells10 ++ cells11 ++ cells12 ++ cells13 ++ cells14 ++ cells15 ++ cells16

theorem checkCells_append (gt : List (ℕ × ℚ)) (l₁ l₂ : List Cell) :
    checkCells gt (l₁ ++ l₂) = (checkCells gt l₁ && checkCells gt l₂) := List.all_append

theorem allCells_ok : checkCells gTable allCells = true := by
  simp only [allCells, checkCells_append, cells01_ok, cells02_ok, cells03_ok, cells04_ok,
    cells05_ok, cells06_ok, cells07_ok, cells08_ok, cells09_ok, cells10_ok, cells11_ok,
    cells12_ok, cells13_ok, cells14_ok, cells15_ok, cells16_ok, Bool.and_self]

theorem allCells_length : allCells.length = 1904 := by decide +kernel

theorem allCells_cover : checkCover (4283 / 100) 980 allCells = true := by decide +kernel

theorem checkCell_of_mem {C : Cell} (hC : C ∈ allCells) : checkCell gTable C = true := by
  have := allCells_ok
  unfold checkCells at this
  exact List.all_eq_true.1 this C hC

/-- A consecutive list of cells covers every real point of `[lo, hi]`. -/
theorem exists_cell_of_checkCover :
    ∀ (l : List Cell) (lo hi : ℚ), checkCover lo hi l = true →
      ∀ L : ℝ, (lo : ℝ) ≤ L → L ≤ hi → ∃ C ∈ l, (C.a : ℝ) ≤ L ∧ L ≤ C.c
  | [], _, _, h => by simp [checkCover] at h
  | [C], lo, hi, h => by
    intro L hlo hhi
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, -⟩, hc⟩ := h
    refine ⟨C, by simp, hlo, hhi.trans (by exact_mod_cast hc)⟩
  | C :: D :: l, lo, hi, h => by
    intro L hlo hhi
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, -⟩, hrest⟩ := h
    by_cases hL : L ≤ C.c
    · exact ⟨C, by simp, hlo, hL⟩
    · obtain ⟨C', hC', h1, h2⟩ :=
        exists_cell_of_checkCover (D :: l) C.c hi hrest L (le_of_lt (not_le.1 hL)) hhi
      exact ⟨C', List.mem_cons_of_mem _ hC', h1, h2⟩

theorem exists_cell (L : ℝ) (h1 : (4283 / 100 : ℝ) ≤ L) (h2 : L ≤ 980) :
    ∃ C ∈ allCells, (C.a : ℝ) ≤ L ∧ L ≤ C.c :=
  exists_cell_of_checkCover allCells _ _ allCells_cover L (by push_cast; linarith)
    (by push_cast; linarith)

end GoldbachBelowTwo.AllEvenCells
