import GoldbachBelowTwo.Certificates.AllEvenCells.VProdData
import GoldbachBelowTwo.Certificates.AllEvenCells.ExpSound

/-!
# Kernel checks of the `v(z)` checkpoints (paper §4.1, `v_lower`)

* `vPiece_sound` : every table entry `(t, M, W)` has `e^t < M + 1` and `W ≤ ∏_{2<ℓ≤M} (ℓ-2)/(ℓ-1)`;
* `twin_sound`   : `twinW ≤ ∏_{2<ℓ≤30000} (1 - 1/(ℓ-1)²)`.

All products are recomputed by trial division (`primeB`) in `decide +kernel`, in chunks.
-/

open Finset

namespace GoldbachBelowTwo.AllEvenCells

/-- `(ℓ-2)/(ℓ-1)`. -/
def vr (n : ℕ) : ℚ := ((n : ℚ) - 2) / ((n : ℚ) - 1)

/-- `1 - 1/(ℓ-1)²`. -/
def twr (n : ℕ) : ℚ := 1 - 1 / ((n : ℚ) - 1) ^ 2

theorem vr_nonneg : ∀ n, 2 < n → 0 ≤ vr n := by
  intro n hn
  have : (3 : ℚ) ≤ n := by exact_mod_cast hn
  unfold vr; exact div_nonneg (by linarith) (by linarith)

theorem twr_nonneg : ∀ n, 2 < n → 0 ≤ twr n := by
  intro n hn
  have : (3 : ℚ) ≤ n := by exact_mod_cast hn
  unfold twr
  have h4 : (4 : ℚ) ≤ ((n : ℚ) - 1) ^ 2 := by nlinarith
  have : 1 / ((n : ℚ) - 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

/-- `e^t ≤ taylorUpQ(t/11)^11` for `0 ≤ t ≤ 11`. -/
def expUpQ (t : ℚ) : ℚ := taylorUpQ (t / 11) ^ 11

theorem exp_le_expUpQ {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 11) : Real.exp t ≤ (expUpQ t : ℝ) := by
  have hb : expPosLe (t / 11) (taylorUpQ (t / 11)) = true := by
    simp only [expPosLe, Bool.and_eq_true, decide_eq_true_eq, le_refl, and_true]
    constructor
    · positivity
    · rw [div_le_one (by norm_num)]; exact h1
  have he := exp_le_of_pos hb
  calc Real.exp t = Real.exp (((t / 11 : ℚ) : ℝ)) ^ 11 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ ((taylorUpQ (t / 11) : ℚ) : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos _).le he 11
    _ = (expUpQ t : ℝ) := by unfold expUpQ; push_cast; ring

/-- The table entries satisfy `0 ≤ t ≤ 11`, `expUpQ t < M + 1`. -/
def tabOK (l : List (ℚ × ℕ × ℚ)) : Bool :=
  l.all (fun e => decide (0 ≤ e.1) && decide (e.1 ≤ 11) && decide (expUpQ e.1 < e.2.1 + 1))

/-- The checkpoints of a table. -/
def toChain (l : List (ℚ × ℕ × ℚ)) : List (ℕ × ℚ) := l.map (fun e => (e.2.1, e.2.2))


theorem vPiece1_ok : chainOK vr 2 1 (toChain vPiece1) = true ∧ tabOK vPiece1 = true := by
  decide +kernel

theorem vPiece2_ok : chainOK vr (chainLast (2, 1) (toChain vPiece1)).1
    (chainLast (2, 1) (toChain vPiece1)).2 (toChain vPiece2) = true ∧ tabOK vPiece2 = true := by
  decide +kernel

theorem vPiece3_ok : chainOK vr (chainLast (2, 1) (toChain vPiece2)).1
    (chainLast (2, 1) (toChain vPiece2)).2 (toChain vPiece3) = true ∧ tabOK vPiece3 = true := by
  decide +kernel

theorem vPiece4_ok : chainOK vr (chainLast (2, 1) (toChain vPiece3)).1
    (chainLast (2, 1) (toChain vPiece3)).2 (toChain vPiece4) = true ∧ tabOK vPiece4 = true := by
  decide +kernel

theorem vPiece5_ok : chainOK vr (chainLast (2, 1) (toChain vPiece4)).1
    (chainLast (2, 1) (toChain vPiece4)).2 (toChain vPiece5) = true ∧ tabOK vPiece5 = true := by
  decide +kernel

theorem twin1_ok : chainOK twr 2 1 twinPiece1 = true := by decide +kernel
theorem twin2_ok : chainOK twr (chainLast (2, 1) twinPiece1).1
    (chainLast (2, 1) twinPiece1).2 twinPiece2 = true := by decide +kernel
theorem twin3_ok : chainOK twr (chainLast (2, 1) twinPiece2).1
    (chainLast (2, 1) twinPiece2).2 twinPiece3 = true := by decide +kernel
theorem twin4_ok : chainOK twr (chainLast (2, 1) twinPiece3).1
    (chainLast (2, 1) twinPiece3).2 twinPiece4 = true := by decide +kernel
theorem twin5_ok : chainOK twr (chainLast (2, 1) twinPiece4).1
    (chainLast (2, 1) twinPiece4).2 twinPiece5 = true := by decide +kernel

end GoldbachBelowTwo.AllEvenCells
