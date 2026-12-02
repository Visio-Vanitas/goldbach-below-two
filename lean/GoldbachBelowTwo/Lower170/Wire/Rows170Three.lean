import GoldbachBelowTwo.Lower170.Wire.PresieveRow
import GoldbachBelowTwo.Lower170.RowTheory

/-!
# Wire (4b): rows `[0]`, `[1]`, `[2]` into `rows170Premises_of_theory`

`rowFamily_three`: the three presieved row decompositions plus a premise family for the other
187 rows give the `hRow` family of `rows170Premises_of_theory`.
`rows170Premises_three`: the resulting `Rows170Premises`; for the three rows only the
`remainder` and `mainTerm` statements (and the cited `MertensRSPremise`) remain, with
`η k = (η k - ηx) + ηx` (the exceptional cost `ηx = 10^{-100}` is charged inside `η k`).
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Distribution.TransferEuler.Inputs

theorem sign_three : ∀ r ∈ Rows170.rows, (r.1 = [0] ∨ r.1 = [1] ∨ r.1 = [2]) → r.sign = -1 := by
  decide +kernel

/-- The `hRow` family from the three rows and the other rows. -/
noncomputable def rowFamily_three {rowIntegral η δ : List ℕ → ℝ}
    (h0 : SieveDecomp (rowSum [0]) (-1) (rowIntegral [0]) (η [0]) (δ [0]))
    (h1 : SieveDecomp (rowSum [1]) (-1) (rowIntegral [1]) (η [1]) (δ [1]))
    (h2 : SieveDecomp (rowSum [2]) (-1) (rowIntegral [2]) (η [2]) (δ [2]))
    (hOther : ∀ r ∈ Rows170.rows, r.1 ≠ [0] → r.1 ≠ [1] → r.1 ≠ [2] →
      SieveDecomp (rowSum r.1) (r.sign : ℝ) (rowIntegral r.1) (η r.1) (δ r.1)) :
    ∀ r ∈ Rows170.rows,
      SieveDecomp (rowSum r.1) (r.sign : ℝ) (rowIntegral r.1) (η r.1) (δ r.1) := fun r hr =>
  if e0 : r.1 = [0] then by
    have hs : (r.sign : ℝ) = -1 := by exact_mod_cast sign_three r hr (Or.inl e0)
    rw [hs, e0]; exact h0
  else if e1 : r.1 = [1] then by
    have hs : (r.sign : ℝ) = -1 := by exact_mod_cast sign_three r hr (Or.inr (Or.inl e1))
    rw [hs, e1]; exact h1
  else if e2 : r.1 = [2] then by
    have hs : (r.sign : ℝ) = -1 := by exact_mod_cast sign_three r hr (Or.inr (Or.inr e2))
    rw [hs, e2]; exact h2
  else hOther r hr e0 e1 e2

/-- Shift the exceptional cost into `η k`. -/
noncomputable def SieveDecomp.ofSubAdd {T : ℕ → ℝ} {σ I η δ : ℝ}
    (D : SieveDecomp T σ I (η - ηx + ηx) δ) : SieveDecomp T σ I η δ := by
  rw [sub_add_cancel] at D; exact D

/-- The presieved row `key` with error `η k` (of which `ηx` pays the exceptional term). -/
noncomputable def rowPreAt (key : List ℕ) (hk : MarkedKey key) (hM : MertensRSPremise) {θ : ℝ}
    (hθ : (key.length : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ) (rowIntegral η δ : List ℕ → ℝ)
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ key * H N)
    (mainTerm : ∀ N, InRange N → ∑ S ∈ markedFam key N, mainPre (1 / 1000) (levelD θ) N S
      ≤ -((rowIntegral key - (η key - ηx)) * H N)) :
    SieveDecomp (rowSum key) (-1) (rowIntegral key) (η key) (δ key) :=
  SieveDecomp.ofSubAdd (presieveRowDecompUpper' key hk hM hθ remainder mainTerm)

/-- **Wiring toward `rows170Premises_of_theory`** for rows `[0]`, `[1]`, `[2]`: residual premises
are `MertensRSPremise`, the level exponent `θ ≥ 589/2000 + 100/1149`, and per row the
`remainder` (distribution) and `mainTerm` (integral) statements; the other rows, the roughness
count, enclosures and budget stay as in `rows170Premises_of_theory`. -/
noncomputable def rows170Premises_three
    (eRow : ℝ) (roughIntegral ηR δR : ℝ) (rowIntegral η δ : List ℕ → ℝ)
    (hM : MertensRSPremise) {θ : ℝ} (hθ : (589 : ℝ) / 2000 + 100 / 1149 ≤ θ)
    (remainder : ∀ k ∈ ([[0], [1], [2]] : List (List ℕ)), ∀ N, InRange N →
      |∑ S ∈ markedFam k N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ k * H N)
    (mainTerm : ∀ k ∈ ([[0], [1], [2]] : List (List ℕ)), ∀ N, InRange N →
      ∑ S ∈ markedFam k N, mainPre (1 / 1000) (levelD θ) N S
        ≤ -((rowIntegral k - (η k - ηx)) * H N))
    (hRough : SieveDecomp roughCount 1 roughIntegral ηR δR)
    (hOther : ∀ r ∈ Rows170.rows, r.1 ≠ [0] → r.1 ≠ [1] → r.1 ≠ [2] →
      SieveDecomp (rowSum r.1) (r.sign : ℝ) (rowIntegral r.1) (η r.1) (δ r.1))
    (encRough : (Rows170.roughPrice : ℝ) ≤ roughIntegral)
    (encRow : ∀ r ∈ Rows170.rows, (r.price : ℝ) ≤ rowIntegral r.1)
    (budget : 18 * (ηR + δR) + (Rows170.rows.map fun r => (r.amp : ℝ) * (η r.1 + δ r.1)).sum
      ≤ 18 * eRow) :
    Rows170Premises :=
  have hθ1 : ∀ k : List ℕ, k.length = 1 → (k.length : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ :=
    fun k hk => by rw [hk]; simpa using hθ
  rows170Premises_of_theory eRow roughIntegral ηR δR rowIntegral η δ hRough
    (rowFamily_three
      (rowPreAt [0] markedKey_0 hM (hθ1 _ rfl) rowIntegral η δ
        (remainder _ (by simp)) (mainTerm _ (by simp)))
      (rowPreAt [1] markedKey_1 hM (hθ1 _ rfl) rowIntegral η δ
        (remainder _ (by simp)) (mainTerm _ (by simp)))
      (rowPreAt [2] markedKey_2 hM (hθ1 _ rfl) rowIntegral η δ
        (remainder _ (by simp)) (mainTerm _ (by simp)))
      hOther)
    encRough encRow budget

end GoldbachBelowTwo.Lower170.Wire
