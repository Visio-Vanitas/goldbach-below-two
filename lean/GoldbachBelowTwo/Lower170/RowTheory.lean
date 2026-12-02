import GoldbachBelowTwo.External.Rows170Premises

/-!
# Generic row theorem for the signed rows of `1 + 1.70` (theory part of `Rows170Premises`)

For a target count `T(N)` (a row sum `rowSum key N`, or `roughCount N`) entering with sign
`σ = ±1`, a `SieveDecomp` records the theory argument of paper §2.6/§3 (lower.tex,
signed-weights.tex, transfer.tex) as data plus premises, for every even `N ≥ E_7(14000)`:

* `decomp` — Buchstab / combinatorial decomposition: `T(N) = Σ_{S ∈ fam N} cnt N S`
  (`S` runs over the marked prime sets of the row; `cnt N S` the count of `p` with the
  marked product dividing `N - p` and the residual sifted — the Buchstab identity
  `Sieve.buchstab_identity` rewrites the sifted conditions);
* `sieve` — per marked set, the linear-sieve inequality
  `σ·(main + rem) ≤ σ·cnt` (lower sieve for `σ = 1`, upper sieve for `σ = -1`;
  supplied by `LinearSieveLower.sieveCount_ge` / `LinearSieveUpper.sieveCount_le`
  in `Lower170/LinearSieveHyp.lean`);
* `remainder` — the summed sieve remainder is `≤ δ·H_N` in absolute value
  (the distribution input: `Distribution.TransferPPStatement deepColumn` applied to the
  chart of the row);
* `mainTerm` — the summed main terms, after the outer prime-sum transfer
  (`Distribution.TransferEulerStatement` densities, Mertens/PNT on the boxes), are
  `≥ (I - η)·H_N` where `I` is the row's multiple integral.

`SieveDecomp.bound` (proved): `(I - η - δ)·H_N ≤ σ·T(N)`.

The numeric part is the parameter `rowIntegral key` with the enclosure premise
`price ≤ rowIntegral key` (certified separately; rows `[1],[0],[2]` to be kernel-checked).

`rows170Premises_of_theory` (proved) assembles `Rows170Premises` with
`err key = η key + δ key`, `eRough = ηR + δR`.
-/

namespace GoldbachBelowTwo.Lower170

open GoldbachBelowTwo SignedWeight Rows170

/-- Range of the 1.70 argument. -/
def InRange (N : ℕ) : Prop := Even N ∧ E 7 14000 ≤ N

theorem two_le_E7 : 2 ≤ E 7 14000 := by
  have h : ∀ j t, 10 ≤ E (j + 2) t := by
    intro j t
    rw [E.eq_2 t (j + 1)]
    have h6 : 1 ≤ E (j + 1) t := by
      rw [E.eq_2 t j]; exact Nat.one_le_pow _ _ (by norm_num)
    exact Nat.le_self_pow (by omega) 10
  exact le_trans (by norm_num) (h 5 14000)

theorem H_nonneg_of_range {N : ℕ} (hN : E 7 14000 ≤ N) : 0 ≤ H N :=
  (H_pos (le_trans two_le_E7 hN)).le

/-- Theory decomposition of one signed count (see the module docstring). Every field except the
data is a premise to be discharged from the sieve, Buchstab and distribution inputs. -/
structure SieveDecomp (T : ℕ → ℝ) (σ : ℝ) (I η δ : ℝ) where
  /-- marked prime sets of the row at `N` -/
  fam : ℕ → Finset (Finset ℕ)
  /-- count attached to a marked set -/
  cnt : ℕ → Finset ℕ → ℝ
  /-- sieve main term of a marked set -/
  main : ℕ → Finset ℕ → ℝ
  /-- sieve remainder `Σ_d λ_d r_d` of a marked set -/
  rem : ℕ → Finset ℕ → ℝ
  decomp : ∀ N, InRange N → T N = ∑ S ∈ fam N, cnt N S
  sieve : ∀ N, InRange N → ∀ S ∈ fam N, σ * (main N S + rem N S) ≤ σ * cnt N S
  remainder : ∀ N, InRange N → |∑ S ∈ fam N, rem N S| ≤ δ * H N
  mainTerm : ∀ N, InRange N → (I - η) * H N ≤ σ * ∑ S ∈ fam N, main N S
  sign : σ = 1 ∨ σ = -1

/-- **Generic row theorem**: `(I - η - δ)·H_N ≤ σ·T(N)`. -/
theorem SieveDecomp.bound {T : ℕ → ℝ} {σ I η δ : ℝ} (D : SieveDecomp T σ I η δ) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N → (I - (η + δ)) * H N ≤ σ * T N := by
  intro N hN hN0
  have hr : InRange N := ⟨hN, hN0⟩
  rw [D.decomp N hr, Finset.mul_sum]
  have hs : ∑ S ∈ D.fam N, σ * (D.main N S + D.rem N S) ≤ ∑ S ∈ D.fam N, σ * D.cnt N S :=
    Finset.sum_le_sum (D.sieve N hr)
  rw [Finset.sum_congr rfl (fun S _ => mul_add σ (D.main N S) (D.rem N S)),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hm := D.mainTerm N hr
  have hrem := D.remainder N hr
  have hσr : -(δ * H N) ≤ σ * ∑ S ∈ D.fam N, D.rem N S := by
    have h1 := abs_le.mp hrem
    rcases D.sign with h | h <;> subst h <;> linarith [h1.1, h1.2]
  linarith

/-- With the enclosure `p ≤ I`, the bound at the certificate price. -/
theorem SieveDecomp.bound_price {T : ℕ → ℝ} {σ I η δ : ℝ} (D : SieveDecomp T σ I η δ) {p : ℝ}
    (hp : p ≤ I) : ∀ N : ℕ, Even N → E 7 14000 ≤ N → (p - (η + δ)) * H N ≤ σ * T N := by
  intro N hN hN0
  have hH := H_nonneg_of_range hN0
  have := D.bound N hN hN0
  nlinarith

/-- **Assembly**: the theory hypotheses for the roughness count and the 190 rows, the
certified enclosures of their integrals, and the error budget give `Rows170Premises`. -/
noncomputable def rows170Premises_of_theory
    (eRow : ℝ) (roughIntegral ηR δR : ℝ) (rowIntegral η δ : List ℕ → ℝ)
    (hRough : SieveDecomp roughCount 1 roughIntegral ηR δR)
    (hRow : ∀ r ∈ Rows170.rows, SieveDecomp (rowSum r.1) (r.sign : ℝ) (rowIntegral r.1) (η r.1) (δ r.1))
    (encRough : (roughPrice : ℝ) ≤ roughIntegral)
    (encRow : ∀ r ∈ Rows170.rows, (r.price : ℝ) ≤ rowIntegral r.1)
    (budget : 18 * (ηR + δR) + (Rows170.rows.map fun r => (r.amp : ℝ) * (η r.1 + δ r.1)).sum
      ≤ 18 * eRow) :
    Rows170Premises where
  eRow := eRow
  eRough := ηR + δR
  err := fun k => η k + δ k
  err_budget := budget
  rough_lower := fun N hN hN0 => by
    have := (hRough.bound_price encRough) N hN hN0
    simpa using this
  row_lower := fun r hr N hN hN0 => (hRow r hr).bound_price (encRow r hr) N hN hN0

end GoldbachBelowTwo.Lower170
