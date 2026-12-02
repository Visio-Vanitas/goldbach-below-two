import GoldbachBelowTwo.Distribution.R2.Cauchy

/-!
# R2, step 2: expanding the square into the three dispersion sums

`X(q,m) = C(q,m) - M(q,m)` with the congruence part `C` and the expected part `M`, so
```
Σ = S_cong - 2 S_cross + S_main,
S_cong  = ∑ ψψ C²      (Chan's quadratic congruence sum; Poisson ⟶ Kloosterman, medium.md S'_3),
S_cross = ∑ ψψ C·M     (cross term, medium.md S'_2),
S_main  = ∑ ψψ M²      (expected², medium.md S_1 "计数误差").
```
(The task's numbering `S1, S2, S3` is the reverse of medium.md's; the Lean names avoid both.)

Proved: `dispInner_eq`, `dispSum_eq`, `congPart_sq` (opening `C²` into the quadruple sum over
`(s₁,r₁),(s₂,r₂),n₁,n₂` whose `m`-sum is the input of Poisson), and the main-term
cancellation `dispSum_le_of_mainTerms`: if all three sums have the same main term `M`
(with `S_cong` passing through its zero frequency `Z`), then
`Σ ≤ |S_cong - Z| + |Z - M| + 2|S_cross - M| + |S_main - M|`.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution

/-- Congruence part `C(q,m)` (with equal products `n * m = N` excluded). -/
noncomputable def congPart (N : ℕ) (U S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) (q m : ℕ) : ℝ :=
  ∑ sr ∈ innerPairs S R, γ₂ sr.1 * γ₃ sr.2 *
    ∑ n ∈ dyadic U, α n * congIndNe N (n * m) (q * sr.1 * sr.2)

/-- Expected part `M(q,m)`. -/
noncomputable def mainPart (U S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) (q m : ℕ) : ℝ :=
  ∑ sr ∈ innerPairs S R, γ₂ sr.1 * γ₃ sr.2 *
    ∑ n ∈ dyadic U, α n * mainInd (n * m) (q * sr.1 * sr.2)

theorem dispInner_eq (N : ℕ) (U S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) (q m : ℕ) :
    dispInner N U S R α γ₂ γ₃ q m = congPart N U S R α γ₂ γ₃ q m - mainPart U S R α γ₂ γ₃ q m := by
  unfold dispInner congPart mainPart
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun sr _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

noncomputable def Scong (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ qm ∈ smoothPairs N Q V, outerWeight ψ Q V qm * congPart N U S R α γ₂ γ₃ qm.1 qm.2 ^ 2

noncomputable def Scross (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ qm ∈ smoothPairs N Q V, outerWeight ψ Q V qm *
    (congPart N U S R α γ₂ γ₃ qm.1 qm.2 * mainPart U S R α γ₂ γ₃ qm.1 qm.2)

noncomputable def Smain (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ qm ∈ smoothPairs N Q V, outerWeight ψ Q V qm * mainPart U S R α γ₂ γ₃ qm.1 qm.2 ^ 2

/-- **Step (2), proved: `Σ = S_cong - 2 S_cross + S_main`.** -/
theorem dispSum_eq (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) :
    dispSum ψ N U V Q S R α γ₂ γ₃ =
      Scong ψ N U V Q S R α γ₂ γ₃ - 2 * Scross ψ N U V Q S R α γ₂ γ₃ + Smain ψ N U V Q S R α γ₂ γ₃ := by
  unfold dispSum Scong Scross Smain
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun qm _ => ?_
  rw [dispInner_eq]
  ring

/-- **Opening `C²`** into the quadruple sum fed to Poisson in `m`. -/
theorem congPart_sq (N : ℕ) (U S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) (q m : ℕ) :
    congPart N U S R α γ₂ γ₃ q m ^ 2 =
      ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
        (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
          (congIndNe N (n₁ * m) (q * k₁.1 * k₁.2) * congIndNe N (n₂ * m) (q * k₂.1 * k₂.2)) := by
  unfold congPart
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  ring

/-- **Main-term cancellation** (pure algebra). -/
theorem le_of_mainTerms {Sig Sc Sx Sm Z M : ℝ} (h : Sig = Sc - 2 * Sx + Sm) :
    Sig ≤ |Sc - Z| + |Z - M| + 2 * |Sx - M| + |Sm - M| := by
  have h1 := le_abs_self (Sc - Z)
  have h2 := le_abs_self (Z - M)
  have h3 := neg_abs_le (Sx - M)
  have h4 := le_abs_self (Sm - M)
  rw [h]; linarith

theorem dispSum_le_of_mainTerms (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ)
    (Z M : ℝ) :
    dispSum ψ N U V Q S R α γ₂ γ₃ ≤ |Scong ψ N U V Q S R α γ₂ γ₃ - Z| + |Z - M| +
      2 * |Scross ψ N U V Q S R α γ₂ γ₃ - M| + |Smain ψ N U V Q S R α γ₂ γ₃ - M| :=
  le_of_mainTerms (dispSum_eq ψ N U V Q S R α γ₂ γ₃)

end GoldbachBelowTwo.Distribution.R2
