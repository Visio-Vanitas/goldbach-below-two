import GoldbachBelowTwo.Upper170.AngleSum.Upper
import GoldbachBelowTwo.Upper170.AngleSum.Small
import GoldbachBelowTwo.Upper170.AngleSum.Recip

/-!
# The `angle` field at `b = b170` (proved from `DusartBounds`)

`hL` of `angle_of_dusart` holds with
`eL = E₁ + 3κ + e₃ + ε₀ (1 + 3κ + e₃)` (`E₁ = 12/(κ³L₀²)`, `κ = 10^{-3000}`, `L₀ = 10^14000`,
`ε₀ = 1/l₀ + 2.53816/l₀²`, `l₀ = θ' L₀`), given `AngleRecipSum θ' e₃ N`; `hS` holds with
`eS = 88791·88790²/10^14000`.
-/

open Real

namespace GoldbachBelowTwo.Upper170

/-- The large-`r` error. -/
noncomputable def angleEL (e3 : ℝ) : ℝ :=
  angleE1 + 3 * angleKappa + e3 + angleEps * (1 + 3 * angleKappa + e3)

/-- Hypothesis `hL` of `angle_of_dusart` at `b170`, `R₀ ≥ 88790`. -/
theorem angle_hL {N R0 : ℕ} {e3 : ℝ} (hR0 : 88790 ≤ R0) (hN : E 7 14000 ≤ N)
    (hR : AngleRecipSum thetaC e3 N) :
    (∑ r ∈ (angleSmall N).filter (fun r => ¬ r ≤ R0),
        max 0 (dusU (angleTop b170 N r) - dusL ((r - 1 : ℕ) : ℝ)))
      ≤ N / Real.log N * ((∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u)))
          + angleEL e3) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : ℕ => (r : ℝ) ≤ (N : ℝ) ^ thetaC)]
  have h1 := lower_range_le hR0 hN
  have h2 := upper_range_le hR0 hN hR
  have hJ' := integral_thetaC_le
  obtain ⟨hJ0, hJ1⟩ := angle_integral_170_bounds
  have hEps : 0 ≤ angleEps := by
    have := angleL1_pos; unfold angleEps; positivity
  have hk := angleKappa_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast N_pos_of_E hN
  have hL0 := angleL0_le_log hN
  clear hN hR
  have hL : 0 < Real.log N := by have := angleL0_ge; linarith
  set A : ℝ := N / Real.log N
  have hA : 0 ≤ A := by positivity
  set J := ∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))
  set J' := ∫ u in thetaC..(1 / 2), 1 / (u * (1 - u))
  have e : (1 + angleEps) * N * (1 / Real.log N * (J' + e3)) = A * ((1 + angleEps) * (J' + e3)) := by
    simp only [A]; field_simp
  rw [e] at h2
  have h3 : (1 + angleEps) * (J' + e3) ≤ J + angleEL e3 - angleE1 := by
    unfold angleEL
    have : (1 + angleEps) * (J' + e3) ≤ (1 + angleEps) * (J + 3 * angleKappa + e3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hA
  nlinarith

/-- **`angle_field_170`.** With Dusart's bounds and the residual Mertens-type premise
`AngleRecipSum θ' e₃` (for all `N ≥ E 7 14000`), the `angle` field holds at `b170`,
`θ = 349999/849999`, with `eAng = eS + eL`. -/
theorem angle_field_170_of_recip (hD : DusartBounds) {e3 : ℝ}
    (hR : ∀ N : ℕ, E 7 14000 ≤ N → AngleRecipSum thetaC e3 N) :
    ∀ N : ℕ, E 7 14000 ≤ N →
      ((excludedPairs b170 N).card : ℝ)
        ≤ N / Real.log N * ((∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u)))
            + (angleES 88790 + angleEL e3)) := by
  intro N hN
  have hb : (0 : ℝ) < b170 := by unfold b170; norm_num
  have hb1 : b170 ≤ 1 := by unfold b170; norm_num
  have hb2 : 1 / 2 ≤ b170 := by unfold b170; norm_num
  exact angle_of_dusart hb hb1 hD (le_refl 88790) (angle_hS hb hb2 88790 hN)
    (angle_hL (le_refl _) hN (hR N hN))

/-- The total angle error `eAng = eS + eL` with `e₃ = 3 ε₀`. -/
noncomputable def eAng170 : ℝ := angleES 88790 + angleEL (3 * abEps angleL1)

/-- **`angle_field_170`.** From Dusart's bounds alone: for `N ≥ E 7 14000`,
`#excludedPairs b170 N ≤ (N/log N)(∫_θ^{1/2} du/(u(1-u)) + eAng170)`. -/
theorem angle_field_170 (hD : DusartBounds) :
    ∀ N : ℕ, E 7 14000 ≤ N →
      ((excludedPairs b170 N).card : ℝ)
        ≤ N / Real.log N * ((∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u)))
            + eAng170) :=
  angle_field_170_of_recip hD (fun _ hN => angleRecipSum_of_dusart hD hN)

end GoldbachBelowTwo.Upper170
