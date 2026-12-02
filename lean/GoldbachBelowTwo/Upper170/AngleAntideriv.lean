import Mathlib

/-!
# The radial integral of Lemma `upper-angle` (proved)

`g(w) = 1/(w log w (log V - log w))` has antiderivative
`F(w) = (log(log w) - log(log V - log w)) / log V` on `1 < w < V`. Hence
`∫_A^D g = (F(D) - F(A))`; with `A = V^a`, `D = V^c` this is
`(log(c/(1-c)) - log(a/(1-a)))/log V = (1/log V) ∫_a^c du/(u(1-u))`
(`AngleIntegral.integral_inv_mul_one_sub`): the passage from the sum over `r` to the angular
integral used with partial summation in Lemma `upper-angle`.
-/

open Real intervalIntegral

namespace GoldbachBelowTwo.Upper170

theorem hasDerivAt_radialF {V w : ℝ} (hw : 1 < w) (hwV : Real.log w < Real.log V) :
    HasDerivAt (fun w => (Real.log (Real.log w) - Real.log (Real.log V - Real.log w)) / Real.log V)
      (1 / (w * Real.log w * (Real.log V - Real.log w))) w := by
  have hw0 : w ≠ 0 := by positivity
  have hl : 0 < Real.log w := Real.log_pos hw
  have hd : 0 < Real.log V - Real.log w := by linarith
  have hV : 0 < Real.log V := by linarith
  have h1 : HasDerivAt (fun w => Real.log w) w⁻¹ w := Real.hasDerivAt_log hw0
  have h2 : HasDerivAt (fun w => Real.log (Real.log w)) ((Real.log w)⁻¹ * w⁻¹) w :=
    (Real.hasDerivAt_log hl.ne').comp w h1
  have h3 : HasDerivAt (fun w => Real.log (Real.log V - Real.log w))
      ((0 - w⁻¹) / (Real.log V - Real.log w)) w :=
    ((hasDerivAt_const w (Real.log V)).sub h1).log hd.ne'
  convert (h2.sub h3).div_const (Real.log V) using 1
  field_simp
  ring

/-- `∫_A^D dw/(w log w log(V/w)) = F(D) - F(A)` for `1 < A ≤ D < V`. -/
theorem integral_radial {V A D : ℝ} (hA : 1 < A) (hAD : A ≤ D) (hDV : D < V) :
    ∫ w in A..D, 1 / (w * Real.log w * (Real.log V - Real.log w))
      = (Real.log (Real.log D) - Real.log (Real.log V - Real.log D)) / Real.log V
        - (Real.log (Real.log A) - Real.log (Real.log V - Real.log A)) / Real.log V := by
  have hmem : ∀ x ∈ Set.uIcc A D, 1 < x ∧ Real.log x < Real.log V := by
    intro x hx
    rw [Set.uIcc_of_le hAD] at hx
    have h1 : 1 < x := lt_of_lt_of_le hA hx.1
    exact ⟨h1, Real.log_lt_log (by linarith) (lt_of_le_of_lt hx.2 hDV)⟩
  apply integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact hasDerivAt_radialF (hmem x hx).1 (hmem x hx).2
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul
      · apply ContinuousOn.mul continuousOn_id
        apply Real.continuousOn_log.mono
        intro x hx; have := (hmem x hx).1; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith
      · apply ContinuousOn.sub continuousOn_const
        apply Real.continuousOn_log.mono
        intro x hx; have := (hmem x hx).1; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith
    · intro x hx
      obtain ⟨h1, h2⟩ := hmem x hx
      have h3 : 0 < Real.log x := Real.log_pos h1
      have h4 : 0 < Real.log V - Real.log x := by linarith
      have h5 : 0 < x := by linarith
      exact (mul_pos (mul_pos h5 h3) h4).ne'

end GoldbachBelowTwo.Upper170
