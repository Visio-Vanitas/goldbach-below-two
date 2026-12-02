import GoldbachBelowTwo.Upper170.AngleSum.Dus
import GoldbachBelowTwo.Upper170.AngleAntideriv

/-!
# Ingredients of the partial summation for `∑ 1/(r log(N/r))` (proved)

`f(t) = 1/(t (L - log t))`, `h(t) = t/log t`, their derivatives, continuity on `[A, D]`,
and `∑_{k ≤ n} 1_{prime}(k) = π(n)`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

noncomputable def abF (L t : ℝ) : ℝ := (t * (L - Real.log t))⁻¹
noncomputable def abF' (L t : ℝ) : ℝ := -(L - Real.log t - 1) / (t * (L - Real.log t)) ^ 2
noncomputable def abH (t : ℝ) : ℝ := t / Real.log t
noncomputable def abH' (t : ℝ) : ℝ := (Real.log t - 1) / Real.log t ^ 2
noncomputable def primeInd (k : ℕ) : ℝ := if k.Prime then 1 else 0

theorem primeInd_sum (n : ℕ) : ∑ k ∈ Icc 0 n, primeInd k = (Nat.primeCounting n : ℝ) := by
  have h : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k; simp
  rw [h]
  unfold primeInd
  rw [Finset.sum_boole, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

theorem hasDerivAt_abF {L t : ℝ} (ht : 0 < t) (hL : Real.log t < L) :
    HasDerivAt (abF L) (abF' L t) t := by
  have h1 : HasDerivAt (fun t => t * (L - Real.log t)) (1 * (L - Real.log t) + t * (0 - t⁻¹)) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_const t L).sub (Real.hasDerivAt_log ht.ne'))
  have hu : t * (L - Real.log t) ≠ 0 := (mul_pos ht (by linarith)).ne'
  have h2 := h1.inv hu
  show HasDerivAt (fun t => (t * (L - Real.log t))⁻¹) _ t
  convert h2 using 1
  unfold abF'
  field_simp
  ring

theorem hasDerivAt_abH {t : ℝ} (ht : 1 < t) : HasDerivAt abH (abH' t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h2 := (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hl
  show HasDerivAt (fun t => t / Real.log t) _ t
  convert h2 using 1
  unfold abH'
  field_simp

section cont
variable {A D L : ℝ}

theorem cont_log (hA : 0 < A) : ContinuousOn Real.log (Set.Icc A D) :=
  Real.continuousOn_log.mono (fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact (lt_of_lt_of_le hA hx.1).ne')

theorem cont_abF' (hA : 0 < A) (hL : ∀ t ∈ Set.Icc A D, Real.log t < L) :
    ContinuousOn (abF' L) (Set.Icc A D) := by
  unfold abF'
  apply ContinuousOn.div
  · exact ((continuousOn_const.sub (cont_log hA)).sub continuousOn_const).neg
  · exact (continuousOn_id.mul (continuousOn_const.sub (cont_log hA))).pow 2
  · intro t ht
    have := hL t ht
    have : 0 < t := lt_of_lt_of_le hA ht.1
    have h2 : 0 < L - Real.log t := by linarith
    exact pow_ne_zero 2 (mul_pos this h2).ne'

theorem cont_abF (hA : 0 < A) (hL : ∀ t ∈ Set.Icc A D, Real.log t < L) :
    ContinuousOn (abF L) (Set.Icc A D) := by
  unfold abF
  apply ContinuousOn.inv₀
  · exact continuousOn_id.mul (continuousOn_const.sub (cont_log hA))
  · intro t ht
    have := hL t ht
    have : 0 < t := lt_of_lt_of_le hA ht.1
    have h2 : 0 < L - Real.log t := by linarith
    exact (mul_pos this h2).ne'

theorem cont_abH (hA : 1 < A) : ContinuousOn abH (Set.Icc A D) := by
  unfold abH
  apply ContinuousOn.div continuousOn_id (cont_log (by linarith))
  intro t ht
  exact (Real.log_pos (lt_of_lt_of_le hA ht.1)).ne'

theorem cont_abH' (hA : 1 < A) : ContinuousOn abH' (Set.Icc A D) := by
  unfold abH'
  apply ContinuousOn.div ((cont_log (by linarith)).sub continuousOn_const)
    ((cont_log (by linarith)).pow 2)
  intro t ht
  exact pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le hA ht.1)).ne'

theorem cont_radial (hA : 1 < A) (hL : ∀ t ∈ Set.Icc A D, Real.log t < L) :
    ContinuousOn (fun w => 1 / (w * Real.log w * (L - Real.log w))) (Set.Icc A D) := by
  apply ContinuousOn.div continuousOn_const
  · exact (continuousOn_id.mul (cont_log (by linarith))).mul
      (continuousOn_const.sub (cont_log (by linarith)))
  · intro t ht
    have := hL t ht
    have : 0 < t := by linarith [ht.1]
    have h3 := Real.log_pos (lt_of_lt_of_le hA ht.1)
    have h4 : 0 < L - Real.log t := by linarith
    exact (mul_pos (mul_pos this h3) h4).ne'

end cont

end GoldbachBelowTwo.Upper170
