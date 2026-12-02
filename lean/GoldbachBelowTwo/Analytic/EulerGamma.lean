/-
Copyright: adapted from the Our-Proof formalization of Li–Shen §2–§3
(`ChenSections/EulerGamma.lean`, Lean 4.35 / Mathlib 56a00585), reused with the authors'
permission. Ported to Lean 4.36 / Mathlib fc4f59e5 for GoldbachBelowTwo.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-! Certified numerical bounds for the exponential of the Euler–Mascheroni
constant, as used in the upper-range sieve. -/

namespace GoldbachBelowTwo.EulerGamma
open Filter Real
open scoped Topology

private theorem log_step {x : ℝ} (hx : 1 ≤ x) :
    1 / (2 * (x+1) * (x+2)) ≤ log (x+1) - log x - 1/(x+1) ∧
    log (x+1) - log x - 1/(x+1) ≤ 1 / (2*x*(x+1)) := by
  let u := 1 / (2*x+1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u < 1 := by dsimp [u]; apply (div_lt_one (by linarith)).mpr; linarith
  have hid : (1+u)/(1-u) = (x+1)/x := by
    dsimp [u]
    field_simp
    nlinarith
  have lo := Real.sum_range_le_log_div hu hu' 1
  have hi := Real.log_div_le_sum_range_add hu hu' 1
  rw [hid, Real.log_div (by linarith) (by linarith)] at lo hi
  norm_num at lo hi
  have hlo : 1 / (2*(x+1)*(x+2)) + 1/(x+1) ≤ 2*u := by
    dsimp [u]
    field_simp
    nlinarith
  have hhi : 2*(u + u^3/(1-u^2)) = 1/(2*x*(x+1)) + 1/(x+1) := by
    have hxpos : 0 < x := by linarith
    dsimp [u]
    field_simp
    ring_nf
    field_simp
    ring
  constructor <;> linarith

private noncomputable def lowerApprox (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+1)

private noncomputable def upperApprox (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+2)

private theorem lower_mono : Monotone lowerApprox := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (log_step (x := (n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
  have hid : (1/2)/(n+1:ℝ) - (1/2)/(n+1+1:ℝ) = 1/(2*(n+1)*(n+1+1):ℝ) := by
    field_simp
    ring
  unfold lowerApprox
  rw [harmonic_succ (n+1)]
  push_cast
  simp only [one_div] at h hid ⊢
  linarith [hid]

private theorem upper_anti : Antitone upperApprox := by
  apply antitone_nat_of_succ_le
  intro n
  have h := (log_step (x := (n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  have hid : (1/2)/(n+2:ℝ) - (1/2)/(n+1+2:ℝ) =
      1/(2*(n+1+1)*(n+1+2):ℝ) := by
    field_simp
    ring
  unfold upperApprox
  rw [harmonic_succ (n+1)]
  push_cast
  simp only [one_div] at h hid ⊢
  linarith [hid]

theorem harmonic_enclosure (n : ℕ) :
    (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+1) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (harmonic (n+1) : ℝ) - log (n+1) - (1/2)/((n:ℝ)+2) := by
  have hh := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hu := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).comp (tendsto_add_atTop_nat 2)
  have hlo : Tendsto lowerApprox atTop (𝓝 eulerMascheroniConstant) := by
    unfold lowerApprox
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sub_zero] using hh.sub hl
  have hhi : Tendsto upperApprox atTop (𝓝 eulerMascheroniConstant) := by
    unfold upperApprox
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sub_zero] using hh.sub hu
  exact ⟨lower_mono.ge_of_tendsto hlo n, upper_anti.le_of_tendsto hhi n⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem harmonic_512 : (6.81651653 : ℚ) < harmonic 512 ∧ harmonic 512 < 6.81651654 := by
  decide +kernel

theorem gamma_bounds :
    (0.577215 : ℝ) < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.577218 := by
  have h := harmonic_enclosure 511
  change (harmonic 512 : ℝ) - log (511+1) - (1/2)/(511+1) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (harmonic 512 : ℝ) - log (511+1) - (1/2)/(511+2) at h
  have l : log (512:ℝ) = 9*log 2 := by
    rw [show (512:ℝ) = 2^9 by norm_num, Real.log_pow]; norm_num
  have hlo : ((6.81651653:ℚ):ℝ) < (harmonic 512:ℝ) := Rat.cast_lt.mpr harmonic_512.1
  have hhi : (harmonic 512:ℝ) < ((6.81651654:ℚ):ℝ) := Rat.cast_lt.mpr harmonic_512.2
  generalize he : harmonic 512 = H at h hlo hhi
  norm_num at h hlo hhi
  rw [l] at h
  constructor <;> linarith [h.1, h.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_gamma_bounds :
    (1.78107 : ℝ) < exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant < 1.78108 := by
  have h₁ := Real.log_div_le_sum_range_add (x := 78107/278107) (by norm_num) (by norm_num) 8
  have h₂ := Real.sum_range_le_log_div (x := 78108/278108) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h₁ h₂
  constructor
  · apply (log_lt_iff_lt_exp (by norm_num)).mp
    linarith [gamma_bounds.1]
  · apply (lt_log_iff_exp_lt (by norm_num)).mp
    linarith [gamma_bounds.2]

/-- `2 e^{-γ} ≥ 1.122914` (from `e^γ < 1.78108`); used in §4.2 of the paper. -/
theorem two_exp_neg_gamma_ge : (1122914 / 1000000 : ℝ) ≤ 2 * exp (-eulerMascheroniConstant) := by
  have h := exp_gamma_bounds.2
  have hpos := exp_pos eulerMascheroniConstant
  rw [exp_neg]
  rw [le_mul_inv_iff₀ hpos]
  nlinarith

end GoldbachBelowTwo.EulerGamma
