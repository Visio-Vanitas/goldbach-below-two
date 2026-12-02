import GoldbachBelowTwo.Distribution.RoughSWProof.Contour.Residual
import GoldbachBelowTwo.Distribution.RoughSWProof.BC.HolLog
import GoldbachBelowTwo.Distribution.RoughSWProof.BC.Centre
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Piece 2: Borel–Carathéodory for `log L(s,χ)` (closes `RoughSWBorelCaratheodoryPremise`)

On the disc `|z - (3/2 + it)| < 1` (inside `Re z > 1/2`, zero-free by `DirichletZeroTheorem`),
`L = exp g` with `g` holomorphic (`exists_log_on_ball`); `Re g = log ‖L‖ ≤ log(2j(|t|+4))`
by piece 1; `|log ‖L(3/2+it)‖| ≤ log 3` (`norm_LFunction_centre_le`); Mathlib's
`Complex.borelCaratheodory_zero` with `R = 1`, `‖z‖ ≤ 3/4` gives `|g(s) - g(c)| ≤ 6M`,
`M = log(2j(|t|+4)) + log 3`, whence `‖L(s)‖⁻¹ ≤ 3^7 (2j(|t|+4))^6`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.BC

open Metric Complex GoldbachBelowTwo GoldbachBelowTwo.Distribution.RoughSWProof

/-- Piece 1 in the form used on the disc: `‖L(z)‖ ≤ 2j(|t|+4)` for `Re z > 1/2`,
`‖z‖ ≤ |t| + 4`. -/
theorem norm_LFunction_le_K {j : ℕ} [NeZero j] (χ : DirichletCharacter ℂ j) (hχ : χ ≠ 1)
    {z : ℂ} {t : ℝ} (hz : 1 / 2 < z.re) (hzt : ‖z‖ ≤ |t| + 4) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ 2 * j * (|t| + 4) := by
  have h := Contour.norm_LFunction_le_mul_norm_div_re χ hχ (by linarith : 0 < z.re)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have : (j : ℝ) * ‖z‖ ≤ j * (|t| + 4) := by gcongr
  have h4 : 0 ≤ (j : ℝ) * (|t| + 4) := by positivity
  nlinarith

theorem lBorelCaratheodoryBound_of_zeroTheorem (hZ : DirichletZeroTheorem) :
    Contour.LBorelCaratheodoryBound := by
  intro j _ χ hχ s hs1 hs2
  set L := DirichletCharacter.LFunction χ with hLdef
  set t := s.im with ht
  set K : ℝ := 2 * j * (|t| + 4) with hK
  have hj1 : (1 : ℝ) ≤ j := by
    have := NeZero.pos j
    exact_mod_cast this
  have hK8 : 8 ≤ K := by
    have : 0 ≤ |t| := abs_nonneg t
    rw [hK]; nlinarith
  have hKpos : 0 < K := by linarith
  have hLne : ∀ z : ℂ, 1 / 2 < z.re → L z ≠ 0 := fun z hz => hZ j χ z hz (Or.inl hχ)
  have hsne : L s ≠ 0 := hLne s (by linarith)
  -- upper bound (piece 1)
  have hnorm_s : ‖s‖ ≤ |t| + 4 := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at this
    linarith
  have hupper : ‖L s‖ ≤ K := norm_LFunction_le_K χ hχ (by linarith) hnorm_s
  have hK6 : K ≤ 3 ^ 7 * K ^ 6 := by
    have h1 : 1 ≤ K ^ 5 := one_le_pow₀ (by linarith)
    have : K ≤ K ^ 6 := by
      calc K = K * 1 := by ring
        _ ≤ K * K ^ 5 := by gcongr
        _ = K ^ 6 := by ring
    nlinarith
  refine ⟨hsne, hupper.trans hK6, ?_⟩
  -- lower bound: Borel–Carathéodory
  set c : ℂ := ⟨3 / 2, t⟩ with hc
  have hball_re : ∀ z ∈ ball c 1, 1 / 2 < z.re := by
    intro z hz
    rw [mem_ball, dist_eq] at hz
    have := Complex.abs_re_le_norm (z - c)
    rw [sub_re] at this
    have hcre : c.re = 3 / 2 := rfl
    rw [hcre] at this
    have := (abs_lt.mp (this.trans_lt hz)).1
    linarith
  have hball_norm : ∀ z ∈ ball c 1, ‖z‖ ≤ |t| + 4 := by
    intro z hz
    rw [mem_ball, dist_eq] at hz
    have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
    have h2 := Complex.norm_le_abs_re_add_abs_im c
    have hcre : c.re = 3 / 2 := rfl
    have hcim : c.im = t := rfl
    rw [hcre, hcim] at h2
    norm_num at h2
    linarith
  have hLdiff : DifferentiableOn ℂ L (ball c 1) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  obtain ⟨g, hgd, hgc, hgL⟩ := exists_log_on_ball one_pos hLdiff
    (fun z hz => hLne z (hball_re z hz))
  have hre : ∀ z ∈ ball c 1, (g z).re = Real.log ‖L z‖ := by
    intro z hz
    rw [hgL z hz, Complex.norm_exp, Real.log_exp]
  have hcmem : c ∈ ball c 1 := mem_ball_self one_pos
  obtain ⟨_, hcinv⟩ := norm_LFunction_centre_le χ t
  have hLc_pos : 0 < ‖L c‖ := norm_pos_iff.mpr (hLne c (hball_re c hcmem))
  have hlogc : -Real.log ‖L c‖ ≤ Real.log 3 := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hLc_pos) hcinv
  set M : ℝ := Real.log K + Real.log 3 with hM
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  have hMpos : 0 < M := by rw [hM]; linarith
  set G : ℂ → ℂ := fun w => g (c + w) - g c with hG
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, c + w ∈ ball c 1 := by
    intro w hw
    rw [mem_ball, dist_eq] at hw ⊢
    simpa using hw
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    have : DifferentiableOn ℂ (fun w => g (c + w)) (ball 0 1) :=
      hgd.comp ((differentiable_const c).add differentiable_id).differentiableOn
        (fun w hw => hmaps w hw)
    exact this.sub_const _
  have hGre : Set.MapsTo G (ball 0 1) {z | z.re ≤ M} := by
    intro w hw
    have hz := hmaps w hw
    simp only [Set.mem_ofPred_eq, hG, sub_re, hre _ hz, hre _ hcmem]
    have h1 : Real.log ‖L (c + w)‖ ≤ Real.log K :=
      Real.log_le_log (norm_pos_iff.mpr (hLne _ (hball_re _ hz)))
        (norm_LFunction_le_K χ hχ (hball_re _ hz) (hball_norm _ hz))
    rw [hM]; linarith
  -- the point
  set w0 : ℂ := s - c with hw0
  have hw0n : ‖w0‖ = 3 / 2 - s.re := by
    have : w0 = ((s.re - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hw0, hc, ht]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hw0mem : w0 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, hw0n]; linarith
  have hBC := Complex.borelCaratheodory_zero hMpos hGd hGre one_pos hw0mem (by simp [hG])
  have hBC' : ‖G w0‖ ≤ 6 * M := by
    refine hBC.trans ?_
    rw [div_le_iff₀ (by rw [hw0n]; linarith), hw0n]
    nlinarith
  have hGw0 : (G w0).re = Real.log ‖L s‖ - Real.log ‖L c‖ := by
    have hcs : c + w0 = s := by rw [hw0]; ring
    simp only [hG, sub_re, hcs]
    rw [hre s (by rw [← hcs]; exact hmaps w0 hw0mem), hre c hcmem]
  have hneg : -(G w0).re ≤ 6 * M := by
    have := Complex.abs_re_le_norm (G w0)
    linarith [neg_abs_le (G w0).re, (abs_le.mp this).1]
  have hfinal : -Real.log ‖L s‖ ≤ 6 * Real.log K + 7 * Real.log 3 := by
    rw [hGw0] at hneg; rw [hM] at hneg; linarith
  have hLs_pos : 0 < ‖L s‖ := norm_pos_iff.mpr hsne
  have htarget : Real.log (3 ^ 7 * K ^ 6) = 6 * Real.log K + 7 * Real.log 3 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [← Real.log_le_log_iff (inv_pos.mpr hLs_pos) (by positivity), htarget, Real.log_inv]
  exact hfinal

/-- **`RoughSWBorelCaratheodoryPremise` holds** (no residual premise). -/
theorem roughSWBorelCaratheodoryPremise : Contour.RoughSWBorelCaratheodoryPremise :=
  lBorelCaratheodoryBound_of_zeroTheorem

end GoldbachBelowTwo.Distribution.RoughSWProof.BC
