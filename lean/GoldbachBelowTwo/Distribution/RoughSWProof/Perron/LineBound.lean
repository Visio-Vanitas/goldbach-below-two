import GoldbachBelowTwo.Distribution.RoughSWProof.Contour.Residual
import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.Kernel

/-!
# Piece (e), pointwise: the integrand on the line `Re s = 1 - 1/log w`

`roughDirichletFn g χ w k s = (L(s,χ) · E(s))^{±1}` with `E(s) = ∏_{p ≤ w or (p ∣ k, p > w)}
(1 - χ(p) p^{-s})` (`+1` for `g = 1`, `-1` for `g = μ`). On `s = σ_w + iv`,
`σ_w = 1 - 1/log w`, combining piece 2 (`LBorelCaratheodoryBound`), the Euler/coprime deletion
bounds and the kernel decay (`norm_boxKernel_le`):
`‖F(s) K_h(s) N^s‖ ≤ 2·10^22 τ(k) j^6 (1+log w)^19 h^{-24} N e^{-log N/log w} / (1+v^2)`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open Complex GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-- The primes `p ≤ w` together with the primes `p ∣ k`, `p > w`. -/
noncomputable def deletedPrimes (w : ℝ) (k : ℕ) : Finset ℕ :=
  (⌊w⌋₊ + 1).primesBelow ∪ k.primeFactors.filter (fun p => w < (p : ℝ))

/-- The deleted Euler factors `∏_{p deleted} (1 - χ(p) p^{-s})`. -/
noncomputable def eulerDeleted {j : ℕ} (χ : DirichletCharacter ℂ j) (w : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ deletedPrimes w k, (1 - χ p * (p : ℂ) ^ (-s))

/-- Exponent `+1` for `g = 1`, `-1` otherwise (`g = μ`). -/
noncomputable def swSign (g : ℕ → ℝ) : ℤ := by
  classical exact if g = (fun _ => 1) then 1 else -1

/-- The continuation `(L(s,χ) E(s))^{±1}` of `∑ g(n) 1_{P^-(n)>w, (n,k)=1} χ(n) n^{-s}`. -/
noncomputable def roughDirichletFn (g : ℕ → ℝ) {j : ℕ} [NeZero j] (χ : DirichletCharacter ℂ j) (w : ℝ)
    (k : ℕ) (s : ℂ) : ℂ :=
  (DirichletCharacter.LFunction χ s * eulerDeleted χ w k s) ^ swSign g

/-- The shifted abscissa `σ_w = 1 - 1/log w`. -/
noncomputable def sigmaW (w : ℝ) : ℝ := 1 - 1 / Real.log w

theorem log_ge_four {w : ℝ} (hw : Real.exp 4 ≤ w) : 4 ≤ Real.log w := by
  have := Real.log_le_log (Real.exp_pos 4) hw
  rwa [Real.log_exp] at this

theorem sigmaW_bounds {w : ℝ} (hw : Real.exp 4 ≤ w) : 3 / 4 ≤ sigmaW w ∧ sigmaW w ≤ 1 := by
  have h4 := log_ge_four hw
  unfold sigmaW
  have h0 : 0 < 1 / Real.log w := by positivity
  have : 1 / Real.log w ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  constructor <;> linarith

theorem norm_eulerDeleted_le {j : ℕ} (χ : DirichletCharacter ℂ j) {w : ℝ}
    (hw : Real.exp 4 ≤ w) {k : ℕ} (hk : 0 < k) {s : ℂ} (hs : s.re = sigmaW w) :
    ‖eulerDeleted χ w k s‖ ≤ (1 + Real.log w) ^ 19 * tau k ∧
    ‖(eulerDeleted χ w k s)⁻¹‖ ≤ (1 + Real.log w) ^ 19 * tau k := by
  have hc : ∀ n : ℕ, ‖χ (n : ZMod j)‖ ≤ 1 := fun n => DirichletCharacter.norm_le_one χ _
  have hdisj : Disjoint ((⌊w⌋₊ + 1).primesBelow)
      (k.primeFactors.filter (fun p => w < (p : ℝ))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 : p < ⌊w⌋₊ + 1 := Nat.lt_of_mem_primesBelow hp
    have h2 : w < (p : ℝ) := (Finset.mem_filter.1 hp').2
    have h3 : p ≤ ⌊w⌋₊ := by omega
    have hw0 : 0 ≤ w := le_trans (Real.exp_pos 4).le hw
    have : (p : ℝ) ≤ w := (Nat.le_floor_iff hw0).1 h3
    linarith
  have hE := Contour.euler_deletion_norm_le hw (fun n => χ n) hc (s := s) (by rw [hs]; rfl)
  have hσ := sigmaW_bounds hw
  have hC := Contour.coprime_deletion_norm_le hw (fun n => χ n) hc (s := s)
    (by rw [hs]; linarith) hk (S := k.primeFactors.filter (fun p => w < (p : ℝ)))
    (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.1 hp).2)
  have h19 : 0 ≤ (1 + Real.log w) ^ 19 := by
    have := log_ge_four hw; positivity
  unfold eulerDeleted deletedPrimes
  rw [Finset.prod_union hdisj]
  constructor
  · rw [norm_mul]
    exact mul_le_mul hE.1 hC.1 (norm_nonneg _) h19
  · rw [mul_inv, norm_mul, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    exact mul_le_mul hE.2 hC.2 (norm_nonneg _) h19

/-- `‖s‖^{19} ≥ (3/4)^{19} (1 + (Im s)^2)` when `Re s ≥ 3/4`. -/
theorem norm_pow_19_ge {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    (3 / 4 : ℝ) ^ 19 * (1 + s.im ^ 2) ≤ ‖s‖ ^ 19 := by
  have hn : 3 / 4 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hsq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h2 : (3 / 4 : ℝ) ^ 2 * (1 + s.im ^ 2) ≤ ‖s‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg s.im]
  have h17 : (3 / 4 : ℝ) ^ 17 ≤ ‖s‖ ^ 17 := pow_le_pow_left₀ (by norm_num) hn 17
  calc (3 / 4 : ℝ) ^ 19 * (1 + s.im ^ 2) = (3 / 4) ^ 17 * ((3 / 4) ^ 2 * (1 + s.im ^ 2)) := by
        ring
    _ ≤ ‖s‖ ^ 17 * ‖s‖ ^ 2 := mul_le_mul h17 h2 (by positivity) (by positivity)
    _ = ‖s‖ ^ 19 := by ring

theorem npow_sigmaW {w : ℝ} {N : ℕ} (hN : 1 ≤ N) (v : ℝ) :
    ‖(N : ℂ) ^ ((sigmaW w : ℂ) + v * I)‖ = (N : ℝ) * Real.exp (-Real.log N / Real.log w) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [Real.rpow_def_of_pos hN0, sigmaW,
    show Real.log N * (1 - 1 / Real.log w) = Real.log N + (-Real.log N / Real.log w) by ring,
    Real.exp_add, Real.exp_log hN0]

/-- **Pointwise bound on the shifted line.** -/
theorem norm_integrand_le (hBC : Contour.LBorelCaratheodoryBound) {j : ℕ} [NeZero j]
    (χ : DirichletCharacter ℂ j) (hχ : χ ≠ 1) {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) {w h : ℝ}
    (hw : Real.exp 4 ≤ w) (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) (v : ℝ) :
    ‖roughDirichletFn g χ w k ((sigmaW w : ℂ) + v * I) *
        boxKernel h 24 ((sigmaW w : ℂ) + v * I) * (N : ℂ) ^ ((sigmaW w : ℂ) + v * I)‖ ≤
      2 * 10 ^ 22 * (tau k * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 / h ^ 24 *
        ((N : ℝ) * Real.exp (-Real.log N / Real.log w))) * (1 + v ^ 2)⁻¹ := by
  set s : ℂ := (sigmaW w : ℂ) + v * I with hsdef
  have hsre : s.re = sigmaW w := by simp [hsdef]
  have hsim : s.im = v := by simp [hsdef]
  obtain ⟨hσ1, hσ2⟩ := sigmaW_bounds hw
  have hl4 := log_ge_four hw
  set T : ℝ := (1 + Real.log w) ^ 19 * tau k with hT
  have hτ := one_le_tau hk
  have hT0 : 0 ≤ T := by positivity
  set B : ℝ := 3 ^ 7 * (2 * j * (|v| + 4)) ^ 6 with hB
  obtain ⟨hL0, hLu, hLi⟩ := hBC j χ hχ s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
  rw [hsim] at hLu hLi
  obtain ⟨hEu, hEi⟩ := norm_eulerDeleted_le χ hw hk hsre
  have hF : ‖roughDirichletFn g χ w k s‖ ≤ B * T := by
    unfold roughDirichletFn swSign
    split_ifs
    · rw [zpow_one, norm_mul]
      exact mul_le_mul hLu hEu (norm_nonneg _) (by positivity)
    · rw [zpow_neg, zpow_one, mul_inv, norm_mul]
      rw [norm_inv]
      exact mul_le_mul hLi hEi (norm_nonneg _) (by positivity)
  have hsn : 3 / 4 ≤ ‖s‖ := (by rw [hsre]; exact hσ1 : (3 : ℝ) / 4 ≤ s.re).trans
    (Complex.re_le_norm s)
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsn; norm_num at hsn
  have hK := norm_boxKernel_le hh 24 (s := s) (by rw [hsre]; linarith) hs0
  have hNs := npow_sigmaW (w := w) hN v
  rw [← hsdef] at hNs
  set P : ℝ := (N : ℝ) * Real.exp (-Real.log N / Real.log w) with hP
  have hP0 : 0 ≤ P := by positivity
  -- |v| + 4 ≤ (19/3)‖s‖
  have hv : |v| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
  have hv4 : |v| + 4 ≤ 19 / 3 * ‖s‖ := by linarith
  have hB' : B ≤ 3 ^ 7 * (2 * j * (19 / 3)) ^ 6 * ‖s‖ ^ 6 := by
    rw [hB]
    have : 2 * (j : ℝ) * (|v| + 4) ≤ 2 * j * (19 / 3) * ‖s‖ := by
      have : (0 : ℝ) ≤ 2 * j := by positivity
      nlinarith
    calc 3 ^ 7 * (2 * j * (|v| + 4)) ^ 6 ≤ 3 ^ 7 * (2 * j * (19 / 3) * ‖s‖) ^ 6 := by
          gcongr
      _ = _ := by ring
  have h19 := norm_pow_19_ge (s := s) (by rw [hsre]; linarith)
  rw [hsim] at h19
  have hspos : 0 < ‖s‖ := by linarith
  have hv2 : 0 < 1 + v ^ 2 := by positivity
  rw [norm_mul, norm_mul, hNs]
  have hKF : ‖roughDirichletFn g χ w k s‖ * ‖boxKernel h 24 s‖ ≤
      (3 ^ 7 * (2 * j * (19 / 3)) ^ 6 * ‖s‖ ^ 6 * T) * (2 ^ 24 / (h ^ 24 * ‖s‖ ^ (24 + 1))) :=
    mul_le_mul (hF.trans (mul_le_mul_of_nonneg_right hB' hT0)) hK (norm_nonneg _)
      (by positivity)
  have hsimp : (3 ^ 7 * (2 * j * (19 / 3)) ^ 6 * ‖s‖ ^ 6 * T) *
      (2 ^ 24 / (h ^ 24 * ‖s‖ ^ (24 + 1))) =
      3 ^ 7 * (2 * (19 / 3)) ^ 6 * 2 ^ 24 * ((j : ℝ) ^ 6 * T / h ^ 24) / ‖s‖ ^ 19 := by
    field_simp
    ring
  rw [hsimp] at hKF
  have hinv : 1 / ‖s‖ ^ 19 ≤ (4 / 3) ^ 19 * (1 + v ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = (4 / 3) ^ 19 * (1 + v ^ 2)⁻¹ * ((3 / 4) ^ 19 * (1 + v ^ 2)) := by
          field_simp
      _ ≤ (4 / 3) ^ 19 * (1 + v ^ 2)⁻¹ * ‖s‖ ^ 19 := by gcongr
  set X : ℝ := (j : ℝ) ^ 6 * T / h ^ 24 with hX
  have hX0 : 0 ≤ X := by positivity
  have hfin : 3 ^ 7 * (2 * (19 / 3)) ^ 6 * 2 ^ 24 * X / ‖s‖ ^ 19 ≤
      2 * 10 ^ 22 * X * (1 + v ^ 2)⁻¹ := by
    have e : 3 ^ 7 * (2 * (19 / 3)) ^ 6 * 2 ^ 24 * X / ‖s‖ ^ 19 =
        (3 ^ 7 * (2 * (19 / 3)) ^ 6 * 2 ^ 24 * X) * (1 / ‖s‖ ^ 19) := by ring
    rw [e]
    calc (3 ^ 7 * (2 * (19 / 3)) ^ 6 * 2 ^ 24 * X) * (1 / ‖s‖ ^ 19)
        ≤ (3 ^ 7 * (2 * (19 / 3)) ^ 6 * 2 ^ 24 * X) * ((4 / 3) ^ 19 * (1 + v ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (3 ^ 7 * (2 * (19 / 3)) ^ 6 * 2 ^ 24 * (4 / 3) ^ 19) * (X * (1 + v ^ 2)⁻¹) := by ring
      _ ≤ (2 * 10 ^ 22) * (X * (1 + v ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 * 10 ^ 22 * X * (1 + v ^ 2)⁻¹ := by ring
  have hgoal : 2 * 10 ^ 22 * (tau k * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 / h ^ 24 * P) *
      (1 + v ^ 2)⁻¹ = (2 * 10 ^ 22 * X * (1 + v ^ 2)⁻¹) * P := by
    rw [hX, hT]; ring
  rw [hgoal]
  exact mul_le_mul_of_nonneg_right (hKF.trans hfin) hP0

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
