import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.KloostermanRel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, step 3: Smooth variable separation and Euler-derivative bounds from `Bump ψ`

Given `Bump ψ` (support in `[1/2, 5/2]`, `|ψ^{(j)}| ≤ 4^j j!(j+1)!`), we separate the coupled
kernel weight `ψ(c/C) · ψ̂(ε m D / c)` in the three log-variables
`a₁ = log(m/P)`, `a₂ = log(|u|/Y)`, `a₃ = log(z/Z) ∈ [0, log 2]` around `t = log(y/Y₀)`, where
`y = 4π√(m A |u|)/(c√z)` and `Y₀ = 4π√(APY)/(C√Z)`:
```
ψ(c/C) · ψ̂(ε m D / c) = p((a₁ + a₂ - a₃)/2 - t) · q((a₁ - a₂ + a₃)/2 + t),
```
with `p(u) = ψ(e^u)` and `q(r) = ψ̂(ρ e^r)`, `ρ = ε P D / C`.

Key results (all proved from `Bump ψ`, zero `sorry`):
* `norm_iteratedDeriv_p_le`, `norm_iteratedDeriv_q_le`: uniform bounds on `‖p^{(i)}‖_∞` and
  `‖q^{(j)}‖_∞` for `i, j ≤ 7`, independent of `ρ`.
* `eulerBound_separatedPhi`: each separated test function `y ↦ G_ij i j u₁ u₂ u₃ (log(y/Y₀))`
  (`i + j ≤ 3`, `u₁, u₂, u₃ ∈ [0, log 2]`) satisfies `EulerBound φ (Y₀/4) (4*Y₀) (10^58)`.
* `anchored_ftc_1d_bound`: 1D anchored FTC + `Finset` filtering bound, applied iteratively in
  `a₃`, `a₂`, `a₁` to prove `norm_dyadicCell_le_of_separated`.
-/

open Complex MeasureTheory Finset
open scoped ContDiff FourierTransform

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-! ### Recursive bounds for `x ∂_x` and `(-1 - x ∂_x)` on `Bump ψ` -/

/-- `Op1 f x = x * f'(x)`. -/
noncomputable def op1 (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x

/-- `Op2 f x = -f(x) - x * f'(x) = -(x * f(x))'`. -/
noncomputable def op2 (f : ℝ → ℝ) (x : ℝ) : ℝ := -f x - x * deriv f x

private theorem contDiff_deriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 hf).2

private theorem supp_deriv_real {f : ℝ → ℝ} (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) :
    ∀ x, deriv f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2 := by
  intro x hx
  by_contra hnot
  have hopen : IsOpen ((Set.Icc (1 / 2 : ℝ) (5 / 2))ᶜ) := isClosed_Icc.isOpen_compl
  have hmem : x ∈ (Set.Icc (1 / 2 : ℝ) (5 / 2))ᶜ := hnot
  have hev : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    by_contra hne
    exact hy (hsupp y hne)
  have hd : deriv f x = 0 := by
    rw [hev.deriv_eq, deriv_const]
  exact hx hd

private theorem contDiff_op1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (op1 f) :=
  contDiff_id.mul (contDiff_deriv_real hf)

private theorem contDiff_op2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (op2 f) :=
  hf.neg.sub (contDiff_id.mul (contDiff_deriv_real hf))

private theorem supp_op1 {f : ℝ → ℝ} (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) :
    ∀ x, op1 f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2 := by
  intro x hx
  apply supp_deriv_real hsupp x
  intro h0; apply hx; simp [op1, h0]

private theorem supp_op2 {f : ℝ → ℝ} (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) :
    ∀ x, op2 f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2 := by
  intro x hx
  by_contra hnot
  have hf0 : f x = 0 := by by_contra h; exact hnot (hsupp x h)
  have hd0 : deriv f x = 0 := by by_contra h; exact hnot (supp_deriv_real hsupp x h)
  apply hx; simp [op2, hf0, hd0]

private theorem iteratedDeriv_id_mul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun y => y * h y) x =
        if k = 0 then x * h x
        else x * iteratedDeriv k h x + (k : ℝ) * iteratedDeriv (k - 1) h x
  | 0, x => by simp
  | k + 1, x => by
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun y => y * h y) =
          if k = 0 then (fun y => y * h y)
          else (fun y => y * iteratedDeriv k h y + (k : ℝ) * iteratedDeriv (k - 1) h y) := by
        funext y
        have := iteratedDeriv_id_mul hh k y
        split_ifs at this ⊢ <;> exact this
      rw [hfun]
      have hd_iter : ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m h) := fun m => by
        induction m with
        | zero => simpa using hh
        | succ m ih => rw [iteratedDeriv_succ]; exact contDiff_deriv_real ih
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          add_tsub_cancel_right, iteratedDeriv_zero]
        have h1 : HasDerivAt (fun y : ℝ => y * h y) (1 * h x + x * deriv h x) x :=
          (hasDerivAt_id x).mul ((hh.differentiable (by simp) x).hasDerivAt)
        rw [h1.deriv, iteratedDeriv_one]; ring
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
        have h1 : HasDerivAt (fun y : ℝ => y * iteratedDeriv (k' + 1) h y)
            (1 * iteratedDeriv (k' + 1) h x + x * deriv (iteratedDeriv (k' + 1) h) x) x :=
          (hasDerivAt_id x).mul (((hd_iter (k' + 1)).differentiable (by simp) x).hasDerivAt)
        have h2 : HasDerivAt (fun y : ℝ => ((k' + 1 : ℕ) : ℝ) * iteratedDeriv k' h y)
            (((k' + 1 : ℕ) : ℝ) * deriv (iteratedDeriv k' h) x) x :=
          (((hd_iter k').differentiable (by simp) x).hasDerivAt).const_mul _
        have h12 : HasDerivAt
            (fun y => y * iteratedDeriv (k' + 1) h y + ((k' + 1 : ℕ) : ℝ) * iteratedDeriv k' h y)
            ((1 * iteratedDeriv (k' + 1) h x + x * deriv (iteratedDeriv (k' + 1) h) x) +
              ((k' + 1 : ℕ) : ℝ) * deriv (iteratedDeriv k' h) x) x := h1.add h2
        rw [h12.deriv]
        have hs1 : deriv (iteratedDeriv (k' + 1) h) x = iteratedDeriv (k' + 2) h x :=
          (iteratedDeriv_succ (f := h) (n := k' + 1)).symm ▸ rfl
        have hs2 : deriv (iteratedDeriv k' h) x = iteratedDeriv (k' + 1) h x :=
          (iteratedDeriv_succ (f := h) (n := k')).symm ▸ rfl
        rw [hs1, hs2]
        push_cast; ring

private theorem supp_iteratedDeriv {f : ℝ → ℝ}
    (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) :
    ∀ (k : ℕ) (x : ℝ), iteratedDeriv k f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2
  | 0, x, hx => hsupp x (by simpa using hx)
  | k + 1, x, hx => by
      rw [iteratedDeriv_succ] at hx
      exact supp_deriv_real (supp_iteratedDeriv hsupp k) x hx

private theorem bump_deriv_le_M0 {ψ : ℝ → ℝ} (hB : Bump ψ) {k : ℕ} (hk : k ≤ 7) (x : ℝ) :
    |iteratedDeriv k ψ x| ≤ 4 ^ 7 * (Nat.factorial 7 : ℝ) * (Nat.factorial 8 : ℝ) := by
  refine (hB.deriv_bound k x).trans ?_
  have h1 : (4 : ℝ) ^ k ≤ 4 ^ 7 := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (k.factorial : ℝ) ≤ (Nat.factorial 7 : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  have h3 : ((k + 1).factorial : ℝ) ≤ (Nat.factorial 8 : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h12 : (4 : ℝ) ^ k * k.factorial ≤ 4 ^ 7 * Nat.factorial 7 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  exact mul_le_mul h12 h3 (by positivity) (by positivity)

/-- Uniform constant `M₀ = 4^7 * 7! * 8!`. -/
noncomputable def bumpM0 : ℝ := 4 ^ 7 * (Nat.factorial 7 : ℝ) * (Nat.factorial 8 : ℝ)

private theorem bumpM0_nonneg : 0 ≤ bumpM0 := by unfold bumpM0; positivity

private theorem contDiff_op1_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ j : ℕ, ContDiff ℝ ∞ (op1^[j] f)
  | 0 => hf
  | j + 1 => by rw [Function.iterate_succ_apply']; exact contDiff_op1 (contDiff_op1_iter hf j)

private theorem contDiff_op2_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ j : ℕ, ContDiff ℝ ∞ (op2^[j] f)
  | 0 => hf
  | j + 1 => by rw [Function.iterate_succ_apply']; exact contDiff_op2 (contDiff_op2_iter hf j)

private theorem supp_op2_iter {f : ℝ → ℝ} (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) :
    ∀ (j : ℕ) (x : ℝ), (op2^[j] f) x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2
  | 0 => hsupp
  | j + 1 => by rw [Function.iterate_succ_apply']; exact supp_op2 (supp_op2_iter hsupp j)

private theorem op1_iter_props {ψ : ℝ → ℝ} (hB : Bump ψ) :
    ∀ j : ℕ, ContDiff ℝ ∞ (op1^[j] ψ) ∧
      (∀ x, (op1^[j] ψ) x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) ∧
      (∀ k, j + k ≤ 7 → ∀ x, |iteratedDeriv k (op1^[j] ψ) x| ≤ 10 ^ j * bumpM0)
  | 0 => ⟨hB.smooth, hB.supp, fun k hk x => by simpa [bumpM0] using bump_deriv_le_M0 hB hk x⟩
  | j + 1 => by
      obtain ⟨hcd, hsupp, hbd⟩ := op1_iter_props hB j
      rw [Function.iterate_succ_apply']
      refine ⟨contDiff_op1 hcd, supp_op1 hsupp, fun k hjk x => ?_⟩
      have hM0 : 0 ≤ bumpM0 := bumpM0_nonneg
      by_cases hx : iteratedDeriv k (op1 (op1^[j] ψ)) x = 0
      · rw [hx, abs_zero]; positivity
      have hxs : 1 / 2 ≤ x ∧ x ≤ 5 / 2 := supp_iteratedDeriv (supp_op1 hsupp) k x hx
      have hid := iteratedDeriv_id_mul (contDiff_deriv_real hcd) k x
      have hop : op1 (op1^[j] ψ) = fun y => y * deriv (op1^[j] ψ) y := rfl
      rw [hop, hid]
      have hd_shift : ∀ m : ℕ, iteratedDeriv m (deriv (op1^[j] ψ)) x =
          iteratedDeriv (m + 1) (op1^[j] ψ) x := fun m => by
        rw [← iteratedDeriv_succ']
      split_ifs with hk0
      · subst hk0
        rw [abs_mul, abs_of_nonneg (by linarith [hxs.1])]
        have h1 : |deriv (op1^[j] ψ) x| ≤ 10 ^ j * bumpM0 := by
          simpa [iteratedDeriv_one] using hbd 1 (by omega) x
        calc x * |deriv (op1^[j] ψ) x| ≤ (5 / 2) * (10 ^ j * bumpM0) :=
              mul_le_mul hxs.2 h1 (abs_nonneg _) (by positivity)
          _ ≤ 10 ^ (j + 1) * bumpM0 := by
              rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ 10 ^ j * bumpM0 by positivity]
      · rw [hd_shift k, hd_shift (k - 1)]
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub]
        have h1 : |iteratedDeriv (k + 1) (op1^[j] ψ) x| ≤ 10 ^ j * bumpM0 := hbd (k + 1) (by omega) x
        have h2 : |iteratedDeriv k (op1^[j] ψ) x| ≤ 10 ^ j * bumpM0 := hbd k (by omega) x
        have hkR : (k : ℝ) ≤ 7 := by exact_mod_cast (show k ≤ 7 by omega)
        calc |x * iteratedDeriv (k + 1) (op1^[j] ψ) x + (k : ℝ) * iteratedDeriv k (op1^[j] ψ) x|
            ≤ |x * iteratedDeriv (k + 1) (op1^[j] ψ) x| +
                |(k : ℝ) * iteratedDeriv k (op1^[j] ψ) x| := abs_add_le _ _
          _ = x * |iteratedDeriv (k + 1) (op1^[j] ψ) x| +
                (k : ℝ) * |iteratedDeriv k (op1^[j] ψ) x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (a := x) (by linarith [hxs.1]),
                abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
          _ ≤ (5 / 2) * (10 ^ j * bumpM0) + 7 * (10 ^ j * bumpM0) :=
              add_le_add (mul_le_mul hxs.2 h1 (abs_nonneg _) (by positivity))
                (mul_le_mul hkR h2 (abs_nonneg _) (by positivity))
          _ ≤ 10 ^ (j + 1) * bumpM0 := by
              rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ 10 ^ j * bumpM0 by positivity]

private theorem op2_iter_props {ψ : ℝ → ℝ} (hB : Bump ψ) :
    ∀ j : ℕ, ContDiff ℝ ∞ (op2^[j] ψ) ∧
      (∀ x, (op2^[j] ψ) x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) ∧
      (∀ k, j + k ≤ 7 → ∀ x, |iteratedDeriv k (op2^[j] ψ) x| ≤ 11 ^ j * bumpM0)
  | 0 => ⟨hB.smooth, hB.supp, fun k hk x => by simpa [bumpM0] using bump_deriv_le_M0 hB hk x⟩
  | j + 1 => by
      obtain ⟨hcd, hsupp, hbd⟩ := op2_iter_props hB j
      rw [Function.iterate_succ_apply']
      refine ⟨contDiff_op2 hcd, supp_op2 hsupp, fun k hjk x => ?_⟩
      have hM0 : 0 ≤ bumpM0 := bumpM0_nonneg
      by_cases hx : iteratedDeriv k (op2 (op2^[j] ψ)) x = 0
      · rw [hx, abs_zero]; positivity
      have hxs : 1 / 2 ≤ x ∧ x ≤ 5 / 2 := supp_iteratedDeriv (supp_op2 hsupp) k x hx
      have hsub_iter : iteratedDeriv k (op2 (op2^[j] ψ)) x =
          -iteratedDeriv k (op2^[j] ψ) x - iteratedDeriv k (fun y => y * deriv (op2^[j] ψ) y) x := by
        have hop' : op2 (op2^[j] ψ) = -(op2^[j] ψ) - op1 (op2^[j] ψ) := rfl
        have h1 : ContDiffAt ℝ k (-(op2^[j] ψ)) x :=
          (hcd.neg.contDiffAt).of_le (by simp)
        have h2 : ContDiffAt ℝ k (op1 (op2^[j] ψ)) x :=
          ((contDiff_op1 hcd).contDiffAt).of_le (by simp)
        rw [hop', iteratedDeriv_sub h1 h2, iteratedDeriv_neg]; rfl
      rw [hsub_iter, iteratedDeriv_id_mul (contDiff_deriv_real hcd) k x]
      have hd_shift : ∀ m : ℕ, iteratedDeriv m (deriv (op2^[j] ψ)) x =
          iteratedDeriv (m + 1) (op2^[j] ψ) x := fun m => by
        rw [← iteratedDeriv_succ']
      have h0 : |iteratedDeriv k (op2^[j] ψ) x| ≤ 11 ^ j * bumpM0 := hbd k (by omega) x
      split_ifs with hk0
      · subst hk0
        have h1 : |deriv (op2^[j] ψ) x| ≤ 11 ^ j * bumpM0 := by
          simpa [iteratedDeriv_one] using hbd 1 (by omega) x
        calc |-iteratedDeriv 0 (op2^[j] ψ) x - x * deriv (op2^[j] ψ) x|
            ≤ |-iteratedDeriv 0 (op2^[j] ψ) x| + |x * deriv (op2^[j] ψ) x| := abs_sub _ _
          _ = |iteratedDeriv 0 (op2^[j] ψ) x| + x * |deriv (op2^[j] ψ) x| := by
              rw [abs_neg, abs_mul, abs_of_nonneg (a := x) (by linarith [hxs.1])]
          _ ≤ 11 ^ j * bumpM0 + (5 / 2) * (11 ^ j * bumpM0) :=
              add_le_add h0 (mul_le_mul hxs.2 h1 (abs_nonneg _) (by positivity))
          _ ≤ 11 ^ (j + 1) * bumpM0 := by
              rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ 11 ^ j * bumpM0 by positivity]
      · rw [hd_shift k, hd_shift (k - 1)]
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub]
        have h1 : |iteratedDeriv (k + 1) (op2^[j] ψ) x| ≤ 11 ^ j * bumpM0 := hbd (k + 1) (by omega) x
        have hkR : (k : ℝ) ≤ 7 := by exact_mod_cast (show k ≤ 7 by omega)
        calc |-iteratedDeriv k (op2^[j] ψ) x -
              (x * iteratedDeriv (k + 1) (op2^[j] ψ) x + (k : ℝ) * iteratedDeriv k (op2^[j] ψ) x)|
            ≤ |-iteratedDeriv k (op2^[j] ψ) x| +
              |x * iteratedDeriv (k + 1) (op2^[j] ψ) x + (k : ℝ) * iteratedDeriv k (op2^[j] ψ) x| :=
              abs_sub _ _
          _ ≤ |iteratedDeriv k (op2^[j] ψ) x| +
              (|x * iteratedDeriv (k + 1) (op2^[j] ψ) x| +
                |(k : ℝ) * iteratedDeriv k (op2^[j] ψ) x|) := by
              rw [abs_neg]; exact add_le_add le_rfl (abs_add_le _ _)
          _ = |iteratedDeriv k (op2^[j] ψ) x| +
              (x * |iteratedDeriv (k + 1) (op2^[j] ψ) x| +
                (k : ℝ) * |iteratedDeriv k (op2^[j] ψ) x|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (a := x) (by linarith [hxs.1]),
                abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
          _ ≤ 11 ^ j * bumpM0 + ((5 / 2) * (11 ^ j * bumpM0) + 7 * (11 ^ j * bumpM0)) :=
              add_le_add h0 (add_le_add (mul_le_mul hxs.2 h1 (abs_nonneg _) (by positivity))
                (mul_le_mul hkR h0 (abs_nonneg _) (by positivity)))
          _ ≤ 11 ^ (j + 1) * bumpM0 := by
              rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ 11 ^ j * bumpM0 by positivity]

/-! ### Derivatives of `p(u) = ψ(e^u)` and `q(r) = ψ̂(ρ e^r)` -/

theorem iteratedDeriv_comp_exp_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (j : ℕ) (u : ℝ), iteratedDeriv j (fun v => (f (Real.exp v) : ℂ)) u =
      ((op1^[j] f) (Real.exp u) : ℂ)
  | 0, _ => rfl
  | j + 1, u => by
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv j (fun v => (f (Real.exp v) : ℂ)) =
          fun v => ((op1^[j] f) (Real.exp v) : ℂ) :=
        funext (iteratedDeriv_comp_exp_real hf j)
      rw [hfun]
      have hcd : ContDiff ℝ ∞ (op1^[j] f) := contDiff_op1_iter hf j
      have hd_r : HasDerivAt (fun v => (op1^[j] f) (Real.exp v))
          (deriv (op1^[j] f) (Real.exp u) * Real.exp u) u :=
        ((hcd.differentiable (by simp) (Real.exp u)).hasDerivAt).comp u (Real.hasDerivAt_exp u)
      have hd_c : HasDerivAt (fun v => ((op1^[j] f) (Real.exp v) : ℂ))
          (((deriv (op1^[j] f) (Real.exp u) * Real.exp u : ℝ) : ℂ)) u :=
        hd_r.ofReal_comp
      rw [hd_c.deriv, Function.iterate_succ_apply']
      unfold op1
      push_cast; ring

theorem norm_iteratedDeriv_p_le {ψ : ℝ → ℝ} (hB : Bump ψ) {j : ℕ} (hj : j ≤ 7) (u : ℝ) :
    ‖iteratedDeriv j (fun v => (ψ (Real.exp v) : ℂ)) u‖ ≤ 10 ^ j * bumpM0 := by
  rw [iteratedDeriv_comp_exp_real hB.smooth j u, Complex.norm_real, Real.norm_eq_abs]
  simpa using (op1_iter_props hB j).2.2 0 (by omega) (Real.exp u)

/-- Express `psiHat f ξ` as an interval integral on `[0, 3]` when `supp f ⊆ [1/2, 5/2]`. -/
private theorem psiHat_eq_intervalIntegral {f : ℝ → ℝ}
    (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) (ξ : ℝ) :
    psiHat f ξ = ∫ t in (0 : ℝ)..3,
      Complex.exp (-2 * Real.pi * I * (t : ℂ) * (ξ : ℂ)) * (f t : ℂ) := by
  unfold psiHat
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrew : (fun t : ℝ => Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * I) • (f t : ℂ)) =
      fun t : ℝ => Complex.exp (-2 * Real.pi * I * (t : ℂ) * (ξ : ℂ)) * (f t : ℂ) := by
    funext t
    rw [smul_eq_mul]; congr 2; push_cast; ring
  rw [hrew, intervalIntegral.integral_of_le (by norm_num)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  have hf0 : f t = 0 := by
    by_contra hne
    have h := hsupp t hne
    exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [hf0]

/-- Key differentiation identity: `d/dr [ψ̂(f)(ρ e^r)] = ψ̂(Op2 f)(ρ e^r)`. -/
private theorem hasDerivAt_psiHat_exp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) (ρ r : ℝ) :
    HasDerivAt (fun u => psiHat f (ρ * Real.exp u)) (psiHat (op2 f) (ρ * Real.exp r)) r := by
  have heq : (fun u => psiHat f (ρ * Real.exp u)) =
      fun u => ∫ t in (0 : ℝ)..3,
        Complex.exp (-2 * Real.pi * I * (t : ℂ) * ((ρ * Real.exp u : ℝ) : ℂ)) * (f t : ℂ) :=
    funext fun u => psiHat_eq_intervalIntegral hsupp (ρ * Real.exp u)
  rw [heq]
  set F : ℝ → ℝ → ℂ := fun u t =>
    Complex.exp (-2 * Real.pi * I * (t : ℂ) * ((ρ * Real.exp u : ℝ) : ℂ)) * (f t : ℂ)
  set F' : ℝ → ℝ → ℂ := fun u t =>
    (-2 * Real.pi * I * (t : ℂ) * ((ρ * Real.exp u : ℝ) : ℂ)) *
      Complex.exp (-2 * Real.pi * I * (t : ℂ) * ((ρ * Real.exp u : ℝ) : ℂ)) * (f t : ℂ)
  have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    refine (Complex.continuous_exp.comp ?_).mul (Complex.continuous_ofReal.comp (hf.continuous.comp continuous_snd))
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp continuous_fst)))))
  have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    have hlin : Continuous (fun p : ℝ × ℝ =>
        -2 * (Real.pi : ℂ) * I * (p.2 : ℂ) * ((ρ * Real.exp p.1 : ℝ) : ℂ)) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp continuous_fst)))
    exact (hlin.mul (Complex.continuous_exp.comp hlin)).mul
      (Complex.continuous_ofReal.comp (hf.continuous.comp continuous_snd))
  have hderiv_pt : ∀ u t, HasDerivAt (fun v => F v t) (F' u t) u := by
    intro u t
    have h1 : HasDerivAt (fun v : ℝ => ((ρ * Real.exp v : ℝ) : ℂ))
        (((ρ * Real.exp u : ℝ) : ℂ)) u := by
      have hreal : HasDerivAt (fun v : ℝ => ρ * Real.exp v) (ρ * Real.exp u) u :=
        (Real.hasDerivAt_exp u).const_mul ρ
      exact hreal.ofReal_comp
    have h2 : HasDerivAt (fun v : ℝ => -2 * (Real.pi : ℂ) * I * (t : ℂ) * ((ρ * Real.exp v : ℝ) : ℂ))
        (-2 * (Real.pi : ℂ) * I * (t : ℂ) * ((ρ * Real.exp u : ℝ) : ℂ)) u :=
      h1.const_mul _
    have h3 := (h2.cexp).mul_const (f t : ℂ)
    convert h3 using 1
    simp only [F']; ring
  -- Bound `‖F' v t‖` uniformly on `v ∈ [r - 1, r + 1]`, `t ∈ [0, 3]`
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := r - 1) (b := r + 1) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 3))).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hball : ∀ᶠ v in nhds r, v ∈ Set.Icc (r - 1) (r + 1) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hdiff_int : HasDerivAt (fun u => ∫ t in (0 : ℝ)..3, F u t)
      (∫ t in (0 : ℝ)..3, F' r t) r := by
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (s := Set.Icc (r - 1) (r + 1)) (F := F) (F' := F') (bound := fun _ => max M 0)
      (a := 0) (b := 3) (x₀ := r)
      (Icc_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun u =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 3)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ht v hv => by
        rw [Set.uIoc_of_le (by norm_num)] at ht
        have hmem : (v, t) ∈ Set.Icc (r - 1) (r + 1) ×ˢ Set.Icc (0 : ℝ) 3 :=
          ⟨hv, ⟨le_of_lt ht.1, ht.2⟩⟩
        exact le_trans (hM (v, t) hmem) (le_max_left M 0))
      (intervalIntegrable_const)
      (Filter.Eventually.of_forall fun t _ v _ => hderiv_pt v t)
    exact h.2
  -- Now integrate by parts on `[0, 3]` to identify `∫₀³ F' r t dt = psiHat (op2 f) (ρ * exp r)`
  have hibp : ∫ t in (0 : ℝ)..3, F' r t = psiHat (op2 f) (ρ * Real.exp r) := by
    rw [psiHat_eq_intervalIntegral (supp_op2 hsupp)]
    set ξ : ℝ := ρ * Real.exp r
    set ufn : ℝ → ℂ := fun t => ((t * f t : ℝ) : ℂ)
    set ufn' : ℝ → ℂ := fun t => (((f t + t * deriv f t : ℝ) : ℂ))
    set vfn : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * I * (t : ℂ) * (ξ : ℂ))
    set vfn' : ℝ → ℂ := fun t =>
      (-2 * Real.pi * I * (ξ : ℂ)) * Complex.exp (-2 * Real.pi * I * (t : ℂ) * (ξ : ℂ))
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 3, HasDerivAt ufn (ufn' t) t := by
      intro t _
      have hr : HasDerivAt (fun s : ℝ => s * f s) (1 * f t + t * deriv f t) t :=
        (hasDerivAt_id t).mul ((hf.differentiable (by simp) t).hasDerivAt)
      rw [one_mul] at hr
      exact hr.ofReal_comp
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 3, HasDerivAt vfn (vfn' t) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => -2 * (Real.pi : ℂ) * I * (s : ℂ) * (ξ : ℂ))
          (-2 * (Real.pi : ℂ) * I * (ξ : ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
        have h2 := (h1.const_mul (-2 * (Real.pi : ℂ) * I)).mul_const (ξ : ℂ)
        convert h2 using 1; ring
      have hcexp := hlin.cexp
      convert hcexp using 1
      simp only [vfn']; ring
    have hu'_int : IntervalIntegrable ufn' volume 0 3 := by
      have hc : Continuous ufn' := Complex.continuous_ofReal.comp
        (hf.continuous.add (continuous_id.mul (contDiff_deriv_real hf).continuous))
      exact hc.intervalIntegrable 0 3
    have hv'_int : IntervalIntegrable vfn' volume 0 3 := by
      have hc : Continuous vfn' := continuous_const.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      exact hc.intervalIntegrable 0 3
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hf0 : f 0 = 0 := by
      by_contra hne; have := hsupp 0 hne; linarith
    have hf3 : f 3 = 0 := by
      by_contra hne; have := hsupp 3 hne; linarith
    have hbdy : ufn 3 * vfn 3 - ufn 0 * vfn 0 = 0 := by
      simp [ufn, hf0, hf3]
    rw [hbdy, zero_sub] at hparts
    have hlhs : ∫ t in (0 : ℝ)..3, F' r t = ∫ t in (0 : ℝ)..3, ufn t * vfn' t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [F', ufn, vfn', ξ]; push_cast; ring
    have hrhs : -(∫ t in (0 : ℝ)..3, ufn' t * vfn t) =
        ∫ t in (0 : ℝ)..3, Complex.exp (-2 * Real.pi * I * (t : ℂ) * (ξ : ℂ)) * (op2 f t : ℂ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [ufn', vfn, op2, ξ]; push_cast; ring
    rw [hlhs, hparts, hrhs]
  rw [← hibp]
  exact hdiff_int

theorem contDiff_psiHat_exp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) (ρ : ℝ) :
    ContDiff ℝ ∞ (fun u => psiHat f (ρ * Real.exp u)) := by
  suffices h : ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      (∀ x, g x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) →
      ContDiff ℝ n (fun u => psiHat g (ρ * Real.exp u)) by
    exact contDiff_infty.2 fun n => h n f hf hsupp
  intro n
  induction n with
  | zero =>
    intro g hg hsg
    simp only [Nat.cast_zero, contDiff_zero]
    have hdiff : Differentiable ℝ (fun u => psiHat g (ρ * Real.exp u)) :=
      fun r => (hasDerivAt_psiHat_exp hg hsg ρ r).differentiableAt
    exact hdiff.continuous
  | succ n ih =>
    intro g hg hsg
    simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun r => (hasDerivAt_psiHat_exp hg hsg ρ r).differentiableAt, ?_, ?_⟩
    · simp
    · have hdeq : deriv (fun u => psiHat g (ρ * Real.exp u)) =
          fun u => psiHat (op2 g) (ρ * Real.exp u) :=
        funext fun r => (hasDerivAt_psiHat_exp hg hsg ρ r).deriv
      rw [hdeq]
      exact ih (op2 g) (contDiff_op2 hg) (supp_op2 hsg)

theorem iteratedDeriv_psiHat_exp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) (ρ : ℝ) :
    ∀ (j : ℕ) (r : ℝ),
      iteratedDeriv j (fun u => psiHat f (ρ * Real.exp u)) r =
        psiHat (op2^[j] f) (ρ * Real.exp r)
  | 0, _ => rfl
  | j + 1, r => by
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv j (fun u => psiHat f (ρ * Real.exp u)) =
          fun u => psiHat (op2^[j] f) (ρ * Real.exp u) :=
        funext (iteratedDeriv_psiHat_exp hf hsupp ρ j)
      rw [hfun]
      rw [(hasDerivAt_psiHat_exp (contDiff_op2_iter hf j) (supp_op2_iter hsupp j) ρ r).deriv,
        Function.iterate_succ_apply']

private theorem norm_psiHat_le_two_mul {f : ℝ → ℝ}
    (hsupp : ∀ x, f x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x, |f x| ≤ B) (ξ : ℝ) :
    ‖psiHat f ξ‖ ≤ 2 * B := by
  unfold psiHat
  refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
  have hle : ∀ t : ℝ, ‖(f t : ℂ)‖ ≤ (Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (fun _ => B) t := by
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases h0 : f t = 0
    · rw [h0, abs_zero]; exact Set.indicator_nonneg (fun _ _ => hB) t
    · rw [Set.indicator_of_mem (hsupp t h0)]; exact hbound t
  have hint : Integrable ((Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (fun _ : ℝ => B)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  calc ∫ t, ‖(f t : ℂ)‖ ≤ ∫ t, (Set.Icc (1 / 2 : ℝ) (5 / 2)).indicator (fun _ => B) t :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * B := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
        norm_num

theorem norm_iteratedDeriv_q_le {ψ : ℝ → ℝ} (hB : Bump ψ) (ρ : ℝ) {j : ℕ} (hj : j ≤ 7) (r : ℝ) :
    ‖iteratedDeriv j (fun u => psiHat ψ (ρ * Real.exp u)) r‖ ≤ 2 * 11 ^ j * bumpM0 := by
  rw [iteratedDeriv_psiHat_exp hB.smooth hB.supp ρ j r]
  have hp := op2_iter_props hB j
  have hM0 : 0 ≤ bumpM0 := bumpM0_nonneg
  have hbound : ∀ x, |(op2^[j] ψ) x| ≤ 11 ^ j * bumpM0 := fun x => by
    simpa using hp.2.2 0 (by omega) x
  have := norm_psiHat_le_two_mul hp.2.1 (by positivity) hbound (ρ * Real.exp r)
  linarith

/-! ### The separated basis functions `G_ij` and their `EulerBound` -/

/-- The `(i, j)`-th separated basis function in log-coordinates `(a₁, a₂, a₃, t)`. -/
noncomputable def sepBasis (ψ : ℝ → ℝ) (ρ : ℝ) (i j : ℕ) (a₁ a₂ a₃ t : ℝ) : ℂ :=
  iteratedDeriv i (fun v => (ψ (Real.exp v) : ℂ)) ((a₁ + a₂ - a₃) / 2 - t) *
    iteratedDeriv j (fun u => psiHat ψ (ρ * Real.exp u)) ((a₁ - a₂ + a₃) / 2 + t)

/-- The separated Kuznetsov test function on `ℝ` for fixed `(i, j, a₁, a₂, a₃)`. -/
noncomputable def sepPhi (ψ : ℝ → ℝ) (ρ Y₀ : ℝ) (i j : ℕ) (a₁ a₂ a₃ : ℝ) (y : ℝ) : ℂ :=
  if 0 < y then sepBasis ψ ρ i j a₁ a₂ a₃ (Real.log (y / Y₀)) else 0

private theorem contDiff_iteratedDeriv_complex {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k f)
  | 0 => by simpa using hf
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.1 (contDiff_iteratedDeriv_complex hf k)).2

private theorem sepBasis_support {ψ : ℝ → ℝ} (hB : Bump ψ) (ρ : ℝ) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    (i j : ℕ) {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ Real.log 2) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ Real.log 2)
    (ha₃ : 0 ≤ a₃ ∧ a₃ ≤ Real.log 2) {y : ℝ} (hy : sepPhi ψ ρ Y₀ i j a₁ a₂ a₃ y ≠ 0) :
    Y₀ / 4 < y ∧ y ≤ 4 * Y₀ := by
  unfold sepPhi at hy
  split_ifs at hy with hypos
  · unfold sepBasis at hy
    have hp_ne : iteratedDeriv i (fun v => (ψ (Real.exp v) : ℂ))
        ((a₁ + a₂ - a₃) / 2 - Real.log (y / Y₀)) ≠ 0 := left_ne_zero_of_mul hy
    rw [iteratedDeriv_comp_exp_real hB.smooth i] at hp_ne
    have hreal_ne : (op1^[i] ψ) (Real.exp ((a₁ + a₂ - a₃) / 2 - Real.log (y / Y₀))) ≠ 0 := by
      intro h0; apply hp_ne; simp [h0]
    have hsupp := (op1_iter_props hB i).2.1 _ hreal_ne
    -- `L = exp((a₁ + a₂ - a₃)/2)` satisfies `1/√2 ≤ L ≤ 2`, and `exp(arg) = L * Y₀ / y`
    set L : ℝ := Real.exp ((a₁ + a₂ - a₃) / 2)
    have harg : Real.exp ((a₁ + a₂ - a₃) / 2 - Real.log (y / Y₀)) = L * Y₀ / y := by
      rw [Real.exp_sub, Real.exp_log (div_pos hypos hY₀), div_div_eq_mul_div]
    rw [harg] at hsupp
    have hL_hi : L ≤ 2 := by
      have : (a₁ + a₂ - a₃) / 2 ≤ Real.log 2 := by linarith [ha₁.2, ha₂.2, ha₃.1]
      calc L ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 this
        _ = 2 := Real.exp_log (by norm_num)
    have hL_lo : 1 / 2 * Real.sqrt 2 ≤ L := by
      have h1 : -(Real.log 2 / 2) ≤ (a₁ + a₂ - a₃) / 2 := by linarith [ha₁.1, ha₂.1, ha₃.2]
      have h2 : Real.exp (-(Real.log 2 / 2)) = 1 / 2 * Real.sqrt 2 := by
        rw [Real.exp_neg]
        have hsq : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
          rw [show Real.log 2 / 2 = Real.log 2 * (1 / 2) by ring,
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
        rw [hsq]
        have h2pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
      linarith [Real.exp_le_exp.2 h1]
    have hsqrt2 : (13 / 10 : ℝ) < Real.sqrt 2 := by
      have : (13 / 10 : ℝ) ^ 2 < 2 := by norm_num
      have hpos : (0 : ℝ) ≤ 13 / 10 := by norm_num
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt (by positivity) this
    constructor
    · -- `L * Y₀ / y ≤ 5/2` ⟹ `y ≥ (2/5) * L * Y₀ > Y₀ / 4`
      have h1 : L * Y₀ ≤ (5 / 2) * y := (div_le_iff₀ hypos).1 hsupp.2
      have h2 : (5 / 2) * (Y₀ / 4) < L * Y₀ := by
        have hL5 : (5 / 8 : ℝ) < L := by linarith
        nlinarith
      linarith
    · -- `1/2 ≤ L * Y₀ / y` ⟹ `y ≤ 2 * L * Y₀ ≤ 4 * Y₀`
      have h1 : (1 / 2) * y ≤ L * Y₀ := (le_div_iff₀ hypos).1 hsupp.1
      nlinarith
  · exact absurd rfl hy

private theorem norm_iteratedDeriv_sepBasis_t {ψ : ℝ → ℝ} (hB : Bump ψ) (ρ : ℝ) :
    ∀ (k i j : ℕ), i + j + k ≤ 7 → ∀ a₁ a₂ a₃ t : ℝ,
      ‖iteratedDeriv k (fun s => sepBasis ψ ρ i j a₁ a₂ a₃ s) t‖ ≤
        2 ^ k * (2 * 11 ^ 7 * bumpM0 ^ 2)
  | 0, i, j, hijk, a₁, a₂, a₃, t => by
      simp only [iteratedDeriv_zero, pow_zero, one_mul, sepBasis, norm_mul]
      have hp := norm_iteratedDeriv_p_le hB (show i ≤ 7 by omega) ((a₁ + a₂ - a₃) / 2 - t)
      have hq := norm_iteratedDeriv_q_le hB ρ (show j ≤ 7 by omega) ((a₁ - a₂ + a₃) / 2 + t)
      have h10 : (10 : ℝ) ^ i ≤ 11 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
      have h11 : (11 : ℝ) ^ i * 11 ^ j ≤ 11 ^ 7 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hM : 0 ≤ bumpM0 := by unfold bumpM0; positivity
      calc ‖iteratedDeriv i (fun v => (ψ (Real.exp v) : ℂ)) ((a₁ + a₂ - a₃) / 2 - t)‖ *
            ‖iteratedDeriv j (fun u => psiHat ψ (ρ * Real.exp u)) ((a₁ - a₂ + a₃) / 2 + t)‖
          ≤ (10 ^ i * bumpM0) * (2 * 11 ^ j * bumpM0) :=
            mul_le_mul hp hq (norm_nonneg _) (by positivity)
        _ ≤ (11 ^ i * bumpM0) * (2 * 11 ^ j * bumpM0) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hM) (by positivity)
        _ = 2 * (11 ^ i * 11 ^ j) * bumpM0 ^ 2 := by ring
        _ ≤ 2 * 11 ^ 7 * bumpM0 ^ 2 := by
            nlinarith [sq_nonneg bumpM0]
  | k + 1, i, j, hijk, a₁, a₂, a₃, t => by
      rw [iteratedDeriv_succ']
      have hp_cd : ContDiff ℝ ∞ (fun v => (ψ (Real.exp v) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hB.smooth.comp Real.contDiff_exp)
      have hq_cd : ContDiff ℝ ∞ (fun u => psiHat ψ (ρ * Real.exp u)) :=
        contDiff_psiHat_exp hB.smooth hB.supp ρ
      have hderiv_t : deriv (fun s => sepBasis ψ ρ i j a₁ a₂ a₃ s) =
          fun s => -sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s + sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s := by
        funext s
        have hp_d : HasDerivAt
            (fun s => iteratedDeriv i (fun v => (ψ (Real.exp v) : ℂ)) ((a₁ + a₂ - a₃) / 2 - s))
            (-iteratedDeriv (i + 1) (fun v => (ψ (Real.exp v) : ℂ)) ((a₁ + a₂ - a₃) / 2 - s)) s := by
          have h1 := ((contDiff_iteratedDeriv_complex hp_cd i).differentiable (by simp)
            ((a₁ + a₂ - a₃) / 2 - s)).hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ => (a₁ + a₂ - a₃) / 2 - s) (-1) s := by
            have := (hasDerivAt_const s ((a₁ + a₂ - a₃) / 2)).fun_sub (hasDerivAt_id s)
            simpa using this
          have h3 := HasDerivAt.scomp s h1 h2
          rw [iteratedDeriv_succ]
          simpa [Function.comp_def, Complex.real_smul] using h3
        have hq_d : HasDerivAt
            (fun s => iteratedDeriv j (fun u => psiHat ψ (ρ * Real.exp u)) ((a₁ - a₂ + a₃) / 2 + s))
            (iteratedDeriv (j + 1) (fun u => psiHat ψ (ρ * Real.exp u)) ((a₁ - a₂ + a₃) / 2 + s)) s := by
          have h1 := ((contDiff_iteratedDeriv_complex hq_cd j).differentiable (by simp)
            ((a₁ - a₂ + a₃) / 2 + s)).hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ => (a₁ - a₂ + a₃) / 2 + s) 1 s := by
            have := (hasDerivAt_const s ((a₁ - a₂ + a₃) / 2)).fun_add (hasDerivAt_id s)
            simpa using this
          have h3 := HasDerivAt.scomp s h1 h2
          rw [iteratedDeriv_succ]
          simpa [Function.comp_def, Complex.real_smul] using h3
        have hmul : HasDerivAt (fun s => sepBasis ψ ρ i j a₁ a₂ a₃ s)
            (-sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s + sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s) s := by
          have h := hp_d.fun_mul hq_d
          have hval : -iteratedDeriv (i + 1) (fun v => (ψ (Real.exp v) : ℂ)) ((a₁ + a₂ - a₃) / 2 - s) *
                iteratedDeriv j (fun u => psiHat ψ (ρ * Real.exp u)) ((a₁ - a₂ + a₃) / 2 + s) +
              iteratedDeriv i (fun v => (ψ (Real.exp v) : ℂ)) ((a₁ + a₂ - a₃) / 2 - s) *
                iteratedDeriv (j + 1) (fun u => psiHat ψ (ρ * Real.exp u)) ((a₁ - a₂ + a₃) / 2 + s) =
              -sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s + sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s := by
            simp only [sepBasis]; ring
          rw [hval] at h
          exact h
        exact hmul.deriv
      rw [hderiv_t]
      have hcd1 : ContDiff ℝ ∞ (fun s => sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s) :=
        ((contDiff_iteratedDeriv_complex hp_cd (i + 1)).comp (contDiff_const.sub contDiff_id)).mul
          ((contDiff_iteratedDeriv_complex hq_cd j).comp (contDiff_const.add contDiff_id))
      have hcd2 : ContDiff ℝ ∞ (fun s => sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s) :=
        ((contDiff_iteratedDeriv_complex hp_cd i).comp (contDiff_const.sub contDiff_id)).mul
          ((contDiff_iteratedDeriv_complex hq_cd (j + 1)).comp (contDiff_const.add contDiff_id))
      have hadd_iter : iteratedDeriv k
          (fun s => -sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s + sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s) t =
          -iteratedDeriv k (fun s => sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s) t +
            iteratedDeriv k (fun s => sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s) t := by
        let g1 : ℝ → ℂ := fun s => sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s
        let g2 : ℝ → ℂ := fun s => sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s
        have hg1 : ContDiffAt ℝ k (-g1) t := (hcd1.neg.contDiffAt).of_le (by simp)
        have hg2 : ContDiffAt ℝ k g2 t := (hcd2.contDiffAt).of_le (by simp)
        change iteratedDeriv k (-g1 + g2) t = -iteratedDeriv k g1 t + iteratedDeriv k g2 t
        rw [iteratedDeriv_add hg1 hg2, iteratedDeriv_neg]
      rw [hadd_iter]
      have h1 := norm_iteratedDeriv_sepBasis_t hB ρ k (i + 1) j (by omega) a₁ a₂ a₃ t
      have h2 := norm_iteratedDeriv_sepBasis_t hB ρ k i (j + 1) (by omega) a₁ a₂ a₃ t
      calc ‖-iteratedDeriv k (fun s => sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s) t +
              iteratedDeriv k (fun s => sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s) t‖
          ≤ ‖-iteratedDeriv k (fun s => sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s) t‖ +
              ‖iteratedDeriv k (fun s => sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s) t‖ := norm_add_le _ _
        _ = ‖iteratedDeriv k (fun s => sepBasis ψ ρ (i + 1) j a₁ a₂ a₃ s) t‖ +
              ‖iteratedDeriv k (fun s => sepBasis ψ ρ i (j + 1) a₁ a₂ a₃ s) t‖ := by rw [norm_neg]
        _ ≤ 2 ^ k * (2 * 11 ^ 7 * bumpM0 ^ 2) + 2 ^ k * (2 * 11 ^ 7 * bumpM0 ^ 2) :=
            add_le_add h1 h2
        _ = 2 ^ (k + 1) * (2 * 11 ^ 7 * bumpM0 ^ 2) := by rw [pow_succ]; ring

/-- Numerical bound: `2^4 * (2 * 11^7 * bumpM0^2) ≤ 10^58`. -/
theorem sepBasis_const_le : 2 ^ 4 * (2 * (11 : ℝ) ^ 7 * bumpM0 ^ 2) ≤ 10 ^ 58 := by
  unfold bumpM0
  norm_num [Nat.factorial]

private theorem iteratedDeriv_comp_sub_const {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (k : ℕ) (x : ℝ), iteratedDeriv k (fun u => f (u - c)) x = iteratedDeriv k f (x - c)
  | 0, _ => rfl
  | k + 1, x => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun u => f (u - c)) = fun u => iteratedDeriv k f (u - c) :=
        funext (iteratedDeriv_comp_sub_const hf c k)
      rw [hfun]
      have h1 := ((contDiff_iteratedDeriv_complex hf k).differentiable (by simp) (x - c)).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => u - c) 1 x := (hasDerivAt_id x).sub_const c
      have h3 : HasDerivAt (fun u => iteratedDeriv k f (u - c)) (deriv (iteratedDeriv k f) (x - c)) x := by
        simpa [Function.comp_def, one_smul] using HasDerivAt.scomp x h1 h2
      exact h3.deriv

/-- Each separated basis function satisfies `EulerBound _ (Y₀/4) (4*Y₀) (10^58)`. -/
theorem eulerBound_sepPhi {ψ : ℝ → ℝ} (hB : Bump ψ) (ρ : ℝ) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    {i j : ℕ} (hij : i + j ≤ 3) {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ Real.log 2) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ Real.log 2)
    (ha₃ : 0 ≤ a₃ ∧ a₃ ≤ Real.log 2) :
    EulerBound (sepPhi ψ ρ Y₀ i j a₁ a₂ a₃) (Y₀ / 4) (4 * Y₀) (10 ^ 58) := by
  set φ := sepPhi ψ ρ Y₀ i j a₁ a₂ a₃
  have hsupp_strict : ∀ y, φ y ≠ 0 → Y₀ / 4 < y ∧ y ≤ 4 * Y₀ :=
    fun y hy => sepBasis_support hB ρ hY₀ i j ha₁ ha₂ ha₃ hy
  have hp_cd : ContDiff ℝ ∞ (fun v => (ψ (Real.exp v) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB.smooth.comp Real.contDiff_exp)
  have hq_cd : ContDiff ℝ ∞ (fun u => psiHat ψ (ρ * Real.exp u)) :=
    contDiff_psiHat_exp hB.smooth hB.supp ρ
  have hbasis_cd : ContDiff ℝ ∞ (fun s => sepBasis ψ ρ i j a₁ a₂ a₃ s) :=
    ((contDiff_iteratedDeriv_complex hp_cd i).comp (contDiff_const.sub contDiff_id)).mul
      ((contDiff_iteratedDeriv_complex hq_cd j).comp (contDiff_const.add contDiff_id))
  have hsmooth : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases lt_or_ge y (Y₀ / 4) with hy | hy
    · have hev : φ =ᶠ[nhds y] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds (show y ∈ Set.Iio (Y₀ / 4) from hy)] with x hx
        by_contra hne
        have hx' : x < Y₀ / 4 := hx
        linarith [(hsupp_strict x hne).1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hy_pos : 0 < y := by linarith
      have hev : φ =ᶠ[nhds y] fun x => sepBasis ψ ρ i j a₁ a₂ a₃ (Real.log (x / Y₀)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Set.Ioi (0 : ℝ) from hy_pos)] with x hx
        have hx' : 0 < x := hx
        simp [φ, sepPhi, hx']
      have hlog_cd : ContDiffAt ℝ ∞ (fun x => Real.log (x / Y₀)) y :=
        (Real.contDiffAt_log.2 (div_pos hy_pos hY₀).ne').comp y
          (contDiffAt_id.div_const Y₀)
      exact ((hbasis_cd.contDiffAt).comp y hlog_cd).congr_of_eventuallyEq hev
  have hcompact : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := Y₀ / 4) (b := 4 * Y₀)) ?_
    intro y hy
    have h := hsupp_strict y hy
    exact ⟨le_of_lt h.1, h.2⟩
  have hpos : ∀ y, φ y ≠ 0 → 0 < y := fun y hy => lt_trans (by positivity) (hsupp_strict y hy).1
  refine ⟨⟨hsmooth, hcompact, hpos⟩, by positivity, by linarith, by positivity,
    fun y hy => ⟨le_of_lt (hsupp_strict y hy).1, (hsupp_strict y hy).2⟩, ?_⟩
  intro k hk y hy
  have hy_eq : y = Real.exp (Real.log y) := (Real.exp_log hy).symm
  rw [hy_eq, ← iteratedDeriv_comp_exp hsmooth k (Real.log y)]
  have hfun : (fun u => φ (Real.exp u)) = fun u => sepBasis ψ ρ i j a₁ a₂ a₃ (u - Real.log Y₀) := by
    funext u
    simp only [φ, sepPhi, Real.exp_pos, ↓reduceIte]
    rw [Real.log_div (Real.exp_pos u).ne' hY₀.ne', Real.log_exp]
  rw [hfun, iteratedDeriv_comp_sub_const hbasis_cd (Real.log Y₀) k (Real.log y)]
  have hbd := norm_iteratedDeriv_sepBasis_t hB ρ k i j (by omega) a₁ a₂ a₃ (Real.log y - Real.log Y₀)
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
  calc ‖iteratedDeriv k (fun s => sepBasis ψ ρ i j a₁ a₂ a₃ s) (Real.log y - Real.log Y₀)‖
      ≤ 2 ^ k * (2 * 11 ^ 7 * bumpM0 ^ 2) := hbd
    _ ≤ 2 ^ 4 * (2 * 11 ^ 7 * bumpM0 ^ 2) :=
        mul_le_mul_of_nonneg_right h2k (by unfold bumpM0; positivity)
    _ ≤ 10 ^ 58 := sepBasis_const_le

/-! ### 1D Anchored FTC lemma and 3D variable separation -/

private theorem cont_finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : ι → ℝ → ℂ) (hc : ∀ x ∈ S, Continuous (g x)) :
    Continuous (fun v => ∑ x ∈ S, g x v) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert x s hxs ih =>
    have hrew : (fun v => ∑ y ∈ insert x s, g y v) = fun v => g x v + ∑ y ∈ s, g y v := by
      funext v; exact Finset.sum_insert hxs
    rw [hrew]
    exact (hc x (mem_insert_self _ _)).add (ih fun y hy => hc y (mem_insert_of_mem hy))

private theorem intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : ι → ℝ → ℂ) {a b : ℝ} (hint : ∀ x ∈ S, IntervalIntegrable (g x) volume a b) :
    ∫ u in a..b, ∑ x ∈ S, g x u = ∑ x ∈ S, ∫ u in a..b, g x u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    have h1 : IntervalIntegrable (g x) volume a b := hint x (mem_insert_self _ _)
    have h2 : IntervalIntegrable (fun u => ∑ y ∈ s, g y u) volume a b := by
      have := IntervalIntegrable.sum s fun y hy => hint y (mem_insert_of_mem hy)
      convert this using 1; funext u; simp [Finset.sum_apply]
    have hrew : (fun u => ∑ y ∈ insert x s, g y u) = fun u => g x u + ∑ y ∈ s, g y u := by
      funext u; exact Finset.sum_insert hxs
    rw [hrew, intervalIntegral.integral_add h1 h2,
      ih (fun y hy => hint y (mem_insert_of_mem hy))]

/-- 1D anchored FTC for a finite sum `∑ x ∈ S, f x (a x)` with `0 ≤ a x ≤ L`:
separates `a x` by rewriting `f x (a x) = f x 0 + ∫₀^L 1_{u ≤ a x} f' x u du` and pulling the
integral outside the finite sum. -/
theorem anchored_ftc_1d_bound {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a : ι → ℝ) (f f' : ι → ℝ → ℂ) {L B : ℝ} (hL : 0 ≤ L)
    (ha : ∀ x ∈ S, 0 ≤ a x ∧ a x ≤ L)
    (hd : ∀ x ∈ S, ∀ u, HasDerivAt (f x) (f' x u) u)
    (hc : ∀ x ∈ S, Continuous (f' x))
    (h0 : ‖∑ x ∈ S, f x 0‖ ≤ B)
    (h1 : ∀ u ∈ Set.Icc (0 : ℝ) L, ‖∑ x ∈ S.filter (fun x => u ≤ a x), f' x u‖ ≤ B) :
    ‖∑ x ∈ S, f x (a x)‖ ≤ (1 + L) * B := by
  have hint_parts : ∀ x ∈ S,
      IntervalIntegrable (fun u => if u ≤ a x then f' x u else 0) volume 0 (a x) ∧
      IntervalIntegrable (fun u => if u ≤ a x then f' x u else 0) volume (a x) L := by
    intro x hx
    have hax := ha x hx
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hax.1]
      refine ((hc x hx).integrableOn_Ioc).congr_fun (fun u hu => ?_) measurableSet_Ioc
      simp [hu.2]
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hax.2]
      refine (integrableOn_zero (μ := volume) (s := Set.Ioc (a x) L)).congr_fun
        (fun u hu => ?_) measurableSet_Ioc
      simp [not_le.2 hu.1]
  have hpt : ∀ x ∈ S, f x (a x) = f x 0 + ∫ u in (0 : ℝ)..L, if u ≤ a x then f' x u else 0 := by
    intro x hx
    have hax := ha x hx
    have hftc : ∫ u in (0 : ℝ)..(a x), f' x u = f x (a x) - f x 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd x hx u)
        ((hc x hx).intervalIntegrable 0 (a x))
    have hsplit : ∫ u in (0 : ℝ)..L, (if u ≤ a x then f' x u else 0) =
        (∫ u in (0 : ℝ)..(a x), if u ≤ a x then f' x u else 0) +
        (∫ u in (a x)..L, if u ≤ a x then f' x u else 0) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_parts x hx).1 (hint_parts x hx).2).symm
    have hleft : ∫ u in (0 : ℝ)..(a x), (if u ≤ a x then f' x u else 0) =
        ∫ u in (0 : ℝ)..(a x), f' x u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hax.1] at hu; simp [hu.2]
    have hright : ∫ u in (a x)..L, (if u ≤ a x then f' x u else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hax.2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      simp [not_le.2 hu.1]
    rw [hsplit, hleft, hright, add_zero, hftc]; ring
  have hint : ∀ x ∈ S, IntervalIntegrable (fun u => if u ≤ a x then f' x u else 0) volume 0 L :=
    fun x hx => (hint_parts x hx).1.trans (hint_parts x hx).2
  have hsum : ∑ x ∈ S, f x (a x) = (∑ x ∈ S, f x 0) +
      ∫ u in (0 : ℝ)..L, ∑ x ∈ S.filter (fun x => u ≤ a x), f' x u := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← intervalIntegral_finset_sum S _ hint]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Finset.sum_filter]
  rw [hsum]
  have hint_bd : ‖∫ u in (0 : ℝ)..L, ∑ x ∈ S.filter (fun x => u ≤ a x), f' x u‖ ≤ L * B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L) (C := B)
      (f := fun u => ∑ x ∈ S.filter (fun x => u ≤ a x), f' x u) (fun u hu => by
        rw [Set.uIoc_of_le hL] at hu
        exact h1 u ⟨le_of_lt hu.1, hu.2⟩)
    simpa [abs_of_nonneg hL, mul_comm] using h
  calc ‖(∑ x ∈ S, f x 0) + ∫ u in (0 : ℝ)..L, ∑ x ∈ S.filter (fun x => u ≤ a x), f' x u‖
      ≤ ‖∑ x ∈ S, f x 0‖ + ‖∫ u in (0 : ℝ)..L, ∑ x ∈ S.filter (fun x => u ≤ a x), f' x u‖ :=
        norm_add_le _ _
    _ ≤ B + L * B := add_le_add h0 hint_bd
    _ = (1 + L) * B := by ring

/-- The separated dyadic cell sum with an arbitrary test function `φ` evaluated at
`y = 4π√(m A |u|) / (c √z)`. -/
noncomputable def separatedCellSum (a : ℤ) (ε : ℤ) (C D : ℝ) (Sβ : Finset (ℤ × ℕ))
    (β : ℤ × ℕ → ℂ) (Ms : Finset ℕ) (φ : ℝ → ℂ) : ℂ :=
  ∑ uz ∈ Sβ, β uz * ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
    if c.Coprime uz.2 then
      ∑ m ∈ Ms,
        ((D / c : ℝ) : ℂ) *
          φ (4 * Real.pi * Real.sqrt ((m : ℝ) * ((a.natAbs : ℝ) * (uz.1.natAbs : ℝ))) /
            ((c : ℝ) * Real.sqrt (uz.2 : ℝ))) *
          poissonKl (a * uz.1) uz.2 c (ε * (m : ℤ))
    else 0

/-- Helper: `HasDerivAt` of `sepBasis` with respect to `a₃`. -/
private theorem hasDerivAt_sepBasis_a3 {ψ : ℝ → ℝ} (hB : Bump ψ) (ρ : ℝ)
    (i j : ℕ) (u₁ u₂ u₃ t : ℝ) :
    HasDerivAt (fun v => sepBasis ψ ρ i j u₁ u₂ v t)
      (-(1 / 2 : ℂ) * sepBasis ψ ρ (i + 1) j u₁ u₂ u₃ t +
        (1 / 2 : ℂ) * sepBasis ψ ρ i (j + 1) u₁ u₂ u₃ t) u₃ := by
  have hp_cd : ContDiff ℝ ∞ (fun v => (ψ (Real.exp v) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB.smooth.comp Real.contDiff_exp)
  have hq_cd : ContDiff ℝ ∞ (fun u => psiHat ψ (ρ * Real.exp u)) :=
    contDiff_psiHat_exp hB.smooth hB.supp ρ
  have hp_d : HasDerivAt
      (fun v => iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - v) / 2 - t))
      (-(1 / 2 : ℂ) * iteratedDeriv (i + 1) (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t)) u₃ := by
    have h1 := ((contDiff_iteratedDeriv_complex hp_cd i).differentiable (by simp)
      ((u₁ + u₂ - u₃) / 2 - t)).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (u₁ + u₂ - v) / 2 - t) (-(1 / 2)) u₃ := by
      have h := (((hasDerivAt_const u₃ (u₁ + u₂)).fun_sub (hasDerivAt_id u₃)).div_const 2).sub_const t
      exact h.congr_deriv (by ring)
    have h3 := HasDerivAt.scomp u₃ h1 h2
    rw [iteratedDeriv_succ]
    have hval : (-(1 / 2 : ℝ)) • deriv (iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ))) ((u₁ + u₂ - u₃) / 2 - t) =
        -(1 / 2 : ℂ) * deriv (iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ))) ((u₁ + u₂ - u₃) / 2 - t) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hval] at h3
    exact h3
  have hq_d : HasDerivAt
      (fun v => iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + v) / 2 + t))
      ((1 / 2 : ℂ) * iteratedDeriv (j + 1) (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t)) u₃ := by
    have h1 := ((contDiff_iteratedDeriv_complex hq_cd j).differentiable (by simp)
      ((u₁ - u₂ + u₃) / 2 + t)).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (u₁ - u₂ + v) / 2 + t) (1 / 2) u₃ := by
      have h := (((hasDerivAt_const u₃ (u₁ - u₂)).fun_add (hasDerivAt_id u₃)).div_const 2).add_const t
      simpa using h
    have h3 := HasDerivAt.scomp u₃ h1 h2
    rw [iteratedDeriv_succ]
    have hval : (1 / 2 : ℝ) • deriv (iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w))) ((u₁ - u₂ + u₃) / 2 + t) =
        (1 / 2 : ℂ) * deriv (iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w))) ((u₁ - u₂ + u₃) / 2 + t) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hval] at h3
    exact h3
  have hmul := hp_d.fun_mul hq_d
  have hval : -(1 / 2 : ℂ) * iteratedDeriv (i + 1) (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t) *
        iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t) +
      iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t) *
        ((1 / 2 : ℂ) * iteratedDeriv (j + 1) (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t)) =
      -(1 / 2 : ℂ) * sepBasis ψ ρ (i + 1) j u₁ u₂ u₃ t +
        (1 / 2 : ℂ) * sepBasis ψ ρ i (j + 1) u₁ u₂ u₃ t := by
    simp only [sepBasis]; ring
  rw [hval] at hmul
  exact hmul

/-- Helper: `HasDerivAt` of `sepBasis` with respect to `a₂`. -/
private theorem hasDerivAt_sepBasis_a2 {ψ : ℝ → ℝ} (hB : Bump ψ) (ρ : ℝ)
    (i j : ℕ) (u₁ u₂ u₃ t : ℝ) :
    HasDerivAt (fun v => sepBasis ψ ρ i j u₁ v u₃ t)
      ((1 / 2 : ℂ) * sepBasis ψ ρ (i + 1) j u₁ u₂ u₃ t -
        (1 / 2 : ℂ) * sepBasis ψ ρ i (j + 1) u₁ u₂ u₃ t) u₂ := by
  have hp_cd : ContDiff ℝ ∞ (fun v => (ψ (Real.exp v) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB.smooth.comp Real.contDiff_exp)
  have hq_cd : ContDiff ℝ ∞ (fun u => psiHat ψ (ρ * Real.exp u)) :=
    contDiff_psiHat_exp hB.smooth hB.supp ρ
  have hp_d : HasDerivAt
      (fun v => iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + v - u₃) / 2 - t))
      ((1 / 2 : ℂ) * iteratedDeriv (i + 1) (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t)) u₂ := by
    have h1 := ((contDiff_iteratedDeriv_complex hp_cd i).differentiable (by simp)
      ((u₁ + u₂ - u₃) / 2 - t)).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (u₁ + v - u₃) / 2 - t) (1 / 2) u₂ := by
      have h := ((((hasDerivAt_const u₂ u₁).fun_add (hasDerivAt_id u₂)).sub_const u₃).div_const 2).sub_const t
      simpa using h
    have h3 := HasDerivAt.scomp u₂ h1 h2
    rw [iteratedDeriv_succ]
    have hval : (1 / 2 : ℝ) • deriv (iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ))) ((u₁ + u₂ - u₃) / 2 - t) =
        (1 / 2 : ℂ) * deriv (iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ))) ((u₁ + u₂ - u₃) / 2 - t) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hval] at h3
    exact h3
  have hq_d : HasDerivAt
      (fun v => iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - v + u₃) / 2 + t))
      (-(1 / 2 : ℂ) * iteratedDeriv (j + 1) (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t)) u₂ := by
    have h1 := ((contDiff_iteratedDeriv_complex hq_cd j).differentiable (by simp)
      ((u₁ - u₂ + u₃) / 2 + t)).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (u₁ - v + u₃) / 2 + t) (-(1 / 2)) u₂ := by
      have h := ((((hasDerivAt_const u₂ u₁).fun_sub (hasDerivAt_id u₂)).add_const u₃).div_const 2).add_const t
      exact h.congr_deriv (by ring)
    have h3 := HasDerivAt.scomp u₂ h1 h2
    rw [iteratedDeriv_succ]
    have hval : (-(1 / 2 : ℝ)) • deriv (iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w))) ((u₁ - u₂ + u₃) / 2 + t) =
        -(1 / 2 : ℂ) * deriv (iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w))) ((u₁ - u₂ + u₃) / 2 + t) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hval] at h3
    exact h3
  have hmul := hp_d.fun_mul hq_d
  have hval : (1 / 2 : ℂ) * iteratedDeriv (i + 1) (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t) *
        iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t) +
      iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t) *
        (-(1 / 2 : ℂ) * iteratedDeriv (j + 1) (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t)) =
      (1 / 2 : ℂ) * sepBasis ψ ρ (i + 1) j u₁ u₂ u₃ t -
        (1 / 2 : ℂ) * sepBasis ψ ρ i (j + 1) u₁ u₂ u₃ t := by
    simp only [sepBasis]; ring
  rw [hval] at hmul
  exact hmul

/-- Helper: `HasDerivAt` of `sepBasis` with respect to `a₁`. -/
private theorem hasDerivAt_sepBasis_a1 {ψ : ℝ → ℝ} (hB : Bump ψ) (ρ : ℝ)
    (i j : ℕ) (u₁ u₂ u₃ t : ℝ) :
    HasDerivAt (fun v => sepBasis ψ ρ i j v u₂ u₃ t)
      ((1 / 2 : ℂ) * sepBasis ψ ρ (i + 1) j u₁ u₂ u₃ t +
        (1 / 2 : ℂ) * sepBasis ψ ρ i (j + 1) u₁ u₂ u₃ t) u₁ := by
  have hp_cd : ContDiff ℝ ∞ (fun v => (ψ (Real.exp v) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB.smooth.comp Real.contDiff_exp)
  have hq_cd : ContDiff ℝ ∞ (fun u => psiHat ψ (ρ * Real.exp u)) :=
    contDiff_psiHat_exp hB.smooth hB.supp ρ
  have hp_d : HasDerivAt
      (fun v => iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ)) ((v + u₂ - u₃) / 2 - t))
      ((1 / 2 : ℂ) * iteratedDeriv (i + 1) (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t)) u₁ := by
    have h1 := ((contDiff_iteratedDeriv_complex hp_cd i).differentiable (by simp)
      ((u₁ + u₂ - u₃) / 2 - t)).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (v + u₂ - u₃) / 2 - t) (1 / 2) u₁ := by
      have h := ((((hasDerivAt_id u₁).add_const u₂).sub_const u₃).div_const 2).sub_const t
      simpa using h
    have h3 := HasDerivAt.scomp u₁ h1 h2
    rw [iteratedDeriv_succ]
    have hval : (1 / 2 : ℝ) • deriv (iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ))) ((u₁ + u₂ - u₃) / 2 - t) =
        (1 / 2 : ℂ) * deriv (iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ))) ((u₁ + u₂ - u₃) / 2 - t) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hval] at h3
    exact h3
  have hq_d : HasDerivAt
      (fun v => iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w)) ((v - u₂ + u₃) / 2 + t))
      ((1 / 2 : ℂ) * iteratedDeriv (j + 1) (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t)) u₁ := by
    have h1 := ((contDiff_iteratedDeriv_complex hq_cd j).differentiable (by simp)
      ((u₁ - u₂ + u₃) / 2 + t)).hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (v - u₂ + u₃) / 2 + t) (1 / 2) u₁ := by
      have h := ((((hasDerivAt_id u₁).sub_const u₂).add_const u₃).div_const 2).add_const t
      simpa using h
    have h3 := HasDerivAt.scomp u₁ h1 h2
    rw [iteratedDeriv_succ]
    have hval : (1 / 2 : ℝ) • deriv (iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w))) ((u₁ - u₂ + u₃) / 2 + t) =
        (1 / 2 : ℂ) * deriv (iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w))) ((u₁ - u₂ + u₃) / 2 + t) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hval] at h3
    exact h3
  have hmul := hp_d.fun_mul hq_d
  have hval : (1 / 2 : ℂ) * iteratedDeriv (i + 1) (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t) *
        iteratedDeriv j (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t) +
      iteratedDeriv i (fun w => (ψ (Real.exp w) : ℂ)) ((u₁ + u₂ - u₃) / 2 - t) *
        ((1 / 2 : ℂ) * iteratedDeriv (j + 1) (fun w => psiHat ψ (ρ * Real.exp w)) ((u₁ - u₂ + u₃) / 2 + t)) =
      (1 / 2 : ℂ) * sepBasis ψ ρ (i + 1) j u₁ u₂ u₃ t +
        (1 / 2 : ℂ) * sepBasis ψ ρ i (j + 1) u₁ u₂ u₃ t := by
    simp only [sepBasis]; ring
  rw [hval] at hmul
  exact hmul

/-- **Master separation theorem**: if every separated test function `φ` with
`EulerBound φ (Y₀/4) (4*Y₀) V` satisfies `‖separatedCellSum a ε C D Sβ' β Ms' φ‖ ≤ K * V`
for all `Ms' ⊆ Ms` and `Sβ' ⊆ Sβ`, then the unseparated dyadic cell sum in `poissonSum` is
bounded by `10^60 * K`. -/
theorem norm_dyadicCell_le_of_separated {ψ : ℝ → ℝ} (hB : Bump ψ)
    {a ε : ℤ} {Y Z C D P K : ℝ} {Sβ : Finset (ℤ × ℕ)} {β : ℤ × ℕ → ℂ} {Ms : Finset ℕ}
    (ha : a ≠ 0) (hε : ε = 1 ∨ ε = -1)
    (hY : 1 / 2 ≤ Y) (hZ : 1 / 2 ≤ Z) (hC : 1 / 2 ≤ C) (hD : 1 / 2 ≤ D) (hP : 1 / 2 ≤ P)
    (hK : 0 ≤ K)
    (hS : ∀ uz ∈ Sβ, Y < |(uz.1 : ℝ)| ∧ |(uz.1 : ℝ)| ≤ 2 * Y ∧ Z < uz.2 ∧ (uz.2 : ℝ) ≤ 2 * Z)
    (hMs : ∀ m ∈ Ms, P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)
    (hsep : ∀ (Sβ' : Finset (ℤ × ℕ)) (Ms' : Finset ℕ) (φ : ℝ → ℂ) (V : ℝ),
      Sβ' ⊆ Sβ → Ms' ⊆ Ms →
      EulerBound φ (4 * Real.pi * Real.sqrt ((a.natAbs : ℝ) * P * Y) / (C * Real.sqrt Z) / 4)
        (4 * (4 * Real.pi * Real.sqrt ((a.natAbs : ℝ) * P * Y) / (C * Real.sqrt Z))) V →
      ‖separatedCellSum a ε C D Sβ' β Ms' φ‖ ≤ K * V) :
    ‖poissonSum ψ a C D Sβ β (signedBlock ε Ms)‖ ≤ 10 ^ 60 * K := by
  set A : ℕ := a.natAbs
  have hA : 0 < A := Int.natAbs_pos.2 ha
  set Y₀ : ℝ := 4 * Real.pi * Real.sqrt ((A : ℝ) * P * Y) / (C * Real.sqrt Z)
  have hY₀ : 0 < Y₀ := by positivity
  set ρ : ℝ := (ε : ℝ) * (P * D / C)
  set L : ℝ := Real.log 2
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hL1 : 1 + L ≤ 2 := by linarith [Real.log_two_lt_d9]
  -- Define `yVal m u z c` and `tVal m u z c`
  let yVal : ℕ → ℤ → ℕ → ℕ → ℝ := fun m u z c =>
    4 * Real.pi * Real.sqrt ((m : ℝ) * ((A : ℝ) * (u.natAbs : ℝ))) / ((c : ℝ) * Real.sqrt (z : ℝ))
  let tVal : ℕ → ℤ → ℕ → ℕ → ℝ := fun m u z c => Real.log (yVal m u z c / Y₀)
  let a1 : ℕ → ℝ := fun m => Real.log ((m : ℝ) / P)
  let a2 : ℤ × ℕ → ℝ := fun uz => Real.log ((uz.1.natAbs : ℝ) / Y)
  let a3 : ℤ × ℕ → ℝ := fun uz => Real.log ((uz.2 : ℝ) / Z)
  have ha1_bd : ∀ m ∈ Ms, 0 ≤ a1 m ∧ a1 m ≤ L := by
    intro m hm
    have := hMs m hm
    exact ⟨Real.log_nonneg ((one_le_div (by linarith)).2 this.1.le),
      Real.log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).2 this.2)⟩
  have ha2_bd : ∀ uz ∈ Sβ, 0 ≤ a2 uz ∧ a2 uz ≤ L := by
    intro uz huz
    have h := hS uz huz
    have hcast : (uz.1.natAbs : ℝ) = |(uz.1 : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← hcast] at h
    exact ⟨Real.log_nonneg ((one_le_div (by linarith)).2 h.1.le),
      Real.log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).2 h.2.1)⟩
  have ha3_bd : ∀ uz ∈ Sβ, 0 ≤ a3 uz ∧ a3 uz ≤ L := by
    intro uz huz
    have h := hS uz huz
    exact ⟨Real.log_nonneg ((one_le_div (by linarith)).2 h.2.2.1.le),
      Real.log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).2 h.2.2.2)⟩
  -- Rewrite `poissonSum` in terms of `sepBasis ψ ρ 0 0 (a1 m) (a2 uz) (a3 uz) (tVal m uz.1 uz.2 c)`
  let term : ℕ → ℕ → (ℤ × ℕ) → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ := fun i j uz m c u₁ u₂ u₃ =>
    if c.Coprime uz.2 then
      β uz * ((D / c : ℝ) : ℂ) * poissonKl (a * uz.1) uz.2 c (ε * (m : ℤ)) *
        sepBasis ψ ρ i j u₁ u₂ u₃ (tVal m uz.1 uz.2 c)
    else 0
  have hrewrite : poissonSum ψ a C D Sβ β (signedBlock ε Ms) =
      ∑ m ∈ Ms, ∑ uz ∈ Sβ, ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
        term 0 0 uz m c (a1 m) (a2 uz) (a3 uz) := by
    unfold poissonSum
    rw [Finset.sum_comm]
    -- First rewrite inner `signedBlock ε Ms` sum as sum over `Ms`
    have hinj : Set.InjOn (fun m : ℕ => ε * (m : ℤ)) (Ms : Set ℕ) := by
      intro m₁ _ m₂ _ heq
      rcases hε with rfl | rfl
      · simp only [one_mul] at heq; exact_mod_cast heq
      · simp only [neg_mul, one_mul, neg_inj] at heq; exact_mod_cast heq
    have hsub_c : Icc 1 ⌊5 * C / 2⌋₊ ⊆ Icc 1 ⌊8 * C⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
    have hinner : ∀ uz ∈ Sβ,
        β uz * ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
          (if c.Coprime uz.2 then
            ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ signedBlock ε Ms,
              ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
          else 0) =
        ∑ m ∈ Ms, ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term 0 0 uz m c (a1 m) (a2 uz) (a3 uz) := by
      intro uz huz
      have hext :
          (∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
            if c.Coprime uz.2 then
              ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ signedBlock ε Ms,
                ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
            else 0) =
          ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
            if c.Coprime uz.2 then
              ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ signedBlock ε Ms,
                ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
            else 0 := by
        refine Finset.sum_subset hsub_c fun c hc hnot => ?_
        have hc1 : 1 ≤ c := (mem_Icc.1 hc).1
        have hgt_fl : ⌊5 * C / 2⌋₊ < c := by
          by_contra hle
          exact hnot (mem_Icc.2 ⟨hc1, Nat.le_of_not_lt hle⟩)
        have hgt : 5 * C / 2 < (c : ℝ) := by
          have h1 : 5 * C / 2 < (⌊5 * C / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (⌊5 * C / 2⌋₊ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hgt_fl
          linarith
        have hψ0 : ψ ((c : ℝ) / C) = 0 := by
          by_contra hne
          have hsp := (hB.supp ((c : ℝ) / C) hne).2
          have hCpos : 0 < C := by linarith
          have hle : (c : ℝ) ≤ 5 * C / 2 := by
            have := (div_le_iff₀ hCpos).1 hsp
            linarith
          linarith
        simp [hψ0]
      rw [hext, Finset.mul_sum]
      have hstep : ∑ c ∈ Icc 1 ⌊8 * C⌋₊, β uz *
          (if c.Coprime uz.2 then
            ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ signedBlock ε Ms,
              ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
          else 0) =
          ∑ c ∈ Icc 1 ⌊8 * C⌋₊, ∑ m ∈ Ms, term 0 0 uz m c (a1 m) (a2 uz) (a3 uz) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc_pos : (0 : ℝ) < (c : ℝ) := by
          exact_mod_cast (mem_Icc.1 hc).1
        by_cases hcop : c.Coprime uz.2
        · rw [ite_eq_left_iff.2 (fun h => absurd hcop h)]
          simp only [signedBlock, Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          dsimp only [term]
          rw [ite_eq_left_iff.2 (fun h => absurd hcop h)]
          simp only [sepBasis, iteratedDeriv_zero]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [(hMs m hm).1]
          have hu_pos : (0 : ℝ) < (uz.1.natAbs : ℝ) := by
            have hcast : (uz.1.natAbs : ℝ) = |(uz.1 : ℝ)| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            linarith [(hS uz huz).1]
          have hz_pos : (0 : ℝ) < (uz.2 : ℝ) := by linarith [(hS uz huz).2.2.1]
          have hy_pos : 0 < yVal m uz.1 uz.2 c := by
            simp only [yVal]; positivity
          -- Algebraic identities for the two exponential arguments
          have harg1 : Real.exp ((a1 m + a2 uz - a3 uz) / 2 - tVal m uz.1 uz.2 c) = (c : ℝ) / C := by
            have hLsq : Real.exp ((a1 m + a2 uz - a3 uz) / 2) =
                Real.sqrt ((m : ℝ) / P * ((uz.1.natAbs : ℝ) / Y) / ((uz.2 : ℝ) / Z)) := by
              rw [show (a1 m + a2 uz - a3 uz) / 2 =
                  Real.log ((m : ℝ) / P * ((uz.1.natAbs : ℝ) / Y) / ((uz.2 : ℝ) / Z)) * (1 / 2) by
                simp only [a1, a2, a3]
                have hlog1 : Real.log ((m : ℝ) / P * ((uz.1.natAbs : ℝ) / Y) / ((uz.2 : ℝ) / Z)) =
                    Real.log ((m : ℝ) / P * ((uz.1.natAbs : ℝ) / Y)) - Real.log ((uz.2 : ℝ) / Z) :=
                  Real.log_div (by positivity) (by positivity)
                have hlog2 : Real.log ((m : ℝ) / P * ((uz.1.natAbs : ℝ) / Y)) =
                    Real.log ((m : ℝ) / P) + Real.log ((uz.1.natAbs : ℝ) / Y) :=
                  Real.log_mul (by positivity) (by positivity)
                rw [hlog1, hlog2]; ring]
              rw [← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow]
            rw [Real.exp_sub, hLsq, Real.exp_log (div_pos hy_pos hY₀)]
            simp only [yVal, Y₀]
            have hrt : Real.sqrt ((m : ℝ) / P * ((uz.1.natAbs : ℝ) / Y) / ((uz.2 : ℝ) / Z)) =
                Real.sqrt ((m : ℝ) * ((A : ℝ) * (uz.1.natAbs : ℝ))) / Real.sqrt (uz.2 : ℝ) /
                  (Real.sqrt ((A : ℝ) * P * Y) / Real.sqrt Z) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
                Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
                Real.sqrt_div (by positivity),
                Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
              have hA0 : Real.sqrt (A : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hA)).ne'
              have hP0 : Real.sqrt P ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
              have hY0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
              have hZ0 : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
              have hz0 : Real.sqrt (uz.2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 hz_pos).ne'
              field_simp
            rw [hrt]
            have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
            have hA0 : Real.sqrt ((A : ℝ) * P * Y) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
            have hZ0 : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
            have hmAu0 : Real.sqrt ((m : ℝ) * ((A : ℝ) * (uz.1.natAbs : ℝ))) ≠ 0 :=
              (Real.sqrt_pos.2 (by positivity)).ne'
            have hz0 : Real.sqrt (uz.2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 hz_pos).ne'
            field_simp
          have harg2 : ρ * Real.exp ((a1 m - a2 uz + a3 uz) / 2 + tVal m uz.1 uz.2 c) =
              ((ε * (m : ℤ) : ℤ) : ℝ) * D / (c : ℝ) := by
            have hsum : (a1 m - a2 uz + a3 uz) / 2 + tVal m uz.1 uz.2 c =
                a1 m - ((a1 m + a2 uz - a3 uz) / 2 - tVal m uz.1 uz.2 c) := by ring
            rw [hsum, Real.exp_sub, harg1, Real.exp_log (div_pos hm_pos (by linarith))]
            simp only [ρ, Int.cast_mul, Int.cast_natCast]
            field_simp
          rw [harg1, harg2]; ring
        · simp [term, hcop]
      rw [hstep, Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  -- Now apply 1D anchored FTC three times (first in `a₃`, then `a₂`, then `a₁`)!
  have hp_cd : ContDiff ℝ ∞ (fun v => (ψ (Real.exp v) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB.smooth.comp Real.contDiff_exp)
  have hq_cd : ContDiff ℝ ∞ (fun u => psiHat ψ (ρ * Real.exp u)) :=
    contDiff_psiHat_exp hB.smooth hB.supp ρ
  -- Level 0: fixed `(u₁, u₂, u₃) ∈ [0, L]^3`, any `i + j ≤ 3`, any `Ms' ⊆ Ms`, `Sβ' ⊆ Sβ`
  have hlevel0 : ∀ (i j : ℕ), i + j ≤ 3 →
      ∀ (Sβ' : Finset (ℤ × ℕ)) (Ms' : Finset ℕ), Sβ' ⊆ Sβ → Ms' ⊆ Ms →
      ∀ u₁ u₂ u₃ : ℝ, (0 ≤ u₁ ∧ u₁ ≤ L) → (0 ≤ u₂ ∧ u₂ ≤ L) → (0 ≤ u₃ ∧ u₃ ≤ L) →
        ‖∑ m ∈ Ms', ∑ uz ∈ Sβ', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i j uz m c u₁ u₂ u₃‖ ≤
          K * 10 ^ 58 := by
    intro i j hij Sβ' Ms' hS' hM' u₁ u₂ u₃ hu₁ hu₂ hu₃
    have heq : (∑ m ∈ Ms', ∑ uz ∈ Sβ', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i j uz m c u₁ u₂ u₃) =
        separatedCellSum a ε C D Sβ' β Ms' (sepPhi ψ ρ Y₀ i j u₁ u₂ u₃) := by
      unfold separatedCellSum
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uz huz => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (mem_Icc.1 hc).1
      by_cases hcop : c.Coprime uz.2
      · rw [ite_eq_left_iff.2 (fun h => absurd hcop h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [(hMs m (hM' hm)).1]
        have hu_pos : (0 : ℝ) < (uz.1.natAbs : ℝ) := by
          have hcast : (uz.1.natAbs : ℝ) = |(uz.1 : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          linarith [(hS uz (hS' huz)).1]
        have hz_pos : (0 : ℝ) < (uz.2 : ℝ) := by linarith [(hS uz (hS' huz)).2.2.1]
        have hy_pos : 0 < yVal m uz.1 uz.2 c := by simp only [yVal]; positivity
        dsimp only [term, sepPhi, yVal, tVal] at hy_pos ⊢
        rw [ite_eq_left_iff.2 (fun h => absurd hcop h), ite_eq_left_iff.2 (fun h => absurd hy_pos h)]
        ring
      · rw [ite_eq_right_iff.2 (fun h => absurd h hcop), mul_zero]
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp only [term]; exact ite_eq_right_iff.2 (fun h => absurd h hcop)
    rw [heq]
    exact hsep Sβ' Ms' (sepPhi ψ ρ Y₀ i j u₁ u₂ u₃) (10 ^ 58) hS' hM'
      (eulerBound_sepPhi hB ρ hY₀ hij hu₁ hu₂ hu₃)
  -- Level 1: free `a₃`, fixed `(u₁, u₂)`, `i + j ≤ 2`
  have hlevel1 : ∀ (i j : ℕ), i + j ≤ 2 →
      ∀ (Sβ' : Finset (ℤ × ℕ)) (Ms' : Finset ℕ), Sβ' ⊆ Sβ → Ms' ⊆ Ms →
      ∀ u₁ u₂ : ℝ, (0 ≤ u₁ ∧ u₁ ≤ L) → (0 ≤ u₂ ∧ u₂ ≤ L) →
        ‖∑ m ∈ Ms', ∑ uz ∈ Sβ', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i j uz m c u₁ u₂ (a3 uz)‖ ≤
          (1 + L) * (K * 10 ^ 58) := by
    intro i j hij Sβ' Ms' hS' hM' u₁ u₂ hu₁ hu₂
    rw [Finset.sum_comm]
    let f : (ℤ × ℕ) → ℝ → ℂ := fun uz u₃ =>
      ∑ m ∈ Ms', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i j uz m c u₁ u₂ u₃
    let f' : (ℤ × ℕ) → ℝ → ℂ := fun uz u₃ =>
      -(1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term (i + 1) j uz m c u₁ u₂ u₃) +
       (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i (j + 1) uz m c u₁ u₂ u₃)
    refine anchored_ftc_1d_bound Sβ' a3 f f' (B := K * 10 ^ 58) hL
      (fun uz huz => ha3_bd uz (hS' huz)) ?_ ?_ ?_ ?_
    · intro uz _ u₃
      have hterm_d : ∀ m ∈ Ms', ∀ c ∈ Icc 1 ⌊8 * C⌋₊,
          HasDerivAt (fun v => term i j uz m c u₁ u₂ v)
            (-(1 / 2 : ℂ) * term (i + 1) j uz m c u₁ u₂ u₃ +
              (1 / 2 : ℂ) * term i (j + 1) uz m c u₁ u₂ u₃) u₃ := by
        intro m _ c _
        by_cases hcop : c.Coprime uz.2
        · dsimp only [term]; simp only [eq_true hcop, ↓reduceIte]
          have h := (hasDerivAt_sepBasis_a3 hB ρ i j u₁ u₂ u₃ (tVal m uz.1 uz.2 c)).const_mul
            (β uz * ((D / c : ℝ) : ℂ) * poissonKl (a * uz.1) uz.2 c (ε * (m : ℤ)))
          convert h using 1; ring
        · dsimp only [term]; simp only [eq_false hcop, ↓reduceIte, mul_zero, add_zero]
          exact hasDerivAt_const _ _
      have hsum_d := HasDerivAt.fun_sum (u := Ms') fun m hm =>
        HasDerivAt.fun_sum (u := Icc 1 ⌊8 * C⌋₊) fun c hc => hterm_d m hm c hc
      convert hsum_d using 1
      simp only [f', Finset.sum_add_distrib, Finset.mul_sum]
    · intro uz _
      have hterm_c : ∀ i' j' m c, Continuous (fun v => term i' j' uz m c u₁ u₂ v) := fun i' j' m c => by
        by_cases hcop : c.Coprime uz.2
        · dsimp only [term]; simp only [eq_true hcop, ↓reduceIte]
          exact continuous_const.mul
            (Differentiable.continuous fun v => (hasDerivAt_sepBasis_a3 hB ρ i' j' u₁ u₂ v (tVal m uz.1 uz.2 c)).differentiableAt)
        · dsimp only [term]; simp only [eq_false hcop, ↓reduceIte]; exact continuous_const
      exact (continuous_const.mul (cont_finset_sum _ _ fun m _ =>
        cont_finset_sum _ _ fun c _ => hterm_c (i + 1) j m c)).add
        (continuous_const.mul (cont_finset_sum _ _ fun m _ =>
          cont_finset_sum _ _ fun c _ => hterm_c i (j + 1) m c))
    · simp only [f]; rw [Finset.sum_comm]
      exact hlevel0 i j (by omega) Sβ' Ms' hS' hM' u₁ u₂ 0 hu₁ hu₂ ⟨le_refl 0, hL⟩
    · intro u₃ hu₃
      set Sβ'' := Sβ'.filter (fun uz => u₃ ≤ a3 uz)
      have hS'' : Sβ'' ⊆ Sβ := (Finset.filter_subset _ _).trans hS'
      have hrew : ∑ uz ∈ Sβ'', f' uz u₃ =
          -(1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ uz ∈ Sβ'', ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
            term (i + 1) j uz m c u₁ u₂ u₃) +
          (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ uz ∈ Sβ'', ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
            term i (j + 1) uz m c u₁ u₂ u₃) := by
        simp only [f', Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (s := Sβ''), Finset.sum_comm (s := Sβ'')]
      rw [hrew]
      have h1 := hlevel0 (i + 1) j (by omega) Sβ'' Ms' hS'' hM' u₁ u₂ u₃ hu₁ hu₂ hu₃
      have h2 := hlevel0 i (j + 1) (by omega) Sβ'' Ms' hS'' hM' u₁ u₂ u₃ hu₁ hu₂ hu₃
      have hn1 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      calc ‖-(1 / 2 : ℂ) * _ + (1 / 2 : ℂ) * _‖
          ≤ ‖-(1 / 2 : ℂ) * _‖ + ‖(1 / 2 : ℂ) * _‖ := norm_add_le _ _
        _ = (1 / 2) * ‖_‖ + (1 / 2) * ‖_‖ := by rw [norm_mul, norm_mul, hn1, hn2]
        _ ≤ (1 / 2) * (K * 10 ^ 58) + (1 / 2) * (K * 10 ^ 58) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = K * 10 ^ 58 := by ring
  -- Level 2: free `a₂, a₃`, fixed `u₁`, `i + j ≤ 1`
  have hlevel2 : ∀ (i j : ℕ), i + j ≤ 1 →
      ∀ (Sβ' : Finset (ℤ × ℕ)) (Ms' : Finset ℕ), Sβ' ⊆ Sβ → Ms' ⊆ Ms →
      ∀ u₁ : ℝ, (0 ≤ u₁ ∧ u₁ ≤ L) →
        ‖∑ m ∈ Ms', ∑ uz ∈ Sβ', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i j uz m c u₁ (a2 uz) (a3 uz)‖ ≤
          (1 + L) ^ 2 * (K * 10 ^ 58) := by
    intro i j hij Sβ' Ms' hS' hM' u₁ hu₁
    rw [Finset.sum_comm]
    let f : (ℤ × ℕ) → ℝ → ℂ := fun uz u₂ =>
      ∑ m ∈ Ms', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i j uz m c u₁ u₂ (a3 uz)
    let f' : (ℤ × ℕ) → ℝ → ℂ := fun uz u₂ =>
      (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term (i + 1) j uz m c u₁ u₂ (a3 uz)) -
      (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term i (j + 1) uz m c u₁ u₂ (a3 uz))
    have hbd := anchored_ftc_1d_bound Sβ' a2 f f' (B := (1 + L) * (K * 10 ^ 58)) hL
      (fun uz huz => ha2_bd uz (hS' huz)) (fun uz _ u₂ => by
        have hterm_d : ∀ m ∈ Ms', ∀ c ∈ Icc 1 ⌊8 * C⌋₊,
            HasDerivAt (fun v => term i j uz m c u₁ v (a3 uz))
              ((1 / 2 : ℂ) * term (i + 1) j uz m c u₁ u₂ (a3 uz) -
                (1 / 2 : ℂ) * term i (j + 1) uz m c u₁ u₂ (a3 uz)) u₂ := by
          intro m _ c _
          by_cases hcop : c.Coprime uz.2
          · dsimp only [term]; simp only [eq_true hcop, ↓reduceIte]
            have h := (hasDerivAt_sepBasis_a2 hB ρ i j u₁ u₂ (a3 uz) (tVal m uz.1 uz.2 c)).const_mul
              (β uz * ((D / c : ℝ) : ℂ) * poissonKl (a * uz.1) uz.2 c (ε * (m : ℤ)))
            convert h using 1; ring
          · dsimp only [term]; simp only [eq_false hcop, ↓reduceIte, mul_zero, sub_self]
            exact hasDerivAt_const _ _
        have hsum_d := HasDerivAt.fun_sum (u := Ms') fun m hm =>
          HasDerivAt.fun_sum (u := Icc 1 ⌊8 * C⌋₊) fun c hc => hterm_d m hm c hc
        convert hsum_d using 1
        simp only [f', Finset.sum_sub_distrib, Finset.mul_sum])
      (fun uz _ => by
        have hterm_c : ∀ i' j' m c, Continuous (fun v => term i' j' uz m c u₁ v (a3 uz)) := fun i' j' m c => by
          by_cases hcop : c.Coprime uz.2
          · dsimp only [term]; simp only [eq_true hcop, ↓reduceIte]
            exact continuous_const.mul
              (Differentiable.continuous fun v => (hasDerivAt_sepBasis_a2 hB ρ i' j' u₁ v (a3 uz) (tVal m uz.1 uz.2 c)).differentiableAt)
          · dsimp only [term]; simp only [eq_false hcop, ↓reduceIte]; exact continuous_const
        exact (continuous_const.mul (cont_finset_sum _ _ fun m _ =>
          cont_finset_sum _ _ fun c _ => hterm_c (i + 1) j m c)).sub
          (continuous_const.mul (cont_finset_sum _ _ fun m _ =>
            cont_finset_sum _ _ fun c _ => hterm_c i (j + 1) m c)))
      (by
        simp only [f]; rw [Finset.sum_comm]
        exact hlevel1 i j (by omega) Sβ' Ms' hS' hM' u₁ 0 hu₁ ⟨le_refl 0, hL⟩)
      (fun u₂ hu₂ => by
        set Sβ'' := Sβ'.filter (fun uz => u₂ ≤ a2 uz)
        have hS'' : Sβ'' ⊆ Sβ := (Finset.filter_subset _ _).trans hS'
        have hrew : ∑ uz ∈ Sβ'', f' uz u₂ =
            (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ uz ∈ Sβ'', ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
              term (i + 1) j uz m c u₁ u₂ (a3 uz)) -
            (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ uz ∈ Sβ'', ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
              term i (j + 1) uz m c u₁ u₂ (a3 uz)) := by
          simp only [f', Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (s := Sβ''), Finset.sum_comm (s := Sβ'')]
        rw [hrew]
        have h1 := hlevel1 (i + 1) j (by omega) Sβ'' Ms' hS'' hM' u₁ u₂ hu₁ hu₂
        have h2 := hlevel1 i (j + 1) (by omega) Sβ'' Ms' hS'' hM' u₁ u₂ hu₁ hu₂
        have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        calc ‖(1 / 2 : ℂ) * _ - (1 / 2 : ℂ) * _‖
            ≤ ‖(1 / 2 : ℂ) * _‖ + ‖(1 / 2 : ℂ) * _‖ := norm_sub_le _ _
          _ = (1 / 2) * ‖_‖ + (1 / 2) * ‖_‖ := by rw [norm_mul, norm_mul, hn2]
          _ ≤ (1 / 2) * ((1 + L) * (K * 10 ^ 58)) + (1 / 2) * ((1 + L) * (K * 10 ^ 58)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (mul_le_mul_of_nonneg_left h2 (by norm_num))
          _ = (1 + L) * (K * 10 ^ 58) := by ring)
    have hsq : (1 + L) * ((1 + L) * (K * 10 ^ 58)) = (1 + L) ^ 2 * (K * 10 ^ 58) := by ring
    linarith
  -- Level 3: free `a₁, a₂, a₃`, `i = j = 0`
  rw [hrewrite]
  let f : ℕ → ℝ → ℂ := fun m u₁ =>
    ∑ uz ∈ Sβ, ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term 0 0 uz m c u₁ (a2 uz) (a3 uz)
  let f' : ℕ → ℝ → ℂ := fun m u₁ =>
    (1 / 2 : ℂ) * (∑ uz ∈ Sβ, ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term 1 0 uz m c u₁ (a2 uz) (a3 uz)) +
    (1 / 2 : ℂ) * (∑ uz ∈ Sβ, ∑ c ∈ Icc 1 ⌊8 * C⌋₊, term 0 1 uz m c u₁ (a2 uz) (a3 uz))
  have hlevel3 := anchored_ftc_1d_bound Ms a1 f f' (B := (1 + L) ^ 2 * (K * 10 ^ 58)) hL ha1_bd
    (fun m _ u₁ => by
      have hterm_d : ∀ uz ∈ Sβ, ∀ c ∈ Icc 1 ⌊8 * C⌋₊,
          HasDerivAt (fun v => term 0 0 uz m c v (a2 uz) (a3 uz))
            ((1 / 2 : ℂ) * term 1 0 uz m c u₁ (a2 uz) (a3 uz) +
              (1 / 2 : ℂ) * term 0 1 uz m c u₁ (a2 uz) (a3 uz)) u₁ := by
        intro uz _ c _
        by_cases hcop : c.Coprime uz.2
        · dsimp only [term]; simp only [eq_true hcop, ↓reduceIte]
          have h := (hasDerivAt_sepBasis_a1 hB ρ 0 0 u₁ (a2 uz) (a3 uz) (tVal m uz.1 uz.2 c)).const_mul
            (β uz * ((D / c : ℝ) : ℂ) * poissonKl (a * uz.1) uz.2 c (ε * (m : ℤ)))
          convert h using 1; ring
        · dsimp only [term]; simp only [eq_false hcop, ↓reduceIte, mul_zero, add_zero]
          exact hasDerivAt_const _ _
      have hsum_d := HasDerivAt.fun_sum (u := Sβ) fun uz huz =>
        HasDerivAt.fun_sum (u := Icc 1 ⌊8 * C⌋₊) fun c hc => hterm_d uz huz c hc
      convert hsum_d using 1
      simp only [f', Finset.sum_add_distrib, Finset.mul_sum])
    (fun m _ => by
      have hterm_c : ∀ i' j' uz c, Continuous (fun v => term i' j' uz m c v (a2 uz) (a3 uz)) := fun i' j' uz c => by
        by_cases hcop : c.Coprime uz.2
        · dsimp only [term]; simp only [eq_true hcop, ↓reduceIte]
          exact continuous_const.mul
            (Differentiable.continuous fun v => (hasDerivAt_sepBasis_a1 hB ρ i' j' v (a2 uz) (a3 uz) (tVal m uz.1 uz.2 c)).differentiableAt)
        · dsimp only [term]; simp only [eq_false hcop, ↓reduceIte]; exact continuous_const
      exact (continuous_const.mul (cont_finset_sum _ _ fun uz _ =>
        cont_finset_sum _ _ fun c _ => hterm_c 1 0 uz c)).add
        (continuous_const.mul (cont_finset_sum _ _ fun uz _ =>
          cont_finset_sum _ _ fun c _ => hterm_c 0 1 uz c)))
    (hlevel2 0 0 (by omega) Sβ Ms subset_rfl subset_rfl 0 ⟨le_refl 0, hL⟩)
    (fun u₁ hu₁ => by
      set Ms' := Ms.filter (fun m => u₁ ≤ a1 m)
      have hM' : Ms' ⊆ Ms := Finset.filter_subset _ _
      have hrew : ∑ m ∈ Ms', f' m u₁ =
          (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ uz ∈ Sβ, ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
            term 1 0 uz m c u₁ (a2 uz) (a3 uz)) +
          (1 / 2 : ℂ) * (∑ m ∈ Ms', ∑ uz ∈ Sβ, ∑ c ∈ Icc 1 ⌊8 * C⌋₊,
            term 0 1 uz m c u₁ (a2 uz) (a3 uz)) := by
        simp only [f', Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hrew]
      have h1 := hlevel2 1 0 (by omega) Sβ Ms' subset_rfl hM' u₁ hu₁
      have h2 := hlevel2 0 1 (by omega) Sβ Ms' subset_rfl hM' u₁ hu₁
      have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      calc ‖(1 / 2 : ℂ) * _ + (1 / 2 : ℂ) * _‖
          ≤ ‖(1 / 2 : ℂ) * _‖ + ‖(1 / 2 : ℂ) * _‖ := norm_add_le _ _
        _ = (1 / 2) * ‖_‖ + (1 / 2) * ‖_‖ := by rw [norm_mul, norm_mul, hn2]
        _ ≤ (1 / 2) * ((1 + L) ^ 2 * (K * 10 ^ 58)) + (1 / 2) * ((1 + L) ^ 2 * (K * 10 ^ 58)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = (1 + L) ^ 2 * (K * 10 ^ 58) := by ring)
  have h1L3 : (1 + L) * ((1 + L) ^ 2 * (K * 10 ^ 58)) ≤ 10 ^ 60 * K := by
    have hpow : (1 + L) ^ 3 ≤ 8 := by
      calc (1 + L) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) hL1 3
        _ = 8 := by norm_num
    have h8 : (1 + L) ^ 3 * 10 ^ 58 ≤ 10 ^ 60 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h8 hK
    linarith
  exact le_trans hlevel3 h1L3

end GoldbachBelowTwo.Spectral.R1b.MidFreq
