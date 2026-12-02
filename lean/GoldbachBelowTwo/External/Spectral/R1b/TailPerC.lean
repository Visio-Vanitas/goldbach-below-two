import GoldbachBelowTwo.External.Spectral.R1.TrivialBounds

/-!
# R1b, step 5: `PoissonTailBound` from a per-modulus Poisson-tail estimate

We strip the bookkeeping (weights `β`, pairs `(u,z)`, sum over `c`, swap `b ↔ c`, splitting
`(c, bz) = 1` into `(c,b) = 1 ∧ (c,z) = 1`, `|ψ(c/C)| ≤ 1`, `∑_{c ≤ 5C/2} c ≤ (25/4)C²`,
`1536 · 25/4 = 9600 ≤ 10⁴`) from `PoissonTailBound ψ`. What remains is the premise
`PoissonTailPerC ψ`: for one modulus `c`, the `b`-sum minus its retained Poisson frequencies
`|h| ≤ H` is at most `1536 · c · x^{-J}` (`kernel.md`: Poisson in `b` along `b ≡ x (c)`,
`|K(h;c)| ≤ c`, `(D/c) ∑_{|h| > H} |ψ̂(hD/c)| ≤ 1536 x^{-J}`).
-/

open Complex Finset

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-- The `b`-sum at a fixed modulus `c`. -/
noncomputable def bSum (ψ : ℝ → ℝ) (a u : ℤ) (z c : ℕ) (D : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 ⌊5 * D / 2⌋₊,
    if c.Coprime b then
      ((ψ (b / D) : ℝ) : ℂ) * ePhase c ((a : ZMod c) * (u : ZMod c) * ((b * z : ℕ) : ZMod c)⁻¹)
    else 0

/-- The Poisson-dual terms at modulus `c` over a frequency set `Hs`. -/
noncomputable def dualSum (ψ : ℝ → ℝ) (n : ℤ) (z c : ℕ) (D : ℝ) (Hs : Finset ℤ) : ℂ :=
  ∑ h ∈ Hs, ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl n z c h

/-- **Premise (per-modulus Poisson + `ψ̂` tail).** -/
def PoissonTailPerC (ψ : ℝ → ℝ) : Prop :=
  ∀ (a : ℤ) (x J C D : ℝ) (u : ℤ) (z c : ℕ),
    a ≠ 0 → Real.exp 1 ≤ x → 1 ≤ J → 1 / 2 ≤ C → 1 / 2 ≤ D → u ≠ 0 →
    1 ≤ c → (c : ℝ) ≤ 5 * C / 2 → c.Coprime z →
    ‖bSum ψ a u z c D - dualSum ψ (a * u) z c D {0}
        - dualSum ψ (a * u) z c D (midFreqs (freqCut x J C D))‖ ≤ 1536 * c * x ^ (-J)

/-- Regrouping the kernel sum by modulus. -/
theorem kernelSum_inner_eq (ψ : ℝ → ℝ) (a : ℤ) (C D : ℝ) (uz : ℤ × ℕ) :
    (∑ b ∈ Icc 1 ⌊5 * D / 2⌋₊, ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
      if c.Coprime (b * uz.2) then
        ((ψ (c / C) * ψ (b / D) : ℝ) : ℂ) *
          ePhase c ((a : ZMod c) * (uz.1 : ZMod c) * ((b * uz.2 : ℕ) : ZMod c)⁻¹)
      else 0) =
    ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
      if c.Coprime uz.2 then ((ψ (c / C) : ℝ) : ℂ) * bSum ψ a uz.1 uz.2 c D else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with hz
  · unfold bSum; rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : c.Coprime b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.Coprime.mul_right hb hz)),
        ite_eq_left_of_eq_true _ _ (eq_true hb)]
      push_cast; ring
    · have hn : ¬ c.Coprime (b * uz.2) := fun h => hb (Nat.Coprime.coprime_mul_right_right h)
      simp only [hn, hb, ↓reduceIte, mul_zero]
  · refine sum_eq_zero fun b _ => ?_
    have hn : ¬ c.Coprime (b * uz.2) := fun h => hz (Nat.Coprime.coprime_mul_left_right h)
    simp only [hn, ↓reduceIte]

theorem poissonTailBound_of_perC {ψ : ℝ → ℝ} (h01 : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1)
    (hP : PoissonTailPerC ψ) : PoissonTailBound ψ := by
  intro a x J Y Z C D sgn Sβ β hH
  obtain ⟨ha, hx, hJ, hY, -, hC, hD, -, hS⟩ := hH
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hxJ : 0 ≤ x ^ (-J) := Real.rpow_nonneg hx0.le _
  set M := ⌊5 * C / 2⌋₊
  have hM : (M : ℝ) ≤ 5 * C / 2 := Nat.floor_le (by linarith)
  unfold kernelSum poissonSum
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun uz huz => ?_)
  have hu : uz.1 ≠ 0 := by
    intro h0
    have := (hS uz huz).1
    rw [h0, Int.cast_zero, abs_zero] at this; linarith
  rw [kernelSum_inner_eq, ← mul_sub, ← mul_sub, norm_mul, ← sum_sub_distrib,
    ← sum_sub_distrib]
  have hc : ∀ c ∈ Icc 1 M,
      ‖(if c.Coprime uz.2 then ((ψ (c / C) : ℝ) : ℂ) * bSum ψ a uz.1 uz.2 c D else 0) -
        (if c.Coprime uz.2 then ((ψ (c / C) : ℝ) : ℂ) *
          dualSum ψ (a * uz.1) uz.2 c D {0} else 0) -
        (if c.Coprime uz.2 then ((ψ (c / C) : ℝ) : ℂ) *
          dualSum ψ (a * uz.1) uz.2 c D (midFreqs (freqCut x J C D)) else 0)‖
        ≤ 1536 * M * x ^ (-J) := by
    intro c hcM
    have hc1 := (mem_Icc.1 hcM).1
    have hcM' : (c : ℝ) ≤ M := by exact_mod_cast (mem_Icc.1 hcM).2
    have hb : 0 ≤ 1536 * (M : ℝ) * x ^ (-J) := by positivity
    split_ifs with hz
    · rw [← mul_sub, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (h01 _).1]
      have hcc : (c : ℝ) ≤ 5 * C / 2 := hcM'.trans hM
      have h1 := hP a x J C D uz.1 uz.2 c ha hx hJ hC hD hu hc1 hcc hz
      calc ψ (c / C) * ‖_‖ ≤ 1 * (1536 * c * x ^ (-J)) :=
            mul_le_mul (h01 _).2 h1 (norm_nonneg _) zero_le_one
        _ ≤ 1536 * M * x ^ (-J) := by rw [one_mul]; gcongr
    · simp only [sub_zero, norm_zero]; exact hb
  calc ‖β uz‖ * ‖∑ c ∈ Icc 1 M, _‖ ≤ ‖β uz‖ * ∑ _c ∈ Icc 1 M, 1536 * (M : ℝ) * x ^ (-J) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hc)) (norm_nonneg _)
    _ = ‖β uz‖ * (1536 * ((M : ℝ) * M) * x ^ (-J)) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf
    _ ≤ ‖β uz‖ * (10 ^ 4 * C ^ 2 * x ^ (-J)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hxJ) (norm_nonneg _)
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        nlinarith
    _ = 10 ^ 4 * C ^ 2 * x ^ (-J) * ‖β uz‖ := by ring

end GoldbachBelowTwo.Spectral.R1b
