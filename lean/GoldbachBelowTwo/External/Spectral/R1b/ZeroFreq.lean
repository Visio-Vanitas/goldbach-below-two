import GoldbachBelowTwo.External.Spectral.R1b.Ramanujan
import GoldbachBelowTwo.External.Spectral.R1b.GcdSum
import GoldbachBelowTwo.External.Spectral.R1b.Psi1

/-!
# R1b, step 3: `ZeroFreqBound ψ₁` (proved, no premises)

`|ψ̂₁(0)| = 3/2`, `|K(0;c)| ≤ ∑_{e | |au|, e | c} e` (Ramanujan), and
`∑_{c ≤ 5C/2} ψ₁(c/C) (∑_{e | N, e | c} e)/c ≤ 5 τ(N)` give
`|poissonSum ψ₁ … {0}| ≤ (3/2) D · 5 τ(|a||u|) ∑ |β| = (15D/2) ∑ |β| τ(|a||u|)`.
-/

open Complex Finset

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-- The inner `c`-sum for one pair `(u, z)`. -/
theorem norm_inner_zero_le (n : ℤ) (hn : n ≠ 0) (z : ℕ) (C D : ℝ) (hC : 0 < C) (hD : 0 < D) :
    ‖∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
        (if c.Coprime z then
          ((ψ₁ (c / C) : ℝ) : ℂ) * ∑ h ∈ ({0} : Finset ℤ),
            ((D / c : ℝ) : ℂ) * psiHat ψ₁ (h * D / c) * poissonKl n z c h
        else 0)‖ ≤ 15 * D / 2 * tauR n.natAbs := by
  set S : ℕ → ℝ := fun c => ∑ e ∈ n.natAbs.divisors, if e ∣ c then (e : ℝ) else 0 with hS
  have hterm : ∀ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
      ‖(if c.Coprime z then
          ((ψ₁ (c / C) : ℝ) : ℂ) * ∑ h ∈ ({0} : Finset ℤ),
            ((D / c : ℝ) : ℂ) * psiHat ψ₁ (h * D / c) * poissonKl n z c h
        else 0)‖ ≤ 3 / 2 * D * (ψ₁ (c / C) * (S c / c)) := by
    intro c hc
    have hc1 : 0 < c := (mem_Icc.1 hc).1
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc1
    have hSnn : 0 ≤ S c := sum_nonneg fun e _ => by split_ifs <;> positivity
    have hR : 0 ≤ 3 / 2 * D * (ψ₁ (c / C) * (S c / c)) := by
      have := ψ₁_nonneg (c / C); positivity
    split_ifs with hcop
    · rw [sum_singleton]
      simp only [Int.cast_zero, zero_mul, zero_div, psiHat_ψ₁_zero]
      have hK := norm_poissonKl_zero_le n hn z c hc1 hcop.symm
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ψ₁_nonneg _),
        abs_of_pos (div_pos hD hc'),
        show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
      have hψ := ψ₁_nonneg (c / C)
      calc ψ₁ (c / C) * (D / c * (3 / 2) * ‖poissonKl n z c 0‖)
          ≤ ψ₁ (c / C) * (D / c * (3 / 2) * S c) := by gcongr
        _ = 3 / 2 * D * (ψ₁ (c / C) * (S c / c)) := by ring
    · rw [norm_zero]; exact hR
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  have hM : ((⌊5 * C / 2⌋₊ : ℕ) : ℝ) ≤ 5 * C / 2 := Nat.floor_le (by positivity)
  have hws : ∀ c : ℕ, ψ₁ (c / C) ≠ 0 → C / 2 ≤ c := by
    intro c h
    have := (ψ₁_supp _ h).1
    rw [le_div_iff₀ hC] at this; linarith
  have h5 := sum_divisorSum_le n.natAbs ⌊5 * C / 2⌋₊ C hM (fun c => ψ₁ (c / C))
    (fun c => ψ₁_le_one _) hws
  unfold tauR
  calc 3 / 2 * D * ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊, ψ₁ (c / C) * (S c / c)
      ≤ 3 / 2 * D * (5 * (n.natAbs.divisors.card : ℝ)) := by gcongr
    _ = 15 * D / 2 * (n.natAbs.divisors.card : ℝ) := by ring

/-- **`ZeroFreqBound ψ₁`** (proved). -/
theorem zeroFreqBound_ψ₁ : ZeroFreqBound ψ₁ := by
  intro a x J Y Z C D sgn Sβ β hH
  obtain ⟨ha, -, -, hY, -, hC, hD, -, hS⟩ := hH
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  unfold poissonSum
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun uz huz => ?_
  have hu : uz.1 ≠ 0 := by
    intro h0
    have := (hS uz huz).1
    rw [h0, Int.cast_zero, abs_zero] at this; linarith
  have hn : a * uz.1 ≠ 0 := mul_ne_zero ha hu
  rw [norm_mul]
  have h := norm_inner_zero_le (a * uz.1) hn uz.2 C D hC0 hD0
  rw [Int.natAbs_mul] at h
  calc ‖β uz‖ * _ ≤ ‖β uz‖ * (15 * D / 2 * tauR (a.natAbs * uz.1.natAbs)) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = 15 * D / 2 * (‖β uz‖ * tauR (a.natAbs * uz.1.natAbs)) := by ring

end GoldbachBelowTwo.Spectral.R1b
