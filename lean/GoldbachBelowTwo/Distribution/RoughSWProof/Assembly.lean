import GoldbachBelowTwo.Distribution.RoughSWProof.Unsmoothing
import GoldbachBelowTwo.Distribution.RoughSWProof.Numerics

/-!
# WP-2: `RoughSWSmallModuliPremise` from the smoothed character-sum bound

The proof of Lemma `dist-rough-sw` (small moduli `j < 64(log x)^{2b}`) splits into
(i) an **analytic core** — the 24-fold box-smoothed character sum of the rough sequence is
small for every nonprincipal character — and (ii) the elementary assembly: orthogonality of
characters, the two endpoints, unsmoothing, and the threshold numerics with
`h = 1/(384(log x)^b)`. Part (ii) is proved here (files `Orthogonality`, `Unsmoothing`,
`Numerics`, `BoxWeight`); part (i) is the residual premise `RoughSWSmoothedPremise`.

## The residual premise (paper, `distribution.tex`, proof of Lemma `dist-rough-sw`)

For a nonprincipal character `χ mod j`, `k ≥ 1`, `g ∈ {1, μ}`, `w ≥ e^4`, `0 < h ≤ 1`, `N ≥ 1`:
`|∑_{n ≤ N, (n,k)=1} W_24(log N - log n) g(n) 1_{P^-(n)>w} χ(n)|
   ≤ 10^22 τ(k) j^6 (1+log w)^19 h^{-24} N exp(-log N/log w)`,
where `W_24` is the 24-fold box average (`boxWeight`). This is verbatim the paper's
"Moving the integral with kernel `Y^s(1-e^{-hs})^{24}/(s(hs)^{24})` to the preceding line costs
at most `10^{22} τ(k) j^6 (1+log w)^{19} h^{-24} Y exp(-log Y/log w)`", whose proof uses
the zero theorem (zero-freeness of `|s-(3/2+iv)|<1`), partial summation
`|L(s,χ)| ≤ j|s|/Re s`, Borel–Carathéodory (`|L|^{±1} ≤ 3^7[2j(|v|+4)]^6` on
`3/4 ≤ Re s ≤ 3/2`), deletion of the Euler factors at `p ≤ w` or `p ∣ k`
(cost `(1+log w)^19 τ(k)`), and Perron/Mellin inversion with the box kernel; there is no pole
since `χ` is nonprincipal.

## Main results (no sorry, no axiom)
* `roughSWSmallModuli_of_smoothedBound : SmoothedRoughCharSumBound → RoughSWSmallModuli`;
* `roughSWSmallModuliPremise_of_smoothed : RoughSWSmoothedPremise → RoughSWSmallModuliPremise`;
* `roughSWLemma_of_smoothed : RoughSWSmoothedPremise → DirichletZeroTheorem → RoughSWLemma`.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.RoughSWProof

open GoldbachBelowTwo GoldbachBelowTwo.Distribution

/-- **Residual analytic core** of Lemma `dist-rough-sw` (see module docstring): the 24-fold
box-smoothed character sums of the rough sequences are small for nonprincipal characters. -/
def SmoothedRoughCharSumBound : Prop :=
  ∀ (j : ℕ) [NeZero j] (χ : DirichletCharacter ℂ j), χ ≠ 1 →
    ∀ (k : ℕ), 0 < k → ∀ (g : ℕ → ℝ), IsSWWeight g →
    ∀ (w h : ℝ), Real.exp 4 ≤ w → 0 < h → h ≤ 1 → ∀ N : ℕ, 1 ≤ N →
      ‖smoothedSum (roughSeq g w) k h 24 χ N‖ ≤
        10 ^ 22 * tau k * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 / h ^ 24 *
          ((N : ℝ) * Real.exp (-Real.log N / Real.log w))

/-- **Premise** (paper, proof of Lemma `dist-rough-sw`; analytic: Borel–Carathéodory for
`log L(s,χ)` on the zero-free discs `|s-(3/2+iv)|<1` and a 24-fold smoothed Perron integral):
the zero theorem implies `SmoothedRoughCharSumBound`. -/
def RoughSWSmoothedPremise : Prop := DirichletZeroTheorem → SmoothedRoughCharSumBound

theorem mul_exp_neg_log_div_le {N V lw : ℝ} (hN : 1 ≤ N) (hNV : N ≤ 2 * V) (hlw : 1 ≤ lw) :
    N * Real.exp (-Real.log N / lw) ≤ 2 * V * Real.exp (-Real.log V / lw) := by
  have hN0 : 0 < N := by linarith
  have hV0 : 0 < V := by linarith
  have hlw0 : 0 < lw := by linarith
  have e : ∀ y : ℝ, 0 < y → y * Real.exp (-Real.log y / lw) =
      Real.exp (Real.log y * (1 - 1 / lw)) := by
    intro y hy
    rw [show Real.log y * (1 - 1 / lw) = Real.log y + (-Real.log y / lw) by ring,
      Real.exp_add, Real.exp_log hy]
  have hfac : 0 ≤ 1 - 1 / lw := by
    have : 1 / lw ≤ 1 := by rw [div_le_one hlw0]; exact hlw
    linarith
  calc N * Real.exp (-Real.log N / lw) = Real.exp (Real.log N * (1 - 1 / lw)) := e N hN0
    _ ≤ Real.exp (Real.log (2 * V) * (1 - 1 / lw)) := by
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonneg_right (Real.log_le_log hN0 hNV) hfac
    _ = 2 * V * Real.exp (-Real.log (2 * V) / lw) := (e (2 * V) (by linarith)).symm
    _ ≤ 2 * V * Real.exp (-Real.log V / lw) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.exp_le_exp.2
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (Real.log_le_log hV0 (by linarith)) hlw0.le

/-- **WP-2 reduction.** The smoothed character-sum bound implies the small-moduli half of
Lemma `dist-rough-sw`. -/
theorem roughSWSmallModuli_of_smoothedBound (HS : SmoothedRoughCharSumBound) :
    RoughSWSmallModuli := by
  intro δ b x U w A B g H hg j hh k hj hk hc hs
  haveI : NeZero j := ⟨hj.ne'⟩
  set P := Real.log x ^ b with hPdef
  have hl1 := one_le_log_of_threshold H.hx H.ht8
  have hP1 : 1 ≤ P := Real.one_le_rpow hl1 H.hb
  have hP0 : 0 < P := by linarith
  have hU8 := eight_logpow_le_of_threshold H
  have hU0 : 0 < U := by linarith
  set hw : ℝ := 1 / (384 * P) with hwdef
  have hw0 : 0 < hw := by positivity
  have hw1 : hw ≤ 1 := by
    rw [hwdef, div_le_one (by positivity)]; linarith
  have hτ := one_le_tau hk
  have hneg : U * tau k * Real.log x ^ (-b) = U * tau k / P := by
    rw [Real.rpow_neg (by linarith), hPdef]; ring
  have hα : ∀ n, |roughSeq g w n| ≤ 1 := by
    intro n; unfold roughSeq; split_ifs
    · exact hg.abs_le_one n
    · simp
  have hkey := key_numeric H hs
  have hlw4 : 4 ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos 4) H.hw4
    rwa [Real.log_exp] at this
  -- one endpoint
  have hend : ∀ χ : DirichletCharacter ℂ j, χ ≠ 1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2 * U →
      ‖prefixSum (roughSeq g w) k χ N‖ ≤ U * tau k / (2 * P) := by
    intro χ hχ N hN hNU
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hun := norm_prefixSum_sub_smoothedSum_le hα k hw0 24 χ N
    have hsm := HS j χ hχ k hk g hg w hw H.hw4 hw0 hw1 N hN
    have hmono := mul_exp_neg_log_div_le hN1 hNU (show (1 : ℝ) ≤ Real.log w by linarith)
    set C : ℝ := 10 ^ 22 * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 / hw ^ 24 with hC
    have hC0 : 0 ≤ C := by
      have : 0 ≤ 1 + Real.log w := by linarith
      positivity
    have hsm' : ‖smoothedSum (roughSeq g w) k hw 24 χ N‖ ≤
        tau k * C * (2 * U * Real.exp (-Real.log U / Real.log w)) := by
      calc ‖smoothedSum (roughSeq g w) k hw 24 χ N‖
          ≤ 10 ^ 22 * tau k * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 / hw ^ 24 *
            ((N : ℝ) * Real.exp (-Real.log N / Real.log w)) := hsm
        _ = tau k * C * ((N : ℝ) * Real.exp (-Real.log N / Real.log w)) := by rw [hC]; ring
        _ ≤ tau k * C * (2 * U * Real.exp (-Real.log U / Real.log w)) :=
            mul_le_mul_of_nonneg_left hmono (by have := one_le_tau hk; positivity)
    have hCbd : C * (2 * U * Real.exp (-Real.log U / Real.log w)) ≤ U / (4 * P) := by
      have : C * Real.exp (-Real.log U / Real.log w) * 8 ≤ 1 / P := by
        refine le_of_eq_of_le ?_ hkey
        rw [hC, hwdef]; ring
      have h2 : C * (2 * U * Real.exp (-Real.log U / Real.log w)) =
          U / 4 * (C * Real.exp (-Real.log U / Real.log w) * 8) := by ring
      rw [h2]
      calc U / 4 * (C * Real.exp (-Real.log U / Real.log w) * 8) ≤ U / 4 * (1 / P) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = U / (4 * P) := by field_simp
    have hsm'' : ‖smoothedSum (roughSeq g w) k hw 24 χ N‖ ≤ tau k * (U / (4 * P)) := by
      refine le_trans hsm' ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hCbd (by linarith)
    have h24 : ((24 : ℕ) : ℝ) * hw * N + 1 ≤ U / (4 * P) := by
      have : ((24 : ℕ) : ℝ) * hw * N ≤ U / (8 * P) := by
        rw [hwdef]
        have : ((24 : ℕ) : ℝ) * (1 / (384 * P)) * N = N / (16 * P) := by
          push_cast; field_simp; ring
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h1 : 1 ≤ U / (8 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h3 : U / (8 * P) + U / (8 * P) = U / (4 * P) := by field_simp; ring
      linarith
    have htri : ‖prefixSum (roughSeq g w) k χ N‖ ≤
        ‖prefixSum (roughSeq g w) k χ N - smoothedSum (roughSeq g w) k hw 24 χ N‖ +
          ‖smoothedSum (roughSeq g w) k hw 24 χ N‖ := norm_le_norm_sub_add _ _
    have hUP : 0 ≤ U / (4 * P) := by positivity
    have : U / (4 * P) ≤ tau k * (U / (4 * P)) := le_mul_of_one_le_left hUP hτ
    have hfin : tau k * (U / (4 * P)) + tau k * (U / (4 * P)) = U * tau k / (2 * P) := by
      field_simp; ring
    calc ‖prefixSum (roughSeq g w) k χ N‖ ≤
        ‖prefixSum (roughSeq g w) k χ N - smoothedSum (roughSeq g w) k hw 24 χ N‖ +
          ‖smoothedSum (roughSeq g w) k hw 24 χ N‖ := htri
      _ ≤ (((24 : ℕ) : ℝ) * hw * N + 1) + tau k * (U / (4 * P)) := add_le_add hun hsm''
      _ ≤ U * tau k / (2 * P) := by linarith
  rw [hneg]
  refine abs_apDisc_le_of_charSum _ _ hc k (by positivity) (fun χ hχ => ?_)
  by_cases hAB : A ≤ B
  · have hA1 : (1 : ℝ) < A := lt_of_lt_of_le (by linarith) H.hA
    have hA2 : 2 ≤ A := by
      have : (1 : ℝ) < A := hA1
      exact_mod_cast this
    rw [charSum_Ico_eq _ k χ (by omega) hAB]
    have hB1 : ((B - 1 : ℕ) : ℝ) ≤ 2 * U := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith [H.hB]
    have hA1' : ((A - 1 : ℕ) : ℝ) ≤ 2 * U := by
      have : ((A - 1 : ℕ) : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : A - 1 ≤ B - 1)
      linarith
    have e1 := hend χ hχ (B - 1) (by omega) hB1
    have e2 := hend χ hχ (A - 1) (by omega) hA1'
    calc ‖prefixSum (roughSeq g w) k χ (B - 1) - prefixSum (roughSeq g w) k χ (A - 1)‖
        ≤ ‖prefixSum (roughSeq g w) k χ (B - 1)‖ + ‖prefixSum (roughSeq g w) k χ (A - 1)‖ :=
          norm_sub_le _ _
      _ ≤ U * tau k / (2 * P) + U * tau k / (2 * P) := add_le_add e1 e2
      _ = U * tau k / P := by field_simp; ring
  · push Not at hAB
    have : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this]
    simp only [charSum, Finset.sum_empty, norm_zero]
    positivity

/-- **WP-2.** The smoothed premise discharges `RoughSWSmallModuliPremise`. -/
theorem roughSWSmallModuliPremise_of_smoothed (hP : RoughSWSmoothedPremise) :
    RoughSWSmallModuliPremise :=
  fun hZ => roughSWSmallModuli_of_smoothedBound (hP hZ)

/-- **Lemma `dist-rough-sw`** (all moduli) from the zero theorem and the smoothed premise. -/
theorem roughSWLemma_of_smoothed (hP : RoughSWSmoothedPremise) (hZ : DirichletZeroTheorem) :
    RoughSWLemma :=
  roughSW_of_zeroTheorem (roughSWSmallModuliPremise_of_smoothed hP) hZ

end GoldbachBelowTwo.Distribution.RoughSWProof
