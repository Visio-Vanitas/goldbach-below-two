import GoldbachBelowTwo.Distribution.RoughSWProof.BoxWeight
import GoldbachBelowTwo.Distribution.RoughSWProof.Orthogonality

/-!
# Endpoints and unsmoothing (Lemma `dist-rough-sw`, WP-2)

Paper: "Recovering the sharp endpoint costs at most `Y(1-e^{-24h})+1`." Here, for one-bounded
coefficients, `‖S(N) - S̃(N)‖ ≤ m h N + 1` (`norm_prefixSum_sub_smoothedSum_le`), where
`S(N) = ∑_{n ≤ N, (n,k)=1} α_n χ(n)` and `S̃` is the `m`-fold box-smoothed sum. The interval
sum on `[A,B)` is `S(B-1) - S(A-1)` (`charSum_Ico_eq`). No premise.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.RoughSWProof

/-- `S(N) = ∑_{1 ≤ n ≤ N, (n,k)=1} α_n χ(n)`. -/
noncomputable def prefixSum (α : ℕ → ℝ) (k : ℕ) {j : ℕ} (χ : DirichletCharacter ℂ j)
    (N : ℕ) : ℂ :=
  charSum (Finset.Icc 1 N) α k χ

/-- The box-smoothed sum `S̃(N) = ∑_{1 ≤ n ≤ N, (n,k)=1} W_m(log N - log n) α_n χ(n)`
(the paper's average of `S(N e^{-u_1-⋯-u_m})` over `u ∈ [0,h]^m`). -/
noncomputable def smoothedSum (α : ℕ → ℝ) (k : ℕ) (h : ℝ) (m : ℕ) {j : ℕ}
    (χ : DirichletCharacter ℂ j) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((boxWeight h m (Real.log N - Real.log n) : ℝ) : ℂ) *
    (((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n)

theorem charSum_Ico_eq (α : ℕ → ℝ) (k : ℕ) {j : ℕ} (χ : DirichletCharacter ℂ j)
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    charSum (Finset.Ico A B) α k χ = prefixSum α k χ (B - 1) - prefixSum α k χ (A - 1) := by
  unfold prefixSum charSum
  have e1 : Finset.Icc 1 (B - 1) = Finset.Ico 1 B := by ext n; simp; omega
  have e2 : Finset.Icc 1 (A - 1) = Finset.Ico 1 A := by ext n; simp; omega
  rw [e1, e2, ← Finset.sum_Ico_consecutive _ hA hAB]
  ring

theorem card_filter_gt_le (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (hcN : c ≤ N) :
    (((Finset.Icc 1 N).filter (fun n : ℕ => c < (n : ℝ))).card : ℝ) ≤ N - c + 1 := by
  have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => c < (n : ℝ)) ⊆
      Finset.Ioc (⌊c⌋₊) N := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_Ioc]
    refine ⟨?_, hn.1.2⟩
    exact (Nat.floor_lt hc).2 hn.2
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at h1
  have h2 : (((Finset.Icc 1 N).filter (fun n : ℕ => c < (n : ℝ))).card : ℝ) ≤
      ((N - ⌊c⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
  have h4 : c < ⌊c⌋₊ + 1 := Nat.lt_floor_add_one c
  rcases le_total ⌊c⌋₊ N with h | h
  · rw [Nat.cast_sub h] at h2
    linarith
  · rw [Nat.sub_eq_zero_of_le h] at h2
    push_cast at h2
    linarith

/-- **Unsmoothing.** For one-bounded `α`, `‖S(N) - S̃(N)‖ ≤ m h N + 1`. -/
theorem norm_prefixSum_sub_smoothedSum_le {α : ℕ → ℝ} (hα : ∀ n, |α n| ≤ 1) (k : ℕ)
    {h : ℝ} (hh : 0 < h) (m : ℕ) {j : ℕ} (χ : DirichletCharacter ℂ j) (N : ℕ) :
    ‖prefixSum α k χ N - smoothedSum α k h m χ N‖ ≤ m * h * N + 1 := by
  set c : ℝ := N * Real.exp (-(m * h)) with hcdef
  have hc0 : 0 ≤ c := by positivity
  unfold prefixSum charSum smoothedSum
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      ‖((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n -
        ((boxWeight h m (Real.log N - Real.log n) : ℝ) : ℂ) *
          (((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n)‖ ≤
        if c < (n : ℝ) then 1 else 0 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hn).2
    have hrw : ((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n -
        ((boxWeight h m (Real.log N - Real.log n) : ℝ) : ℂ) *
          (((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n) =
        ((1 - boxWeight h m (Real.log N - Real.log n) : ℝ) : ℂ) *
          (((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n) := by push_cast; ring
    rw [hrw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hW0 := boxWeight_nonneg hh m (Real.log N - Real.log n)
    have hW1 := boxWeight_le_one hh m (Real.log N - Real.log n)
    have hcoef : |(if n.Coprime k then α n else 0 : ℝ)| ≤ 1 := by
      split_ifs
      · exact hα n
      · simp
    have hχ := DirichletCharacter.norm_le_one χ (n : ZMod j)
    have hprod : |(if n.Coprime k then α n else 0 : ℝ)| * ‖χ (n : ZMod j)‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hcoef hχ (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
    by_cases hcn : c < (n : ℝ)
    · rw [if_pos hcn, abs_of_nonneg (by linarith)]
      calc (1 - boxWeight h m (Real.log N - Real.log n)) *
            (|(if n.Coprime k then α n else 0 : ℝ)| * ‖χ (n : ZMod j)‖)
          ≤ 1 * 1 := mul_le_mul (by linarith) hprod (by positivity) zero_le_one
        _ = 1 := by norm_num
    · rw [if_neg hcn]
      push Not at hcn
      have hnpos : (0 : ℝ) < n := by linarith
      have hNpos : (0 : ℝ) < N := by linarith
      have hlog : (m : ℝ) * h ≤ Real.log N - Real.log n := by
        have : Real.log n ≤ Real.log c := Real.log_le_log hnpos hcn
        have hcl : Real.log c = Real.log N - m * h := by
          rw [hcdef, Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        linarith
      rw [boxWeight_eq_one hh m hlog]
      simp
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hpt) ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hcN : c ≤ N := by
    rw [hcdef]
    have : Real.exp (-(m * h)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ m * h := by positivity
      linarith)
    nlinarith
  refine le_trans (card_filter_gt_le N hc0 hcN) ?_
  have hexp : 1 - m * h ≤ Real.exp (-(m * h)) := by
    have := Real.add_one_le_exp (-(m * h)); linarith
  have : (N : ℝ) - c ≤ m * h * N := by
    rw [hcdef]; nlinarith
  linarith

end GoldbachBelowTwo.Distribution.RoughSWProof
