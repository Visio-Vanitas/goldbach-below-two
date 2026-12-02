import GoldbachBelowTwo.Distribution.Defs
import GoldbachBelowTwo.External.ZeroTheorem

/-!
# Lemma `dist-rough-sw` (paper §3.1): effective Siegel–Walfisz for rough sequences

Paper statement (`distribution.tex`, Lemma `dist-rough-sw`):
Let `0 < δ ≤ 1`, `U ≥ x^δ`, `t := log log x`, `e^4 ≤ w ≤ exp(2 log x / t^3)`.
For an interval `I ⊂ [U, 2U]` and `g = 1` or `μ`, the sequence `g(n) 1_I(n) 1_{P^-(n) > w}`
satisfies (`dist-aux`)
`|∑_{n≡h (j), (n,k)=1} α_n - φ(j)⁻¹ ∑_{(n,kj)=1} α_n| ≤ U τ(k) (log x)^{-b}` for `(h,j)=1`,
provided `t ≥ max{8, √(4(37b+19)/δ), ∛(4(100 log 10 + 25 log 2)/δ)}`.

The proof splits at `j = 64 (log x)^{2b}`:
* `j < 64 (log x)^{2b}`: characters, the zero theorem, Borel–Carathéodory, a 24-fold
  smoothed Perron integral (`sw-review.md` eq. (1)). **Premise** `RoughSWSmallModuliPremise`
  (it takes `DirichletZeroTheorem` as hypothesis).
* `j ≥ 64 (log x)^{2b}`: "count integers in the interval and use `φ(j) ≥ √(j/2)`; the
  resulting bound `4U/√j + 1` suffices". **Proved here** (`roughSW_largeModuli`), with
  no premise, including the derivation of `U ≥ 2 (log x)^b` from the `t`-threshold
  (`two_logpow_le_of_threshold`).

`roughSW_of_zeroTheorem` assembles the full lemma from the premise and the zero theorem.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution

/-- `P^-(n) > w` (with `P^-(1) = ∞`). -/
def RoughAbove (w : ℝ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, w < (p : ℝ)

open Classical in
/-- The rough sequence `n ↦ g(n) 1_{P^-(n) > w}` (the interval cut-off is the summation range). -/
noncomputable def roughSeq (g : ℕ → ℝ) (w : ℝ) (n : ℕ) : ℝ :=
  if RoughAbove w n then g n else 0

/-- The divisor function `τ(k)` as a real number. -/
noncomputable def tau (k : ℕ) : ℝ := (k.divisors.card : ℝ)

theorem one_le_tau {k : ℕ} (hk : 0 < k) : 1 ≤ tau k := by
  unfold tau
  have : 1 ≤ k.divisors.card := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hk.ne'⟩
  exact_mod_cast this

/-- `g = 1` or `g = μ`. -/
def IsSWWeight (g : ℕ → ℝ) : Prop :=
  g = (fun _ => 1) ∨ g = (fun n => (ArithmeticFunction.moebius n : ℝ))

theorem IsSWWeight.abs_le_one {g : ℕ → ℝ} (hg : IsSWWeight g) (n : ℕ) : |g n| ≤ 1 := by
  rcases hg with rfl | rfl
  · simp
  · show |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- The auxiliary progression estimate (`dist-aux`) at exponent `b`, for the moduli `j`
satisfying `J j`. -/
def AuxBound (s : Finset ℕ) (α : ℕ → ℝ) (U x b : ℝ) (J : ℕ → Prop) : Prop :=
  ∀ j h k : ℕ, 0 < j → 0 < k → h.Coprime j → J j →
    |apDisc s α j h k| ≤ U * tau k * (Real.log x) ^ (-b)

/-- The hypotheses of Lemma `dist-rough-sw`; the interval is `I = [A, B) ⊂ [U, 2U]`. -/
structure RoughSWHyp (δ b x U w : ℝ) (A B : ℕ) : Prop where
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hb : 0 ≤ b
  hx : 1 < x
  hU : x ^ δ ≤ U
  hA : U ≤ A
  hB : (B : ℝ) ≤ 2 * U + 1
  hw4 : Real.exp 4 ≤ w
  hw : w ≤ Real.exp (2 * Real.log x / (Real.log (Real.log x)) ^ 3)
  ht8 : 8 ≤ Real.log (Real.log x)
  ht2 : 4 * (37 * b + 19) / δ ≤ (Real.log (Real.log x)) ^ 2
  ht3 : 4 * (100 * Real.log 10 + 25 * Real.log 2) / δ ≤ (Real.log (Real.log x)) ^ 3

/-- The paper's split point: `j < 64 (log x)^{2b}`. -/
def SmallModulus (x b : ℝ) (j : ℕ) : Prop := (j : ℝ) < 64 * (Real.log x ^ b) ^ 2

/-- Lemma `dist-rough-sw`, restricted to the moduli in `J x b`. -/
def RoughSW (J : ℝ → ℝ → ℕ → Prop) : Prop :=
  ∀ (δ b x U w : ℝ) (A B : ℕ) (g : ℕ → ℝ), RoughSWHyp δ b x U w A B → IsSWWeight g →
    AuxBound (Finset.Ico A B) (roughSeq g w) U x b (J x b)

/-- **Lemma `dist-rough-sw`** (all moduli). -/
def RoughSWLemma : Prop := RoughSW (fun _ _ _ => True)

/-- The small-moduli half of Lemma `dist-rough-sw`. -/
def RoughSWSmallModuli : Prop := RoughSW SmallModulus

/-- **Premise** (analytic, class (A) but out of current reach: needs Perron/Mellin inversion
with a 24-fold smoothing kernel and Borel–Carathéodory for `log L(s,χ)`): the zero theorem
implies the small-moduli half (`sw-review.md`, eq. (1)–(2)). -/
def RoughSWSmallModuliPremise : Prop := DirichletZeroTheorem → RoughSWSmallModuli

/-! ### The large-moduli half: proved -/

theorem abs_sum_le_card (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |∑ n ∈ s, f n| ≤ s.card := by
  calc |∑ n ∈ s, f n| ≤ ∑ n ∈ s, |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hf n)
    _ = s.card := by simp

/-- The integer-count bound `4U/√j + 1` for any one-bounded sequence on `[A,B) ⊂ [U,2U]`. -/
theorem abs_apDisc_le_count {α : ℕ → ℝ} (hα : ∀ n, |α n| ≤ 1) {A B : ℕ} {U : ℝ}
    (hU1 : 1 ≤ U) (hA : U ≤ A) (hB : (B : ℝ) ≤ 2 * U + 1) {j h k : ℕ} (hj : 0 < j) :
    |apDisc (Finset.Ico A B) α j h k| ≤ 4 * U / Real.sqrt j + 1 := by
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 (by linarith)
  have hφpos : (0 : ℝ) < Nat.totient j := by exact_mod_cast Nat.totient_pos.2 hj
  -- class sum
  have h1 : |apSum (Finset.Ico A B) α j h k| ≤ U / j + 1 := by
    unfold apSum
    refine le_trans (abs_sum_le_card _ _ hα) (le_trans ?_ (card_filter_modEq_Ico_le_real (h := h) hU0 hj hA hB))
    exact_mod_cast Finset.card_le_card (fun n hn => by
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩)
  -- coprime sum
  have h2 : |copSum (Finset.Ico A B) α (k * j)| ≤ U + 1 := by
    unfold copSum
    refine le_trans (abs_sum_le_card _ _ hα) (le_trans ?_ (card_Ico_le_real hU0 hA hB))
    exact_mod_cast Finset.card_filter_le _ _
  -- `1/φ(j) ≤ √2/√j`
  have h3 : 1 / (Nat.totient j : ℝ) ≤ Real.sqrt 2 / Real.sqrt j := by
    rw [div_le_div_iff₀ hφpos hsj, one_mul]
    have := sqrt_le_sqrt_two_mul_totient j
    linarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsj_le : Real.sqrt j ≤ j := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h4 : U / j ≤ U / Real.sqrt j := div_le_div_of_nonneg_left hU0 hsj hsj_le
  have h5 : |copSum (Finset.Ico A B) α (k * j)| / (Nat.totient j : ℝ) ≤ 3 * U / Real.sqrt j := by
    calc |copSum (Finset.Ico A B) α (k * j)| / (Nat.totient j : ℝ)
        = |copSum (Finset.Ico A B) α (k * j)| * (1 / (Nat.totient j : ℝ)) := by ring
      _ ≤ (U + 1) * (Real.sqrt 2 / Real.sqrt j) :=
          mul_le_mul h2 h3 (by positivity) (by linarith)
      _ ≤ (2 * U) * ((3 / 2) / Real.sqrt j) := by
          apply mul_le_mul (by linarith) (div_le_div_of_nonneg_right hs2 hsj.le)
            (by positivity) (by linarith)
      _ = 3 * U / Real.sqrt j := by ring
  unfold apDisc
  calc |apSum (Finset.Ico A B) α j h k - copSum (Finset.Ico A B) α (k * j) / (Nat.totient j : ℝ)|
      ≤ |apSum (Finset.Ico A B) α j h k| + |copSum (Finset.Ico A B) α (k * j) / (Nat.totient j : ℝ)| :=
        abs_sub _ _
    _ = |apSum (Finset.Ico A B) α j h k| + |copSum (Finset.Ico A B) α (k * j)| / (Nat.totient j : ℝ) := by
        rw [abs_div, abs_of_pos hφpos]
    _ ≤ (U / Real.sqrt j + 1) + 3 * U / Real.sqrt j := by linarith
    _ = 4 * U / Real.sqrt j + 1 := by ring

/-- `e^t ≥ t^3/4` for `t ≥ 0` (via `e^{t/3} ≥ 1 + t/3 + t²/18 ≥ 4t/5`). -/
theorem cube_div_four_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 3 / 4 ≤ Real.exp t := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 3 by linarith)
  have h1 : 4 * t / 5 ≤ Real.exp (t / 3) := by nlinarith [sq_nonneg (t - 21 / 5)]
  have h2 : Real.exp t = Real.exp (t / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  have h3 : (4 * t / 5) ^ 3 ≤ Real.exp (t / 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  nlinarith

/-- From the `t`-threshold of Lemma `dist-rough-sw` and `U ≥ x^δ`: `U ≥ 2 (log x)^b`. -/
theorem two_logpow_le_of_threshold {δ b x U : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b) (hx : 1 < x)
    (hU : x ^ δ ≤ U) (ht8 : 8 ≤ Real.log (Real.log x))
    (ht2 : 4 * (37 * b + 19) / δ ≤ (Real.log (Real.log x)) ^ 2) :
    2 * Real.log x ^ b ≤ U := by
  set ℓ := Real.log x with hℓ
  set t := Real.log ℓ with ht
  have hℓpos : 0 < ℓ := Real.log_pos hx
  have hℓt : ℓ = Real.exp t := (Real.exp_log hℓpos).symm
  have ht0 : 0 ≤ t := by linarith
  -- `δ t² ≥ 4(b+1)`
  have hδt : 4 * (b + 1) ≤ δ * t ^ 2 := by
    rw [div_le_iff₀ hδ] at ht2
    nlinarith
  have hexp := cube_div_four_le_exp ht0
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  -- `log 2 + b t ≤ δ ℓ`
  have key : Real.log 2 + b * t ≤ δ * ℓ := by
    rw [hℓt]
    have : δ * (t ^ 3 / 4) ≤ δ * Real.exp t := mul_le_mul_of_nonneg_left hexp hδ.le
    have : t * (b + 1) ≤ δ * (t ^ 3 / 4) := by nlinarith
    nlinarith
  have hpow : 2 * ℓ ^ b = Real.exp (Real.log 2 + b * t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hℓpos, ← ht]
    ring_nf
  have hxδ : x ^ δ = Real.exp (δ * ℓ) := by
    rw [Real.rpow_def_of_pos (by linarith), hℓ]; ring_nf
  calc 2 * ℓ ^ b = Real.exp (Real.log 2 + b * t) := hpow
    _ ≤ Real.exp (δ * ℓ) := Real.exp_le_exp.2 key
    _ = x ^ δ := hxδ.symm
    _ ≤ U := hU

/-- **Large-moduli half of Lemma `dist-rough-sw`: proved.** For `j ≥ 64 (log x)^{2b}` the
bound holds for any one-bounded sequence on `[A,B) ⊂ [U,2U]` once `U ≥ 2(log x)^b`. -/
theorem auxBound_largeModuli_of_bounded {α : ℕ → ℝ} (hα : ∀ n, |α n| ≤ 1) {A B : ℕ}
    {U x b : ℝ} (hx : 1 < x) (hU1 : 1 ≤ U) (hA : U ≤ A) (hB : (B : ℝ) ≤ 2 * U + 1)
    (hU2 : 2 * Real.log x ^ b ≤ U) :
    AuxBound (Finset.Ico A B) α U x b (fun j => ¬ SmallModulus x b j) := by
  intro j h k hj hk _ hJ
  unfold SmallModulus at hJ
  push Not at hJ
  set P := Real.log x ^ b with hP
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hPpos : 0 < P := Real.rpow_pos_of_pos hlog b
  have hsj : 8 * P ≤ Real.sqrt j := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have hsjpos : 0 < Real.sqrt j := lt_of_lt_of_le (by positivity) hsj
  have hcount := abs_apDisc_le_count hα hU1 hA hB (h := h) (k := k) hj
  have h1 : 4 * U / Real.sqrt j ≤ U / (2 * P) := by
    rw [div_le_div_iff₀ hsjpos (by positivity)]
    nlinarith
  have h2 : 1 ≤ U / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : U / (2 * P) + U / (2 * P) = U * (Real.log x) ^ (-b) := by
    rw [Real.rpow_neg hlog.le, ← hP]
    field_simp
    ring
  have hτ := one_le_tau hk
  have hneg : 0 ≤ U * (Real.log x) ^ (-b) := by
    have : 0 ≤ (Real.log x) ^ (-b) := Real.rpow_nonneg hlog.le _
    positivity
  calc |apDisc (Finset.Ico A B) α j h k| ≤ 4 * U / Real.sqrt j + 1 := hcount
    _ ≤ U * (Real.log x) ^ (-b) := by linarith
    _ = U * (Real.log x) ^ (-b) * 1 := by ring
    _ ≤ U * (Real.log x) ^ (-b) * tau k := mul_le_mul_of_nonneg_left hτ hneg
    _ = U * tau k * (Real.log x) ^ (-b) := by ring

/-- `log x ≥ 1` (indeed `≥ e^8`) under the threshold `log log x ≥ 8`. -/
theorem one_le_log_of_threshold {x : ℝ} (hx : 1 < x) (ht8 : 8 ≤ Real.log (Real.log x)) :
    1 ≤ Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  by_contra h
  push Not at h
  have : Real.log (Real.log x) < 0 := Real.log_neg hlog h
  linarith

/-- **The large-moduli half of Lemma `dist-rough-sw` (proved, no premise).** -/
theorem roughSW_largeModuli : RoughSW (fun x b j => ¬ SmallModulus x b j) := by
  intro δ b x U w A B g H hg
  have hU2 := two_logpow_le_of_threshold H.hδ H.hb H.hx H.hU H.ht8 H.ht2
  have hl1 := one_le_log_of_threshold H.hx H.ht8
  have hP1 : 1 ≤ Real.log x ^ b := Real.one_le_rpow hl1 H.hb
  have hU1 : 1 ≤ U := by linarith
  refine auxBound_largeModuli_of_bounded (fun n => ?_) H.hx hU1 H.hA H.hB hU2
  unfold roughSeq
  split_ifs
  · exact hg.abs_le_one n
  · simp

/-- Combining the two halves. -/
theorem roughSW_of_smallModuli (h : RoughSWSmallModuli) : RoughSWLemma := by
  intro δ b x U w A B g H hg j hh k hj hk hc _
  by_cases hs : SmallModulus x b j
  · exact h δ b x U w A B g H hg j hh k hj hk hc hs
  · exact roughSW_largeModuli δ b x U w A B g H hg j hh k hj hk hc hs

/-- **Lemma `dist-rough-sw` from the zero theorem and the small-moduli premise.** -/
theorem roughSW_of_zeroTheorem (hP : RoughSWSmallModuliPremise) (hZ : DirichletZeroTheorem) :
    RoughSWLemma :=
  roughSW_of_smallModuli (hP hZ)

end GoldbachBelowTwo.Distribution
