import GoldbachBelowTwo.Core.Defs

/-!
# Threshold arithmetic of §3.1–3.2 (proved)

1. **The power tower** (`threshold.tex`, proof of Thm `main`; `distribution.tex`, last
   paragraph; `transfer.tex`, end of proof of Lemma `transfer-pp`):
   for even `N ≥ E_7(14000)`, `log N > E_6(13999) > 10^50`, and for every chart parameter
   `P_k < E_2(13003)`, `E_4(P_k) < E_6(13003) < log N`. Shallow column: `N ≥ E_7(500)`,
   `P < E_2(483)`.
2. **The monomial-threshold lemma** (`distribution.tex`, end of proof of Prop. `dist-local`;
   `medium.md`, table before eq. (11)): each term
   `C exp{b₁t + b₃t³ + d eᵗ/t − a₁eᵗ − g eᵗ/t³ − j₂t²}` is at most `1/m₀` beyond the stated
   threshold, in all four cases (length saving, rough saving, smoothing saving, pure
   logarithmic saving).
-/

open Real

namespace GoldbachBelowTwo.Distribution

/-! ### The tower `E_j(t)` -/

theorem E_succ (j t : ℕ) : E (j + 1) t = 10 ^ E j t := rfl

theorem E_add (i j t : ℕ) : E (i + j) t = E i (E j t) := by
  induction i with
  | zero => simp [E]
  | succ i ih => rw [Nat.succ_add, E_succ, ih, E_succ]

theorem E_strictMono (j : ℕ) : StrictMono (E j) := by
  induction j with
  | zero => exact strictMono_id
  | succ j ih =>
    intro a b hab
    rw [E_succ, E_succ]
    exact Nat.pow_lt_pow_right (by norm_num) (ih hab)

theorem E_lt_E_succ (j t : ℕ) : E j t < E (j + 1) t := by
  rw [E_succ]; exact Nat.lt_pow_self (by norm_num)

theorem E_mono_index {j j' : ℕ} (h : j ≤ j') (t : ℕ) : E j t ≤ E j' t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (E_lt_E_succ _ t).le

theorem E_one (t : ℕ) : E 1 t = 10 ^ t := rfl

/-- The deep chart comparison: `P < E_2(13003) ⟹ E_4(P) < E_6(13003)`. -/
theorem E4_lt_E6_of_lt_E2 {P : ℕ} (hP : P < E 2 13003) : E 4 P < E 6 13003 := by
  have := E_strictMono 4 hP
  rwa [← E_add] at this

/-- The real form of `N ≥ E_{j+1}(t) ⟹ log N ≥ E_j(t)·log 10 > E_j(t)` (for `t ≥ 1`). -/
theorem E_lt_log {j t N : ℕ} (ht : 1 ≤ t) (hN : E (j + 1) t ≤ N) : (E j t : ℝ) < Real.log N := by
  have h10 : (1 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hpos : (0 : ℝ) < (E (j + 1) t : ℝ) := by
    have : 0 < E (j + 1) t := by rw [E_succ]; positivity
    exact_mod_cast this
  have hle : Real.log (E (j + 1) t : ℝ) ≤ Real.log N :=
    Real.log_le_log hpos (by exact_mod_cast hN)
  have hcast : ((E (j + 1) t : ℕ) : ℝ) = (10 : ℝ) ^ (E j t) := by
    rw [E_succ]; push_cast; rfl
  rw [hcast, Real.log_pow] at hle
  have hE1 : (1 : ℝ) ≤ E j t := by
    have : E 0 t ≤ E j t := E_mono_index (Nat.zero_le j) t
    have : 1 ≤ E j t := le_trans ht this
    exact_mod_cast this
  nlinarith

/-- **Deep column.** For `N ≥ E_7(14000)`: `log N > E_6(13999)`. -/
theorem log_gt_E6 {N : ℕ} (hN : E 7 14000 ≤ N) : (E 6 13999 : ℝ) < Real.log N := by
  have h1 := E_lt_log (j := 6) (t := 14000) (by norm_num) hN
  have h2 : (E 6 13999 : ℝ) < E 6 14000 := by exact_mod_cast E_strictMono 6 (by norm_num)
  linarith

/-- `E_6(13999) > 10^50`. -/
theorem E6_gt : (10 : ℝ) ^ 50 < E 6 13999 := by
  have h1 : E 1 13999 ≤ E 6 13999 := E_mono_index (by norm_num) _
  have h2 : 10 ^ 50 < E 1 13999 := by
    rw [E_one]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact_mod_cast lt_of_lt_of_le h2 h1

/-- **Deep threshold (`threshold.tex`, proof of Theorem `main`).** For even `N ≥ E_7(14000)`
and every chart parameter `P_k < E_2(13003)`: `E_4(P_k) < E_6(13003) < log N`. -/
theorem deep_threshold {N : ℕ} (hN : E 7 14000 ≤ N) {P : ℕ} (hP : P < E 2 13003) :
    (E 4 P : ℝ) < Real.log N := by
  have h1 : (E 4 P : ℝ) < E 6 13003 := by exact_mod_cast E4_lt_E6_of_lt_E2 hP
  have h2 : (E 6 13003 : ℝ) < E 6 13999 := by exact_mod_cast E_strictMono 6 (by norm_num)
  linarith [log_gt_E6 hN]

/-- **Shallow threshold** (six-update column of Lemma `transfer-pp`): `N ≥ E_7(500)` and
`P < E_2(483)` give `E_4(P) < log N`. -/
theorem shallow_threshold {N : ℕ} (hN : E 7 500 ≤ N) {P : ℕ} (hP : P < E 2 483) :
    (E 4 P : ℝ) < Real.log N := by
  have h0 : E 4 P < E 6 483 := by
    have := E_strictMono 4 hP; rwa [← E_add] at this
  have h1 : (E 4 P : ℝ) < E 6 483 := by exact_mod_cast h0
  have h2 : (E 6 483 : ℝ) < E 6 500 := by exact_mod_cast E_strictMono 6 (by norm_num)
  linarith [E_lt_log (j := 6) (t := 500) (by norm_num) hN]

/-- The deep threshold covers the shallow one: `E_7(500) ≤ E_7(14000)`. -/
theorem E7_500_le : E 7 500 ≤ E 7 14000 := (E_strictMono 7 (by norm_num)).le

/-! ### The monomial-threshold lemma (`medium.md` before (11)) -/

/-- The monomial `C exp{b₁t + b₃t³ + d eᵗ/t − a₁eᵗ − g eᵗ/t³ − j₂t²}`. -/
noncomputable def monomial (C b₁ b₃ d a₁ g j₂ t : ℝ) : ℝ :=
  C * Real.exp (b₁ * t + b₃ * t ^ 3 + d * Real.exp t / t - a₁ * Real.exp t
    - g * Real.exp t / t ^ 3 - j₂ * t ^ 2)

/-- `K := 1 + max(0,b₁) + b₃ + max(0, log(m₀C))`. -/
noncomputable def Kmono (m₀ C b₁ b₃ : ℝ) : ℝ := 1 + max 0 b₁ + b₃ + max 0 (Real.log (m₀ * C))

theorem monomial_le_iff {m₀ C X : ℝ} (hm : 0 < m₀) (hC : 0 < C) :
    C * Real.exp X ≤ 1 / m₀ ↔ Real.log (m₀ * C) + X ≤ 0 := by
  have hmC : 0 < m₀ * C := mul_pos hm hC
  rw [le_div_iff₀ hm]
  have : C * Real.exp X * m₀ = Real.exp (Real.log (m₀ * C) + X) := by
    rw [Real.exp_add, Real.exp_log hmC]; ring
  rw [this, Real.exp_le_one_iff]

/-- `log(m₀C) + b₁t + b₃t³ ≤ K t³` for `t ≥ 1`. -/
theorem log_add_le_K {m₀ C b₁ b₃ t : ℝ} (hb₃ : 0 ≤ b₃) (ht : 1 ≤ t) :
    Real.log (m₀ * C) + b₁ * t + b₃ * t ^ 3 ≤ Kmono m₀ C b₁ b₃ * t ^ 3 := by
  unfold Kmono
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have ht3e : t ^ 3 = t * t ^ 2 := by ring
  have ht3 : t ≤ t ^ 3 := by nlinarith
  have ht31 : 1 ≤ t ^ 3 := by nlinarith
  have e1 : Real.log (m₀ * C) ≤ max 0 (Real.log (m₀ * C)) * t ^ 3 := by
    have := le_max_right 0 (Real.log (m₀ * C))
    have := le_max_left 0 (Real.log (m₀ * C))
    nlinarith
  have e2 : b₁ * t ≤ max 0 b₁ * t ^ 3 := by
    have := le_max_right 0 b₁
    have := le_max_left 0 b₁
    nlinarith
  nlinarith

theorem exp_ge_pow_div_fact {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : t ^ n / n.factorial ≤ Real.exp t :=
  Real.pow_div_factorial_le_exp t ht n

/-- Case 1 (a length, spectral or equal-product saving `a₁ > 0`):
`t ≥ max(2d/a₁, 48K/a₁)` gives the term `≤ 1/m₀`. -/
theorem monomial_le_case_length {m₀ C b₁ b₃ d a₁ g j₂ t : ℝ} (hm : 0 < m₀) (hC : 0 < C)
    (hb₃ : 0 ≤ b₃) (hd : 0 ≤ d) (ha : 0 < a₁) (hg : 0 ≤ g) (hj : 0 ≤ j₂) (ht : 1 ≤ t)
    (ht1 : 2 * d / a₁ ≤ t) (ht2 : 48 * Kmono m₀ C b₁ b₃ / a₁ ≤ t) :
    monomial C b₁ b₃ d a₁ g j₂ t ≤ 1 / m₀ := by
  unfold monomial
  rw [monomial_le_iff hm hC]
  set K := Kmono m₀ C b₁ b₃
  have hK := log_add_le_K (m₀ := m₀) (C := C) (b₁ := b₁) hb₃ ht
  have et := Real.exp_pos t
  have ht0 : 0 < t := by linarith
  have h4 : t ^ 4 / 24 ≤ Real.exp t := by
    have := exp_ge_pow_div_fact ht0.le 4; norm_num [Nat.factorial] at this; linarith
  have hdt : d * Real.exp t / t ≤ a₁ * Real.exp t / 2 := by
    rw [div_le_iff₀ ht0]
    rw [div_le_iff₀ ha] at ht1
    nlinarith
  have hKt : 48 * K ≤ a₁ * t := by rw [div_le_iff₀ ha] at ht2; linarith
  have hg' : 0 ≤ g * Real.exp t / t ^ 3 := by positivity
  have hj' : 0 ≤ j₂ * t ^ 2 := by positivity
  have hmain : K * t ^ 3 ≤ a₁ * Real.exp t / 2 := by
    have : K * t ^ 3 ≤ a₁ * t ^ 4 / 48 := by
      have h3 : 0 ≤ t ^ 3 := by positivity
      nlinarith
    nlinarith
  linarith

/-- Case 2 (a pure rough saving `g > 0`, `d = 0`): `t ≥ 5040K/g`. -/
theorem monomial_le_case_rough {m₀ C b₁ b₃ a₁ g j₂ t : ℝ} (hm : 0 < m₀) (hC : 0 < C)
    (hb₃ : 0 ≤ b₃) (ha : 0 ≤ a₁) (hg : 0 < g) (hj : 0 ≤ j₂) (ht : 1 ≤ t)
    (ht2 : 5040 * Kmono m₀ C b₁ b₃ / g ≤ t) :
    monomial C b₁ b₃ 0 a₁ g j₂ t ≤ 1 / m₀ := by
  unfold monomial
  rw [monomial_le_iff hm hC]
  set K := Kmono m₀ C b₁ b₃
  have hK := log_add_le_K (m₀ := m₀) (C := C) (b₁ := b₁) hb₃ ht
  have ht0 : 0 < t := by linarith
  have h7 : t ^ 7 / 5040 ≤ Real.exp t := by
    have := exp_ge_pow_div_fact ht0.le 7; norm_num [Nat.factorial] at this; linarith
  have hKt : 5040 * K ≤ g * t := by rw [div_le_iff₀ hg] at ht2; linarith
  have ht3 : 0 < t ^ 3 := by positivity
  have hrough : g * t ^ 4 / 5040 ≤ g * Real.exp t / t ^ 3 := by
    rw [div_le_div_iff₀ (by norm_num) ht3]
    have : t ^ 7 ≤ 5040 * Real.exp t := by linarith
    nlinarith
  have hmain : K * t ^ 3 ≤ g * t ^ 4 / 5040 := by nlinarith
  have ha' : 0 ≤ a₁ * Real.exp t := by positivity
  have hj' : 0 ≤ j₂ * t ^ 2 := by positivity
  simp only [zero_mul, zero_div, add_zero]
  linarith

/-- Case 3 (a smoothing saving `j₂ > 0`, `b₃ = d = 0`): `t ≥ K/j₂`. -/
theorem monomial_le_case_smooth {m₀ C b₁ a₁ g j₂ t : ℝ} (hm : 0 < m₀) (hC : 0 < C)
    (ha : 0 ≤ a₁) (hg : 0 ≤ g) (hj : 0 < j₂) (ht : 1 ≤ t)
    (ht2 : Kmono m₀ C b₁ 0 / j₂ ≤ t) :
    monomial C b₁ 0 0 a₁ g j₂ t ≤ 1 / m₀ := by
  unfold monomial
  rw [monomial_le_iff hm hC]
  set K := Kmono m₀ C b₁ 0 with hKdef
  have ht0 : 0 < t := by linarith
  have hKt : K ≤ j₂ * t := by rw [div_le_iff₀ hj] at ht2; linarith
  have hlin : Real.log (m₀ * C) + b₁ * t ≤ K * t := by
    rw [hKdef]; unfold Kmono
    have := le_max_right 0 (Real.log (m₀ * C))
    have := le_max_left 0 (Real.log (m₀ * C))
    have := le_max_right 0 b₁
    have := le_max_left 0 b₁
    nlinarith
  have ha' : 0 ≤ a₁ * Real.exp t := by positivity
  have hg' : 0 ≤ g * Real.exp t / t ^ 3 := by positivity
  simp only [zero_mul, zero_div, add_zero]
  nlinarith

/-- Case 4 (a pure logarithmic saving `b₁ < 0`, `b₃ = d = 0`):
`t ≥ max(0, log(m₀C))/(−b₁)`. -/
theorem monomial_le_case_log {m₀ C b₁ a₁ g j₂ t : ℝ} (hm : 0 < m₀) (hC : 0 < C)
    (hb : b₁ < 0) (ha : 0 ≤ a₁) (hg : 0 ≤ g) (hj : 0 ≤ j₂) (ht : 0 < t)
    (ht2 : max 0 (Real.log (m₀ * C)) / (-b₁) ≤ t) :
    monomial C b₁ 0 0 a₁ g j₂ t ≤ 1 / m₀ := by
  unfold monomial
  rw [monomial_le_iff hm hC]
  have hnb : 0 < -b₁ := by linarith
  have h1 : max 0 (Real.log (m₀ * C)) ≤ -b₁ * t := by
    rw [div_le_iff₀ hnb] at ht2; linarith
  have := le_max_right 0 (Real.log (m₀ * C))
  have ha' : 0 ≤ a₁ * Real.exp t := by positivity
  have hg' : 0 ≤ g * Real.exp t / t ^ 3 := by positivity
  have hj' : 0 ≤ j₂ * t ^ 2 := by positivity
  simp only [zero_mul, zero_div, add_zero]
  nlinarith

/-- Summing: if each of `m₀` terms is `≤ 1/m₀`, the total is `≤ 1`. -/
theorem sum_le_one_of_each {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, f i ≤ 1 / s.card) :
    ∑ i ∈ s, f i ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, (1 / (s.card : ℝ)) := Finset.sum_le_sum h
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

end GoldbachBelowTwo.Distribution
