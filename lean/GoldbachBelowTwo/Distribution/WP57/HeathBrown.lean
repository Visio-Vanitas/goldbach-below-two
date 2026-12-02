import Mathlib

/-!
# WP-5: the order-3 Heath–Brown identity

`distribution.tex` §3.1 ("The Heath–Brown identity with cut at `(2N)^{1/3}`") and
`transfer.tex`, proof of Lemma `transfer-pp` ("Use the order-three Heath–Brown identity with
`Z := (2N)^{1/3}`"):
`Λ = ∑_{j=1}^{3} (-1)^{j-1} C(3,j) μ_{≤Z}^{*j} * 1^{*(j-1)} * log` on `n ≤ Z^3`.
With `Z = (2N)^{1/3}` this covers every `n ≤ 2N` (`heathBrown3_of_le_two_mul`).
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace GoldbachBelowTwo.Distribution.WP57

/-- The truncated Möbius function `μ_{≤Z}` as a real arithmetic function. -/
noncomputable def muLe (Z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ Z then (μ n : ℝ) else 0, by simp⟩

@[simp] theorem muLe_apply (Z : ℝ) (n : ℕ) :
    muLe Z n = if (n : ℝ) ≤ Z then (μ n : ℝ) else 0 := rfl

/-- `f` is supported on `n > A`. -/
def SuppGt (f : ArithmeticFunction ℝ) (A : ℝ) : Prop := ∀ n : ℕ, f n ≠ 0 → A < n

theorem SuppGt.mul {f g : ArithmeticFunction ℝ} {A B : ℝ} (hf : SuppGt f A) (hg : SuppGt g B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : SuppGt (f * g) (A * B) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h1 : f x.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : g x.2 ≠ 0 := right_ne_zero_of_mul hne
  have hn' : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have a1 := hf _ h1
  have a2 := hg _ h2
  have : (n : ℝ) = (x.1 : ℝ) * x.2 := by exact_mod_cast hn'.symm
  rw [this]
  exact mul_lt_mul'' a1 a2 hA hB

theorem SuppGt.mul_left {f : ArithmeticFunction ℝ} {A : ℝ} (hf : SuppGt f A)
    (g : ArithmeticFunction ℝ) : SuppGt (g * f) A := by
  intro n hn
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h1 : g x.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : f x.2 ≠ 0 := right_ne_zero_of_mul hne
  have hmem := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1 : x.1 ≠ 0 := by rintro h; simp [h] at h1
  have hle : x.2 ≤ n := by
    rw [← hmem.1]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx1)
  exact lt_of_lt_of_le (hf _ h2) (by exact_mod_cast hle)

/-- `1 - ζ * μ_{≤Z} = ζ * μ_{>Z}` is supported on `n > Z`. -/
theorem suppGt_one_sub (Z : ℝ) :
    SuppGt (1 - (ζ : ArithmeticFunction ℝ) * muLe Z) Z := by
  have h : (1 : ArithmeticFunction ℝ) - (ζ : ArithmeticFunction ℝ) * muLe Z =
      (ζ : ArithmeticFunction ℝ) * ((μ : ArithmeticFunction ℝ) - muLe Z) := by
    rw [mul_sub, coe_zeta_mul_coe_moebius]
  rw [h]
  refine SuppGt.mul_left ?_ _
  intro n hn
  by_contra hle
  push Not at hle
  apply hn
  simp [muLe_apply, hle]

/-- **Order-3 Heath–Brown identity (proved).** For `Z ≥ 0` and `n ≤ Z^3`,
`Λ(n) = ∑_{j=1}^3 (-1)^{j-1} C(3,j) (μ_{≤Z}^{*j} * 1^{*(j-1)} * log)(n)`. -/
theorem heathBrown3 {Z : ℝ} (hZ : 0 ≤ Z) {n : ℕ} (hn : (n : ℝ) ≤ Z ^ 3) :
    vonMangoldt n = ∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (j - 1) * (Nat.choose 3 j : ℝ) *
      ((muLe Z) ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) * log) n := by
  set M := muLe Z
  set z : ArithmeticFunction ℝ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
  set X : ArithmeticFunction ℝ := 1 - z * M
  have hlog : (log : ArithmeticFunction ℝ) = vonMangoldt * z := vonMangoldt_mul_zeta.symm
  have hid : (vonMangoldt : ArithmeticFunction ℝ) =
      3 • (M * log) - 3 • (M ^ 2 * z * log) + M ^ 3 * z ^ 2 * log + X ^ 3 * vonMangoldt := by
    simp only [X, hlog]; ring
  have hsupp : SuppGt (X ^ 3 * vonMangoldt) (Z ^ 3) := by
    have h1 := suppGt_one_sub Z
    have h3 : SuppGt (X ^ 3) (Z ^ 3) := by
      rw [pow_succ, pow_two, pow_succ, pow_two]
      exact (h1.mul h1 hZ hZ).mul h1 (mul_nonneg hZ hZ) hZ
    have := h3.mul_left vonMangoldt
    rwa [mul_comm] at this
  have h0 : (X ^ 3 * vonMangoldt) n = 0 := by
    by_contra h; exact absurd (hsupp n h) (not_lt.mpr hn)
  have := congrArg (fun f : ArithmeticFunction ℝ => f n) hid
  simp only [add_apply, sub_apply, smul_apply, h0, add_zero] at this
  rw [this, Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  have c1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num [Nat.choose]
  have c2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose]
  have c3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num [Nat.choose]
  simp only [c1, c2, c3, Nat.sub_self, pow_zero, pow_one, mul_one, nsmul_eq_mul,
    show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl]
  ring

/-- With `Z = (2N)^{1/3}` the identity holds for every `n ≤ 2N`. -/
theorem heathBrown3_of_le_two_mul {N n : ℕ} (hn : n ≤ 2 * N) :
    vonMangoldt n = ∑ j ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (j - 1) * (Nat.choose 3 j : ℝ) *
      ((muLe ((2 * N : ℝ) ^ ((1 : ℝ) / 3))) ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) * log) n := by
  apply heathBrown3 (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  exact_mod_cast hn

/-- The coefficient sum of the order-3 identity: `∑_{j=1}^3 C(3,j) = 7`. -/
theorem heathBrown3_coeff_sum : ∑ j ∈ Finset.Icc 1 3, Nat.choose 3 j = 7 := by decide

end GoldbachBelowTwo.Distribution.WP57
