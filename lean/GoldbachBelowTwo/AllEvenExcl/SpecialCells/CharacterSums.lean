import GoldbachBelowTwo.AllEvenExcl.SpecialCells.OneDimDenom
import GoldbachBelowTwo.Sieve.SelbergDiagonalization.QuadraticForm
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Literature premises, character-sum bounds, and Selberg rectangle bound (paper §4.1)

Contains:
1. `SpecialCellLitPremises`: the three cited literature bounds (Rosser–Schoenfeld (3.6),
   Lee Cor. 4.4 / Table 5 under GRH, Schoenfeld 1976 Cor. 1 under RH).
2. Discrete Abel summation for monotone / antitone weights.
3. Nonprincipal prime character-sum bounds `‖∑ χ(r)‖ ≤ 7 L √Y` and `‖∑ q χ(q)‖ ≤ 7 L U √U`.
4. Principal prime mass upper bounds via Schoenfeld's `π(x) - li(x)`.
5. Character orthogonality + Selberg `Λ²` upper bound on a single rectangle `[R, Y) × [R, U]`.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

/-! ### Cited literature premises -/

/-- Cited literature bounds for the two special cells `[228, 230]` and `[315, 320]`
(`paper/global-details.tex` §4.1, lines 233–272). -/
structure SpecialCellLitPremises : Prop where
  /-- Rosser–Schoenfeld (1962), (3.6): `π(x) ≤ 1.25506 x / log x` for `x > 1`. -/
  rs36 : ∀ x : ℝ, 1 < x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 125506 / 100000 * x / Real.log x
  /-- Lee (Corollary 4.4 / Table 5, under GRH, row `log x₀ = 100`):
  for every modulus `q ≥ 1` with `q ≤ e^{100}`, every nonprincipal Dirichlet character
  `χ` mod `q`, and every real `x ≥ e^{100}`,
  `‖∑_{p ≤ x prime} χ(p) log p‖ ≤ (log x)^2 √x`. -/
  lee_theta_char : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    (q : ℝ) ≤ Real.exp 100 → ∀ x : ℝ, Real.exp 100 ≤ x →
    ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p * (Real.log p : ℂ)‖ ≤ (Real.log x) ^ 2 * Real.sqrt x
  /-- Schoenfeld (1976, Cor. 1, under RH): there exists a constant `c₀` (the Cauchy principal
  value `li(2)`) such that for every `x ≥ 2657`,
  `|π(x) - (c₀ + ∫_2^x dt / log t)| ≤ √x log x / (8 π)`. -/
  schoenfeld_pi_li : ∃ c₀ : ℝ, ∀ x : ℝ, 2657 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (c₀ + ∫ t in (2 : ℝ)..x, 1 / Real.log t)| ≤
      Real.sqrt x * Real.log x / (8 * Real.pi)

/-! ### Discrete Abel summation -/

/-- Exact discrete Abel summation on `Ioc n₀ n₁` over `ℂ`. -/
theorem abel_sum_Ioc_complex (n₀ : ℕ) : ∀ n₁ : ℕ, n₀ < n₁ →
    ∀ (S : ℕ → ℂ) (w : ℕ → ℝ),
    ∑ n ∈ Ioc n₀ n₁, (w n : ℂ) * (S n - S (n - 1)) =
      (w n₁ : ℂ) * S n₁ - (w (n₀ + 1) : ℂ) * S n₀ -
        ∑ n ∈ Ico (n₀ + 1) n₁, (((w (n + 1) - w n : ℝ) : ℂ) * S n) := by
  intro n₁ hlt S w
  induction n₁ with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hk
    · have hIoc : Ioc n₀ (n₀ + 1) = {n₀ + 1} := by
        ext x; simp only [mem_Ioc, mem_singleton]; omega
      have hIco : Ico (n₀ + 1) (n₀ + 1) = ∅ := Ico_self _
      rw [hIoc, hIco, sum_singleton, sum_empty, Nat.add_sub_cancel]
      ring
    · have hIoc : Ioc n₀ (k + 1) = insert (k + 1) (Ioc n₀ k) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnotIoc : k + 1 ∉ Ioc n₀ k := by simp
      have hIco : Ico (n₀ + 1) (k + 1) = insert k (Ico (n₀ + 1) k) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      have hnotIco : k ∉ Ico (n₀ + 1) k := by simp
      rw [hIoc, sum_insert hnotIoc, ih hk, hIco, sum_insert hnotIco, Nat.add_sub_cancel]
      push_cast
      ring

/-- Telescoping sum helper `∑ n ∈ Ico a b, (w (n + 1) - w n) = w b - w a` for `a ≤ b`. -/
lemma sum_Ico_sub_succ (w : ℕ → ℝ) : ∀ a b : ℕ, a ≤ b →
    ∑ n ∈ Ico a b, (w (n + 1) - w n) = w b - w a := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hIco : Ico a (k + 1) = insert k (Ico a k) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, sum_insert (by simp), ih (by omega)]
      ring

/-- Norm bound from discrete Abel summation for antitone nonnegative `w`. -/
theorem norm_abel_sum_antitone {n₀ n₁ : ℕ} {S : ℕ → ℂ} {w : ℕ → ℝ} {M : ℝ}
    (hS : ∀ n ∈ Icc n₀ n₁, ‖S n‖ ≤ M)
    (hw0 : ∀ n ∈ Ioc n₀ n₁, 0 ≤ w n)
    (hwanti : ∀ n ∈ Ico (n₀ + 1) n₁, w (n + 1) ≤ w n) :
    ‖∑ n ∈ Ioc n₀ n₁, (w n : ℂ) * (S n - S (n - 1))‖ ≤
      if n₀ < n₁ then 2 * w (n₀ + 1) * M else 0 := by
  by_cases hlt : n₀ < n₁
  · simp only [hlt, ↓reduceIte]
    rw [abel_sum_Ioc_complex n₀ n₁ hlt S w]
    have h1 : ‖(w n₁ : ℂ) * S n₁‖ ≤ w n₁ * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n₁ (mem_Ioc.mpr ⟨hlt, le_rfl⟩))]
      exact mul_le_mul_of_nonneg_left (hS n₁ (mem_Icc.mpr ⟨hlt.le, le_rfl⟩))
        (hw0 n₁ (mem_Ioc.mpr ⟨hlt, le_rfl⟩))
    have h2 : ‖(w (n₀ + 1) : ℂ) * S n₀‖ ≤ w (n₀ + 1) * M := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw0 (n₀ + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self _, hlt⟩))]
      exact mul_le_mul_of_nonneg_left (hS n₀ (mem_Icc.mpr ⟨le_rfl, hlt.le⟩))
        (hw0 (n₀ + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self _, hlt⟩))
    have h3 : ‖∑ n ∈ Ico (n₀ + 1) n₁, (((w (n + 1) - w n : ℝ) : ℂ) * S n)‖ ≤
        (w (n₀ + 1) - w n₁) * M := by
      calc ‖∑ n ∈ Ico (n₀ + 1) n₁, (((w (n + 1) - w n : ℝ) : ℂ) * S n)‖
          ≤ ∑ n ∈ Ico (n₀ + 1) n₁, ‖(((w (n + 1) - w n : ℝ) : ℂ) * S n)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Ico (n₀ + 1) n₁, (w n - w (n + 1)) * M := by
            refine sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.mpr (hwanti n hn)), neg_sub]
            exact mul_le_mul_of_nonneg_left (hS n (by
              have := mem_Ico.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩))
              (sub_nonneg.mpr (hwanti n hn))
        _ = (∑ n ∈ Ico (n₀ + 1) n₁, (w n - w (n + 1))) * M := by rw [sum_mul]
        _ = (w (n₀ + 1) - w n₁) * M := by
            congr 1
            have htel := sum_Ico_sub_succ w (n₀ + 1) n₁ hlt
            have hneg : ∑ n ∈ Ico (n₀ + 1) n₁, (w n - w (n + 1)) =
                -(∑ n ∈ Ico (n₀ + 1) n₁, (w (n + 1) - w n)) := by
              rw [← sum_neg_distrib]
              exact sum_congr rfl fun _ _ => by ring
            linarith
    have htri1 := norm_sub_le ((w n₁ : ℂ) * S n₁ - (w (n₀ + 1) : ℂ) * S n₀)
      (∑ n ∈ Ico (n₀ + 1) n₁, (((w (n + 1) - w n : ℝ) : ℂ) * S n))
    have htri2 := norm_sub_le ((w n₁ : ℂ) * S n₁) ((w (n₀ + 1) : ℂ) * S n₀)
    linarith
  · simp only [hlt, ↓reduceIte]
    have hemp : Ioc n₀ n₁ = ∅ := by
      ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty, norm_zero]

/-- Norm bound from discrete Abel summation for monotone nonnegative `w`. -/
theorem norm_abel_sum_monotone {n₀ n₁ : ℕ} {S : ℕ → ℂ} {w : ℕ → ℝ} {M : ℝ}
    (hS : ∀ n ∈ Icc n₀ n₁, ‖S n‖ ≤ M)
    (hw0 : ∀ n ∈ Ioc n₀ n₁, 0 ≤ w n)
    (hwmono : ∀ n ∈ Ico (n₀ + 1) n₁, w n ≤ w (n + 1)) :
    ‖∑ n ∈ Ioc n₀ n₁, (w n : ℂ) * (S n - S (n - 1))‖ ≤
      if n₀ < n₁ then 2 * w n₁ * M else 0 := by
  by_cases hlt : n₀ < n₁
  · simp only [hlt, ↓reduceIte]
    rw [abel_sum_Ioc_complex n₀ n₁ hlt S w]
    have h1 : ‖(w n₁ : ℂ) * S n₁‖ ≤ w n₁ * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n₁ (mem_Ioc.mpr ⟨hlt, le_rfl⟩))]
      exact mul_le_mul_of_nonneg_left (hS n₁ (mem_Icc.mpr ⟨hlt.le, le_rfl⟩))
        (hw0 n₁ (mem_Ioc.mpr ⟨hlt, le_rfl⟩))
    have h2 : ‖(w (n₀ + 1) : ℂ) * S n₀‖ ≤ w (n₀ + 1) * M := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw0 (n₀ + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self _, hlt⟩))]
      exact mul_le_mul_of_nonneg_left (hS n₀ (mem_Icc.mpr ⟨le_rfl, hlt.le⟩))
        (hw0 (n₀ + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self _, hlt⟩))
    have h3 : ‖∑ n ∈ Ico (n₀ + 1) n₁, (((w (n + 1) - w n : ℝ) : ℂ) * S n)‖ ≤
        (w n₁ - w (n₀ + 1)) * M := by
      calc ‖∑ n ∈ Ico (n₀ + 1) n₁, (((w (n + 1) - w n : ℝ) : ℂ) * S n)‖
          ≤ ∑ n ∈ Ico (n₀ + 1) n₁, ‖(((w (n + 1) - w n : ℝ) : ℂ) * S n)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Ico (n₀ + 1) n₁, (w (n + 1) - w n) * M := by
            refine sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hwmono n hn))]
            exact mul_le_mul_of_nonneg_left (hS n (by
              have := mem_Ico.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩))
              (sub_nonneg.mpr (hwmono n hn))
        _ = (∑ n ∈ Ico (n₀ + 1) n₁, (w (n + 1) - w n)) * M := by rw [sum_mul]
        _ = (w n₁ - w (n₀ + 1)) * M := by rw [sum_Ico_sub_succ w (n₀ + 1) n₁ hlt]
    have htri1 := norm_sub_le ((w n₁ : ℂ) * S n₁ - (w (n₀ + 1) : ℂ) * S n₀)
      (∑ n ∈ Ico (n₀ + 1) n₁, (((w (n + 1) - w n : ℝ) : ℂ) * S n))
    have htri2 := norm_sub_le ((w n₁ : ℂ) * S n₁) ((w (n₀ + 1) : ℂ) * S n₀)
    linarith
  · simp only [hlt, ↓reduceIte]
    have hemp : Ioc n₀ n₁ = ∅ := by
      ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty, norm_zero]

/-! ### Nonprincipal prime character-sum bounds (Lee Cor. 4.4 / Table 5) -/

/-- Primes in `(n₀, n₁]`. -/
def primesIn (n₀ n₁ : ℕ) : Finset ℕ := (Ioc n₀ n₁).filter Nat.Prime

/-- Partial sum `ϑ(n, χ) = ∑_{p ≤ n prime} χ(p) log p`. -/
noncomputable def thetaChar {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ) : ℂ :=
  ∑ p ∈ Nat.primesLE n, χ p * (Real.log p : ℂ)

lemma thetaChar_diff {m : ℕ} (χ : DirichletCharacter ℂ m) {n : ℕ} (hn : 1 ≤ n) :
    thetaChar χ n - thetaChar χ (n - 1) =
      if n.Prime then χ n * (Real.log n : ℂ) else 0 := by
  unfold thetaChar
  have hset : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    split_ifs with hp
    · ext x; simp only [Nat.mem_primesLE, mem_insert]; constructor
      · rintro ⟨hx, hxp⟩
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hxp⟩
      · rintro (rfl | ⟨hx, hxp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hxp⟩
    · ext x; simp only [Nat.mem_primesLE]; constructor
      · rintro ⟨hx, hxp⟩
        have hne : x ≠ n := fun h => hp (h ▸ hxp)
        exact ⟨by omega, hxp⟩
      · rintro ⟨hx, hxp⟩; exact ⟨by omega, hxp⟩
  rw [hset]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      simp only [Nat.mem_primesLE]; omega
    rw [sum_insert hnot, add_sub_cancel_right]
  · rw [sub_self]

/-- `t ↦ t / log t` is nondecreasing for `t ≥ e`. -/
lemma div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx1 : 1 < x := lt_of_lt_of_le he hx
  have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
  have hlx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hly : 1 ≤ Real.log y := le_trans hlx (Real.log_le_log (by linarith) hxy)
  -- Equivalently, `x * log y ≤ y * log x`, i.e. `(log y - log x) / (y - x) ≤ log x / x`?
  -- Wait: `x / log x ≤ y / log y ↔ x * log y ≤ y * log x ↔ log(y/x) ≤ (y/x - 1) * log x`!
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at hlog
  have h1 : Real.log y - Real.log x ≤ (y / x - 1) * Real.log x := by
    have h0 : 0 ≤ y / x - 1 := sub_nonneg.mpr ((one_le_div (by linarith)).mpr hxy)
    nlinarith only [hlog, hlx, h0]
  have h2 : x * (Real.log y - Real.log x) ≤ x * ((y / x - 1) * Real.log x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : x * ((y / x - 1) * Real.log x) = (y - x) * Real.log x := by
    have hx0 : x ≠ 0 := by linarith
    field_simp [hx0]
  linarith

/-- Unweighted prime character sum bound on `(n₀, n₁]` from Lee's Corollary 4.4. -/
theorem norm_sum_char_primesIn_le (P : SpecialCellLitPremises)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1)
    (hm : (m : ℝ) ≤ Real.exp 100)
    {n₀ n₁ : ℕ} {B L : ℝ} (hL : 0 < L)
    (hn0 : Real.exp 100 ≤ n₀) (hlog0 : 47 / 100 * L ≤ Real.log ((n₀ + 1 : ℕ) : ℝ))
    (hn1B : (n₁ : ℝ) ≤ B) (hBN : Real.log B ≤ L) :
    ‖∑ r ∈ primesIn n₀ n₁, χ r‖ ≤ 7 * L * Real.sqrt B := by
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg _) hn1B
  have hsum_eq : ∑ r ∈ primesIn n₀ n₁, χ r =
      ∑ n ∈ Ioc n₀ n₁, ((1 / Real.log n : ℝ) : ℂ) * (thetaChar χ n - thetaChar χ (n - 1)) := by
    unfold primesIn
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hn_ge : 1 ≤ n := by
      have hmem := mem_Ioc.mp hn
      omega
    rw [thetaChar_diff χ hn_ge]
    split_ifs with hp
    · have hlog_ne : Real.log n ≠ 0 := by
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
        exact (Real.log_pos (by linarith)).ne'
      calc χ n = χ n * ((1 / Real.log n * Real.log n : ℝ) : ℂ) := by
              rw [one_div_mul_cancel hlog_ne, Complex.ofReal_one, mul_one]
        _ = ((1 / Real.log n : ℝ) : ℂ) * (χ n * (Real.log n : ℂ)) := by
              rw [Complex.ofReal_mul]; ring
    · simp
  rw [hsum_eq]
  have hS : ∀ n ∈ Icc n₀ n₁, ‖thetaChar χ n‖ ≤ L ^ 2 * Real.sqrt B := by
    intro n hn
    have hmem := mem_Icc.mp hn
    have hn_ge : Real.exp 100 ≤ (n : ℝ) := le_trans hn0 (by exact_mod_cast hmem.1)
    have hn_le : (n : ℝ) ≤ B := le_trans (by exact_mod_cast hmem.2) hn1B
    have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
    have hlee := P.lee_theta_char m χ hχ hm (n : ℝ) hn_ge
    rw [hfl] at hlee
    have hlog_pos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      have := Real.add_one_le_exp (100 : ℝ); linarith)
    have hlog_le : Real.log (n : ℝ) ≤ L :=
      le_trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 100) hn_ge) hn_le) hBN
    have hsq_le : Real.log (n : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
    have hrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt B := Real.sqrt_le_sqrt hn_le
    exact hlee.trans (mul_le_mul hsq_le hrt_le (Real.sqrt_nonneg _) (by positivity))
  have habel := norm_abel_sum_antitone (n₀ := n₀) (n₁ := n₁) (S := thetaChar χ)
    (w := fun n => 1 / Real.log n) (M := L ^ 2 * Real.sqrt B) hS
    (fun n hn => by
      have hn_ge : Real.exp 100 ≤ (n : ℝ) := le_trans hn0 (by exact_mod_cast (mem_Ioc.mp hn).1.le)
      have h1 : 1 < (n : ℝ) := lt_of_lt_of_le (by have := Real.add_one_le_exp (100 : ℝ); linarith) hn_ge
      exact div_nonneg zero_le_one (Real.log_pos h1).le)
    (fun n hn => by
      have hmem := mem_Ico.mp hn
      have hn_ge : Real.exp 100 ≤ (n : ℝ) := le_trans hn0 (by exact_mod_cast (by omega : n₀ ≤ n))
      have h1 : 1 < (n : ℝ) := lt_of_lt_of_le (by have := Real.add_one_le_exp (100 : ℝ); linarith) hn_ge
      apply one_div_le_one_div_of_le (Real.log_pos h1)
      apply Real.log_le_log (by linarith)
      exact_mod_cast Nat.le_succ n)
  refine habel.trans ?_
  split_ifs with hlt
  · have hlog_pos : 0 < Real.log ((n₀ + 1 : ℕ) : ℝ) := by linarith
    have hdiv : 2 * (1 / Real.log ((n₀ + 1 : ℕ) : ℝ)) ≤ 7 / L := by
      rw [mul_one_div, div_le_div_iff₀ hlog_pos hL]
      linarith
    calc 2 * (1 / Real.log ((n₀ + 1 : ℕ) : ℝ)) * (L ^ 2 * Real.sqrt B)
        ≤ (7 / L) * (L ^ 2 * Real.sqrt B) := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 7 * L * Real.sqrt B := by field_simp [hL.ne']
  · positivity

/-- Weighted prime character sum bound `‖∑ q χ(q)‖ ≤ 7 L U √U` from Lee's Corollary 4.4. -/
theorem norm_sum_char_weighted_primesIn_le (P : SpecialCellLitPremises)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1)
    (hm : (m : ℝ) ≤ Real.exp 100)
    {n₀ n₁ : ℕ} {U L : ℝ} (hL : 0 < L) (hU : 0 < U)
    (hn0 : Real.exp 100 ≤ n₀) (hlog0 : 47 / 100 * L ≤ Real.log ((n₀ + 1 : ℕ) : ℝ))
    (hn1U : (n₁ : ℝ) ≤ U) (hUN : Real.log U ≤ L) :
    ‖∑ q ∈ primesIn n₀ n₁, (q : ℂ) * χ q‖ ≤ 7 * L * U * Real.sqrt U := by
  have hsum_eq : ∑ q ∈ primesIn n₀ n₁, (q : ℂ) * χ q =
      (U : ℂ) * ∑ n ∈ Ioc n₀ n₁,
        (((n : ℝ) / (U * Real.log n) : ℝ) : ℂ) * (thetaChar χ n - thetaChar χ (n - 1)) := by
    unfold primesIn
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn_ge : 1 ≤ n := by have := mem_Ioc.mp hn; omega
    rw [thetaChar_diff χ hn_ge]
    split_ifs with hp
    · have hlog_ne : Real.log n ≠ 0 := by
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
        exact (Real.log_pos (by linarith)).ne'
      have hreal : U * ((n : ℝ) / (U * Real.log n) * Real.log n) = (n : ℝ) := by
        field_simp [hlog_ne, hU.ne']
      calc (n : ℂ) * χ n = ((n : ℝ) : ℂ) * χ n := by simp
        _ = ((U * ((n : ℝ) / (U * Real.log n) * Real.log n) : ℝ) : ℂ) * χ n := by rw [hreal]
        _ = (U : ℂ) * ((((n : ℝ) / (U * Real.log n) : ℝ) : ℂ) * (χ n * (Real.log n : ℂ))) := by
              rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
    · simp
  rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hU.le]
  have hS : ∀ n ∈ Icc n₀ n₁, ‖thetaChar χ n‖ ≤ L ^ 2 * Real.sqrt U := by
    intro n hn
    have hmem := mem_Icc.mp hn
    have hn_ge : Real.exp 100 ≤ (n : ℝ) := le_trans hn0 (by exact_mod_cast hmem.1)
    have hn_le : (n : ℝ) ≤ U := le_trans (by exact_mod_cast hmem.2) hn1U
    have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
    have hlee := P.lee_theta_char m χ hχ hm (n : ℝ) hn_ge
    rw [hfl] at hlee
    have hlog_pos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      have := Real.add_one_le_exp (100 : ℝ); linarith)
    have hlog_le : Real.log (n : ℝ) ≤ L :=
      le_trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 100) hn_ge) hn_le) hUN
    have hsq_le : Real.log (n : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
    have hrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt hn_le
    exact hlee.trans (mul_le_mul hsq_le hrt_le (Real.sqrt_nonneg _) (by positivity))
  have habel := norm_abel_sum_monotone (n₀ := n₀) (n₁ := n₁) (S := thetaChar χ)
    (w := fun n => (n : ℝ) / (U * Real.log n)) (M := L ^ 2 * Real.sqrt U) hS
    (fun n hn => by
      have hn_ge : Real.exp 100 ≤ (n : ℝ) := le_trans hn0 (by exact_mod_cast (mem_Ioc.mp hn).1.le)
      have h1 : 1 < (n : ℝ) := lt_of_lt_of_le (by have := Real.add_one_le_exp (100 : ℝ); linarith) hn_ge
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos h1
      positivity)
    (fun n hn => by
      have hmem := mem_Ico.mp hn
      have hn_ge : Real.exp 100 ≤ (n : ℝ) := le_trans hn0 (by exact_mod_cast (by omega : n₀ ≤ n))
      have he1 : Real.exp 1 ≤ (n : ℝ) := le_trans (Real.exp_le_exp.mpr (by norm_num)) hn_ge
      have hsucc : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hmono := div_log_mono he1 hsucc
      calc (n : ℝ) / (U * Real.log n) = ((n : ℝ) / Real.log n) / U := by ring
        _ ≤ (((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) / U :=
            div_le_div_of_nonneg_right hmono hU.le
        _ = ((n + 1 : ℕ) : ℝ) / (U * Real.log ((n + 1 : ℕ) : ℝ)) := by ring)
  have hinner : ‖∑ n ∈ Ioc n₀ n₁, (((n : ℝ) / (U * Real.log n) : ℝ) : ℂ) *
      (thetaChar χ n - thetaChar χ (n - 1))‖ ≤ 7 * L * Real.sqrt U := by
    refine habel.trans ?_
    split_ifs with hlt
    · have hlog1 : 47 / 100 * L ≤ Real.log (n₁ : ℝ) :=
        hlog0.trans (Real.log_le_log (by positivity) (by exact_mod_cast hlt))
      have hlog_pos : 0 < Real.log (n₁ : ℝ) := by linarith
      have hw1 : (n₁ : ℝ) / (U * Real.log n₁) ≤ 1 / Real.log n₁ := by
        rw [div_le_div_iff₀ (mul_pos hU hlog_pos) hlog_pos]
        nlinarith
      have hdiv : 2 * ((n₁ : ℝ) / (U * Real.log n₁)) ≤ 7 / L := by
        calc 2 * ((n₁ : ℝ) / (U * Real.log n₁))
            ≤ 2 * (1 / Real.log n₁) := by linarith
          _ ≤ 7 / L := by rw [mul_one_div, div_le_div_iff₀ hlog_pos hL]; linarith
      calc 2 * ((n₁ : ℝ) / (U * Real.log n₁)) * (L ^ 2 * Real.sqrt U)
          ≤ (7 / L) * (L ^ 2 * Real.sqrt U) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = 7 * L * Real.sqrt U := by field_simp [hL.ne']
    · positivity
  calc U * ‖∑ n ∈ Ioc n₀ n₁, (((n : ℝ) / (U * Real.log n) : ℝ) : ℂ) *
          (thetaChar χ n - thetaChar χ (n - 1))‖
      ≤ U * (7 * L * Real.sqrt U) := mul_le_mul_of_nonneg_left hinner hU.le
    _ = 7 * L * U * Real.sqrt U := by ring

/-! ### Principal prime-mass upper bounds (Schoenfeld 1976, Cor. 1) -/

lemma card_primesIn_eq_sub {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) :
    ((primesIn n₀ n₁).card : ℝ) = (Nat.primeCounting n₁ : ℝ) - (Nat.primeCounting n₀ : ℝ) := by
  have hdisj : Disjoint (Nat.primesLE n₀) (primesIn n₀ n₁) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.le_of_mem_primesLE hp1
    have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
    omega
  have hunion : Nat.primesLE n₀ ∪ primesIn n₀ n₁ = Nat.primesLE n₁ := by
    ext p
    simp only [mem_union, Nat.mem_primesLE, primesIn, mem_filter, mem_Ioc]
    constructor
    · rintro (⟨h1, hp⟩ | ⟨⟨_, h2⟩, hp⟩)
      · exact ⟨le_trans h1 h, hp⟩
      · exact ⟨h2, hp⟩
    · rintro ⟨h1, hp⟩
      by_cases h0 : p ≤ n₀
      · exact Or.inl ⟨h0, hp⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, hp⟩
  have hcard : (Nat.primesLE n₀).card + (primesIn n₀ n₁).card = (Nat.primesLE n₁).card := by
    rw [← card_union_of_disjoint hdisj, hunion]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  have hcast : (Nat.primeCounting n₀ : ℝ) + ((primesIn n₀ n₁).card : ℝ) =
      (Nat.primeCounting n₁ : ℝ) := by exact_mod_cast hcard
  linarith

lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.div continuousOn_const
    (Real.continuousOn_log.mono fun t ht => (lt_trans zero_lt_one (lt_of_lt_of_le ha ht.1)).ne') ?_
  intro t ht
  exact (Real.log_pos (lt_of_lt_of_le ha ht.1)).ne'

lemma intervalIntegrable_div_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => t / Real.log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.div continuousOn_id
    (Real.continuousOn_log.mono fun t ht => (lt_trans zero_lt_one (lt_of_lt_of_le ha ht.1)).ne') ?_
  intro t ht
  exact (Real.log_pos (lt_of_lt_of_le ha ht.1)).ne'

/-- Lower bound on the unweighted logarithmic integral:
if `log B - log A ≥ h/2`, `0 < h ≤ 1`, `1 < A ≤ B`, `log B ≤ L`, then
`h B / (3 L) ≤ ∫ t in A..B, 1 / log t`. -/
lemma li_interval_lower {A B h L : ℝ} (hA : 1 < A) (hAB : A ≤ B) (hh : 0 < h) (hh1 : h ≤ 1)
    (hwidth : h / 2 ≤ Real.log B - Real.log A) (hBL : Real.log B ≤ L) :
    h * B / (3 * L) ≤ ∫ t in A..B, 1 / Real.log t := by
  have hB : 1 < B := lt_of_lt_of_le hA hAB
  have hL : 0 < L := lt_of_lt_of_le (Real.log_pos hB) hBL
  have hpt : ∀ t ∈ Set.Icc A B, 1 / L ≤ 1 / Real.log t := fun t ht =>
    one_div_le_one_div_of_le (Real.log_pos (lt_of_lt_of_le hA ht.1))
      ((Real.log_le_log (by linarith [ht.1]) ht.2).trans hBL)
  have hint : (B - A) / L ≤ ∫ t in A..B, 1 / Real.log t := by
    have h1 := intervalIntegral.integral_mono_on hAB intervalIntegrable_const
      (intervalIntegrable_inv_log hA hAB) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    simpa [div_eq_mul_inv] using h1
  -- `B - A ≥ h * B / 3`
  have hBA : h * B / 3 ≤ B - A := by
    have hexp : Real.exp (-(h / 2)) ≤ 1 / (1 + h / 2) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (h / 2)])
    have hAB_ratio : A / B ≤ Real.exp (-(h / 2)) := by
      rw [← Real.exp_log (div_pos (by linarith) (by linarith)), Real.log_div (by linarith) (by linarith)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hAB_le : A / B ≤ 1 / (1 + h / 2) := hAB_ratio.trans hexp
    have h1 : 1 - A / B ≥ (h / 2) / (1 + h / 2) := by
      have : 1 - 1 / (1 + h / 2) = (h / 2) / (1 + h / 2) := by
        have : (1 : ℝ) + h / 2 ≠ 0 := by linarith
        field_simp [this]; ring
      linarith
    have h2 : h / 3 ≤ (h / 2) / (1 + h / 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith only [hh, hh1]
    have h3 : h / 3 ≤ 1 - A / B := h2.trans h1
    have hBpos : 0 < B := by linarith
    have hmul := mul_le_mul_of_nonneg_right h3 hBpos.le
    have h4 : (1 - A / B) * B = B - A := by field_simp [hBpos.ne']
    linarith
  have h5 : h * B / (3 * L) = (h * B / 3) / L := by ring
  rw [h5]
  exact (div_le_div_of_nonneg_right hBA hL.le).trans hint

/-- Lower bound on the weighted logarithmic integral `∫_A^B (t / log t) dt`:
if additionally `B ≤ 2 A`, then `h B^2 / (6 L) ≤ ∫ t in A..B, t / log t`. -/
lemma li_weighted_interval_lower {A B h L : ℝ} (hA : 1 < A) (hAB : A ≤ B) (hB2A : B ≤ 2 * A)
    (hh : 0 < h) (hh1 : h ≤ 1) (hwidth : h / 2 ≤ Real.log B - Real.log A) (hBL : Real.log B ≤ L) :
    h * B ^ 2 / (6 * L) ≤ ∫ t in A..B, t / Real.log t := by
  have hB : 0 < B := by linarith
  have hpt : ∀ t ∈ Set.Icc A B, (B / 2) * (1 / Real.log t) ≤ t / Real.log t := fun t ht => by
    have hlp : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hA ht.1)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith [ht.1]) hlp.le
  have h1 := intervalIntegral.integral_mono_on hAB
    ((intervalIntegrable_inv_log hA hAB).const_mul (B / 2))
    (intervalIntegrable_div_log hA hAB) hpt
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := li_interval_lower hA hAB hh hh1 hwidth hBL
  have h3 : h * B ^ 2 / (6 * L) = (B / 2) * (h * B / (3 * L)) := by ring
  rw [h3]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1

/-- Unweighted principal prime mass upper bound from Schoenfeld (1976, Cor. 1). -/
theorem card_primesIn_le_li_mul (P : SpecialCellLitPremises)
    {R Y h L : ℝ} {n₀ n₁ : ℕ}
    (hR : 2658 ≤ R) (hRY : R ≤ Y) (hh : 0 < h) (hh1 : h ≤ 1)
    (hwidth : h / 2 ≤ Real.log Y - Real.log R) (hYL : Real.log Y ≤ L)
    (hn0_lo : R - 1 ≤ n₀) (hn0_hi : (n₀ : ℝ) ≤ R) (hn1_hi : (n₁ : ℝ) ≤ Y)
    (hrel : 12 * L ^ 2 / (h * Real.sqrt Y) ≤ 1 / 10 ^ 7) :
    ((primesIn n₀ n₁).card : ℝ) ≤ (1 + 1 / 10 ^ 7) * ∫ t in R..Y, 1 / Real.log t := by
  have hL : 0 < L := lt_of_lt_of_le (Real.log_pos (by linarith)) hYL
  have hY0 : 0 < Y := by linarith
  have hI_lo := li_interval_lower (by linarith) hRY hh hh1 hwidth hYL
  have hI_nonneg : 0 ≤ ∫ t in R..Y, 1 / Real.log t := le_trans (by positivity) hI_lo
  by_cases hle : n₀ ≤ n₁
  · obtain ⟨c₀, hschoen⟩ := P.schoenfeld_pi_li
    have hn0_2657 : (2657 : ℝ) ≤ n₀ := by linarith
    have hn1_2657 : (2657 : ℝ) ≤ n₁ := le_trans hn0_2657 (by exact_mod_cast hle)
    have hE0 := hschoen (n₀ : ℝ) hn0_2657
    have hE1 := hschoen (n₁ : ℝ) hn1_2657
    rw [Nat.floor_natCast] at hE0 hE1
    rw [card_primesIn_eq_sub hle]
    have hdiff_int : (c₀ + ∫ t in (2 : ℝ)..(n₁ : ℝ), 1 / Real.log t) -
        (c₀ + ∫ t in (2 : ℝ)..(n₀ : ℝ), 1 / Real.log t) =
        ∫ t in (n₀ : ℝ)..(n₁ : ℝ), 1 / Real.log t := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_log (by norm_num) (by linarith : (2 : ℝ) ≤ n₀))
        (intervalIntegrable_inv_log (by linarith) (by exact_mod_cast hle : (n₀ : ℝ) ≤ n₁))
      linarith
    have hpi_le : (Nat.primeCounting n₁ : ℝ) - (Nat.primeCounting n₀ : ℝ) ≤
        (∫ t in (n₀ : ℝ)..(n₁ : ℝ), 1 / Real.log t) +
          Real.sqrt Y * L / (4 * Real.pi) := by
      have h1 : (Nat.primeCounting n₁ : ℝ) - (c₀ + ∫ t in (2 : ℝ)..(n₁ : ℝ), 1 / Real.log t) ≤
          Real.sqrt n₁ * Real.log n₁ / (8 * Real.pi) := (abs_le.mp hE1).2
      have h0 : -(Real.sqrt n₀ * Real.log n₀ / (8 * Real.pi)) ≤
          (Nat.primeCounting n₀ : ℝ) - (c₀ + ∫ t in (2 : ℝ)..(n₀ : ℝ), 1 / Real.log t) :=
        (abs_le.mp hE0).1
      have hbound1 : Real.sqrt n₁ * Real.log n₁ / (8 * Real.pi) ≤ Real.sqrt Y * L / (8 * Real.pi) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (Real.sqrt_le_sqrt hn1_hi)
          ((Real.log_le_log (by linarith) hn1_hi).trans hYL)
          (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
      have hbound0 : Real.sqrt n₀ * Real.log n₀ / (8 * Real.pi) ≤ Real.sqrt Y * L / (8 * Real.pi) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hn0Y : (n₀ : ℝ) ≤ Y := le_trans hn0_hi hRY
        exact mul_le_mul (Real.sqrt_le_sqrt hn0Y)
          ((Real.log_le_log (by linarith) hn0Y).trans hYL)
          (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
      have hhalf : Real.sqrt Y * L / (8 * Real.pi) + Real.sqrt Y * L / (8 * Real.pi) =
          Real.sqrt Y * L / (4 * Real.pi) := by ring
      linarith
    -- Compare `∫_{n₀}^{n₁} ≤ ∫_R^Y + 1`
    have hint_shift : ∫ t in (n₀ : ℝ)..(n₁ : ℝ), 1 / Real.log t ≤
        (∫ t in R..Y, 1 / Real.log t) + 1 := by
      have h1 : ∫ t in (n₀ : ℝ)..(n₁ : ℝ), 1 / Real.log t ≤
          ∫ t in (n₀ : ℝ)..Y, 1 / Real.log t := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_inv_log (by linarith) (by exact_mod_cast hle : (n₀ : ℝ) ≤ n₁))
          (intervalIntegrable_inv_log (by linarith) hn1_hi)
        have hnn : 0 ≤ ∫ t in (n₁ : ℝ)..Y, 1 / Real.log t :=
          intervalIntegral.integral_nonneg hn1_hi fun t ht =>
            div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1]))
        linarith
      have h2 : ∫ t in (n₀ : ℝ)..Y, 1 / Real.log t =
          (∫ t in (n₀ : ℝ)..R, 1 / Real.log t) + ∫ t in R..Y, 1 / Real.log t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_inv_log (by linarith) hn0_hi)
          (intervalIntegrable_inv_log (by linarith) hRY)).symm
      have h3 : ∫ t in (n₀ : ℝ)..R, 1 / Real.log t ≤ 1 := by
        have hpt : ∀ t ∈ Set.Icc (n₀ : ℝ) R, 1 / Real.log t ≤ 1 := fun t ht => by
          have ht3 : Real.exp 1 ≤ t := by
            have : Real.exp 1 ≤ 3 := by
              have h := Real.add_one_le_exp (-(1 : ℝ))
              -- use `exp(-1) ≥ 1 - 1` doesn't help; use `exp 1 < 3` from `Real.exp_one_lt_d9`
              linarith [Real.exp_one_lt_d9]
            linarith [ht.1]
          have hlt1 : 1 ≤ Real.log t := by
            have := Real.log_le_log (Real.exp_pos 1) ht3
            rwa [Real.log_exp] at this
          rw [div_le_one (by linarith)]; exact hlt1
        have hle1 := intervalIntegral.integral_mono_on hn0_hi
          (intervalIntegrable_inv_log (by linarith) hn0_hi) intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle1
        linarith
      linarith
    -- Combine `1 + √Y L / (4π) ≤ 2 L √Y ≤ 10^{-7} ∫_R^Y`
    have herr : 1 + Real.sqrt Y * L / (4 * Real.pi) ≤ 2 * L * Real.sqrt Y := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hrt : (1 : ℝ) ≤ Real.sqrt Y := by
        rw [Real.one_le_sqrt]; linarith
      have hL1 : (1 : ℝ) ≤ L := by
        have h1 : Real.exp 1 ≤ Y := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h1
        rw [Real.log_exp] at this; linarith
      have hdiv : Real.sqrt Y * L / (4 * Real.pi) ≤ Real.sqrt Y * L := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : 0 ≤ Real.sqrt Y * L := by positivity
        nlinarith only [hpi3, hmul]
      nlinarith only [hdiv, hrt, hL1]
    have herr2 : 2 * L * Real.sqrt Y ≤ (1 / 10 ^ 7) * (∫ t in R..Y, 1 / Real.log t) := by
      have hrt_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
      have hrel' : 2 * L * Real.sqrt Y ≤ (1 / 10 ^ 7) * (h * Y / (3 * L)) := by
        have h1 : 2 * L * Real.sqrt Y = (6 * L ^ 2 / (h * Real.sqrt Y)) * (h * Y / (3 * L)) := by
          have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
          field_simp [hL.ne', hh.ne', hrt_pos.ne']
          nlinarith [hsq]
        rw [h1]
        have h6 : 6 * L ^ 2 / (h * Real.sqrt Y) ≤ 1 / 10 ^ 7 := by
          have : 6 * L ^ 2 / (h * Real.sqrt Y) ≤ 12 * L ^ 2 / (h * Real.sqrt Y) := by
            apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
          exact this.trans hrel
        exact mul_le_mul_of_nonneg_right h6 (by positivity)
      exact hrel'.trans (mul_le_mul_of_nonneg_left hI_lo (by positivity))
    linarith
  · have hemp : primesIn n₀ n₁ = ∅ := by
      ext p; simp only [primesIn, mem_filter, mem_Ioc, notMem_empty, iff_false]; omega
    rw [hemp, card_empty, Nat.cast_zero]
    positivity

private lemma sum_Ioc_integral_eq (f : ℝ → ℝ) (n₀ : ℕ) : ∀ n₁ : ℕ, n₀ < n₁ →
    (∀ n ∈ Ioc n₀ n₁, IntervalIntegrable f MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ)) →
    ∑ n ∈ Ioc n₀ n₁, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t =
      ∫ t in (n₀ : ℝ)..(n₁ : ℝ), f t := by
  intro n₁ hlt hf
  have hint_all : ∀ k, n₀ < k →
      (∀ n ∈ Ioc n₀ k, IntervalIntegrable f MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ)) →
      IntervalIntegrable f MeasureTheory.volume (n₀ : ℝ) (k : ℝ) := by
    intro k hk hfk
    induction k with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hj
      · simpa using hfk (n₀ + 1) (mem_Ioc.mpr ⟨Nat.lt_succ_self _, le_rfl⟩)
      · exact (ih hj (fun n hn => hfk n (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
            (mem_Ioc.mp hn).2.trans (Nat.le_succ j)⟩))).trans
          (by simpa using hfk (j + 1) (mem_Ioc.mpr ⟨hk, le_rfl⟩))
  induction n₁ with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hk
    · have hIoc : Ioc n₀ (n₀ + 1) = {n₀ + 1} := by
        ext x; simp only [mem_Ioc, mem_singleton]; omega
      rw [hIoc, sum_singleton, Nat.add_sub_cancel]
    · have hIoc : Ioc n₀ (k + 1) = insert (k + 1) (Ioc n₀ k) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hfk : ∀ n ∈ Ioc n₀ k, IntervalIntegrable f MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
        fun n hn => hf n (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans (Nat.le_succ k)⟩)
      rw [hIoc, sum_insert (by simp), Nat.add_sub_cancel, ih hk hfk, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals (hint_all k hk hfk)
        (by simpa using hf (k + 1) (mem_Ioc.mpr ⟨hlt, le_rfl⟩))

/-- Weighted principal prime mass upper bound from Schoenfeld (1976, Cor. 1). -/
theorem sum_primesIn_le_li_mul (P : SpecialCellLitPremises)
    {R U h L : ℝ} {n₀ n₁ : ℕ}
    (hR : 2658 ≤ R) (hRU : R ≤ U) (hU2R : U ≤ 2 * R) (hh : 0 < h) (hh1 : h ≤ 1)
    (hwidth : h / 2 ≤ Real.log U - Real.log R) (hUL : Real.log U ≤ L)
    (hn0_lo : R - 1 ≤ n₀) (hn0_hi : (n₀ : ℝ) ≤ R) (hn1_hi : (n₁ : ℝ) ≤ U)
    (hrel : 12 * L ^ 2 / (h * Real.sqrt U) ≤ 1 / 10 ^ 7) :
    ∑ q ∈ primesIn n₀ n₁, (q : ℝ) ≤ (1 + 1 / 10 ^ 7) * ∫ t in R..U, t / Real.log t := by
  have hL : 0 < L := lt_of_lt_of_le (Real.log_pos (by linarith)) hUL
  have hU0 : 0 < U := by linarith
  have hI_lo := li_weighted_interval_lower (by linarith) hRU hU2R hh hh1 hwidth hUL
  have hI_nonneg : 0 ≤ ∫ t in R..U, t / Real.log t := le_trans (by positivity) hI_lo
  by_cases hlt : n₀ < n₁
  · obtain ⟨c₀, hschoen⟩ := P.schoenfeld_pi_li
    have hn0_ge : (2657 : ℝ) ≤ n₀ := by linarith
    have hn1_ge : (2657 : ℝ) ≤ n₁ := le_trans hn0_ge (by exact_mod_cast hlt.le)
    set E : ℕ → ℝ := fun n =>
      (Nat.primeCounting n : ℝ) - (c₀ + ∫ t in (2 : ℝ)..(n : ℝ), 1 / Real.log t) with hEdef
    have hE_bound : ∀ n ∈ Icc n₀ n₁, |E n| ≤ Real.sqrt U * L / (8 * Real.pi) := by
      intro n hn
      have hmem := mem_Icc.mp hn
      have hn_ge : (2657 : ℝ) ≤ n := by linarith [show (n₀ : ℝ) ≤ n by exact_mod_cast hmem.1]
      have hn_le : (n : ℝ) ≤ U := le_trans (by exact_mod_cast hmem.2) hn1_hi
      have h := hschoen (n : ℝ) hn_ge
      rw [Nat.floor_natCast] at h
      refine h.trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (Real.sqrt_le_sqrt hn_le)
        ((Real.log_le_log (by linarith) hn_le).trans hUL)
        (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
    -- Decompose `∑_{q ∈ primesIn n₀ n₁} q` into integral part + error part
    have hpi_diff : ∀ n ∈ Ioc n₀ n₁,
        (if n.Prime then (1 : ℝ) else 0) =
          (Nat.primeCounting n : ℝ) - (Nat.primeCounting (n - 1) : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := by have := mem_Ioc.mp hn; omega
      have h := card_primesIn_eq_sub (n₀ := n - 1) (n₁ := n) (by omega)
      have hset : primesIn (n - 1) n = if n.Prime then {n} else ∅ := by
        split_ifs with hp
        · ext x; simp only [primesIn, mem_filter, mem_Ioc, mem_singleton]; constructor
          · rintro ⟨⟨_, _⟩, _⟩; omega
          · rintro rfl; exact ⟨⟨by omega, le_rfl⟩, hp⟩
        · ext x; simp only [primesIn, mem_filter, mem_Ioc, notMem_empty, iff_false]
          rintro ⟨⟨_, _⟩, hxp⟩
          have : x = n := by omega
          exact hp (this ▸ hxp)
      rw [hset] at h
      split_ifs at h ⊢ <;> simp at h ⊢ <;> linarith
    have hsplit_sum : ∑ q ∈ primesIn n₀ n₁, (q : ℝ) =
        (∑ n ∈ Ioc n₀ n₁, (n : ℝ) * ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), 1 / Real.log t) +
          ∑ n ∈ Ioc n₀ n₁, (n : ℝ) * (E n - E (n - 1)) := by
      unfold primesIn
      rw [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := mem_Ioc.mp hn; omega
      have hn_ge : (2657 : ℝ) ≤ (n - 1 : ℕ) := by
        have hmem := mem_Ioc.mp hn
        have : n₀ ≤ n - 1 := by omega
        linarith [show (n₀ : ℝ) ≤ (n - 1 : ℕ) by exact_mod_cast this]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_log (by norm_num) (by linarith : (2 : ℝ) ≤ (n - 1 : ℕ)))
        (intervalIntegrable_inv_log (by linarith) (by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ n))
      have hd := hpi_diff n hn
      have hmul : (if n.Prime then (n : ℝ) else 0) = (n : ℝ) * (if n.Prime then 1 else 0) := by
        split_ifs <;> ring
      rw [hmul, hd, hEdef]
      dsimp only
      rw [← hadd]
      ring
    -- Part 1: integral sum ≤ ∫_R^U (t / log t) dt + 2 * U
    have hpart1 : ∑ n ∈ Ioc n₀ n₁, (n : ℝ) * ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), 1 / Real.log t ≤
        (∫ t in R..U, t / Real.log t) + 2 * U := by
      have hstep : ∀ n ∈ Ioc n₀ n₁,
          (n : ℝ) * ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), 1 / Real.log t ≤
            (∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t / Real.log t) +
              ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), 1 / Real.log t := by
        intro n hn
        have hn1 : 1 ≤ n := by have := mem_Ioc.mp hn; omega
        have hn_ge : (2657 : ℝ) ≤ (n - 1 : ℕ) := by
          have : n₀ ≤ n - 1 := by have := mem_Ioc.mp hn; omega
          linarith [show (n₀ : ℝ) ≤ (n - 1 : ℕ) by exact_mod_cast this]
        have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (intervalIntegrable_div_log (by linarith) hle_n)
            (intervalIntegrable_inv_log (by linarith) hle_n)]
        refine intervalIntegral.integral_mono_on hle_n
          ((intervalIntegrable_inv_log (by linarith) hle_n).const_mul (n : ℝ))
          ((intervalIntegrable_div_log (by linarith) hle_n).add
            (intervalIntegrable_inv_log (by linarith) hle_n)) ?_
        intro t ht
        have hlp : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        have hnt : (n : ℝ) ≤ t + 1 := by
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
          linarith [ht.1]
        calc (n : ℝ) * (1 / Real.log t) = (n : ℝ) / Real.log t := by ring
          _ ≤ (t + 1) / Real.log t := div_le_div_of_nonneg_right hnt hlp.le
          _ = t / Real.log t + 1 / Real.log t := by ring
      have hsum_le := sum_le_sum hstep
      rw [sum_add_distrib] at hsum_le
      have hM1 := sum_Ioc_integral_eq (fun t => t / Real.log t) n₀ n₁ hlt (fun n hn => by
        have hn_ge : (2657 : ℝ) ≤ (n - 1 : ℕ) := by
          have : n₀ ≤ n - 1 := by have := mem_Ioc.mp hn; omega
          linarith [show (n₀ : ℝ) ≤ (n - 1 : ℕ) by exact_mod_cast this]
        exact intervalIntegrable_div_log (by linarith) (by exact_mod_cast Nat.sub_le n 1))
      have hM2 := sum_Ioc_integral_eq (fun t => 1 / Real.log t) n₀ n₁ hlt (fun n hn => by
        have hn_ge : (2657 : ℝ) ≤ (n - 1 : ℕ) := by
          have : n₀ ≤ n - 1 := by have := mem_Ioc.mp hn; omega
          linarith [show (n₀ : ℝ) ≤ (n - 1 : ℕ) by exact_mod_cast this]
        exact intervalIntegrable_inv_log (by linarith) (by exact_mod_cast Nat.sub_le n 1))
      rw [hM1, hM2] at hsum_le
      -- Bound `∫_{n₀}^{n₁} (t / log t) dt ≤ ∫_R^U (t / log t) dt + U`
      have hshift1 : ∫ t in (n₀ : ℝ)..(n₁ : ℝ), t / Real.log t ≤
          (∫ t in R..U, t / Real.log t) + U := by
        have h1 : ∫ t in (n₀ : ℝ)..(n₁ : ℝ), t / Real.log t ≤
            ∫ t in (n₀ : ℝ)..U, t / Real.log t := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_div_log (by linarith) (by exact_mod_cast hlt.le : (n₀ : ℝ) ≤ n₁))
            (intervalIntegrable_div_log (by linarith) hn1_hi)
          have hnn : 0 ≤ ∫ t in (n₁ : ℝ)..U, t / Real.log t :=
            intervalIntegral.integral_nonneg hn1_hi fun t ht =>
              div_nonneg (by linarith [ht.1]) (Real.log_nonneg (by linarith [ht.1]))
          linarith
        have h2 : ∫ t in (n₀ : ℝ)..U, t / Real.log t =
            (∫ t in (n₀ : ℝ)..R, t / Real.log t) + ∫ t in R..U, t / Real.log t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_div_log (by linarith) hn0_hi)
            (intervalIntegrable_div_log (by linarith) hRU)).symm
        have h3 : ∫ t in (n₀ : ℝ)..R, t / Real.log t ≤ U := by
          have hpt : ∀ t ∈ Set.Icc (n₀ : ℝ) R, t / Real.log t ≤ U := fun t ht => by
            have ht3 : Real.exp 1 ≤ t := by linarith [ht.1, Real.exp_one_lt_d9]
            have hlt1 : 1 ≤ Real.log t := by
              have := Real.log_le_log (Real.exp_pos 1) ht3; rwa [Real.log_exp] at this
            calc t / Real.log t ≤ t / 1 := div_le_div_of_nonneg_left (by linarith [ht.1]) zero_lt_one hlt1
              _ = t := div_one t
              _ ≤ U := le_trans ht.2 hRU
          have hleU := intervalIntegral.integral_mono_on hn0_hi
            (intervalIntegrable_div_log (by linarith) hn0_hi) intervalIntegrable_const hpt
          rw [intervalIntegral.integral_const, smul_eq_mul] at hleU
          nlinarith only [hleU, hn0_lo, hU0]
        linarith
      -- Bound `∫_{n₀}^{n₁} (1 / log t) dt ≤ U`
      have hshift2 : ∫ t in (n₀ : ℝ)..(n₁ : ℝ), 1 / Real.log t ≤ U := by
        have hpt : ∀ t ∈ Set.Icc (n₀ : ℝ) (n₁ : ℝ), 1 / Real.log t ≤ 1 := fun t ht => by
          have ht3 : Real.exp 1 ≤ t := by linarith [ht.1, Real.exp_one_lt_d9]
          have hlt1 : 1 ≤ Real.log t := by
            have := Real.log_le_log (Real.exp_pos 1) ht3; rwa [Real.log_exp] at this
          rw [div_le_one (by linarith)]; exact hlt1
        have hle1 := intervalIntegral.integral_mono_on (by exact_mod_cast hlt.le)
          (intervalIntegrable_inv_log (by linarith) (by exact_mod_cast hlt.le))
          intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle1
        linarith
      linarith
    -- Part 2: Abel summation on `∑ (n : ℝ) * (E n - E (n - 1))`
    have hpart2 : ∑ n ∈ Ioc n₀ n₁, (n : ℝ) * (E n - E (n - 1)) ≤
        U * (Real.sqrt U * L / (4 * Real.pi)) := by
      have habel := norm_abel_sum_monotone (n₀ := n₀) (n₁ := n₁)
        (S := fun n => (E n : ℂ)) (w := fun n => (n : ℝ))
        (M := Real.sqrt U * L / (8 * Real.pi))
        (fun n hn => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hE_bound n hn)
        (fun n _ => Nat.cast_nonneg _)
        (fun n _ => by exact_mod_cast Nat.le_succ n)
      simp only [hlt, ↓reduceIte] at habel
      have hreal : (∑ n ∈ Ioc n₀ n₁, (n : ℝ) * (E n - E (n - 1))) ≤
          ‖∑ n ∈ Ioc n₀ n₁, ((n : ℝ) : ℂ) * ((E n : ℂ) - (E (n - 1) : ℂ))‖ := by
        have heq : ∑ n ∈ Ioc n₀ n₁, ((n : ℝ) : ℂ) * ((E n : ℂ) - (E (n - 1) : ℂ)) =
            ((∑ n ∈ Ioc n₀ n₁, (n : ℝ) * (E n - E (n - 1)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
      have hbound : 2 * (n₁ : ℝ) * (Real.sqrt U * L / (8 * Real.pi)) ≤
          U * (Real.sqrt U * L / (4 * Real.pi)) := by
        have : 2 * (n₁ : ℝ) * (Real.sqrt U * L / (8 * Real.pi)) =
            (n₁ : ℝ) * (Real.sqrt U * L / (4 * Real.pi)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hn1_hi (by positivity)
      exact hreal.trans (habel.trans hbound)
    -- Combine `2 * U + U * (√U L / (4π)) ≤ 2 * L * U * √U ≤ 10^{-7} * ∫_R^U t/log t`
    have herr : 2 * U + U * (Real.sqrt U * L / (4 * Real.pi)) ≤ 2 * L * U * Real.sqrt U := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hrt : (2 : ℝ) ≤ Real.sqrt U := by
        rw [Real.le_sqrt (by norm_num) hU0.le]; linarith
      have hL1 : (1 : ℝ) ≤ L := by
        have h1 : Real.exp 1 ≤ U := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h1
        rw [Real.log_exp] at this; linarith
      have hdiv : Real.sqrt U * L / (4 * Real.pi) ≤ Real.sqrt U * L := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : 0 ≤ Real.sqrt U * L := by positivity
        nlinarith only [hpi3, hmul]
      have h2U : 2 * U ≤ U * (Real.sqrt U * L) := by
        have : 2 ≤ Real.sqrt U * L := by nlinarith only [hrt, hL1]
        nlinarith only [this, hU0]
      nlinarith only [hdiv, h2U, hU0]
    have herr2 : 2 * L * U * Real.sqrt U ≤ (1 / 10 ^ 7) * (∫ t in R..U, t / Real.log t) := by
      have hrt_pos : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU0
      have hrel' : 2 * L * U * Real.sqrt U ≤ (1 / 10 ^ 7) * (h * U ^ 2 / (6 * L)) := by
        have h1 : 2 * L * U * Real.sqrt U =
            (12 * L ^ 2 / (h * Real.sqrt U)) * (h * U ^ 2 / (6 * L)) := by
          have hsq : Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU0.le
          field_simp [hL.ne', hh.ne', hrt_pos.ne']
          nlinarith [hsq]
        rw [h1]
        exact mul_le_mul_of_nonneg_right hrel (by positivity)
      exact hrel'.trans (mul_le_mul_of_nonneg_left hI_lo (by positivity))
    linarith
  · have hemp : primesIn n₀ n₁ = ∅ := by
      ext p; simp only [primesIn, mem_filter, mem_Ioc, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty]
    positivity

/-! ### Character orthogonality and Selberg square on one rectangle -/

/-- Character orthogonality for the congruence `r * q ≡ N [MOD m]` on `P₁ × P₂`. -/
lemma rect_cong_eq_char_sum (P₁ P₂ : Finset ℕ) {N m : ℕ} [NeZero m]
    (hNm : N.Coprime m) (hP₁ : ∀ r ∈ P₁, r.Coprime m) (hP₂ : ∀ q ∈ P₂, q.Coprime m) :
    ((∑ rq ∈ (P₁ ×ˢ P₂).filter (fun rq => rq.1 * rq.2 ≡ N [MOD m]), (rq.2 : ℝ) : ℝ) : ℂ) =
      (Nat.totient m : ℂ)⁻¹ *
        (((P₁.card : ℝ) * (∑ q ∈ P₂, (q : ℝ)) : ℝ) : ℂ) +
      (Nat.totient m : ℂ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1,
          χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hφ : (Nat.totient m : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hm).ne'
  have huN : IsUnit (N : ZMod m) := (ZMod.isUnit_iff_coprime N m).2 hNm
  have huN' : IsUnit ((N : ZMod m)⁻¹) :=
    ⟨⟨(N : ZMod m)⁻¹, (N : ZMod m), ZMod.inv_mul_of_unit _ huN, ZMod.mul_inv_of_unit _ huN⟩, rfl⟩
  have hfull : ((∑ rq ∈ (P₁ ×ˢ P₂).filter (fun rq => rq.1 * rq.2 ≡ N [MOD m]), (rq.2 : ℝ) : ℝ) : ℂ) =
      (Nat.totient m : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ m,
          χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q) := by
    have hswap : ∑ χ : DirichletCharacter ℂ m,
          χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q) =
        ∑ rq ∈ P₁ ×ˢ P₂,
          (∑ χ : DirichletCharacter ℂ m, χ (N : ZMod m)⁻¹ * χ ((rq.1 * rq.2 : ℕ) : ZMod m)) *
            (rq.2 : ℂ) := by
      have h1 : ∀ χ : DirichletCharacter ℂ m,
          χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q) =
          ∑ rq ∈ P₁ ×ˢ P₂, χ (N : ZMod m)⁻¹ * χ ((rq.1 * rq.2 : ℕ) : ZMod m) * (rq.2 : ℂ) := by
        intro χ
        rw [sum_product, mul_assoc, sum_mul, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [Nat.cast_mul, map_mul]
        ring
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun rq _ => ?_
      rw [sum_mul]
    rw [hswap, mul_sum, sum_filter, Complex.ofReal_sum]
    refine sum_congr rfl fun rq _ => ?_
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ huN ((rq.1 * rq.2 : ℕ) : ZMod m)]
    have hiff : (N : ZMod m) = ((rq.1 * rq.2 : ℕ) : ZMod m) ↔ rq.1 * rq.2 ≡ N [MOD m] := by
      rw [eq_comm]; exact ZMod.natCast_eq_natCast_iff _ _ _
    by_cases hc : rq.1 * rq.2 ≡ N [MOD m]
    · have hc' : (N : ZMod m) = ((rq.1 * rq.2 : ℕ) : ZMod m) := hiff.mpr hc
      simp only [hc, hc', ↓reduceIte, Complex.ofReal_natCast]
      field_simp [hφ]
    · have hc' : ¬ (N : ZMod m) = ((rq.1 * rq.2 : ℕ) : ZMod m) := fun h => hc (hiff.mp h)
      simp only [hc, hc', ↓reduceIte, zero_mul, mul_zero, Complex.ofReal_zero]
  rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ m)), mul_add]
  congr 1
  congr 1
  rw [MulChar.one_apply huN', one_mul]
  have h1 : ∑ r ∈ P₁, (1 : DirichletCharacter ℂ m) r = (P₁.card : ℂ) := by
    have : ∀ r ∈ P₁, (1 : DirichletCharacter ℂ m) r = 1 := fun r hr =>
      MulChar.one_apply ((ZMod.isUnit_iff_coprime r m).2 (hP₁ r hr))
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ q ∈ P₂, (q : ℂ) * (1 : DirichletCharacter ℂ m) q = ((∑ q ∈ P₂, (q : ℝ) : ℝ) : ℂ) := by
    have : ∀ q ∈ P₂, (q : ℂ) * (1 : DirichletCharacter ℂ m) q = (q : ℂ) := fun q hq => by
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime q m).2 (hP₂ q hq)), mul_one]
    rw [sum_congr rfl this, Complex.ofReal_sum]
    simp
  rw [h1, h2]
  push_cast
  ring

lemma card_erase_dirichlet_le (m : ℕ) [NeZero m] :
    ((Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1).card ≤ Nat.totient m := by
  refine le_trans Finset.card_erase_le (le_of_eq ?_)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m

/-- **Selberg `Λ²` + character orthogonality bound on one rectangle `P₁ × P₂`**. -/
theorem selberg_rectangle_bound (P : SpecialCellLitPremises)
    {N : ℕ} {Z Y U L : ℝ} {n₀ n₁ n₂ : ℕ}
    (hL : 0 < L) (hZ1 : 1 ≤ Z) (hZ2 : Z ^ 2 ≤ Real.exp 100)
    (hU : 0 < U)
    (hn0_exp : Real.exp 100 ≤ n₀)
    (hlog0 : 47 / 100 * L ≤ Real.log ((n₀ + 1 : ℕ) : ℝ))
    (hn1Y : (n₁ : ℝ) ≤ Y) (hYN : Real.log Y ≤ L)
    (hn2U : (n₂ : ℝ) ≤ U) (hUN : Real.log U ≤ L)
    (hR_gt_Z : ∀ r ∈ primesIn n₀ n₁, Z < (r : ℝ))
    (hQ_gt_Z : ∀ q ∈ primesIn n₀ n₂, Z < (q : ℝ)) :
    let P₁ := primesIn n₀ n₁
    let P₂ := primesIn n₀ n₂
    let Sgood := (P₁ ×ˢ P₂).filter (fun rq =>
      rq.1 * rq.2 < N ∧ (N - rq.1 * rq.2).Prime ∧ Z < ((N - rq.1 * rq.2 : ℕ) : ℝ))
    ∑ rq ∈ Sgood, (rq.2 : ℝ) ≤
      (1 / GN1 N Z) * ((P₁.card : ℝ) * ∑ q ∈ P₂, (q : ℝ)) +
        Z ^ 2 * (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U) := by
  dsimp only
  set P₁ := primesIn n₀ n₁
  set P₂ := primesIn n₀ n₂
  set Sgood := (P₁ ×ˢ P₂).filter (fun rq =>
    rq.1 * rq.2 < N ∧ (N - rq.1 * rq.2).Prime ∧ Z < ((N - rq.1 * rq.2 : ℕ) : ℝ))
  set Pr := sievePrimes1 N Z
  set xi := ⌊Z⌋₊
  set D := Sieve.D_xi Pr xi
  set lam := Sieve.selbergLam gPrime1 Pr xi
  have hPpr := sievePrimes1_prime N Z
  have hg := gPrime1_bounds N Z
  have hxi1 : 1 ≤ xi := Nat.le_floor (by exact_mod_cast hZ1)
  have h1D : 1 ∈ D := Sieve.one_mem_D_xi Pr hxi1
  have hlam1 : lam 1 = 1 := Sieve.selbergLam_one hPpr hg hxi1
  -- Step 1: Pointwise Selberg square inequality on `P₁ × P₂`
  have hselb : ∑ rq ∈ Sgood, (rq.2 : ℝ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ∑ rq ∈ (P₁ ×ˢ P₂).filter (fun rq => rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂]), (rq.2 : ℝ) := by
    set Sfn : ℕ × ℕ → ℝ := fun rq =>
      ∑ d ∈ D.filter (fun d => rq.1 * rq.2 ≡ N [MOD d]), lam d
    have hpt : ∀ rq ∈ P₁ ×ˢ P₂,
        (if rq.1 * rq.2 < N ∧ (N - rq.1 * rq.2).Prime ∧ Z < ((N - rq.1 * rq.2 : ℕ) : ℝ)
          then (rq.2 : ℝ) else 0) ≤ (rq.2 : ℝ) * (Sfn rq) ^ 2 := by
      intro rq _
      split_ifs with hgood
      · have hfilt : D.filter (fun d => rq.1 * rq.2 ≡ N [MOD d]) = {1} := by
          ext d
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hdD, hcong⟩
            have hd_pos := Sieve.pos_of_mem_D_xi hPpr hdD
            have hd_le : d ≤ xi := ((Sieve.mem_D_xi_iff Pr xi d).mp hdD).2
            have hd_le_Z : (d : ℝ) ≤ Z := le_trans (by exact_mod_cast hd_le) (Nat.floor_le (by linarith))
            have hlt_p : d < N - rq.1 * rq.2 := by
              have : (d : ℝ) < ((N - rq.1 * rq.2 : ℕ) : ℝ) := lt_of_le_of_lt hd_le_Z hgood.2.2
              exact_mod_cast this
            have hdvd : d ∣ N - rq.1 * rq.2 := by
              have hmod : (rq.1 * rq.2) % d = N % d := hcong
              rw [Nat.dvd_iff_mod_eq_zero]
              have hle : rq.1 * rq.2 ≤ N := hgood.1.le
              have hsub := Nat.sub_add_cancel hle
              have := congrArg (· % d) hsub
              rw [Nat.add_mod, hmod] at this
              have hlt1 : (N - rq.1 * rq.2) % d < d := Nat.mod_lt _ hd_pos
              have hlt2 : N % d < d := Nat.mod_lt _ hd_pos
              by_contra hne
              have hge : (N - rq.1 * rq.2) % d + N % d ≥ d := by
                by_contra hlt_sum
                push Not at hlt_sum
                rw [Nat.mod_eq_of_lt hlt_sum] at this
                omega
              have hsub2 : ((N - rq.1 * rq.2) % d + N % d) % d =
                  (N - rq.1 * rq.2) % d + N % d - d := by
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
              rw [hsub2] at this
              omega
            rcases hgood.2.1.eq_one_or_self_of_dvd d hdvd with h1 | hself
            · exact h1
            · omega
          · rintro rfl
            exact ⟨h1D, Nat.modEq_one⟩
        have hS1 : Sfn rq = 1 := by simp [Sfn, hfilt, hlam1]
        rw [hS1, one_pow, mul_one]
      · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hle : ∑ rq ∈ Sgood, (rq.2 : ℝ) ≤ ∑ rq ∈ P₁ ×ˢ P₂, (rq.2 : ℝ) * (Sfn rq) ^ 2 := by
      unfold Sgood
      rw [sum_filter]
      exact sum_le_sum hpt
    refine hle.trans (le_of_eq ?_)
    have hinner : ∀ rq ∈ P₁ ×ˢ P₂, (rq.2 : ℝ) * (Sfn rq) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂] then lam d₁ * lam d₂ * (rq.2 : ℝ) else 0 := by
      intro rq _
      have hS_if : Sfn rq = ∑ d ∈ D, if rq.1 * rq.2 ≡ N [MOD d] then lam d else 0 := by
        simp only [Sfn, sum_filter]
      rw [sq, hS_if, sum_mul, mul_sum]
      refine sum_congr rfl fun d₁ _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun d₂ _ => ?_
      have hlcm_iff : rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂] ↔
          rq.1 * rq.2 ≡ N [MOD d₁] ∧ rq.1 * rq.2 ≡ N [MOD d₂] := by
        rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
        set z : ℤ := (N : ℤ) - (rq.1 * rq.2 : ℕ)
        have h1 : ∀ k : ℕ, (k : ℤ) ∣ z ↔ k ∣ z.natAbs := fun k => Int.natCast_dvd
        rw [h1, h1, h1]
        exact Nat.lcm_dvd_iff
      by_cases h₁ : rq.1 * rq.2 ≡ N [MOD d₁] <;> by_cases h₂ : rq.1 * rq.2 ≡ N [MOD d₂]
      · have h12 : rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂] := hlcm_iff.mpr ⟨h₁, h₂⟩
        simp only [h₁, h₂, h12, ↓reduceIte]; ring
      · have h12 : ¬ rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂] := fun h => h₂ (hlcm_iff.mp h).2
        simp only [h₁, h₂, h12, ↓reduceIte, mul_zero]
      · have h12 : ¬ rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂] := fun h => h₁ (hlcm_iff.mp h).1
        simp only [h₁, h₂, h12, ↓reduceIte, zero_mul, mul_zero]
      · have h12 : ¬ rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂] := fun h => h₁ (hlcm_iff.mp h).1
        simp only [h₁, h₂, h12, ↓reduceIte, mul_zero]
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d₂ _ => ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun rq _ => ?_
    split_ifs <;> ring
  -- Step 2: Apply character orthogonality to each pair `(d₁, d₂) ∈ D × D`
  have hpair : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      ∃ err : ℝ,
        ∑ rq ∈ (P₁ ×ˢ P₂).filter (fun rq => rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂]), (rq.2 : ℝ) =
          Sieve.gProd gPrime1 (Nat.lcm d₁ d₂) * ((P₁.card : ℝ) * ∑ q ∈ P₂, (q : ℝ)) + err ∧
        |err| ≤ (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U) := by
    intro d₁ hd₁ d₂ hd₂
    set m := Nat.lcm d₁ d₂ with hmdef
    have hd₁_pos := Sieve.pos_of_mem_D_xi hPpr hd₁
    have hd₂_pos := Sieve.pos_of_mem_D_xi hPpr hd₂
    have hm_ne : m ≠ 0 := Nat.lcm_ne_zero hd₁_pos.ne' hd₂_pos.ne'
    have : NeZero m := ⟨hm_ne⟩
    have hd₁_sq := Sieve.squarefree_of_mem_D_xi hPpr hd₁
    have hd₂_sq := Sieve.squarefree_of_mem_D_xi hPpr hd₂
    have hm_sq : Squarefree m := by
      rw [Nat.squarefree_iff_factorization_le_one hm_ne]
      intro p
      rw [hmdef, Nat.factorization_lcm hd₁_pos.ne' hd₂_pos.ne']
      exact max_le
        ((Nat.squarefree_iff_factorization_le_one hd₁_pos.ne').mp hd₁_sq p)
        ((Nat.squarefree_iff_factorization_le_one hd₂_pos.ne').mp hd₂_sq p)
    have hm_sub : m.primeFactors ⊆ Pr := by
      rw [Sieve.primeFactors_lcm hd₁_pos.ne' hd₂_pos.ne']
      exact Finset.union_subset (Sieve.primeFactors_subset_of_mem_D_xi hPpr hd₁)
        (Sieve.primeFactors_subset_of_mem_D_xi hPpr hd₂)
    have hNm : N.Coprime m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hp := Nat.minFac_prime hne
      have hdvd_gcd := Nat.minFac_dvd (Nat.gcd N m)
      have hpN : (Nat.gcd N m).minFac ∣ N := hdvd_gcd.trans (Nat.gcd_dvd_left N m)
      have hpm : (Nat.gcd N m).minFac ∣ m := hdvd_gcd.trans (Nat.gcd_dvd_right N m)
      have hmem : (Nat.gcd N m).minFac ∈ Pr :=
        hm_sub (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm_ne⟩)
      exact (mem_filter.mp hmem).2.2 hpN
    have hprime_cop : ∀ p : ℕ, p.Prime → Z < (p : ℝ) → p.Coprime m := fun p hp hpZ => by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hmem := hm_sub (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm_ne⟩)
      have hple : p ≤ xi := (mem_Icc.mp (mem_filter.mp hmem).1).2
      have : (p : ℝ) ≤ Z := le_trans (by exact_mod_cast hple) (Nat.floor_le (by linarith))
      linarith
    have hP₁_cop : ∀ r ∈ P₁, r.Coprime m := fun r hr =>
      hprime_cop r (mem_filter.mp hr).2 (hR_gt_Z r hr)
    have hP₂_cop : ∀ q ∈ P₂, q.Coprime m := fun q hq =>
      hprime_cop q (mem_filter.mp hq).2 (hQ_gt_Z q hq)
    have hm_le_exp : (m : ℝ) ≤ Real.exp 100 := by
      have hd₁_le : d₁ ≤ xi := ((Sieve.mem_D_xi_iff Pr xi d₁).mp hd₁).2
      have hd₂_le : d₂ ≤ xi := ((Sieve.mem_D_xi_iff Pr xi d₂).mp hd₂).2
      have hm_le_mul : m ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hd₁_pos hd₂_pos) (Nat.lcm_dvd_mul d₁ d₂)
      have hm_le_xi : (m : ℝ) ≤ (xi : ℝ) ^ 2 := by
        have : m ≤ xi * xi := hm_le_mul.trans (Nat.mul_le_mul hd₁_le hd₂_le)
        rw [sq]; exact_mod_cast this
      have hxi_le : (xi : ℝ) ≤ Z := Nat.floor_le (by linarith)
      have hsq_le : (xi : ℝ) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hxi_le 2
      exact hm_le_xi.trans (hsq_le.trans hZ2)
    have horth := rect_cong_eq_char_sum P₁ P₂ hNm hP₁_cop hP₂_cop
    set lhsR : ℝ := ∑ rq ∈ (P₁ ×ˢ P₂).filter (fun rq => rq.1 * rq.2 ≡ N [MOD m]), (rq.2 : ℝ)
    set mainR : ℝ := Sieve.gProd gPrime1 m * ((P₁.card : ℝ) * ∑ q ∈ P₂, (q : ℝ))
    refine ⟨lhsR - mainR, by ring, ?_⟩
    have hmain_eq : (mainR : ℂ) = (Nat.totient m : ℂ)⁻¹ *
        (((P₁.card : ℝ) * (∑ q ∈ P₂, (q : ℝ)) : ℝ) : ℂ) := by
      simp only [mainR, gProd_gPrime1_eq_inv_totient hm_sq, one_div]
      push_cast; ring
    have herr_eq : ((lhsR - mainR : ℝ) : ℂ) = (Nat.totient m : ℂ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1,
          χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q) := by
      push_cast
      rw [horth, hmain_eq]
      ring
    have hnorm := congrArg norm herr_eq
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hnorm
    rw [hnorm]
    have hφpos : (0 : ℝ) < Nat.totient m := by
      exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hm_ne)
    have hsum_bound : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1,
        χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q)‖ ≤
        (Nat.totient m : ℝ) * ((7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1,
          ‖χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q)‖ ≤
            (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U) := by
        intro χ hχ
        have hχne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
        rw [norm_mul, norm_mul]
        have h1 : ‖χ (N : ZMod m)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have h2 := norm_sum_char_primesIn_le P χ hχne hm_le_exp hL hn0_exp hlog0 hn1Y hYN
        have h3 := norm_sum_char_weighted_primesIn_le P χ hχne hm_le_exp hL hU hn0_exp hlog0 hn2U hUN
        calc ‖χ (N : ZMod m)⁻¹‖ * ‖∑ r ∈ P₁, χ r‖ * ‖∑ q ∈ P₂, (q : ℂ) * χ q‖
            ≤ 1 * (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U) := by
              have h12 : ‖χ (N : ZMod m)⁻¹‖ * ‖∑ r ∈ P₁, χ r‖ ≤ 1 * (7 * L * Real.sqrt Y) :=
                mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              exact mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
          _ = (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U) := by ring
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_dirichlet_le m) (by positivity)
    calc (Nat.totient m : ℝ)⁻¹ *
          ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1,
            χ (N : ZMod m)⁻¹ * (∑ r ∈ P₁, χ r) * (∑ q ∈ P₂, (q : ℂ) * χ q)‖
        ≤ (Nat.totient m : ℝ)⁻¹ *
            ((Nat.totient m : ℝ) * ((7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U))) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U) := by field_simp [hφpos.ne']
  -- Step 3: Sum principal and error terms over `d₁, d₂ ∈ D`
  set M_err : ℝ := (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U)
  set Pmass : ℝ := (P₁.card : ℝ) * ∑ q ∈ P₂, (q : ℝ)
  have hterm_le : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      lam d₁ * lam d₂ *
        ∑ rq ∈ (P₁ ×ˢ P₂).filter (fun rq => rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂]), (rq.2 : ℝ) ≤
      lam d₁ * lam d₂ * Sieve.gProd gPrime1 (Nat.lcm d₁ d₂) * Pmass + M_err := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨err, heq, herr⟩ := hpair d₁ hd₁ d₂ hd₂
    rw [heq, mul_add]
    have hlam_d₁ : |lam d₁| ≤ 1 := Sieve.abs_selbergLam_le_one hPpr hg xi d₁
    have hlam_d₂ : |lam d₂| ≤ 1 := Sieve.abs_selbergLam_le_one hPpr hg xi d₂
    have hprod_le : lam d₁ * lam d₂ * err ≤ M_err := by
      calc lam d₁ * lam d₂ * err ≤ |lam d₁ * lam d₂ * err| := le_abs_self _
        _ = |lam d₁| * |lam d₂| * |err| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * M_err := by
            have h12 : |lam d₁| * |lam d₂| ≤ 1 * 1 :=
              mul_le_mul hlam_d₁ hlam_d₂ (abs_nonneg _) zero_le_one
            exact mul_le_mul h12 herr (abs_nonneg _) (by norm_num)
        _ = M_err := by ring
    linarith
  have hD_card : (D.card : ℝ) ≤ Z := by
    have hsub : D ⊆ Icc 1 xi := by
      intro d hd
      exact mem_Icc.mpr ⟨Sieve.pos_of_mem_D_xi hPpr hd, ((Sieve.mem_D_xi_iff Pr xi d).mp hd).2⟩
    have hc : D.card ≤ xi := by simpa using card_le_card hsub
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by linarith))
  have hquad := Sieve.selberg_quad_form_eq_inv_J hPpr hg hxi1
  rw [selbergJ_eq_GN1 N Z] at hquad
  refine hselb.trans ?_
  calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          ∑ rq ∈ (P₁ ×ˢ P₂).filter (fun rq => rq.1 * rq.2 ≡ N [MOD Nat.lcm d₁ d₂]), (rq.2 : ℝ)
      ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          (lam d₁ * lam d₂ * Sieve.gProd gPrime1 (Nat.lcm d₁ d₂) * Pmass + M_err) :=
        sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hterm_le d₁ hd₁ d₂ hd₂
    _ = (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * Sieve.gProd gPrime1 (Nat.lcm d₁ d₂)) * Pmass +
          ((D.card : ℝ) ^ 2) * M_err := by
        simp_rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
        ring
    _ = (1 / GN1 N Z) * Pmass + ((D.card : ℝ) ^ 2) * M_err := by rw [hquad]
    _ ≤ (1 / GN1 N Z) * Pmass + Z ^ 2 * M_err := by
        have hsq : (D.card : ℝ) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_card 2
        have hM0 : 0 ≤ M_err := by positivity
        nlinarith only [hsq, hM0]
    _ = (1 / GN1 N Z) * ((P₁.card : ℝ) * ∑ q ∈ P₂, (q : ℝ)) +
          Z ^ 2 * (7 * L * Real.sqrt Y) * (7 * L * U * Real.sqrt U) := by ring

end GoldbachBelowTwo.AllEvenExcl
