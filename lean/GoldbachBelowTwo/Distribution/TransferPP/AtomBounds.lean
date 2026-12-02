import GoldbachBelowTwo.Distribution.Statements
import GoldbachBelowTwo.Distribution.WP57.DivisorBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Modulus atom support, divisor moments, and threshold arithmetic for Lemma `transfer-pp`

Key results (all proved, no premises):
* `mem_dyadic_bounds`: `n ∈ dyadic Y → 1/2 < Y ∧ Y ≤ n ∧ (n : ℝ) < 2 * Y ∧ 1 ≤ n`.
* `abs_tripleConv_le_tau_sq`, `abs_lam_le_norm_mul_tau_sq`.
* `lam_ne_zero_bounds`: for `deepColumn.N₀ ≤ N` and admissible atoms,
  `C.lam d ≠ 0 → 1 ≤ d ∧ (d : ℝ) < (N : ℝ) ^ (32 / 100 : ℝ) ∧ d.Coprime N`.
* `divK r n` (number of ordered `r`-tuples of positive integers with product `n`),
  Riesz refinement `divK_mul_le`, `tau_pow_le_divK`, `sum_divK_le`, `sum_divK_div_le`.
* `card_prime_tuples_prod_eq_le`, `sum_divisors_tau_sq_le`, `le_totient_mul_tau`,
  `sum_tau_sq_div_totient_log_le`, `sum_tau_cube_div_totient_log_le`.
* Symbolic threshold dominance for `N ≥ E 7 14000`: `log_divD_le_E2_13000`,
  `deep_rpow_dominates`, `deep_log_dominates`, `deep_exp_neg_sq_log_dominates`.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution

/-! ### Dyadic interval and triple-convolution bounds -/

theorem card_divisorsAntidiagonal_eq (d : ℕ) :
    d.divisorsAntidiagonal.card = d.divisors.card := by
  refine Finset.card_nbij (fun p => p.1) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hp
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨⟨p.2, hp.1.symm⟩, hp.2⟩
  · intro p hp q hq heq
    rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hp hq
    dsimp only at heq
    have hp1 : p.1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hp; exact hp.2 hp.1.symm
    have hp2 : p.2 = q.2 := by
      have : p.1 * p.2 = p.1 * q.2 := by rw [hp.1, ← hq.1, heq]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp1) this
    exact Prod.ext heq hp2
  · intro a ha
    rw [Finset.mem_coe, Nat.mem_divisors] at ha
    obtain ⟨b, hb⟩ := ha.1
    exact ⟨(a, b), by rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal]; exact ⟨hb.symm, ha.2⟩, rfl⟩

theorem mem_dyadic_bounds {Y : ℝ} {n : ℕ} (hn : n ∈ dyadic Y) :
    (1 : ℝ) / 2 < Y ∧ Y ≤ (n : ℝ) ∧ (n : ℝ) < 2 * Y ∧ 1 ≤ n := by
  unfold dyadic at hn
  rw [Finset.mem_Ico] at hn
  obtain ⟨hlo, hhi⟩ := hn
  have hYn : Y ≤ (n : ℝ) := le_trans (Nat.le_ceil Y) (by exact_mod_cast hlo)
  have hn2Y : (n : ℝ) < 2 * Y := by
    by_contra h
    push Not at h
    have : ⌈2 * Y⌉₊ ≤ n := Nat.ceil_le.mpr h
    lia
  have hYhalf : (1 : ℝ) / 2 < Y := by
    by_contra h
    push Not at h
    have h2Y : 2 * Y ≤ 1 := by linarith only [h]
    have hc2 : ⌈2 * Y⌉₊ ≤ 1 := Nat.ceil_le.mpr h2Y
    by_cases hY0 : Y ≤ 0
    · have hc0 : ⌈2 * Y⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith only [hY0])
      lia
    · push Not at hY0
      have hc1 : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hY0).ne'
      lia
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by lia
    subst hn0
    simp only [Nat.cast_zero] at hYn
    linarith only [hYhalf, hYn]
  exact ⟨hYhalf, hYn, hn2Y, hn1⟩

theorem abs_tripleConv_le_tau_sq {γ₁ γ₂ γ₃ : ℕ → ℝ}
    (h1 : ∀ n, |γ₁ n| ≤ 1) (h2 : ∀ n, |γ₂ n| ≤ 1) (h3 : ∀ n, |γ₃ n| ≤ 1) (d : ℕ) :
    |tripleConv γ₁ γ₂ γ₃ d| ≤ tau d ^ 2 := by
  unfold tripleConv tau
  have hinner : ∀ qe ∈ d.divisorsAntidiagonal,
      |γ₁ qe.1 * ∑ sr ∈ qe.2.divisorsAntidiagonal, γ₂ sr.1 * γ₃ sr.2| ≤ (d.divisors.card : ℝ) := by
    intro qe hqe
    rw [abs_mul]
    have hmem := Nat.mem_divisorsAntidiagonal.mp hqe
    have hsub : qe.2.divisors ⊆ d.divisors := by
      intro x hx
      rw [Nat.mem_divisors] at hx ⊢
      exact ⟨hx.1.trans ⟨qe.1, by rw [mul_comm, hmem.1]⟩, hmem.2⟩
    have hsum : |∑ sr ∈ qe.2.divisorsAntidiagonal, γ₂ sr.1 * γ₃ sr.2| ≤
        (qe.2.divisorsAntidiagonal.card : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ sr ∈ qe.2.divisorsAntidiagonal, |γ₂ sr.1 * γ₃ sr.2| ≤ 1 := by
        intro sr _
        rw [abs_mul]
        have ha := h2 sr.1
        have hb := h3 sr.2
        have h0 := abs_nonneg (γ₂ sr.1)
        have h0' := abs_nonneg (γ₃ sr.2)
        nlinarith only [ha, hb, h0, h0']
      calc ∑ sr ∈ qe.2.divisorsAntidiagonal, |γ₂ sr.1 * γ₃ sr.2|
          ≤ ∑ _sr ∈ qe.2.divisorsAntidiagonal, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (qe.2.divisorsAntidiagonal.card : ℝ) := by simp
    have hcard : qe.2.divisorsAntidiagonal.card ≤ d.divisors.card := by
      rw [card_divisorsAntidiagonal_eq]
      exact Finset.card_le_card hsub
    calc |γ₁ qe.1| * |∑ sr ∈ qe.2.divisorsAntidiagonal, γ₂ sr.1 * γ₃ sr.2|
        ≤ 1 * (qe.2.divisorsAntidiagonal.card : ℝ) :=
          mul_le_mul (h1 qe.1) hsum (abs_nonneg _) zero_le_one
      _ = (qe.2.divisorsAntidiagonal.card : ℝ) := one_mul _
      _ ≤ (d.divisors.card : ℝ) := by exact_mod_cast hcard
  calc |∑ qe ∈ d.divisorsAntidiagonal, γ₁ qe.1 * ∑ sr ∈ qe.2.divisorsAntidiagonal, γ₂ sr.1 * γ₃ sr.2|
      ≤ ∑ qe ∈ d.divisorsAntidiagonal, |γ₁ qe.1 * ∑ sr ∈ qe.2.divisorsAntidiagonal, γ₂ sr.1 * γ₃ sr.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _qe ∈ d.divisorsAntidiagonal, (d.divisors.card : ℝ) := Finset.sum_le_sum hinner
    _ = (d.divisorsAntidiagonal.card : ℝ) * (d.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (d.divisors.card : ℝ) ^ 2 := by rw [card_divisorsAntidiagonal_eq, sq]

theorem abs_lam_le_norm_mul_tau_sq (C : PPChart) {N : ℕ} {ζ K : ℝ}
    (hadm : ∀ a ∈ C.atoms, a.Admissible N ζ K) (d : ℕ) :
    |C.lam d| ≤ C.norm * tau d ^ 2 := by
  unfold PPChart.lam PPChart.norm
  have hlist : ∀ (l : List ModAtom), (∀ a ∈ l, a.Admissible N ζ K) →
      |(l.map (fun a => a.eval d)).sum| ≤ (l.map (fun a => |a.c|)).sum * tau d ^ 2 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      have ha := hl a List.mem_cons_self
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      have heval : |a.eval d| ≤ |a.c| * tau d ^ 2 := by
        unfold ModAtom.eval
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_tripleConv_le_tau_sq (fun n => (ha.bound n).1) (fun n => (ha.bound n).2.1)
            (fun n => (ha.bound n).2.2) d) (abs_nonneg _)
      exact le_trans (abs_add_le _ _) (add_le_add heval ht)
  exact hlist C.atoms hadm

theorem PPChart.norm_nonneg (C : PPChart) : 0 ≤ C.norm := by
  unfold PPChart.norm
  exact List.sum_nonneg fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg a.c

/-! ### Variable-exponent power helpers (prevent `npowRec` unfolding on large `ℕ` exponents) -/

theorem ten_pow_pos (n : ℕ) : (0 : ℝ) < (10 : ℝ) ^ n := pow_pos (by norm_num) n

theorem ten_pow_nonneg (n : ℕ) : (0 : ℝ) ≤ (10 : ℝ) ^ n := pow_nonneg (by norm_num) n

theorem ten_pow_mono {m n : ℕ} (h : m ≤ n) : (10 : ℝ) ^ m ≤ (10 : ℝ) ^ n :=
  pow_le_pow_right₀ (by norm_num) h

theorem real_pow_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < x ^ n := pow_pos hx n

theorem real_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ x ^ n := pow_nonneg hx n

theorem ten_pow_add (m n : ℕ) : (10 : ℝ) ^ m * (10 : ℝ) ^ n = (10 : ℝ) ^ (m + n) :=
  (pow_add (10 : ℝ) m n).symm

theorem ten_pow_mul (m n : ℕ) : ((10 : ℝ) ^ m) ^ n = (10 : ℝ) ^ (m * n) :=
  (pow_mul (10 : ℝ) m n).symm

theorem ten_pow_ten_pow_eq_E2 (t : ℕ) : 10 ^ (10 ^ t) = E 2 t := by
  rw [E_succ 1 t, E_one]

theorem E2_mul_pow_lt_E2_succ {t k : ℕ} (hk : k < 10 ^ t) :
    E 2 t * 10 ^ k < E 2 (t + 1) := by
  have hmul : E 2 t * 10 ^ k = 10 ^ (E 1 t + k) := by
    rw [E_succ 1 t, ← Nat.pow_add]
  have hexp : E 1 t + k < E 1 (t + 1) := by
    rw [E_one, E_one, Nat.pow_succ]
    generalize (10 : ℕ) ^ t = A at hk ⊢
    omega
  rw [hmul, E_succ 1 (t + 1)]
  exact Nat.pow_lt_pow_right (by norm_num) hexp

theorem E_cast_eq_ten_pow (j t : ℕ) : ((E (j + 1) t : ℕ) : ℝ) = (10 : ℝ) ^ (E j t) := by
  rw [E_succ]; push_cast; rfl

theorem E1_cast_eq_ten_pow (t : ℕ) : ((E 1 t : ℕ) : ℝ) = (10 : ℝ) ^ t := by
  rw [E_one]; push_cast; rfl

theorem E_pos : ∀ j t : ℕ, 0 < t → 0 < E j t
  | 0, _, ht => ht
  | j + 1, t, _ => by rw [E_succ]; exact Nat.pow_pos (by norm_num)

theorem three_mul_ten_pow_le_E2 (k : ℕ) : 3 * 10 ^ k ≤ E 2 (k + 1) := by
  have h1 : 3 * 10 ^ k ≤ 10 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h2 : E 1 (k + 1) ≤ E 2 (k + 1) := (E_lt_E_succ 1 (k + 1)).le
  exact le_trans h1 h2

theorem nat_cast_ten_pow (n : ℕ) : ((10 ^ n : ℕ) : ℝ) = (10 : ℝ) ^ n := by push_cast; rfl

theorem nat_pow_le_ten_pow {m n : ℕ} (h : m ≤ n) : 10 ^ m ≤ 10 ^ n :=
  Nat.pow_le_pow_right (by norm_num) h

theorem E1_pos (k : ℕ) : (0 : ℝ) < (E 1 k : ℝ) :=
  Nat.cast_pos.mpr (by rw [E_one]; exact Nat.pow_pos (by norm_num))

theorem E1_nonneg (k : ℕ) : (0 : ℝ) ≤ (E 1 k : ℝ) := (E1_pos k).le

theorem E1_add (a b : ℕ) : (E 1 (a + b) : ℝ) = (E 1 a : ℝ) * (E 1 b : ℝ) := by
  have : E 1 (a + b) = E 1 a * E 1 b := by rw [E_one, E_one, E_one, pow_add]
  exact_mod_cast this

theorem E1_mul_pow (a b : ℕ) : ((E 1 a : ℝ)) ^ b = (E 1 (a * b) : ℝ) := by
  have : (E 1 a) ^ b = E 1 (a * b) := by rw [E_one, E_one, pow_mul]
  exact_mod_cast this

theorem E1_mono {a b : ℕ} (h : a ≤ b) : (E 1 a : ℝ) ≤ (E 1 b : ℝ) :=
  Nat.cast_le.mpr (by rw [E_one, E_one]; exact nat_pow_le_ten_pow h)

/-! ### Support bound `d < N^{32/100}` for every admissible atom -/

theorem deepColumn_N0_eq : deepColumn.N₀ = E 7 14000 := rfl
theorem deepColumn_alpha_eq : deepColumn.α = 1 / (10 : ℝ) ^ 320 := rfl
theorem deepColumn_zeta_eq : deepColumn.ζ = 1 / (10 : ℝ) ^ 400 := rfl
theorem deepColumn_K_eq : deepColumn.K = (2 : ℝ) ^ (deepColumn.mmax + 14) := rfl
theorem deepColumn_F_eq : deepColumn.F = (10 : ℝ) ^ ((10 : ℕ) ^ 13007) := rfl

theorem deepColumn_alpha_eq_inv_E1 : deepColumn.α = 1 / (E 1 320 : ℝ) := by
  rw [deepColumn_alpha_eq]
  generalize (320 : ℕ) = k
  rw [E1_cast_eq_ten_pow k]

theorem deepColumn_zeta_eq_inv_E1 : deepColumn.ζ = 1 / (E 1 400 : ℝ) := by
  rw [deepColumn_zeta_eq]
  generalize (400 : ℕ) = k
  rw [E1_cast_eq_ten_pow k]

theorem deepN0_ge_ten : 10 ≤ deepColumn.N₀ := by
  rw [deepColumn_N0_eq]
  have h1 : E 1 14000 ≤ E 7 14000 := E_mono_index (by norm_num) 14000
  have h2 : E 0 14000 ≤ E 1 14000 := (E_lt_E_succ 0 14000).le
  have h0 : 10 ≤ E 0 14000 := by change 10 ≤ 14000; omega
  exact le_trans h0 (le_trans h2 h1)

theorem log_deep_ge {N : ℕ} (hN : deepColumn.N₀ ≤ N) : (10 : ℝ) ^ 50 < Real.log N :=
  lt_trans E6_gt (log_gt_E6 hN)

theorem log_deep_gt_1000 {N : ℕ} (hN : deepColumn.N₀ ≤ N) : (1000 : ℝ) < Real.log N := by
  have h50 : (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 50 := ten_pow_mono (by omega)
  have h3 : (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
  have hlog := log_deep_ge hN
  linarith only [h50, h3, hlog]

theorem deep_zeta_pos : 0 < deepColumn.ζ := by
  rw [deepColumn_zeta_eq]
  generalize (400 : ℕ) = n
  exact div_pos one_pos (ten_pow_pos n)

theorem deep_zeta_le : deepColumn.ζ ≤ (1 : ℝ) / 10000 := by
  rw [deepColumn_zeta_eq]
  have hpow : (10 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 400 := ten_pow_mono (by omega)
  have h104 : (10000 : ℝ) = (10 : ℝ) ^ 4 := by norm_num
  rw [h104]
  generalize (400 : ℕ) = n at hpow ⊢
  exact one_div_le_one_div_of_le (ten_pow_pos 4) hpow

/-- Generic version with abstract `ζ, K` so no tactic unfolds huge exponents. -/
theorem admissible_eval_ne_zero_bounds_aux {a : ModAtom} {N d : ℕ} {ζ K : ℝ}
    (hN10 : 10 ≤ N) (hlogN : (1000 : ℝ) < Real.log N)
    (hζpos : 0 < ζ) (hζle : ζ ≤ (1 : ℝ) / 10000) (hK1 : (1 : ℝ) ≤ K)
    (hadm : a.Admissible N ζ K) (hd : a.eval d ≠ 0) :
    1 ≤ d ∧ (d : ℝ) < (N : ℝ) ^ (32 / 100 : ℝ) ∧ d.Coprime N := by
  unfold ModAtom.eval tripleConv at hd
  have hconv : ∑ qe ∈ d.divisorsAntidiagonal, a.γ₁ qe.1 *
      ∑ sr ∈ qe.2.divisorsAntidiagonal, a.γ₂ sr.1 * a.γ₃ sr.2 ≠ 0 := right_ne_zero_of_mul hd
  obtain ⟨qe, hqe, hqe_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hconv
  have h1ne : a.γ₁ qe.1 ≠ 0 := left_ne_zero_of_mul hqe_ne
  obtain ⟨sr, hsr, hsr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hqe_ne)
  have h2ne : a.γ₂ sr.1 ≠ 0 := left_ne_zero_of_mul hsr_ne
  have h3ne : a.γ₃ sr.2 ≠ 0 := right_ne_zero_of_mul hsr_ne
  have hd_eq : qe.1 * (sr.1 * sr.2) = d := by
    rw [(Nat.mem_divisorsAntidiagonal.mp hsr).1, (Nat.mem_divisorsAntidiagonal.mp hqe).1]
  obtain ⟨hq_dy, hq_cop⟩ := hadm.supp₁ qe.1 h1ne
  obtain ⟨hs_dy, hs_cop⟩ := hadm.supp₂ sr.1 h2ne
  obtain ⟨hr_dy, hr_cop⟩ := hadm.supp₃ sr.2 h3ne
  obtain ⟨hQhalf, _, hqlt, hq1⟩ := mem_dyadic_bounds hq_dy
  obtain ⟨hShalf, _, hslt, hs1⟩ := mem_dyadic_bounds hs_dy
  obtain ⟨hRhalf, _, hrlt, hr1⟩ := mem_dyadic_bounds hr_dy
  have hd1 : 1 ≤ d := by
    rw [← hd_eq]
    exact Nat.mul_pos hq1 (Nat.mul_pos hs1 hr1)
  have hdcop : d.Coprime N := by
    rw [← hd_eq]
    exact hq_cop.mul_left (hs_cop.mul_left hr_cop)
  have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN10R]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN10R]
  have hden1 : (1 : ℝ) ≤ K * (1 + Real.log N) ^ 12 := by
    have h1 : (1 : ℝ) ≤ (1 + Real.log N) ^ 12 := one_le_pow₀ (by linarith only [hlogN])
    nlinarith only [hK1, h1]
  have hxlo : (N : ℝ) / (K * (1 + Real.log N) ^ 12) ≤ (N : ℝ) :=
    div_le_self hNpos.le hden1
  have hxhi : (N : ℝ) ≤ K * (N : ℝ) := by nlinarith only [hK1, hNpos]
  have hζsmall : 2 * ζ ≤ 1 / 3 + ζ / 2 := by linarith only [hζle]
  have hR1 := hadm.ranges (N : ℝ) ((N : ℝ) ^ (2 * ζ)) hxlo hxhi le_rfl
    (Real.rpow_le_rpow_of_exponent_le hN1 hζsmall)
  have hQlt : a.Q < (N : ℝ) ^ (2 * ζ) := by
    have hneg : (N : ℝ) ^ (-(ζ / 2000)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [hζpos])
    have hUpos : 0 < (N : ℝ) ^ (2 * ζ) := Real.rpow_pos_of_pos hNpos _
    calc a.Q < (N : ℝ) ^ (2 * ζ) * (N : ℝ) ^ (-(ζ / 2000)) := hR1.1
      _ ≤ (N : ℝ) ^ (2 * ζ) * 1 := mul_le_mul_of_nonneg_left hneg hUpos.le
      _ = (N : ℝ) ^ (2 * ζ) := mul_one _
  have hR2 := hadm.ranges (N : ℝ) ((N : ℝ) ^ (1 / 3 + ζ / 2)) hxlo hxhi
    (Real.rpow_le_rpow_of_exponent_le hN1 hζsmall) le_rfl
  have hSR2 : a.S * a.R ^ 2 < (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h2 := hR2.2.1
    have hpow : ((N : ℝ) ^ (1 / 3 + ζ / 2)) ^ 2 = (N : ℝ) ^ (2 / 3 + ζ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
    rw [hpow] at h2
    have hlt1 : (N : ℝ) ^ (1 - 8 * (ζ / 2000)) ≤ (N : ℝ) ^ (1 + ζ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hζpos])
    have hmul : (N : ℝ) ^ (2 / 3 + ζ) * (a.S * a.R ^ 2) <
        (N : ℝ) ^ (2 / 3 + ζ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hsum : (N : ℝ) ^ (2 / 3 + ζ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 + ζ) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      rw [hsum]
      calc (N : ℝ) ^ (2 / 3 + ζ) * (a.S * a.R ^ 2)
          = (N : ℝ) ^ (2 / 3 + ζ) * a.S * a.R ^ 2 := by ring
        _ < (N : ℝ) ^ (1 - 8 * (ζ / 2000)) := h2
        _ ≤ (N : ℝ) ^ (1 + ζ) := hlt1
    exact lt_of_mul_lt_mul_left hmul (Real.rpow_pos_of_pos hNpos _).le
  have hS5 : a.S ^ 5 < 8 * (N : ℝ) ^ (139 / 96 : ℝ) := by
    have h3 := hR2.2.2.1
    have hQR2 : (1 : ℝ) / 8 < a.Q * a.R ^ 2 := by nlinarith only [hQhalf, hRhalf]
    have hsum1 : (N : ℝ) ^ θKS * (N : ℝ) ^ (1 / 3 + ζ / 2) = (N : ℝ) ^ (53 / 96 + ζ / 2) := by
      rw [← Real.rpow_add hNpos]; unfold θKS; congr 1; ring
    have hsum2 : (N : ℝ) ^ (53 / 96 + ζ / 2) * (N : ℝ) ^ (139 / 96 : ℝ) = (N : ℝ) ^ (2 + ζ / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hle2 : (N : ℝ) ^ (2 - 15 * (ζ / 2000)) ≤ (N : ℝ) ^ (2 + ζ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hζpos])
    have hQSR : a.Q * a.S ^ 5 * a.R ^ 2 < (N : ℝ) ^ (139 / 96 : ℝ) := by
      have hmul : (N : ℝ) ^ (53 / 96 + ζ / 2) * (a.Q * a.S ^ 5 * a.R ^ 2) <
          (N : ℝ) ^ (53 / 96 + ζ / 2) * (N : ℝ) ^ (139 / 96 : ℝ) := by
        rw [hsum2]
        calc (N : ℝ) ^ (53 / 96 + ζ / 2) * (a.Q * a.S ^ 5 * a.R ^ 2)
            = (N : ℝ) ^ θKS * (N : ℝ) ^ (1 / 3 + ζ / 2) * a.Q * a.S ^ 5 * a.R ^ 2 := by
              rw [← hsum1]; ring
          _ < (N : ℝ) ^ (2 - 15 * (ζ / 2000)) := h3
          _ ≤ (N : ℝ) ^ (2 + ζ / 2) := hle2
      exact lt_of_mul_lt_mul_left hmul (Real.rpow_pos_of_pos hNpos _).le
    have hS5pos : 0 < a.S ^ 5 := pow_pos (by linarith only [hShalf]) 5
    have hlt := mul_lt_mul_of_pos_right hQR2 hS5pos
    have hcomm : (a.Q * a.R ^ 2) * a.S ^ 5 = a.Q * a.S ^ 5 * a.R ^ 2 := by ring
    linarith only [hlt, hcomm, hQSR]
  have hSR : a.S * a.R < 2 * (N : ℝ) ^ (315 / 1000 : ℝ) := by
    have hpow10 : (a.S * a.R) ^ 10 < (2 * (N : ℝ) ^ (315 / 1000 : ℝ)) ^ 10 := by
      have hid : (a.S * a.R) ^ 10 = (a.S * a.R ^ 2) ^ 5 * a.S ^ 5 := by ring
      have hA : (a.S * a.R ^ 2) ^ 5 < ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 5 :=
        pow_lt_pow_left₀ hSR2 (by positivity) (by decide)
      have hB : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 5 = (N : ℝ) ^ (5 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hC1 : ((N : ℝ) ^ (315 / 1000 : ℝ)) ^ (10 : ℕ) = (N : ℝ) ^ (315 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hC : (2 * (N : ℝ) ^ (315 / 1000 : ℝ)) ^ (10 : ℕ) = 1024 * (N : ℝ) ^ (315 / 100 : ℝ) := by
        rw [mul_pow, hC1]; norm_num
      have hNpow : (N : ℝ) ^ (299 / 96 : ℝ) ≤ (N : ℝ) ^ (315 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      rw [hid, hC]
      calc (a.S * a.R ^ 2) ^ 5 * a.S ^ 5
          < (N : ℝ) ^ (5 / 3 : ℝ) * (8 * (N : ℝ) ^ (139 / 96 : ℝ)) := by
            rw [← hB]
            exact mul_lt_mul'' hA hS5 (by positivity) (by positivity)
        _ = 8 * ((N : ℝ) ^ (5 / 3 : ℝ) * (N : ℝ) ^ (139 / 96 : ℝ)) := by ring
        _ = 8 * (N : ℝ) ^ (299 / 96 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ 8 * (N : ℝ) ^ (315 / 100 : ℝ) := mul_le_mul_of_nonneg_left hNpow (by norm_num)
        _ < 1024 * (N : ℝ) ^ (315 / 100 : ℝ) := by
            have hpos := Real.rpow_pos_of_pos hNpos (315 / 100 : ℝ)
            linarith only [hpos]
    by_contra h
    push Not at h
    have h10 := pow_le_pow_left₀ (by positivity) h 10
    linarith only [h10, hpow10]
  have hd_cast : (d : ℝ) = (qe.1 : ℝ) * ((sr.1 : ℝ) * (sr.2 : ℝ)) := by exact_mod_cast hd_eq.symm
  have hd_lt1 : (d : ℝ) < 16 * (N : ℝ) ^ (315 / 1000 + 2 * ζ) := by
    have hsr_lt : (sr.1 : ℝ) * (sr.2 : ℝ) < 4 * (a.S * a.R) := by
      calc (sr.1 : ℝ) * (sr.2 : ℝ) < (2 * a.S) * (2 * a.R) :=
            mul_lt_mul'' hslt hrlt (by positivity) (by positivity)
        _ = 4 * (a.S * a.R) := by ring
    have hqsr_lt : (qe.1 : ℝ) * ((sr.1 : ℝ) * (sr.2 : ℝ)) < (2 * a.Q) * (4 * (a.S * a.R)) :=
      mul_lt_mul'' hqlt hsr_lt (by positivity) (by positivity)
    have hQSR_lt : a.Q * (a.S * a.R) < (N : ℝ) ^ (2 * ζ) * (2 * (N : ℝ) ^ (315 / 1000 : ℝ)) :=
      mul_lt_mul'' hQlt hSR (by positivity) (by positivity)
    rw [hd_cast]
    calc (qe.1 : ℝ) * ((sr.1 : ℝ) * (sr.2 : ℝ))
        < 8 * (a.Q * (a.S * a.R)) := by linarith only [hqsr_lt]
      _ < 8 * ((N : ℝ) ^ (2 * ζ) * (2 * (N : ℝ) ^ (315 / 1000 : ℝ))) := by linarith only [hQSR_lt]
      _ = 16 * ((N : ℝ) ^ (315 / 1000 : ℝ) * (N : ℝ) ^ (2 * ζ)) := by ring
      _ = 16 * (N : ℝ) ^ (315 / 1000 + 2 * ζ) := by rw [← Real.rpow_add hNpos]
  have h16 : (16 : ℝ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos]
    have h16e : (16 : ℝ) ≤ Real.exp 4 := by
      have he := Real.exp_one_gt_d9
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have hpow : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 4
      have hnum : (16 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
      linarith only [hpow, hnum]
    exact le_trans h16e (Real.exp_le_exp.mpr (by linarith only [hlogN]))
  have hd_lt : (d : ℝ) < (N : ℝ) ^ (32 / 100 : ℝ) := by
    calc (d : ℝ) < 16 * (N : ℝ) ^ (315 / 1000 + 2 * ζ) := hd_lt1
      _ ≤ (N : ℝ) ^ (4 / 1000 : ℝ) * (N : ℝ) ^ (315 / 1000 + 2 * ζ) :=
          mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (4 / 1000 + (315 / 1000 + 2 * ζ)) := by rw [← Real.rpow_add hNpos]
      _ ≤ (N : ℝ) ^ (32 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hζle])
  exact ⟨hd1, hd_lt, hdcop⟩

theorem deepColumn_K_ge_one : (1 : ℝ) ≤ deepColumn.K := by
  rw [deepColumn_K_eq]
  generalize (deepColumn.mmax + 14 : ℕ) = n
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem admissible_eval_ne_zero_bounds {a : ModAtom} {N d : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hadm : a.Admissible N deepColumn.ζ deepColumn.K)
    (hd : a.eval d ≠ 0) :
    1 ≤ d ∧ (d : ℝ) < (N : ℝ) ^ (32 / 100 : ℝ) ∧ d.Coprime N := by
  have h10 := le_trans deepN0_ge_ten hN
  have hL := log_deep_gt_1000 hN
  rw [deepColumn_zeta_eq_inv_E1] at hadm
  have hζ1 : (0 : ℝ) < 1 / (E 1 400 : ℝ) := div_pos one_pos (E1_pos 400)
  have hζ2 : (1 : ℝ) / (E 1 400 : ℝ) ≤ 1 / 10000 := by
    have h4 : (10000 : ℝ) ≤ (E 1 400 : ℝ) := by
      have : 10000 ≤ E 1 400 := by
        rw [E_one]
        exact le_trans (by norm_num : 10000 ≤ 10 ^ 4) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hKeq : deepColumn.K = (2 : ℝ) ^ (deepColumn.mmax + 14) := deepColumn_K_eq
  obtain ⟨kK, hkK⟩ : ∃ k : ℕ, k = deepColumn.mmax + 14 := ⟨_, rfl⟩
  rw [hKeq, ← hkK] at hadm
  have hK1 : (1 : ℝ) ≤ (2 : ℝ) ^ kK := one_le_pow₀ (by norm_num)
  exact admissible_eval_ne_zero_bounds_aux h10 hL hζ1 hζ2 hK1 hadm hd

theorem lam_ne_zero_bounds (C : PPChart) {N d : ℕ}
    (hN : deepColumn.N₀ ≤ N)
    (hadm : ∀ a ∈ C.atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hd : C.lam d ≠ 0) :
    1 ≤ d ∧ (d : ℝ) < (N : ℝ) ^ (32 / 100 : ℝ) ∧ d.Coprime N := by
  unfold PPChart.lam at hd
  have hex : ∃ x ∈ C.atoms.map (fun a => a.eval d), x ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (List.sum_eq_zero h)
  obtain ⟨_, hmem, hne⟩ := hex
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
  exact admissible_eval_ne_zero_bounds hN (hadm a ha) hne

/-! ### Elementary arithmetic helpers -/

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  have h : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd.1
      exact Finset.mem_image.mpr ⟨(u, v),
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩, Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩
    calc (a * b).divisors.card
        ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
      _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
      _ = a.divisors.card * b.divisors.card := Finset.card_product _ _
  exact_mod_cast h

theorem sum_divisors_tau_sq_le {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, tau d ^ 2 ≤ tau n ^ 3 := by
  have hle : ∀ d ∈ n.divisors, tau d ^ 2 ≤ tau n ^ 2 := by
    intro d hd
    have hsub : d.divisors ⊆ n.divisors := by
      intro x hx
      rw [Nat.mem_divisors] at hx hd ⊢
      exact ⟨hx.1.trans hd.1, hn⟩
    have h1 : tau d ≤ tau n := by unfold tau; exact_mod_cast Finset.card_le_card hsub
    have h0 : 0 ≤ tau d := by unfold tau; positivity
    exact pow_le_pow_left₀ h0 h1 2
  calc ∑ d ∈ n.divisors, tau d ^ 2
      ≤ ∑ _d ∈ n.divisors, tau n ^ 2 := Finset.sum_le_sum hle
    _ = tau n * tau n ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    _ = tau n ^ 3 := by ring

private theorem prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ}
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (not_le.mpr hp.one_lt)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- Number of ordered `m`-tuples of primes whose product is `P` is at most `m!`. -/
theorem card_prime_tuples_prod_eq_le (m P : ℕ) (S : Finset (Fin m → ℕ))
    (hS : ∀ f ∈ S, (∀ i, (f i).Prime) ∧ ∏ i, f i = P) :
    S.card ≤ m.factorial := by
  induction m generalizing P with
  | zero =>
    calc S.card ≤ (Finset.univ : Finset (Fin 0 → ℕ)).card := Finset.card_le_univ S
      _ = 1 := by simp
      _ = (0 : ℕ).factorial := rfl
  | succ m ih =>
    by_cases hSne : S.Nonempty
    · obtain ⟨f₀, hf₀⟩ := hSne
      have hP0 : P ≠ 0 := by
        rw [← (hS f₀ hf₀).2]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => ((hS f₀ hf₀).1 i).ne_zero
      have hpf_sub : P.primeFactors ⊆ Finset.univ.image f₀ := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ ∏ i, f₀ i := by rw [(hS f₀ hf₀).2]; exact Nat.dvd_of_mem_primeFactors hp
        obtain ⟨i, _, hpi⟩ := prime_dvd_finset_prod hpr hdvd
        have heq : p = f₀ i := (Nat.prime_dvd_prime_iff_eq hpr ((hS f₀ hf₀).1 i)).mp hpi
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩
      have hpf_card : P.primeFactors.card ≤ m + 1 := by
        calc P.primeFactors.card ≤ (Finset.univ.image f₀).card := Finset.card_le_card hpf_sub
          _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
          _ = m + 1 := by simp
      have hpart : S.card = ∑ p ∈ P.primeFactors, (S.filter (fun f => f 0 = p)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext f
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hf
            refine ⟨f 0, ?_, hf, rfl⟩
            refine Nat.mem_primeFactors.mpr ⟨(hS f hf).1 0, ?_, hP0⟩
            rw [← (hS f hf).2]
            exact Finset.dvd_prod_of_mem f (Finset.mem_univ 0)
          · rintro ⟨_, _, hf, _⟩; exact hf
        · intro p _ q _ hpq
          exact Finset.disjoint_filter.mpr fun f _ h1 h2 => hpq (h1.symm.trans h2)
      have hfiber : ∀ p ∈ P.primeFactors, (S.filter (fun f => f 0 = p)).card ≤ m.factorial := by
        intro p hp
        have hpp : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        let T := (S.filter (fun f => f 0 = p)).image (fun f (j : Fin m) => f j.succ)
        have hcard_eq : (S.filter (fun f => f 0 = p)).card = T.card := by
          symm
          apply Finset.card_image_of_injOn
          intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.mp hf₁).2
          have h2 := (Finset.mem_filter.mp hf₂).2
          funext i
          refine Fin.cases ?_ ?_ i
          · exact h1.trans h2.symm
          · intro j; exact congrFun heq j
        rw [hcard_eq]
        apply ih (P / p) T
        intro g hg
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hfS, hf0⟩ := Finset.mem_filter.mp hf
        refine ⟨fun j => (hS f hfS).1 j.succ, ?_⟩
        have hprod := (hS f hfS).2
        rw [Fin.prod_univ_succ, hf0] at hprod
        exact (Nat.mul_right_inj hpp.ne').mp
          (by rw [hprod, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)])
      rw [hpart]
      calc ∑ p ∈ P.primeFactors, (S.filter (fun f => f 0 = p)).card
          ≤ ∑ _p ∈ P.primeFactors, m.factorial := Finset.sum_le_sum hfiber
        _ = P.primeFactors.card * m.factorial := by simp
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ hpf_card
        _ = (m + 1).factorial := rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact Nat.zero_le _

theorem sum_inv_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log N := by
  have hh : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_congr rfl fun n _ => by rw [one_div]
  rw [hh]
  exact harmonic_le_one_add_log N

/-- `d ≤ φ(d) · τ(d)` for every `d : ℕ`. -/
theorem le_totient_mul_tau (d : ℕ) : (d : ℝ) ≤ (Nat.totient d : ℝ) * tau d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd0 : d ≠ 0 := hd.ne'
  have h1 : (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors d)
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have htau : tau d = ∏ p ∈ d.primeFactors, ((d.factorization p : ℝ) + 1) := by
    unfold tau; rw [Nat.card_divisors hd0]; push_cast; rfl
  have hprod_le : ∏ p ∈ d.primeFactors, (p : ℝ) ≤
      (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) * tau d := by
    rw [htau, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos; positivity) (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hfac : 1 ≤ d.factorization p := by
      have hmem := Nat.mem_primeFactors.mp hp
      exact Nat.Prime.factorization_pos_of_dvd hmem.1 hd0 hmem.2.1
    have hfacR : (1 : ℝ) ≤ (d.factorization p : ℝ) := by exact_mod_cast hfac
    nlinarith only [hp2, hfacR]
  have hPpos : 0 < ∏ p ∈ d.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hmul : (d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) ≤
      (Nat.totient d : ℝ) * tau d * ∏ p ∈ d.primeFactors, (p : ℝ) := by
    calc (d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ)
        ≤ (d : ℝ) * ((∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) * tau d) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ((d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) * tau d := by ring
      _ = ((Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ)) * tau d := by rw [← h1]
      _ = (Nat.totient d : ℝ) * tau d * ∏ p ∈ d.primeFactors, (p : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hPpos

/-- `τ(d)^k / φ(d) ≤ τ(d)^{k+1} / d` for `d ≥ 1`. -/
theorem tau_pow_div_totient_le {d : ℕ} (hd : 0 < d) (k : ℕ) :
    tau d ^ k / (Nat.totient d : ℝ) ≤ tau d ^ (k + 1) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hφR : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [div_le_div_iff₀ hφR hdR, pow_succ]
  have hle := le_totient_mul_tau d
  have hnn : 0 ≤ tau d ^ k := by unfold tau; positivity
  have hmul := mul_le_mul_of_nonneg_left hle hnn
  linarith only [hmul, show tau d ^ k * ((Nat.totient d : ℝ) * tau d) =
    tau d ^ k * tau d * (Nat.totient d : ℝ) by ring]

/-! ### Higher-order divisor function `divK r n = d_r(n)` and moment bounds -/

/-- `divK r n` is the `r`-fold Dirichlet convolution of `1` (`d_r(n)`), defined recursively. -/
def divK : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | r + 1, n => ∑ ab ∈ n.divisorsAntidiagonal, divK r ab.2

theorem divK_zero_eq (n : ℕ) : divK 0 n = if n = 1 then 1 else 0 := rfl

theorem divK_succ_eq (r n : ℕ) :
    divK (r + 1) n = ∑ ab ∈ n.divisorsAntidiagonal, divK r ab.2 := rfl

theorem divK_zero_right : ∀ r : ℕ, divK r 0 = 0
  | 0 => by simp [divK]
  | r + 1 => by simp [divK]

theorem divK_one_eq (n : ℕ) : divK 1 n = if n = 0 then 0 else 1 := by
  rw [divK_succ_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne']
    have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn.ne'⟩
    rw [Finset.sum_eq_single (n, 1)]
    · simp [divK]
    · intro ab hab hne
      rw [divK_zero_eq]
      split_ifs with h1
      · exfalso; apply hne
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hab).1
        rw [h1, mul_one] at hmul
        exact Prod.ext hmul h1
      · rfl
    · intro h; exact absurd hmem h

theorem divK_two_eq (n : ℕ) : divK 2 n = n.divisors.card := by
  rw [divK_succ_eq]
  have h1 : ∀ ab ∈ n.divisorsAntidiagonal, divK 1 ab.2 = 1 := by
    intro ab hab
    have hne : ab.2 ≠ 0 := by
      intro h0
      have hmem := Nat.mem_divisorsAntidiagonal.mp hab
      rw [h0, mul_zero] at hmem
      exact hmem.2 hmem.1.symm
    rw [divK_one_eq, ite_eq_right hne]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_divisorsAntidiagonal_eq n

theorem divK_two_cast (n : ℕ) : (divK 2 n : ℝ) = tau n := by
  rw [divK_two_eq]; rfl

theorem divK_add (r s n : ℕ) :
    divK (r + s) n = ∑ ab ∈ n.divisorsAntidiagonal, divK r ab.1 * divK s ab.2 := by
  induction r generalizing n with
  | zero =>
    rw [zero_add]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [divK_zero_right]
    · rw [Finset.sum_eq_single (1, n)]
      · simp [divK]
      · intro ab hab hne
        rw [divK_zero_eq]
        split_ifs with h1
        · exfalso; apply hne
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hab).1
          rw [h1, one_mul] at hmul
          exact Prod.ext h1 hmul
        · simp
      · intro h; exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, hn.ne'⟩) h
  | succ r ih =>
    rw [Nat.succ_add, divK_succ_eq]
    have hL : ∑ ab ∈ n.divisorsAntidiagonal, divK (r + s) ab.2 =
        ∑ ab ∈ n.divisorsAntidiagonal, ∑ cd ∈ ab.2.divisorsAntidiagonal, divK r cd.1 * divK s cd.2 :=
      Finset.sum_congr rfl fun ab _ => ih ab.2
    rw [hL]
    have hR : ∑ uv ∈ n.divisorsAntidiagonal, divK (r + 1) uv.1 * divK s uv.2 =
        ∑ uv ∈ n.divisorsAntidiagonal, ∑ xy ∈ uv.1.divisorsAntidiagonal, divK r xy.2 * divK s uv.2 := by
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [divK_succ_eq, Finset.sum_mul]
    rw [hR]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p => ⟨(p.1.1 * p.2.1, p.2.2), (p.1.1, p.2.1)⟩)
        (fun q => ⟨(q.2.1, q.2.2 * q.1.2), (q.2.2, q.1.2)⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
        refine Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn.ne'⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, ?_⟩⟩
        · rw [mul_assoc, hp.2.1, hp.1.1]
        · intro h0
          dsimp only at h0
          have : p.1.1 * p.2.1 * p.2.2 = 0 := by rw [h0, zero_mul]
          rw [mul_assoc, hp.2.1, hp.1.1] at this
          exact hn.ne' this
      · intro q hq
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hq
        refine Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn.ne'⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, ?_⟩⟩
        · rw [← mul_assoc, hq.2.1, hq.1.1]
        · intro h0
          dsimp only at h0
          have : q.2.1 * (q.2.2 * q.1.2) = 0 := by rw [h0, mul_zero]
          rw [← mul_assoc, hq.2.1, hq.1.1] at this
          exact hn.ne' this
      · intro p hp
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
        ext <;> simp [hp.2.1]
      · intro q hq
        simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hq
        ext <;> simp [hq.2.1]
      · intro _ _; rfl

/-- Canonical Riesz refinement for `x * y = u * v` (with `u * v ≠ 0`):
maps `(x, y)` into `u.divisorsAntidiagonal ×ˢ v.divisorsAntidiagonal` with `w11 * w21 = x`
and `w12 * w22 = y`. -/
private theorem divK_submul (r : ℕ) : ∀ u v : ℕ, divK r (u * v) ≤ divK r u * divK r v := by
  induction r with
  | zero =>
    intro u v
    simp only [divK_zero_eq]
    by_cases h : u * v = 1
    · have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right h
      have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left h
      subst hu1; subst hv1; simp
    · simp [h]
  | succ r ih =>
    intro u v
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp [divK_zero_right]
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp [divK_zero_right]
    have huv0 : u * v ≠ 0 := mul_ne_zero hu.ne' hv.ne'
    rw [divK_succ_eq, divK_succ_eq, divK_succ_eq, Finset.sum_mul_sum, ← Finset.sum_product']
    let φ : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun xy =>
      let g := Nat.gcd xy.1 u
      ((g, u / g), (xy.1 / g, v / (xy.1 / g)))
    have hprop : ∀ xy ∈ (u * v).divisorsAntidiagonal,
        φ xy ∈ u.divisorsAntidiagonal ×ˢ v.divisorsAntidiagonal ∧
        (φ xy).1.1 * (φ xy).2.1 = xy.1 ∧ (φ xy).1.2 * (φ xy).2.2 = xy.2 := by
      intro xy hxy
      have hmul : xy.1 * xy.2 = u * v := (Nat.mem_divisorsAntidiagonal.mp hxy).1
      have hx0 : xy.1 ≠ 0 := fun h0 => huv0 (by rw [← hmul, h0, zero_mul])
      set g := Nat.gcd xy.1 u
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hu
      have hgu : g ∣ u := Nat.gcd_dvd_right xy.1 u
      have hgx : g ∣ xy.1 := Nat.gcd_dvd_left xy.1 u
      have h1 : g * (u / g) = u := Nat.mul_div_cancel' hgu
      have h2 : g * (xy.1 / g) = xy.1 := Nat.mul_div_cancel' hgx
      have hcop : (xy.1 / g).Coprime (u / g) := Nat.coprime_div_gcd_div_gcd hgpos
      have heq_div : (xy.1 / g) * xy.2 = (u / g) * v := by
        apply Nat.eq_of_mul_eq_mul_left hgpos
        calc g * ((xy.1 / g) * xy.2) = (g * (xy.1 / g)) * xy.2 := by ring
          _ = xy.1 * xy.2 := by rw [h2]
          _ = u * v := hmul
          _ = (g * (u / g)) * v := by rw [h1]
          _ = g * ((u / g) * v) := by ring
      have hdvd_v : (xy.1 / g) ∣ v :=
        hcop.dvd_of_dvd_mul_left ⟨xy.2, by rw [heq_div]⟩
      have h3 : (xy.1 / g) * (v / (xy.1 / g)) = v := Nat.mul_div_cancel' hdvd_v
      have hx_div_pos : 0 < xy.1 / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hgx) hgpos
      have h4 : (u / g) * (v / (xy.1 / g)) = xy.2 := by
        apply Nat.eq_of_mul_eq_mul_left hx_div_pos
        calc (xy.1 / g) * ((u / g) * (v / (xy.1 / g)))
            = (u / g) * ((xy.1 / g) * (v / (xy.1 / g))) := by ring
          _ = (u / g) * v := by rw [h3]
          _ = (xy.1 / g) * xy.2 := heq_div.symm
      refine ⟨Finset.mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨h1, hu.ne'⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨h3, hv.ne'⟩⟩, h2, h4⟩
    have hinj : Set.InjOn φ ((u * v).divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      have hp' := hprop p hp
      have hq' := hprop q hq
      have hx : p.1 = q.1 := by rw [← hp'.2.1, ← hq'.2.1, heq]
      have hy : p.2 = q.2 := by rw [← hp'.2.2, ← hq'.2.2, heq]
      exact Prod.ext hx hy
    calc ∑ xy ∈ (u * v).divisorsAntidiagonal, divK r xy.2
        ≤ ∑ xy ∈ (u * v).divisorsAntidiagonal, divK r (φ xy).1.2 * divK r (φ xy).2.2 := by
          refine Finset.sum_le_sum fun xy hxy => ?_
          rw [← (hprop xy hxy).2.2]
          exact ih _ _
      _ = ∑ z ∈ (u * v).divisorsAntidiagonal.image φ, divK r z.1.2 * divK r z.2.2 :=
          (Finset.sum_image (f := fun z : (ℕ × ℕ) × (ℕ × ℕ) => divK r z.1.2 * divK r z.2.2) hinj).symm
      _ ≤ ∑ z ∈ u.divisorsAntidiagonal ×ˢ v.divisorsAntidiagonal, divK r z.1.2 * divK r z.2.2 := by
          refine Finset.sum_le_sum_of_subset ?_
          intro z hz
          obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp hz
          exact (hprop xy hxy).1

theorem divK_mul_le (a b n : ℕ) : divK a n * divK b n ≤ divK (a * b) n := by
  induction a generalizing n with
  | zero =>
    simp only [zero_mul, divK_zero_eq]
    split_ifs with h1
    · subst h1
      have : divK b 1 = 1 := by
        induction b with
        | zero => rfl
        | succ b ih => rw [divK_succ_eq]; simp [ih]
      simp [this]
    · simp
  | succ a ih =>
    rw [divK_succ_eq, Finset.sum_mul, Nat.succ_mul, add_comm (a * b) b, divK_add]
    refine Finset.sum_le_sum fun uv huv => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp huv).1
    calc divK a uv.2 * divK b n
        = divK a uv.2 * divK b (uv.1 * uv.2) := by rw [hmul]
      _ ≤ divK a uv.2 * (divK b uv.1 * divK b uv.2) :=
          Nat.mul_le_mul_left _ (divK_submul b uv.1 uv.2)
      _ = divK b uv.1 * (divK a uv.2 * divK b uv.2) := by ring
      _ ≤ divK b uv.1 * divK (a * b) uv.2 := Nat.mul_le_mul_left _ (ih uv.2)

theorem tau_pow_le_divK {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : tau n ^ r ≤ (divK (2 ^ r) n : ℝ) := by
  have h : n.divisors.card ^ r ≤ divK (2 ^ r) n := by
    induction r, hr using Nat.le_induction with
    | base =>
      simp only [pow_one, divK_two_eq, le_refl]
    | succ r _ ih =>
      rw [pow_succ, pow_succ]
      calc n.divisors.card ^ r * n.divisors.card
          = n.divisors.card ^ r * divK 2 n := by rw [divK_two_eq]
        _ ≤ divK (2 ^ r) n * divK 2 n := Nat.mul_le_mul_right _ ih
        _ ≤ divK (2 ^ r * 2) n := divK_mul_le (2 ^ r) 2 n
  unfold tau
  exact_mod_cast h

theorem sum_divK_div_le (r : ℕ) : ∀ M : ℕ,
    ∑ n ∈ Finset.Icc 1 M, (divK r n : ℝ) / (n : ℝ) ≤ (1 + Real.log M) ^ r := by
  induction r with
  | zero =>
    intro M
    simp only [pow_zero]
    by_cases hM : 1 ≤ M
    · have hmem : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
      rw [Finset.sum_eq_single 1]
      · simp [divK_zero_eq]
      · intro n _ hne; simp [divK_zero_eq, hne]
      · intro h; exact absurd hmem h
    · have hemp : Finset.Icc 1 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; norm_num
  | succ r ih =>
    intro M
    have hlognn : 0 ≤ 1 + Real.log M := by have := Real.log_natCast_nonneg M; linarith
    have hstep : ∑ n ∈ Finset.Icc 1 M, (divK (r + 1) n : ℝ) / (n : ℝ) ≤
        (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ Finset.Icc 1 M, (divK r b : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hL : ∑ n ∈ Finset.Icc 1 M, (divK (r + 1) n : ℝ) / (n : ℝ) =
          ∑ p ∈ (Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal),
            (divK r p.2.2 : ℝ) / ((p.2.1 : ℝ) * (p.2.2 : ℝ)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [divK_succ_eq, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hmul : (ab.1 : ℝ) * (ab.2 : ℝ) = (n : ℝ) := by
          exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hab).1
        rw [hmul]
      rw [hL]
      let emb : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun p => p.2
      have hinj : Set.InjOn emb ((Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal) : Set _) := by
        intro p hp q hq heq
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
          Nat.mem_divisorsAntidiagonal] at hp hq
        have h2 : p.2 = q.2 := heq
        have h1 : p.1 = q.1 := by rw [← hp.2.1, ← hq.2.1, h2]
        exact Sigma.ext h1 (heq_of_eq h2)
      have hsub : ((Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal)).image emb ⊆
          Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
        intro ab hab
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hab
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
        have ha1 : 1 ≤ p.2.1 := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hp; exact hp.2.2 hp.2.1.symm
        have hb1 : 1 ≤ p.2.2 := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hp; exact hp.2.2 hp.2.1.symm
        have haM : p.2.1 ≤ M := le_trans (Nat.le_mul_of_pos_right _ hb1) (by rw [hp.2.1]; exact hp.1.2)
        have hbM : p.2.2 ≤ M := le_trans (Nat.le_mul_of_pos_left _ ha1) (by rw [hp.2.1]; exact hp.1.2)
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haM⟩, Finset.mem_Icc.mpr ⟨hb1, hbM⟩⟩
      calc ∑ p ∈ (Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal),
              (divK r p.2.2 : ℝ) / ((p.2.1 : ℝ) * (p.2.2 : ℝ))
          = ∑ ab ∈ ((Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal)).image emb,
              (1 : ℝ) / (ab.1 : ℝ) * ((divK r ab.2 : ℝ) / (ab.2 : ℝ)) := by
            rw [Finset.sum_image (f := fun ab : ℕ × ℕ =>
              (1 : ℝ) / (ab.1 : ℝ) * ((divK r ab.2 : ℝ) / (ab.2 : ℝ))) hinj]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [emb]; ring
        _ ≤ ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
              (1 : ℝ) / (ab.1 : ℝ) * ((divK r ab.2 : ℝ) / (ab.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc ∑ n ∈ Finset.Icc 1 M, (divK (r + 1) n : ℝ) / (n : ℝ)
        ≤ (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 M, (divK r b : ℝ) / (b : ℝ)) := hstep
      _ ≤ (1 + Real.log M) * (1 + Real.log M) ^ r :=
          mul_le_mul (sum_inv_Icc_le M) (ih M)
            (Finset.sum_nonneg fun _ _ => by positivity) hlognn
      _ = (1 + Real.log M) ^ (r + 1) := by rw [pow_succ']

theorem sum_divK_le (r : ℕ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (divK (r + 1) n : ℝ) ≤ (M : ℝ) * (1 + Real.log M) ^ r := by
  have hstep : ∑ n ∈ Finset.Icc 1 M, (divK (r + 1) n : ℝ) ≤
      (M : ℝ) * ∑ b ∈ Finset.Icc 1 M, (divK r b : ℝ) / (b : ℝ) := by
    have hL : ∑ n ∈ Finset.Icc 1 M, (divK (r + 1) n : ℝ) =
        ∑ p ∈ (Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal), (divK r p.2.2 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => by rw [divK_succ_eq, Nat.cast_sum]
    rw [hL]
    let emb : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun p => p.2
    have hinj : Set.InjOn emb ((Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal) : Set _) := by
      intro p hp q hq heq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
        Nat.mem_divisorsAntidiagonal] at hp hq
      have h2 : p.2 = q.2 := heq
      have h1 : p.1 = q.1 := by rw [← hp.2.1, ← hq.2.1, h2]
      exact Sigma.ext h1 (heq_of_eq h2)
    have hsub : ((Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal)).image emb ⊆
        (Finset.Icc 1 M).biUnion (fun b => (Finset.Icc 1 (M / b)).image (fun a => (a, b))) := by
      intro ab hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hab
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
      have ha1 : 1 ≤ p.2.1 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hp; exact hp.2.2 hp.2.1.symm
      have hb1 : 1 ≤ p.2.2 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hp; exact hp.2.2 hp.2.1.symm
      have hbM : p.2.2 ≤ M := le_trans (Nat.le_mul_of_pos_left _ ha1) (by rw [hp.2.1]; exact hp.1.2)
      have ha_div : p.2.1 ≤ M / p.2.2 :=
        (Nat.le_div_iff_mul_le hb1).mpr (by rw [hp.2.1]; exact hp.1.2)
      exact Finset.mem_biUnion.mpr ⟨p.2.2, Finset.mem_Icc.mpr ⟨hb1, hbM⟩,
        Finset.mem_image.mpr ⟨p.2.1, Finset.mem_Icc.mpr ⟨ha1, ha_div⟩, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ)
        (fun b => (Finset.Icc 1 (M / b)).image (fun a => (a, b))) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.snd h2').symm
    calc ∑ p ∈ (Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal), (divK r p.2.2 : ℝ)
        = ∑ ab ∈ ((Finset.Icc 1 M).sigma (fun n => n.divisorsAntidiagonal)).image emb,
            (divK r ab.2 : ℝ) :=
          (Finset.sum_image (f := fun ab : ℕ × ℕ => (divK r ab.2 : ℝ)) hinj).symm
      _ ≤ ∑ ab ∈ (Finset.Icc 1 M).biUnion (fun b => (Finset.Icc 1 (M / b)).image (fun a => (a, b))),
            (divK r ab.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ b ∈ Finset.Icc 1 M, ∑ ab ∈ (Finset.Icc 1 (M / b)).image (fun a => (a, b)),
            (divK r ab.2 : ℝ) := Finset.sum_biUnion hdisj
      _ = ∑ b ∈ Finset.Icc 1 M, ((M / b : ℕ) : ℝ) * (divK r b : ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_image (f := fun ab : ℕ × ℕ => (divK r ab.2 : ℝ))
            (fun _ _ _ _ h => congrArg Prod.fst h)]
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Finset.Icc 1 M, ((M : ℝ) / (b : ℝ)) * (divK r b : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
          have hdiv : ((M / b : ℕ) : ℝ) ≤ (M : ℝ) / (b : ℝ) := Nat.cast_div_le
          exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (M : ℝ) * ∑ b ∈ Finset.Icc 1 M, (divK r b : ℝ) / (b : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  exact le_trans hstep (mul_le_mul_of_nonneg_left (sum_divK_div_le r M) (Nat.cast_nonneg M))

theorem sum_tau_sq_div_totient_log_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, tau d ^ 2 / (Nat.totient d : ℝ) ≤ (1 + Real.log M) ^ 8 := by
  calc ∑ d ∈ Finset.Icc 1 M, tau d ^ 2 / (Nat.totient d : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, tau d ^ 3 / (d : ℝ) :=
        Finset.sum_le_sum fun d hd => tau_pow_div_totient_le (Finset.mem_Icc.mp hd).1 2
    _ ≤ ∑ d ∈ Finset.Icc 1 M, (divK 8 d : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum fun d _ =>
          div_le_div_of_nonneg_right (tau_pow_le_divK (by decide : 1 ≤ 3) d) (Nat.cast_nonneg d)
    _ ≤ (1 + Real.log M) ^ 8 := sum_divK_div_le 8 M

theorem sum_tau_cube_div_totient_log_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, tau d ^ 3 / (Nat.totient d : ℝ) ≤ (1 + Real.log M) ^ 16 := by
  calc ∑ d ∈ Finset.Icc 1 M, tau d ^ 3 / (Nat.totient d : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, tau d ^ 4 / (d : ℝ) :=
        Finset.sum_le_sum fun d hd => tau_pow_div_totient_le (Finset.mem_Icc.mp hd).1 3
    _ ≤ ∑ d ∈ Finset.Icc 1 M, (divK 16 d : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum fun d _ =>
          div_le_div_of_nonneg_right (tau_pow_le_divK (by decide : 1 ≤ 4) d) (Nat.cast_nonneg d)
    _ ≤ (1 + Real.log M) ^ 16 := sum_divK_div_le 16 M

theorem sum_tau_pow_six_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, tau m ^ 6 ≤ (M : ℝ) * (1 + Real.log M) ^ 63 := by
  calc ∑ m ∈ Finset.Icc 1 M, tau m ^ 6
      ≤ ∑ m ∈ Finset.Icc 1 M, (divK 64 m : ℝ) :=
        Finset.sum_le_sum fun m _ => tau_pow_le_divK (by decide : 1 ≤ 6) m
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 63 := sum_divK_le 63 M

theorem sum_tau_pow_twelve_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, tau m ^ 12 ≤ (M : ℝ) * (1 + Real.log M) ^ 4095 := by
  calc ∑ m ∈ Finset.Icc 1 M, tau m ^ 12
      ≤ ∑ m ∈ Finset.Icc 1 M, (divK 4096 m : ℝ) :=
        Finset.sum_le_sum fun m _ => tau_pow_le_divK (by decide : 1 ≤ 12) m
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 4095 := sum_divK_le 4095 M

theorem sum_divK6_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (divK 6 m : ℝ) ^ 2 ≤ (M : ℝ) * (1 + Real.log M) ^ 35 := by
  calc ∑ m ∈ Finset.Icc 1 M, (divK 6 m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, (divK 36 m : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [sq]; exact_mod_cast divK_mul_le 6 6 m
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 35 := sum_divK_le 35 M

theorem sum_divK6_pow_four_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (divK 6 m : ℝ) ^ 4 ≤ (M : ℝ) * (1 + Real.log M) ^ 1295 := by
  calc ∑ m ∈ Finset.Icc 1 M, (divK 6 m : ℝ) ^ 4
      ≤ ∑ m ∈ Finset.Icc 1 M, (divK 1296 m : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h1 : divK 6 m * divK 6 m ≤ divK 36 m := divK_mul_le 6 6 m
        have h2 : divK 36 m * divK 36 m ≤ divK 1296 m := divK_mul_le 36 36 m
        have h3 : (divK 6 m) ^ 4 ≤ divK 1296 m := by
          calc (divK 6 m) ^ 4 = (divK 6 m * divK 6 m) * (divK 6 m * divK 6 m) := by ring
            _ ≤ divK 36 m * divK 36 m := Nat.mul_le_mul h1 h1
            _ ≤ divK 1296 m := h2
        exact_mod_cast h3
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ 1295 := sum_divK_le 1295 M

theorem sum_tau_sq_div_totient_le {M : ℕ} {e : ℝ} (he : 0 < e) :
    ∑ d ∈ Finset.Icc 1 M, tau d ^ 2 / (Nat.totient d : ℝ) ≤
      WP57.divD 3 e * (M : ℝ) ^ e * (1 + Real.log M) := by
  have hDpos : 0 ≤ WP57.divD 3 e := by
    unfold WP57.divD
    have hlt : (2 : ℝ) ^ (-e / 3) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
    exact Real.rpow_nonneg (by linarith only [hlt]) _
  calc ∑ d ∈ Finset.Icc 1 M, tau d ^ 2 / (Nat.totient d : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, tau d ^ 3 / (d : ℝ) :=
        Finset.sum_le_sum fun d hd => tau_pow_div_totient_le (Finset.mem_Icc.mp hd).1 2
    _ ≤ ∑ d ∈ Finset.Icc 1 M, (WP57.divD 3 e * (M : ℝ) ^ e) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdM : d ≤ M := (Finset.mem_Icc.mp hd).2
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have htau3 : tau d ^ 3 ≤ WP57.divD 3 e * (d : ℝ) ^ e := by
          have := WP57.tau_rpow_le (c := 3) (e := e) (by norm_num) he (Nat.pos_iff_ne_zero.mp hd1)
          simpa using this
        have hde : (d : ℝ) ^ e ≤ (M : ℝ) ^ e :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdM) he.le
        have hnum : tau d ^ 3 ≤ WP57.divD 3 e * (M : ℝ) ^ e :=
          le_trans htau3 (mul_le_mul_of_nonneg_left hde hDpos)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hnum hdR.le
    _ = WP57.divD 3 e * (M : ℝ) ^ e * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ WP57.divD 3 e * (M : ℝ) ^ e * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left (sum_inv_Icc_le M) ?_
        exact mul_nonneg hDpos (Real.rpow_nonneg (Nat.cast_nonneg M) e)

/-! ### Explicit upper bound on `log (divD c e)` and deep-column threshold dominance -/

theorem one_sub_two_rpow_neg_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    x / 2 ≤ 1 - (2 : ℝ) ^ (-x) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_hi : Real.log 2 < (70 / 100 : ℝ) := by have := Real.log_two_lt_d9; linarith
  set t := x * Real.log 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by nlinarith only [hx0, hx1, hlog2_hi, ht]
  have hpow : (2 : ℝ) ^ (-x) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; linarith only [ht]
  rw [hpow]
  have hexp : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht0
  have hprod : 1 ≤ Real.exp t * (1 - t + t ^ 2 / 2) := by
    have hpos : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith only [ht0, ht1]
    have h1 : (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) = 1 + t ^ 4 / 4 := by ring
    have h2 : (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) ≤ Real.exp t * (1 - t + t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hexp hpos
    nlinarith only [h1, h2, pow_nonneg ht0 4]
  have hneg : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos t)]
    linarith only [hprod]
  have ht2 : t ^ 2 ≤ t / 2 := by nlinarith only [ht0, ht1]
  nlinarith only [hneg, ht2, hx0, hlog2_lo, ht]

theorem divD_pos {c e : ℝ} (hc : 0 < c) (he : 0 < e) : 0 < WP57.divD c e := by
  unfold WP57.divD
  have hlt : (2 : ℝ) ^ (-e / c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos he hc))
  exact Real.rpow_pos_of_pos (by linarith only [hlt]) _

theorem log_divD_le {c e : ℝ} (hc : 0 < c) (he : 0 < e) (hce : 2 * e ≤ c) :
    Real.log (WP57.divD c e) ≤ c * (2 : ℝ) ^ (c / e) * Real.log (2 * c / e) := by
  unfold WP57.divD
  have hlt : (2 : ℝ) ^ (-e / c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos he hc))
  have hbase : 0 < 1 - (2 : ℝ) ^ (-e / c) := by linarith only [hlt]
  rw [Real.log_rpow hbase]
  have hec_pos : 0 < e / c := div_pos he hc
  have hec_le : e / c ≤ 1 / 2 := by rw [div_le_div_iff₀ hc (by norm_num)]; linarith only [hce]
  have hge : e / (2 * c) ≤ 1 - (2 : ℝ) ^ (-e / c) := by
    have h := one_sub_two_rpow_neg_ge hec_pos hec_le
    rw [show -(e / c) = -e / c by ring, show e / c / 2 = e / (2 * c) by ring] at h
    exact h
  have hlog_inv : -Real.log (1 - (2 : ℝ) ^ (-e / c)) ≤ Real.log (2 * c / e) := by
    have h1 : Real.log (e / (2 * c)) ≤ Real.log (1 - (2 : ℝ) ^ (-e / c)) :=
      Real.log_le_log (by positivity) hge
    have h2 : Real.log (e / (2 * c)) = -Real.log (2 * c / e) := by
      rw [← Real.log_inv, inv_div]
    linarith only [h1, h2]
  have hfl : (⌊(2 : ℝ) ^ (c / e)⌋₊ : ℝ) ≤ (2 : ℝ) ^ (c / e) := Nat.floor_le (by positivity)
  have hbase1 : 1 - (2 : ℝ) ^ (-e / c) ≤ 1 := by
    have h2pos : 0 < (2 : ℝ) ^ (-e / c) := by positivity
    linarith only [h2pos]
  have hneg_nn : 0 ≤ -Real.log (1 - (2 : ℝ) ^ (-e / c)) := by
    have := Real.log_nonpos hbase.le hbase1
    linarith only [this]
  calc -(c * (⌊(2 : ℝ) ^ (c / e)⌋₊ : ℝ)) * Real.log (1 - (2 : ℝ) ^ (-e / c))
      = c * (⌊(2 : ℝ) ^ (c / e)⌋₊ : ℝ) * (-Real.log (1 - (2 : ℝ) ^ (-e / c))) := by ring
    _ ≤ c * (2 : ℝ) ^ (c / e) * Real.log (2 * c / e) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfl hc.le) hlog_inv hneg_nn (by positivity)

theorem log_le_div_of_ge {x c : ℝ} (hc : 0 < c) (hx : 4 * c ^ 2 ≤ x) :
    Real.log x ≤ x / c := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx0.le]; ring
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    linarith only [this]
  have h3 : 2 * Real.sqrt x ≤ x / c := by
    rw [le_div_iff₀ hc]
    have hs : 2 * c ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) hx0.le]
      nlinarith only [hx]
    have hsq := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
    rw [Real.mul_self_sqrt hx0.le] at hsq
    linarith only [hsq]
  linarith only [h1, h2, h3]

/-- Pure `Nat` helper: `E 2 13015 * E 1 400 < E 6 13999`. -/
theorem E2_13015_mul_lt_E6 : E 2 13015 * E 1 400 < E 6 13999 := by
  rw [E_one]
  have hk : 400 < 10 ^ 13015 :=
    lt_of_lt_of_le (by norm_num : 400 < 10 ^ 3) (nat_pow_le_ten_pow (by omega : 3 ≤ 13015))
  have hlt2 : E 2 13015 * 10 ^ 400 < E 2 13016 := E2_mul_pow_lt_E2_succ hk
  have h26 : E 2 13016 ≤ E 6 13016 := E_mono_index (by norm_num) 13016
  have h6 : E 6 13016 < E 6 13999 := E_strictMono 6 (by omega)
  exact lt_trans (lt_of_lt_of_le hlt2 h26) h6

/-- For `N ≥ E 7 14000`, `E 2 13015 < (Real.log N) / (E 1 400 : ℝ)`. -/
theorem E2_13015_lt_log_div {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    (E 2 13015 : ℝ) < Real.log N / (E 1 400 : ℝ) := by
  have hL := log_gt_E6 hN
  have h1R : ((E 2 13015 * E 1 400 : ℕ) : ℝ) < (E 6 13999 : ℝ) :=
    Nat.cast_lt.mpr E2_13015_mul_lt_E6
  have hlt := lt_trans h1R hL
  rw [Nat.cast_mul] at hlt
  exact (lt_div_iff₀ (E1_pos 400)).mpr hlt

/-- Abstract helper for `deep_rpow_dominates` (avoids unfolding `10^330`, `10^345`, `10^400`). -/
private theorem deep_rpow_dominates_aux {N : ℕ} {C e P330 P345 P400 E2val : ℝ} {B : ℕ}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hL10 : (10 : ℝ) < Real.log N)
    (hP330 : 0 < P330) (hP345 : 0 < P345)
    (h345_eq : P345 = (10 : ℝ) ^ 8 * P330 * (10 : ℝ) ^ 7)
    (h400_ge : 2 * P330 ≤ P400)
    (hc_le : 4 * P345 ^ 2 ≤ 1 + Real.log N)
    (hE2 : E2val < Real.log N / P400)
    (hC : 0 < C) (hlogC : Real.log C ≤ E2val)
    (hB : B ≤ 10 ^ 8) (he : 1 / P330 ≤ e) :
    C * (1 + Real.log N) ^ B ≤ (N : ℝ) ^ e := by
  have h1L : 0 < 1 + Real.log N := by linarith only [hL10]
  have hlog1L : Real.log (1 + Real.log N) ≤ (1 + Real.log N) / P345 :=
    log_le_div_of_ge hP345 hc_le
  have hB1 : (B : ℝ) * Real.log (1 + Real.log N) ≤ Real.log N / (2 * P330) := by
    have hBR : (B : ℝ) ≤ (10 : ℝ) ^ 8 := by exact_mod_cast hB
    have h1L2 : 1 + Real.log N ≤ 2 * Real.log N := by linarith only [hL10]
    have hnn : 0 ≤ Real.log (1 + Real.log N) := Real.log_nonneg (by linarith only [hL10])
    have hstep1 : (B : ℝ) * Real.log (1 + Real.log N) ≤
        (10 : ℝ) ^ 8 * ((2 * Real.log N) / P345) := by
      calc (B : ℝ) * Real.log (1 + Real.log N)
          ≤ (10 : ℝ) ^ 8 * Real.log (1 + Real.log N) := mul_le_mul_of_nonneg_right hBR hnn
        _ ≤ (10 : ℝ) ^ 8 * ((1 + Real.log N) / P345) :=
            mul_le_mul_of_nonneg_left hlog1L (by positivity)
        _ ≤ (10 : ℝ) ^ 8 * ((2 * Real.log N) / P345) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1L2 hP345.le) (by positivity)
    rw [h345_eq] at hstep1
    have heq : (10 : ℝ) ^ 8 * (2 * Real.log N / ((10 : ℝ) ^ 8 * P330 * (10 : ℝ) ^ 7)) =
        (2 / (10 : ℝ) ^ 7) * (Real.log N / P330) := by field_simp
    rw [heq] at hstep1
    have hfrac : (2 : ℝ) / (10 : ℝ) ^ 7 ≤ 1 / 2 := by norm_num
    have hq : 0 ≤ Real.log N / P330 := div_nonneg (by linarith only [hL10]) hP330.le
    have hstep2 := mul_le_mul_of_nonneg_right hfrac hq
    have hhalf : (1 / 2 : ℝ) * (Real.log N / P330) = Real.log N / (2 * P330) := by ring
    linarith only [hstep1, hstep2, hhalf]
  have hC1 : Real.log C ≤ Real.log N / (2 * P330) := by
    have hdiv : Real.log N / P400 ≤ Real.log N / (2 * P330) :=
      div_le_div_of_nonneg_left (by linarith only [hL10]) (by positivity) h400_ge
    linarith only [hlogC, hE2, hdiv]
  have hsum : Real.log C + (B : ℝ) * Real.log (1 + Real.log N) ≤ e * Real.log N := by
    have hLdiv : Real.log N / (2 * P330) + Real.log N / (2 * P330) = (1 / P330) * Real.log N := by ring
    have heL : (1 / P330) * Real.log N ≤ e * Real.log N :=
      mul_le_mul_of_nonneg_right he (by linarith only [hL10])
    linarith only [hC1, hB1, hLdiv, heL]
  have hLHS : C * (1 + Real.log N) ^ B =
      Real.exp (Real.log C + (B : ℝ) * Real.log (1 + Real.log N)) := by
    rw [Real.exp_add, Real.exp_log hC, ← Real.log_pow, Real.exp_log (real_pow_pos h1L B)]
  rw [hLHS, Real.rpow_def_of_pos hNpos]
  exact Real.exp_le_exp.mpr (by linarith only [hsum])

/-- Explicit real-power dominance at `N ≥ E 7 14000`: if `0 < C`, `log C ≤ E 2 13015`,
`B ≤ 10^8`, and `e ≥ 1 / E 1 330`, then `C * (1 + Real.log N)^B ≤ (N : ℝ)^e`. -/
theorem deep_rpow_dominates {N : ℕ} (hN : deepColumn.N₀ ≤ N) {C e : ℝ} {B : ℕ}
    (hC : 0 < C) (hlogC : Real.log C ≤ (E 2 13015 : ℝ))
    (hB : B ≤ 10 ^ 8) (he : (1 : ℝ) / (E 1 330 : ℝ) ≤ e) :
    C * (1 + Real.log N) ^ B ≤ (N : ℝ) ^ e := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h10 : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
    exact_mod_cast h10
  have hL10 : (10 : ℝ) < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  have h345_eq : (E 1 345 : ℝ) = (10 : ℝ) ^ 8 * (E 1 330 : ℝ) * (10 : ℝ) ^ 7 := by
    rw [show (345 : ℕ) = (8 + 330) + 7 by omega, E1_add (8 + 330) 7, E1_add 8 330,
      E1_cast_eq_ten_pow 8, E1_cast_eq_ten_pow 7]
  have h400_ge : 2 * (E 1 330 : ℝ) ≤ (E 1 400 : ℝ) := by
    have h70 : (2 : ℝ) ≤ (E 1 70 : ℝ) := by
      have : 2 ≤ E 1 70 := by
        rw [E_one]
        exact le_trans (by norm_num : 2 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    rw [show (400 : ℕ) = 70 + 330 by omega, E1_add 70 330]
    exact mul_le_mul_of_nonneg_right h70 (E1_nonneg 330)
  have hc_le : 4 * (E 1 345 : ℝ) ^ 2 ≤ 1 + Real.log N := by
    have h691 : E 1 691 < E 6 13999 :=
      lt_of_lt_of_le (E_strictMono 1 (by omega)) (E_mono_index (by norm_num) 13999)
    have h691R : (E 1 691 : ℝ) < Real.log N := lt_trans (Nat.cast_lt.mpr h691) (log_gt_E6 hN)
    have h4le : 4 * (E 1 345 : ℝ) ^ 2 ≤ (E 1 691 : ℝ) := by
      rw [E1_mul_pow 345 2, show (345 * 2 : ℕ) = 690 by omega,
        show (691 : ℕ) = 1 + 690 by omega, E1_add 1 690, E1_cast_eq_ten_pow 1]
      exact mul_le_mul_of_nonneg_right (by norm_num) (E1_nonneg 690)
    exact le_trans h4le (le_trans h691R.le (le_add_of_nonneg_left zero_le_one))
  exact deep_rpow_dominates_aux hNpos hL10 (E1_pos 330) (E1_pos 345)
    h345_eq h400_ge hc_le (E2_13015_lt_log_div hN) hC hlogC hB he

/-- For `N ≥ E 7 14000`, `E 5 13998 < Real.log (Real.log N)`. -/
theorem E5_13998_lt_log_log {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    (E 5 13998 : ℝ) < Real.log (Real.log N) := by
  have hL := log_gt_E6 hN
  have hE6_pos : (0 : ℝ) < (E 6 13999 : ℝ) := Nat.cast_pos.mpr (E_pos 6 13999 (by omega))
  have h1 : Real.log (E 6 13999 : ℝ) < Real.log (Real.log N) := Real.log_lt_log hE6_pos hL
  have h10 : (1 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  rw [E_cast_eq_ten_pow 5 13999, Real.log_pow] at h1
  have hE5_ge1 : (1 : ℝ) ≤ (E 5 13999 : ℝ) := by
    have h0 : 1 ≤ E 5 13999 := E_pos 5 13999 (by omega)
    exact Nat.one_le_cast.mpr h0
  have hlt : (E 5 13998 : ℝ) < (E 5 13999 : ℝ) := Nat.cast_lt.mpr (E_strictMono 5 (by omega))
  generalize (E 5 13998 : ℝ) = A at hlt ⊢
  generalize (E 5 13999 : ℝ) = B at h1 hE5_ge1 hlt
  nlinarith only [h1, h10, hE5_ge1, hlt]

/-- For `N ≥ E 7 14000`, if `0 < C` and `log C ≤ E 2 13015`, then `C ≤ Real.log N`. -/
theorem deep_const_le_log {N : ℕ} (hN : deepColumn.N₀ ≤ N) {C : ℝ}
    (hC : 0 < C) (hlogC : Real.log C ≤ (E 2 13015 : ℝ)) :
    C ≤ Real.log N := by
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  have h25 : (E 2 13015 : ℝ) ≤ (E 5 13998 : ℝ) := by
    have h1 : E 2 13015 ≤ E 5 13015 := E_mono_index (by norm_num) 13015
    have h2 : E 5 13015 ≤ E 5 13998 := (E_strictMono 5 (by omega)).le
    exact Nat.cast_le.mpr (le_trans h1 h2)
  have hlog : Real.log C < Real.log (Real.log N) :=
    lt_of_le_of_lt (le_trans hlogC h25) (E5_13998_lt_log_log hN)
  exact ((Real.log_lt_log_iff hC hLpos).mp hlog).le

/-- Pure `Nat` helper: `10 ^ (10 ^ 6) < E 6 13999`. -/
private theorem ten_pow_million_lt_E6 : 10 ^ (10 ^ 6) < E 6 13999 := by
  have h1 : E 2 6 ≤ E 6 6 := E_mono_index (by norm_num : 2 ≤ 6) 6
  have h2 : E 6 6 < E 6 13999 := E_strictMono 6 (by omega)
  have h3 : E 2 6 < E 6 13999 := lt_of_le_of_lt h1 h2
  rw [← ten_pow_ten_pow_eq_E2 6] at h3
  exact h3

/-- For `N ≥ E 7 14000`, if `0 < C`, `log C ≤ E 2 13015`, and `B + 2 ≤ E_pow`,
then `C * (1 + Real.log N)^B ≤ (Real.log N)^E_pow`. -/
theorem deep_log_dominates {N : ℕ} (hN : deepColumn.N₀ ≤ N) {C : ℝ} {B E_pow : ℕ}
    (hC : 0 < C) (hlogC : Real.log C ≤ (E 2 13015 : ℝ))
    (hBE : B + 2 ≤ E_pow) (hB : B ≤ 10 ^ 6) :
    C * (1 + Real.log N) ^ B ≤ (Real.log N) ^ E_pow := by
  have hL1000 := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have h1L : 1 + Real.log N ≤ 2 * Real.log N := by linarith only [hL1000]
  have h2B : (2 : ℝ) ^ B ≤ Real.log N := by
    have h1 : (2 : ℝ) ^ B ≤ (10 : ℝ) ^ B := pow_le_pow_left₀ (by norm_num) (by norm_num) B
    have h2 := ten_pow_mono hB
    have h3R := (Nat.cast_lt (α := ℝ)).mpr ten_pow_million_lt_E6
    rw [nat_cast_ten_pow (10 ^ 6)] at h3R
    obtain ⟨M, hM⟩ : ∃ x : ℝ, x = (10 : ℝ) ^ (10 ^ 6) := ⟨_, rfl⟩
    rw [← hM] at h2 h3R
    exact le_trans h1 (le_trans h2 (lt_trans h3R (log_gt_E6 hN)).le)
  have hC_le : C ≤ Real.log N := deep_const_le_log hN hC hlogC
  calc C * (1 + Real.log N) ^ B
      ≤ Real.log N * (2 * Real.log N) ^ B :=
        mul_le_mul hC_le (pow_le_pow_left₀ (by linarith only [hL1000]) h1L B)
          (real_pow_nonneg (by linarith only [hL1000]) B) hLpos.le
    _ = Real.log N * ((2 : ℝ) ^ B * (Real.log N) ^ B) := by rw [mul_pow]
    _ ≤ Real.log N * (Real.log N * (Real.log N) ^ B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2B (real_pow_nonneg hLpos.le B)) hLpos.le
    _ = (Real.log N) ^ (B + 2) := by ring
    _ ≤ (Real.log N) ^ E_pow := pow_le_pow_right₀ hL1 hBE

/-- Abstract helper for `deep_exp_neg_sq_log_dominates` (avoids unfolding `E` inside tactics). -/
private theorem deep_exp_neg_sq_log_dominates_aux {L C E2val : ℝ} {B M : ℕ}
    (hL1000 : (1000 : ℝ) < L) (hC : 0 < C) (hlogC : Real.log C ≤ E2val)
    (hE2t : E2val ≤ Real.log L) (ht_big : (10 : ℝ) ^ 7 ≤ Real.log L)
    (hB : B ≤ 10 ^ 6) (hM : M ≤ 101) :
    C * (1 + L) ^ B * Real.exp (-(2 * (Real.log L) ^ 2)) ≤ 1 / L ^ M := by
  have hLpos : 0 < L := by linarith only [hL1000]
  have h1Lpos : 0 < 1 + L := by linarith only [hL1000]
  set t := Real.log L with ht
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_big
  have hlog1L : Real.log (1 + L) ≤ t + 1 := by
    have hle : 1 + L ≤ 2 * L := by linarith only [hL1000]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    calc Real.log (1 + L) ≤ Real.log (2 * L) := Real.log_le_log h1Lpos hle
      _ = Real.log 2 + t := Real.log_mul (by norm_num) hLpos.ne'
      _ ≤ t + 1 := by linarith only [h2]
  have hsum : Real.log C + (B : ℝ) * Real.log (1 + L) + (M : ℝ) * t ≤ 2 * t ^ 2 := by
    have hBR : (B : ℝ) ≤ (10 : ℝ) ^ 6 := by exact_mod_cast hB
    have hMR : (M : ℝ) ≤ 101 := by exact_mod_cast hM
    have hBprod : (B : ℝ) * Real.log (1 + L) ≤ (10 : ℝ) ^ 6 * (t + 1) :=
      mul_le_mul hBR hlog1L (Real.log_nonneg (by linarith only [hL1000])) (by norm_num)
    have hC_t : Real.log C ≤ t := le_trans hlogC hE2t
    nlinarith only [hC_t, hBprod, hMR, ht_big, ht_pos]
  rw [le_div_iff₀ (real_pow_pos hLpos M)]
  have hLHS : C * (1 + L) ^ B * Real.exp (-(2 * t ^ 2)) * L ^ M =
      Real.exp (Real.log C + (B : ℝ) * Real.log (1 + L) + (M : ℝ) * t - 2 * t ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hC,
      ← Real.log_pow, Real.exp_log (real_pow_pos h1Lpos B),
      ← Real.log_pow, Real.exp_log (real_pow_pos hLpos M)]
    ring
  rw [hLHS, Real.exp_le_one_iff]
  linarith only [hsum]

/-- For `N ≥ E 7 14000`, `C * (1 + L)^B * exp(-2 (log L)^2) ≤ 1 / L^M`
whenever `0 < C`, `log C ≤ E 2 13015`, `B ≤ 10^6`, `M ≤ 101`. -/
theorem deep_exp_neg_sq_log_dominates {N : ℕ} (hN : deepColumn.N₀ ≤ N) {C : ℝ} {B M : ℕ}
    (hC : 0 < C) (hlogC : Real.log C ≤ (E 2 13015 : ℝ)) (hB : B ≤ 10 ^ 6) (hM : M ≤ 101) :
    C * (1 + Real.log N) ^ B * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) ≤
      1 / (Real.log N) ^ M := by
  have ht_ge := E5_13998_lt_log_log hN
  have hE2t : (E 2 13015 : ℝ) ≤ Real.log (Real.log N) := by
    have ha : E 2 13015 ≤ E 5 13015 := E_mono_index (by norm_num) 13015
    have hb : E 5 13015 ≤ E 5 13998 := (E_strictMono 5 (by omega)).le
    exact le_trans (Nat.cast_le.mpr (le_trans ha hb)) ht_ge.le
  have ht_big : (10 : ℝ) ^ 7 ≤ Real.log (Real.log N) := by
    have h7 : E 1 7 ≤ E 5 13998 :=
      le_trans (E_mono_index (by norm_num) 7) (E_strictMono 5 (by omega)).le
    have h7R : (10 : ℝ) ^ 7 ≤ (E 5 13998 : ℝ) := by
      rw [← E1_cast_eq_ten_pow 7]
      exact Nat.cast_le.mpr h7
    exact le_trans h7R ht_ge.le
  exact deep_exp_neg_sq_log_dominates_aux (log_deep_gt_1000 hN) hC hlogC hE2t ht_big hB hM

/-- Abstract helper for `log_divD_le_E2_13000`. -/
private theorem log_divD_le_E2_13000_aux {c e P330 P400 : ℝ} {n330 : ℕ}
    (hc0 : 0 < c) (hc3 : c ≤ 3) (hP330 : 0 < P330) (hP330_cast : (n330 : ℝ) = P330)
    (he0 : 1 / P330 ≤ e) (hce : 2 * e ≤ c)
    (h6_le : 6 * P330 ≤ P400)
    (hprod_le : 3 * (10 : ℝ) ^ (3 * n330) * P400 ≤ (E 2 13000 : ℝ)) :
    Real.log (WP57.divD c e) ≤ (E 2 13000 : ℝ) := by
  have hepos : 0 < e := lt_of_lt_of_le (by positivity) he0
  have h1 := log_divD_le hc0 hepos hce
  have hce_le : c / e ≤ 3 * P330 := by
    rw [div_le_iff₀ hepos]
    have hmul : 3 * P330 * (1 / P330) ≤ 3 * P330 * e :=
      mul_le_mul_of_nonneg_left he0 (by positivity)
    have hsimp : 3 * P330 * (1 / P330) = 3 := by field_simp
    linarith only [hmul, hsimp, hc3]
  have h2pow : (2 : ℝ) ^ (c / e) ≤ (10 : ℝ) ^ (3 * n330) := by
    have hcast : ((3 * n330 : ℕ) : ℝ) = 3 * P330 := by rw [Nat.cast_mul, hP330_cast]; norm_num
    calc (2 : ℝ) ^ (c / e) ≤ (2 : ℝ) ^ ((3 * n330 : ℕ) : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [hcast]; exact hce_le
      _ = (2 : ℝ) ^ (3 * n330) := Real.rpow_natCast _ _
      _ ≤ (10 : ℝ) ^ (3 * n330) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hlog : Real.log (2 * c / e) ≤ P400 := by
    have h2ce : 2 * c / e ≤ 6 * P330 := by
      have : 2 * c / e = 2 * (c / e) := by ring
      linarith only [this, hce_le]
    have hle1 : Real.log (2 * c / e) ≤ 2 * c / e := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 * c / e by positivity)
      linarith only [this]
    linarith only [hle1, h2ce, h6_le]
  have hnn1 : 0 ≤ (2 : ℝ) ^ (c / e) := by positivity
  have hnn2 : 0 ≤ Real.log (2 * c / e) :=
    Real.log_nonneg (by rw [one_le_div hepos]; linarith only [hce, hc0])
  have h3 : c * (2 : ℝ) ^ (c / e) * Real.log (2 * c / e) ≤ 3 * (10 : ℝ) ^ (3 * n330) * P400 :=
    mul_le_mul (mul_le_mul hc3 h2pow hnn1 (by norm_num)) hlog hnn2 (by positivity)
  exact le_trans h1 (le_trans h3 hprod_le)

/-- `log (divD c e) ≤ E 2 13000` for `0 < c ≤ 3`, `e ≥ 1 / E 1 330`, `2e ≤ c`. -/
theorem log_divD_le_E2_13000 {c e : ℝ} (hc0 : 0 < c) (hc3 : c ≤ 3)
    (he0 : (1 : ℝ) / (E 1 330 : ℝ) ≤ e) (hce : 2 * e ≤ c) :
    Real.log (WP57.divD c e) ≤ (E 2 13000 : ℝ) := by
  have h6 : 6 * (E 1 330 : ℝ) ≤ (E 1 400 : ℝ) := by
    have h70 : (6 : ℝ) ≤ (E 1 70 : ℝ) := by
      have : 6 ≤ E 1 70 := by
        rw [E_one]
        exact le_trans (by norm_num : 6 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    rw [show (400 : ℕ) = 70 + 330 by omega, E1_add 70 330]
    exact mul_le_mul_of_nonneg_right h70 (E1_nonneg 330)
  have hexp : 1 + 3 * E 1 330 + 400 ≤ E 1 13000 := by
    rw [E_one, E_one]
    have hAB : 10 ^ 330 ≤ 10 ^ 12999 := nat_pow_le_ten_pow (by omega)
    have hB10 : 10 ^ 13000 = 10 * 10 ^ 12999 := by rw [← Nat.pow_succ']
    have h401 : 401 ≤ 10 ^ 12999 :=
      le_trans (by norm_num : 401 ≤ 10 ^ 3) (nat_pow_le_ten_pow (by omega : 3 ≤ 12999))
    rw [hB10]
    generalize (10 : ℕ) ^ 330 = A at hAB ⊢
    generalize (10 : ℕ) ^ 12999 = B at hAB h401 ⊢
    omega
  have hprod : (3 : ℝ) * (10 : ℝ) ^ (3 * E 1 330) * (E 1 400 : ℝ) ≤ (E 2 13000 : ℝ) := by
    rw [E_cast_eq_ten_pow 1 13000]
    have h1 : (3 : ℝ) * (10 : ℝ) ^ (3 * E 1 330) * (E 1 400 : ℝ) =
        (3 : ℝ) * (E 1 (3 * E 1 330) : ℝ) * (E 1 400 : ℝ) := by
      rw [E1_cast_eq_ten_pow (3 * E 1 330)]
    have h2 : (3 : ℝ) * (E 1 (3 * E 1 330) : ℝ) * (E 1 400 : ℝ) ≤
        (E 1 (E 1 13000) : ℝ) := by
      have h3le : (3 : ℝ) ≤ (E 1 1 : ℝ) := by rw [E1_cast_eq_ten_pow 1]; norm_num
      calc (3 : ℝ) * (E 1 (3 * E 1 330) : ℝ) * (E 1 400 : ℝ)
          ≤ (E 1 1 : ℝ) * (E 1 (3 * E 1 330) : ℝ) * (E 1 400 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (E1_nonneg 400)
            exact mul_le_mul_of_nonneg_right h3le (E1_nonneg _)
        _ = (E 1 (1 + 3 * E 1 330 + 400) : ℝ) := by
            rw [E1_add (1 + 3 * E 1 330) 400, E1_add 1 (3 * E 1 330)]
        _ ≤ (E 1 (E 1 13000) : ℝ) := E1_mono hexp
    rw [h1]
    exact le_trans h2 (by rw [E1_cast_eq_ten_pow (E 1 13000)])
  exact log_divD_le_E2_13000_aux (n330 := E 1 330) hc0 hc3 (E1_pos 330)
    rfl he0 hce h6 hprod

/-- `log deepColumn.F ≤ E 2 13008`. -/
theorem log_deepF_le_E2_13008 : Real.log deepColumn.F ≤ (E 2 13008 : ℝ) := by
  rw [deepColumn_F_eq, Real.log_pow]
  have hlog10 : Real.log 10 ≤ 3 := by
    have h : (10 : ℝ) ≤ Real.exp 3 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hpow : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
      linarith [show (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
    rwa [Real.log_le_iff_le_exp (by norm_num)]
  have hnatR : ((3 * 10 ^ 13007 : ℕ) : ℝ) ≤ (E 2 13008 : ℝ) :=
    Nat.cast_le.mpr (three_mul_ten_pow_le_E2 13007)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hnatR
  have hnn : (0 : ℝ) ≤ ((10 ^ 13007 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_left hlog10 hnn) (by rw [mul_comm]; exact hnatR)

end GoldbachBelowTwo.Distribution.TransferPP
