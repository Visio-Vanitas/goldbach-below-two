import GoldbachBelowTwo.Distribution.TransferEuler.Close.Residual
import GoldbachBelowTwo.Distribution.Threshold

/-!
# Deep-tower discharge of `ScalarSlackPremise` and `TransferEulerDeepInputsPremise`

For `N ≥ E_7(14000)`, `B ≤ N` odd, and `v ∈ [10^{-320}, 1]`, choosing
`w₀ = E_2(5000)`, `ε₁ = 4 / 10^{10000}`, `h = 1 / 10^{10000}` satisfies all scalar
inequalities of `ScalarSlack B N v (1 / 10^{9000}) w₀ ε₁ h`.

All inequalities are proved symbolically in terms of abstract exponent parameters
`(t, a, b, j, c, d, e, f, g, r : ℕ)` and instantiated at the deep-tower values, so Lean never
reduces large powers during elaboration or kernel checking.

Combined with `transferEulerDeepInputsPremise_of_mertens_scalar`, this discharges
`TransferEulerDeepInputsPremise` from `MertensRSPremise` alone.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Distribution.TransferEuler.Close

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

private lemma ten_pow_pos (n : ℕ) : (0 : ℝ) < (10 : ℝ) ^ n :=
  pow_pos (by norm_num) n

private lemma ten_pow_nonneg (n : ℕ) : (0 : ℝ) ≤ (10 : ℝ) ^ n :=
  (ten_pow_pos n).le

private lemma inv_ten_pow_pos (n : ℕ) : (0 : ℝ) < 1 / (10 : ℝ) ^ n :=
  one_div_pos.mpr (ten_pow_pos n)

private lemma inv_ten_pow_nonneg (n : ℕ) : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ n :=
  (inv_ten_pow_pos n).le

private lemma ten_pow_le {a b : ℕ} (h : a ≤ b) : (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private lemma inv_ten_pow_le {a b : ℕ} (h : b ≤ a) : (1 : ℝ) / 10 ^ a ≤ 1 / 10 ^ b :=
  one_div_le_one_div_of_le (ten_pow_pos b) (ten_pow_le h)

private lemma mul_pow_inv_cancel {m n k : ℕ} (h : m + n = k) :
    (1 / (10 : ℝ) ^ m) * (10 : ℝ) ^ k = (10 : ℝ) ^ n := by
  subst h
  rw [pow_add, one_div, inv_mul_cancel_left₀ (ten_pow_pos m).ne']

private lemma pow_mul_inv_cancel {m n k : ℕ} (h : m + n = k) :
    (10 : ℝ) ^ k * (1 / (10 : ℝ) ^ m) = (10 : ℝ) ^ n := by
  rw [mul_comm]; exact mul_pow_inv_cancel h

private lemma pow_div_pow_le_inv {m n k : ℕ} (h : m + n ≤ k) :
    (10 : ℝ) ^ m / (10 : ℝ) ^ k ≤ 1 / (10 : ℝ) ^ n := by
  rw [div_le_div_iff₀ (ten_pow_pos k) (ten_pow_pos n), one_mul, ← pow_add]
  exact ten_pow_le h

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 0 < 1 - x := by linarith
  have h3 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' h2).2 h3
  have h5 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ h2]
    nlinarith only [hx0, hx]
  exact h4.trans h5

private lemma two_exp_neg_gamma_le_two :
    2 * Real.exp (-Real.eulerMascheroniConstant) ≤ 2 := by
  have hγ : (0 : ℝ) ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma inner_upper_le {η q δ u : ℝ} (hη : η ≤ u) (hq : q ≤ u) (hδ : δ ≤ u) :
    4 * (η + q) + 3 * (4 * δ + 25000 * (4 * u)) ≤ 300020 * u := by
  linarith

private lemma inner_lower_le {η δ u : ℝ} (hu : 0 ≤ u) (hη : η ≤ u) (hδ : δ ≤ u) :
    2 * (η + u) + (4 * δ + 25000 * (4 * u)) ≤ 300020 * u := by
  linarith

private lemma sub_two_of_one_add_ten_succ {z : ℝ} {k k' : ℕ} (hk : k + 1 = k')
    (h : 1 + (10 : ℝ) ^ k' ≤ z) : (10 : ℝ) ^ k ≤ z - 2 := by
  subst hk
  have hk1 : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ'] at h
  generalize (10 : ℝ) ^ k = s at hk1 h ⊢
  linarith

private lemma E1_cast (n : ℕ) : ((E 1 n : ℕ) : ℝ) = (10 : ℝ) ^ n := by
  rw [E_one, Nat.cast_pow, Nat.cast_ofNat]

private lemma E2_mul_self (t : ℕ) :
    E 2 t * E 2 t = E 1 (E 1 t + E 1 t) := by
  rw [E_succ 1 t, ← pow_add, ← E_one]

private lemma E1_add_self_le (t : ℕ) : E 1 t + E 1 t ≤ E 1 (t + 1) := by
  rw [E_one, E_one, pow_succ', ← two_mul]
  exact Nat.mul_le_mul_right _ (by decide)

private lemma E1_le_E2 {d j : ℕ} (hd5 : d < 10 ^ 5) (h5j : 5 ≤ j) :
    E 1 d ≤ E 2 j := by
  have h1 : d < E 1 5 := by rw [E_one]; exact hd5
  have h2 : E 1 5 ≤ E 1 j := (E_strictMono 1).monotone h5j
  have h3 : E 1 d < E 1 (E 1 j) := E_strictMono 1 (lt_of_lt_of_le h1 h2)
  rw [← E_add 1 1 j] at h3
  exact h3.le

private lemma E2_mul_E1_le_E6 {d j t : ℕ} (hd5 : d < 10 ^ 5) (h5j : 5 ≤ j) (hjt : j + 1 < t) :
    E 2 j * E 1 d ≤ E 6 t := by
  have hstep1 : E 2 j * E 1 d ≤ E 2 j * E 2 j :=
    Nat.mul_le_mul_left _ (E1_le_E2 hd5 h5j)
  have hstep2 : E 2 j * E 2 j = E 1 (E 1 j + E 1 j) := E2_mul_self j
  have hexp : E 1 j + E 1 j ≤ E 1 t :=
    (E1_add_self_le j).trans (E_strictMono 1 hjt).le
  have hstep3 : E 1 (E 1 j + E 1 j) ≤ E 2 t := by
    have h := (E_strictMono 1).monotone hexp
    rwa [← E_add 1 1 t] at h
  have hstep4 : E 2 t ≤ E 6 t := E_mono_index (by decide) t
  exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4))

private lemma mertensK_E2_le {j c d : ℕ} (hj1 : 1 ≤ j) (hd5 : d < 10 ^ 5) (h5j : 5 ≤ j)
    (hc1 : 1 ≤ c) (hc2j : c ≤ j * 2) (hc1d : c + 1 ≤ d) :
    mertensK (E 2 j) ≤ 1 + 4 * (1 / (10 : ℝ) ^ c) := by
  have hw0_d : (10 : ℝ) ^ d ≤ (E 2 j : ℝ) := by
    have h : ((E 1 d : ℕ) : ℝ) ≤ (E 2 j : ℝ) := by exact_mod_cast E1_le_E2 hd5 h5j
    rwa [E1_cast] at h
  have hd1 : 1 ≤ d := le_trans (by omega) hc1d
  have hw0_3 : (3 : ℝ) ≤ (E 2 j : ℝ) :=
    ((show (3 : ℝ) ≤ (10 : ℝ) ^ 1 by norm_num).trans (ten_pow_le hd1)).trans hw0_d
  have hη0 : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ c := inv_ten_pow_nonneg c
  have hη_le : (1 : ℝ) / (10 : ℝ) ^ c ≤ 1 / 10 := by
    simpa only [pow_one] using inv_ten_pow_le hc1
  have h1 : 1 / ((E 2 j : ℝ) - 2) ≤ 1 / (10 : ℝ) ^ c := by
    have hsub : (10 : ℝ) ^ c ≤ (E 2 j : ℝ) - 2 := by
      refine le_sub_iff_add_le.mpr ?_
      have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ c :=
        (show (2 : ℝ) ≤ (10 : ℝ) ^ 1 by norm_num).trans (ten_pow_le hc1)
      calc (10 : ℝ) ^ c + 2
          ≤ (10 : ℝ) ^ c + (10 : ℝ) ^ c := add_le_add le_rfl h2
        _ = 2 * (10 : ℝ) ^ c := (two_mul _).symm
        _ ≤ 10 * (10 : ℝ) ^ c := mul_le_mul_of_nonneg_right (by norm_num) (ten_pow_nonneg c)
        _ = (10 : ℝ) ^ (c + 1) := (pow_succ' (10 : ℝ) c).symm
        _ ≤ (10 : ℝ) ^ d := ten_pow_le hc1d
        _ ≤ (E 2 j : ℝ) := hw0_d
    exact one_div_le_one_div_of_le (ten_pow_pos c) hsub
  have h2 : 1 / (2 * Real.log (E 2 j : ℝ) ^ 2) ≤ 1 / (10 : ℝ) ^ c := by
    have hlog : (10 : ℝ) ^ j < Real.log (E 2 j : ℝ) := by
      have hl := E_lt_log (j := 1) (t := j) (N := E 2 j) hj1 le_rfl
      rwa [E1_cast] at hl
    have hsq : (10 : ℝ) ^ c ≤ 2 * Real.log (E 2 j : ℝ) ^ 2 := by
      have hsq' : ((10 : ℝ) ^ j) ^ 2 ≤ Real.log (E 2 j : ℝ) ^ 2 :=
        pow_le_pow_left₀ (ten_pow_nonneg j) hlog.le 2
      rw [← pow_mul] at hsq'
      calc (10 : ℝ) ^ c
          ≤ (10 : ℝ) ^ (j * 2) := ten_pow_le hc2j
        _ ≤ Real.log (E 2 j : ℝ) ^ 2 := hsq'
        _ ≤ 2 * Real.log (E 2 j : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
    exact one_div_le_one_div_of_le (ten_pow_pos c) hsq
  exact mertensK_le hw0_3 hη0 hη_le h1 h2

/-- Parametric version of the deep-tower scalar slack bound, keeping all large exponents
symbolic as `ℕ` variables. -/
private theorem scalarSlackPremise_param {t a b j c d e f g r : ℕ}
    (ht1 : 1 ≤ t) (hj1 : 1 ≤ j) (hd5 : d < 10 ^ 5) (h5j : 5 ≤ j) (hjt : j + 1 < t)
    (hc4 : 4 ≤ c) (hc2j : c ≤ j * 2) (hc1d : c + 1 ≤ d)
    (hae : a + e = d) (hfe : f + 1 = e) (hag : a + g = f) (hc1g : c + 1 ≤ g)
    (hcr : c + r = e) (hr1 : 1 ≤ r) (habc : 6 + a + b ≤ c) :
    ScalarSlackPremise (E 7 t) (1 / (10 : ℝ) ^ a) (1 / (10 : ℝ) ^ b) := by
  intro N B v _hN hNN₀ hB hBN hv _hv1
  refine ⟨E 2 j, 4 * (1 / (10 : ℝ) ^ c), 1 / (10 : ℝ) ^ c, ?_⟩
  have hc1 : 1 ≤ c := by omega
  have hd3 : 3 ≤ d := by omega
  have he3 : 3 ≤ e := by omega
  have hce : c ≤ e := by omega
  have hcf : c ≤ f := by omega
  have hu_pos : (0 : ℝ) < 1 / (10 : ℝ) ^ c := inv_ten_pow_pos c
  have hv_pos : 0 < v := lt_of_lt_of_le (inv_ten_pow_pos a) hv
  have hN_ge1 : 1 ≤ N := le_trans (one_le_E 7 t ht1) hNN₀
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1
  have hw0_d : (10 : ℝ) ^ d ≤ (E 2 j : ℝ) := by
    have h : ((E 1 d : ℕ) : ℝ) ≤ (E 2 j : ℝ) := by exact_mod_cast E1_le_E2 hd5 h5j
    rwa [E1_cast] at h
  have hw0_ge1 : (1 : ℝ) ≤ (E 2 j : ℝ) :=
    le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hw0_d
  have hw0_nonneg : (0 : ℝ) ≤ (E 2 j : ℝ) := zero_le_one.trans hw0_ge1
  have hw0_pos : (0 : ℝ) < (E 2 j : ℝ) := lt_of_lt_of_le zero_lt_one hw0_ge1
  have hw0_286 : (286 : ℝ) ≤ (E 2 j : ℝ) :=
    ((show (286 : ℝ) ≤ (10 : ℝ) ^ 3 by norm_num).trans (ten_pow_le hd3)).trans hw0_d
  have hL_w0 : (E 2 j : ℝ) * (10 : ℝ) ^ d ≤ Real.log N := by
    have hE6 : (E 6 t : ℝ) < Real.log N := E_lt_log (j := 6) (t := t) ht1 hNN₀
    have hmul : ((E 2 j * E 1 d : ℕ) : ℝ) ≤ (E 6 t : ℝ) := by
      exact_mod_cast E2_mul_E1_le_E6 hd5 h5j hjt
    rw [Nat.cast_mul, E1_cast] at hmul
    exact hmul.trans hE6.le
  have hL_pos : 0 < Real.log N :=
    lt_of_lt_of_le (mul_pos hw0_pos (ten_pow_pos d)) hL_w0
  have hvL_w0 : (E 2 j : ℝ) * (10 : ℝ) ^ e ≤ v * Real.log N := by
    calc (E 2 j : ℝ) * (10 : ℝ) ^ e
        = (E 2 j : ℝ) * ((1 / (10 : ℝ) ^ a) * (10 : ℝ) ^ d) := by rw [mul_pow_inv_cancel hae]
      _ = (1 / (10 : ℝ) ^ a) * ((E 2 j : ℝ) * (10 : ℝ) ^ d) := mul_left_comm _ _ _
      _ ≤ v * Real.log N :=
            mul_le_mul hv hL_w0 (mul_nonneg hw0_nonneg (ten_pow_nonneg d)) hv_pos.le
  have hvL_ge : (10 : ℝ) ^ e ≤ v * Real.log N := by
    calc (10 : ℝ) ^ e = 1 * (10 : ℝ) ^ e := (one_mul _).symm
      _ ≤ (E 2 j : ℝ) * (10 : ℝ) ^ e := mul_le_mul_of_nonneg_right hw0_ge1 (ten_pow_nonneg e)
      _ ≤ v * Real.log N := hvL_w0
  have hvL_pos : 0 < v * Real.log N := lt_of_lt_of_le (ten_pow_pos e) hvL_ge
  -- Bounds on z = N^v
  have hz_ge : 1 + (10 : ℝ) ^ e ≤ (N : ℝ) ^ v := by
    rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    calc 1 + (10 : ℝ) ^ e ≤ 1 + v * Real.log N := add_le_add le_rfl hvL_ge
      _ = v * Real.log N + 1 := add_comm _ _
      _ ≤ Real.exp (v * Real.log N) := Real.add_one_le_exp (v * Real.log N)
  have hz_286 : (286 : ℝ) ≤ (N : ℝ) ^ v := by
    have h286 : (286 : ℝ) ≤ (10 : ℝ) ^ e :=
      (show (286 : ℝ) ≤ (10 : ℝ) ^ 3 by norm_num).trans (ten_pow_le he3)
    exact h286.trans ((le_add_of_nonneg_left zero_le_one).trans hz_ge)
  have hz_sub2 : (10 : ℝ) ^ f ≤ (N : ℝ) ^ v - 2 :=
    sub_two_of_one_add_ten_succ hfe hz_ge
  -- Bounds on u = 1 / 10^c, ε₁ = 4 u, h = u
  have hu_le_half : (1 : ℝ) / (10 : ℝ) ^ c ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num)
      ((show (2 : ℝ) ≤ (10 : ℝ) ^ 1 by norm_num).trans (ten_pow_le hc1))
  have hε₁_pos : (0 : ℝ) < 4 * (1 / (10 : ℝ) ^ c) := mul_pos (by norm_num) hu_pos
  have hε₁_le : 4 * (1 / (10 : ℝ) ^ c) ≤ 1 / 1000 := by
    calc 4 * (1 / (10 : ℝ) ^ c)
        ≤ 10 * (1 / (10 : ℝ) ^ c) := mul_le_mul_of_nonneg_right (by norm_num) hu_pos.le
      _ = (10 : ℝ) ^ 1 / (10 : ℝ) ^ c := by rw [pow_one, mul_one_div]
      _ ≤ 1 / (10 : ℝ) ^ 3 := pow_div_pow_le_inv hc4
      _ = 1 / 1000 := by norm_num
  have hK : mertensK (E 2 j) ≤ 1 + 4 * (1 / (10 : ℝ) ^ c) :=
    mertensK_E2_le hj1 hd5 h5j hc1 hc2j hc1d
  -- Bound on δ = log Q / (v log N) ≤ 1 / 10^c
  have hδ_le_u :
      Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ)) / (v * Real.log N) ≤
        1 / (10 : ℝ) ^ c := by
    rw [div_le_iff₀ hvL_pos]
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hlogQ :
        Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ)) ≤ (E 2 j : ℝ) * 3 := by
      calc Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ))
          ≤ (E 2 j : ℝ) * Real.log 4 := log_siftQ_prod_le B N ((N : ℝ) ^ v) (E 2 j)
        _ ≤ (E 2 j : ℝ) * 3 := mul_le_mul_of_nonneg_left hlog4 hw0_nonneg
    have h3 : (3 : ℝ) ≤ (10 : ℝ) ^ r :=
      (show (3 : ℝ) ≤ (10 : ℝ) ^ 1 by norm_num).trans (ten_pow_le hr1)
    have hrhs : (E 2 j : ℝ) * 3 ≤ (1 / (10 : ℝ) ^ c) * (v * Real.log N) := by
      calc (E 2 j : ℝ) * 3
          ≤ (E 2 j : ℝ) * (10 : ℝ) ^ r := mul_le_mul_of_nonneg_left h3 hw0_nonneg
        _ = (E 2 j : ℝ) * ((1 / (10 : ℝ) ^ c) * (10 : ℝ) ^ e) := by rw [mul_pow_inv_cancel hcr]
        _ = (1 / (10 : ℝ) ^ c) * ((E 2 j : ℝ) * (10 : ℝ) ^ e) := mul_left_comm _ _ _
        _ ≤ (1 / (10 : ℝ) ^ c) * (v * Real.log N) := mul_le_mul_of_nonneg_left hvL_w0 hu_pos.le
    exact hlogQ.trans hrhs
  have hδ1 :
      Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ)) / (v * Real.log N) ≤ 1 :=
    hδ_le_u.trans (hu_le_half.trans (by norm_num))
  -- Bound on η = 1 / (2 (v log N)^2) ≤ 1 / 10^c
  have hη_le_u : 1 / (2 * (v * Real.log N) ^ 2) ≤ 1 / (10 : ℝ) ^ c := by
    have h1 : (10 : ℝ) ^ c ≤ v * Real.log N := (ten_pow_le hce).trans hvL_ge
    have h2 : (1 : ℝ) ≤ v * Real.log N :=
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans h1
    have h3 : (10 : ℝ) ^ c ≤ 2 * (v * Real.log N) ^ 2 := by
      calc (10 : ℝ) ^ c ≤ v * Real.log N := h1
        _ = (v * Real.log N) * 1 := (mul_one _).symm
        _ ≤ (v * Real.log N) * (v * Real.log N) := mul_le_mul_of_nonneg_left h2 hvL_pos.le
        _ = (v * Real.log N) ^ 2 := (sq _).symm
        _ ≤ 2 * (v * Real.log N) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
    exact one_div_le_one_div_of_le (ten_pow_pos c) h3
  have hη_half : 1 / (2 * (v * Real.log N) ^ 2) ≤ 1 / 2 := hη_le_u.trans hu_le_half
  -- Bound on q = 1 / (⌈N^v⌉ - 2) ≤ 1 / 10^c
  have hq_le_u : 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2) ≤ 1 / (10 : ℝ) ^ c := by
    have hceil : (N : ℝ) ^ v - 2 ≤ (⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2 :=
      sub_le_sub_right (Nat.le_ceil _) 2
    have hden : (10 : ℝ) ^ c ≤ (⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2 :=
      (ten_pow_le hcf).trans (hz_sub2.trans hceil)
    exact one_div_le_one_div_of_le (ten_pow_pos c) hden
  have hq_half : 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2) ≤ 1 / 2 := hq_le_u.trans hu_le_half
  have hηh : 1 / (2 * (v * Real.log N) ^ 2) + 1 / (10 : ℝ) ^ c ≤ 1 :=
    (add_le_add hη_half hu_le_half).trans (by norm_num)
  -- Bound on H = exp(log(BN) / ((N^v - 2)(v log N))) ≤ 1 + 1 / 10^c
  have hH :
      Real.exp (Real.log ((B * N : ℕ) : ℝ) / (((N : ℝ) ^ v - 2) * (v * Real.log N))) ≤
        1 + 1 / (10 : ℝ) ^ c := by
    set x := Real.log ((B * N : ℕ) : ℝ) / (((N : ℝ) ^ v - 2) * (v * Real.log N))
    have hB_ge1 : 1 ≤ B := by
      rcases hB with ⟨k, rfl⟩
      exact Nat.succ_le_succ (Nat.zero_le _)
    have hBN_ge1 : (1 : ℝ) ≤ ((B * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hB_ge1 hN_ge1
    have hz2_pos : 0 < (N : ℝ) ^ v - 2 := lt_of_lt_of_le (ten_pow_pos f) hz_sub2
    have hx_nonneg : 0 ≤ x :=
      div_nonneg (Real.log_nonneg hBN_ge1) (mul_pos hz2_pos hvL_pos).le
    have hlog_BN : Real.log ((B * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
      have hBN_le : ((B * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hB_le : (B : ℝ) ≤ N := by exact_mod_cast hBN
        rw [Nat.cast_mul]
        nlinarith only [hB_le, hN_pos]
      calc Real.log ((B * N : ℕ) : ℝ)
          ≤ Real.log ((N : ℝ) ^ 2) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one hBN_ge1) hBN_le
        _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
    have hden_ge : 4 * (10 : ℝ) ^ c ≤ ((N : ℝ) ^ v - 2) * v := by
      have hprod : (10 : ℝ) ^ g ≤ ((N : ℝ) ^ v - 2) * v := by
        calc (10 : ℝ) ^ g = (10 : ℝ) ^ f * (1 / (10 : ℝ) ^ a) := (pow_mul_inv_cancel hag).symm
          _ ≤ ((N : ℝ) ^ v - 2) * v := mul_le_mul hz_sub2 hv (inv_ten_pow_nonneg a) hz2_pos.le
      have h4 : 4 * (10 : ℝ) ^ c ≤ (10 : ℝ) ^ g := by
        calc 4 * (10 : ℝ) ^ c
            ≤ 10 * (10 : ℝ) ^ c := mul_le_mul_of_nonneg_right (by norm_num) (ten_pow_nonneg c)
          _ = (10 : ℝ) ^ (c + 1) := (pow_succ' (10 : ℝ) c).symm
          _ ≤ (10 : ℝ) ^ g := ten_pow_le hc1g
      exact h4.trans hprod
    have hx_le : x ≤ (1 / (10 : ℝ) ^ c) / 2 := by
      calc x ≤ (2 * Real.log N) / (((N : ℝ) ^ v - 2) * (v * Real.log N)) :=
            div_le_div_of_nonneg_right hlog_BN (mul_pos hz2_pos hvL_pos).le
        _ = 2 / (((N : ℝ) ^ v - 2) * v) := by
            have hLne : Real.log N ≠ 0 := hL_pos.ne'
            have hmul : ((N : ℝ) ^ v - 2) * (v * Real.log N) =
                (((N : ℝ) ^ v - 2) * v) * Real.log N := by ring
            rw [hmul, mul_div_mul_right 2 _ hLne]
        _ ≤ 2 / (4 * (10 : ℝ) ^ c) :=
            div_le_div_of_nonneg_left (by norm_num)
              (mul_pos (by norm_num) (ten_pow_pos c)) hden_ge
        _ = (1 / (10 : ℝ) ^ c) / 2 := by ring
    have hx_half : x ≤ 1 / 2 :=
      hx_le.trans (div_le_div_of_nonneg_right (hu_le_half.trans (by norm_num)) (by norm_num))
    have hexp := exp_le_one_add_two_mul hx_nonneg hx_half
    have h2x : 2 * x ≤ 1 / (10 : ℝ) ^ c := by
      calc 2 * x ≤ 2 * ((1 / (10 : ℝ) ^ c) / 2) := mul_le_mul_of_nonneg_left hx_le (by norm_num)
        _ = 1 / (10 : ℝ) ^ c := mul_div_cancel₀ _ (by norm_num)
    exact hexp.trans (add_le_add le_rfl h2x)
  -- Final smallness bounds (both upper and lower slack ≤ 1 / 10^b)
  have hpref : 2 * Real.exp (-Real.eulerMascheroniConstant) / v ≤ 2 * (10 : ℝ) ^ a := by
    rw [div_le_iff₀ hv_pos]
    calc 2 * Real.exp (-Real.eulerMascheroniConstant) ≤ 2 := two_exp_neg_gamma_le_two
      _ = 2 * ((10 : ℝ) ^ a * (1 / (10 : ℝ) ^ a)) := by
            rw [mul_one_div_cancel (ten_pow_pos a).ne', mul_one]
      _ = 2 * (10 : ℝ) ^ a * (1 / (10 : ℝ) ^ a) := (mul_assoc _ _ _).symm
      _ ≤ 2 * (10 : ℝ) ^ a * v :=
            mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) (ten_pow_nonneg a))
  have hpref_nonneg : 0 ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) / v :=
    div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hv_pos.le
  have h300_nonneg : (0 : ℝ) ≤ 300020 * (1 / (10 : ℝ) ^ c) :=
    mul_nonneg (by norm_num) hu_pos.le
  have hprod_le :
      (2 * (10 : ℝ) ^ a) * (300020 * (1 / (10 : ℝ) ^ c)) ≤ 1 / (10 : ℝ) ^ b := by
    calc (2 * (10 : ℝ) ^ a) * (300020 * (1 / (10 : ℝ) ^ c))
        = 600040 * (10 : ℝ) ^ a / (10 : ℝ) ^ c := by ring
      _ ≤ (10 : ℝ) ^ 6 * (10 : ℝ) ^ a / (10 : ℝ) ^ c := by
            have h6 : (600040 : ℝ) ≤ (10 : ℝ) ^ 6 := by norm_num
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h6 (ten_pow_nonneg a)) (ten_pow_nonneg c)
      _ = (10 : ℝ) ^ (6 + a) / (10 : ℝ) ^ c := by rw [← pow_add]
      _ ≤ 1 / (10 : ℝ) ^ b := pow_div_pow_le_inv habc
  have hsm1 :
      2 * Real.exp (-Real.eulerMascheroniConstant) / v *
        (4 * (1 / (2 * (v * Real.log N) ^ 2) + 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2)) +
          3 * (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ)) /
            (v * Real.log N)) + 25000 * (4 * (1 / (10 : ℝ) ^ c)))) ≤ 1 / (10 : ℝ) ^ b := by
    have hinner := inner_upper_le hη_le_u hq_le_u hδ_le_u
    calc 2 * Real.exp (-Real.eulerMascheroniConstant) / v *
          (4 * (1 / (2 * (v * Real.log N) ^ 2) + 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2)) +
            3 * (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ)) /
              (v * Real.log N)) + 25000 * (4 * (1 / (10 : ℝ) ^ c))))
        ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) / v * (300020 * (1 / (10 : ℝ) ^ c)) :=
            mul_le_mul_of_nonneg_left hinner hpref_nonneg
      _ ≤ (2 * (10 : ℝ) ^ a) * (300020 * (1 / (10 : ℝ) ^ c)) :=
            mul_le_mul_of_nonneg_right hpref h300_nonneg
      _ ≤ 1 / (10 : ℝ) ^ b := hprod_le
  have hsm2 :
      2 * Real.exp (-Real.eulerMascheroniConstant) / v *
        (2 * (1 / (2 * (v * Real.log N) ^ 2) + 1 / (10 : ℝ) ^ c) +
          (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ)) /
            (v * Real.log N)) + 25000 * (4 * (1 / (10 : ℝ) ^ c)))) ≤ 1 / (10 : ℝ) ^ b := by
    have hinner := inner_lower_le hu_pos.le hη_le_u hδ_le_u
    calc 2 * Real.exp (-Real.eulerMascheroniConstant) / v *
          (2 * (1 / (2 * (v * Real.log N) ^ 2) + 1 / (10 : ℝ) ^ c) +
            (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) (E 2 j), (p : ℝ)) /
              (v * Real.log N)) + 25000 * (4 * (1 / (10 : ℝ) ^ c))))
        ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) / v * (300020 * (1 / (10 : ℝ) ^ c)) :=
            mul_le_mul_of_nonneg_left hinner hpref_nonneg
      _ ≤ (2 * (10 : ℝ) ^ a) * (300020 * (1 / (10 : ℝ) ^ c)) :=
            mul_le_mul_of_nonneg_right hpref h300_nonneg
      _ ≤ 1 / (10 : ℝ) ^ b := hprod_le
  exact ⟨hz_286, hε₁_pos, hε₁_le, hw0_286, hK, hδ1, hη_half, hq_half,
    hu_pos.le, hηh, hH, hsm1, hsm2⟩

/-- **Deep-tower scalar slack premise**: all scalar conditions of `ScalarSlack` hold for
`N ≥ E_7(14000)`, `B ≤ N` odd, `v ∈ [10^{-320}, 1]`, and `ε = 10^{-9000}`. -/
theorem scalarSlackPremise_deep :
    ScalarSlackPremise (E 7 14000) (1 / 10 ^ 320) (1 / 10 ^ 9000) := by
  generalize ht : (14000 : ℕ) = t
  generalize ha : (320 : ℕ) = a
  generalize hb : (9000 : ℕ) = b
  exact scalarSlackPremise_param (t := t) (a := a) (b := b)
    (j := 5000) (c := 10000) (d := 11000) (e := 10680) (f := 10679) (g := 10359) (r := 680)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by norm_num) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by omega)

/-- **Deep column**: `TransferEulerDeepInputsPremise` follows from `MertensRSPremise` alone. -/
theorem transferEulerDeepInputsPremise_of_mertens (hM : MertensRSPremise) :
    TransferEulerDeepInputsPremise :=
  transferEulerDeepInputsPremise_of_mertens_scalar hM scalarSlackPremise_deep

end GoldbachBelowTwo.Distribution.TransferEuler.Close
