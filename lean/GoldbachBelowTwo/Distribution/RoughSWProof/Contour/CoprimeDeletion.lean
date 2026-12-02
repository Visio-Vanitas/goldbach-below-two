import GoldbachBelowTwo.Distribution.RoughSW

/-!
# Euler-factor deletion at `p ∣ k`, `p > w` (Lemma `dist-rough-sw`, piece 3, second half)

Paper: "The other deleted factors cost at most `2^{ω(k)} ≤ τ(k)`."

Proved (no premise): `two_pow_card_primeFactors_le_tau` and `coprime_deletion_norm_le`
(for `Re s ≥ 1/2`, any `S ⊆ primeFactors k` with all `p ∈ S` above `w ≥ e^4`, and `‖c p‖ ≤ 1`,
both `‖∏_{p∈S}(1 - c p p^{-s})‖` and its reciprocal are `≤ τ(k)`).
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Contour

open Finset GoldbachBelowTwo.Distribution

theorem two_pow_card_primeFactors_le_tau {k : ℕ} (hk : 0 < k) :
    (2 : ℝ) ^ k.primeFactors.card ≤ tau k := by
  unfold tau
  rw [Nat.card_divisors hk.ne']
  push_cast
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
  have : 1 ≤ k.factorization p :=
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hk.ne'
      (Nat.dvd_of_mem_primeFactors hp))
  have : (1 : ℝ) ≤ (k.factorization p : ℝ) := by exact_mod_cast this
  linarith

theorem coprime_deletion_norm_le {w : ℝ} (hw : Real.exp 4 ≤ w) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) {k : ℕ} (hk : 0 < k)
    {S : Finset ℕ} (hSk : S ⊆ k.primeFactors) (hSw : ∀ p ∈ S, w < p) :
    ‖∏ p ∈ S, (1 - c p * (p : ℂ) ^ (-s))‖ ≤ tau k ∧
    ‖∏ p ∈ S, (1 - c p * (p : ℂ) ^ (-s))⁻¹‖ ≤ tau k := by
  have hw4 : (4 : ℝ) ≤ w := by
    have := Real.add_one_le_exp 4; linarith
  have hx : ∀ p ∈ S, ‖c p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
    intro p hp
    have hp4 : (4 : ℝ) ≤ p := by linarith [hSw p hp]
    have hp0 : (0 : ℝ) < p := by linarith
    have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      have : ((p : ℂ)) = ((p : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    rw [norm_mul, hnorm]
    have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
        div_le_div_iff₀ (Real.sqrt_pos.2 hp0) (by norm_num)]
      have : (2 : ℝ) ≤ Real.sqrt p := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hp4
      linarith
    calc ‖c p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (1 / 2) :=
          mul_le_mul (hc p) (h1.trans h2) (Real.rpow_nonneg hp0.le _) zero_le_one
      _ = 1 / 2 := by norm_num
  have hcard : (2 : ℝ) ^ S.card ≤ tau k :=
    le_trans (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hSk))
      (two_pow_card_primeFactors_le_tau hk)
  constructor
  · rw [norm_prod]
    refine le_trans ?_ hcard
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
    calc ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖c p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hx p hp]
  · rw [norm_prod]
    refine le_trans ?_ hcard
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
    rw [norm_inv]
    have hlow : 1 / 2 ≤ ‖1 - c p * (p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (c p * (p : ℂ) ^ (-s))
      rw [norm_one] at this
      linarith [hx p hp]
    calc ‖1 - c p * (p : ℂ) ^ (-s)‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hlow
      _ = 2 := by norm_num

end GoldbachBelowTwo.Distribution.RoughSWProof.Contour
