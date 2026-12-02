import GoldbachBelowTwo.Distribution.R2.KernelStep
import GoldbachBelowTwo.Distribution.WP57.DivisorBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R2, step 6: assembly to `ChanMajorant` (proved)

`dispersionMajorant_of_residual : R2Residual → DispersionMajorantPremise`.

For each admissible instance: `conv² ≤ outerMoment · Σ` (step 1), `Σ = S_cong - 2S_cross + S_main`
and main-term cancellation (step 2), the four residual error bounds (steps 3–4), each of the form
`outerMoment·|err| ≤ (x L^{-A})² ∑ τ(t)`. Hence `conv² ≤ (x L^{-A})² ∑ τ(t)` over the merged list
(cross-term list scaled by `2`), and `|conv| ≤ x L^{-A} ∑ √τ(t)`; `√τ` is again a valid monomial
(`monoHalf`: all exponents halved, `C ↦ √C`).
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.SpectralSplit
  GoldbachBelowTwo.Spectral

/-- `√τ`: halve every exponent, `C ↦ √C`. -/
noncomputable def monoHalf (τ : MonoTerm) : MonoTerm :=
  ⟨Real.sqrt τ.C, τ.b₁ / 2, τ.b₃ / 2, τ.d / 2, τ.a₁ / 2, τ.g / 2, τ.j₂ / 2⟩

/-- `c·τ`. -/
noncomputable def monoScale (c : ℝ) (τ : MonoTerm) : MonoTerm :=
  ⟨c * τ.C, τ.b₁, τ.b₃, τ.d, τ.a₁, τ.g, τ.j₂⟩

theorem monoHalf_eval (τ : MonoTerm) (hC : 0 ≤ τ.C) (t : ℝ) :
    (monoHalf τ).eval t = Real.sqrt (τ.eval t) := by
  unfold monoHalf MonoTerm.eval monomial
  have hX : ∀ X : ℝ, Real.sqrt (Real.exp X) = Real.exp (X / 2) := fun X => by
    rw [show Real.exp X = Real.exp (X / 2) * Real.exp (X / 2) by rw [← Real.exp_add, add_halves]]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [Real.sqrt_mul hC, hX]
  congr 2
  ring

theorem monoScale_eval (c : ℝ) (τ : MonoTerm) (t : ℝ) :
    (monoScale c τ).eval t = c * τ.eval t := by
  unfold monoScale MonoTerm.eval monomial
  ring

theorem mono_eval_pos {τ : MonoTerm} (h : τ.Valid) (t : ℝ) : 0 < τ.eval t := by
  unfold MonoTerm.eval monomial
  exact mul_pos h.1 (Real.exp_pos _)

theorem valid_half {τ : MonoTerm} (h : τ.Valid) : (monoHalf τ).Valid := by
  obtain ⟨hC, hb₃, hd, ha, hg, hj, hcase⟩ := h
  unfold monoHalf
  refine ⟨Real.sqrt_pos.2 hC, by simp only; linarith, by simp only; linarith,
    by simp only; linarith, by simp only; linarith, by simp only; linarith, ?_⟩
  simp only
  rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; linarith
  · right; left; exact ⟨by linarith, by rw [h2]; norm_num⟩
  · right; right; left; exact ⟨by linarith, by rw [h2]; norm_num, by rw [h3]; norm_num⟩
  · right; right; right; exact ⟨by linarith, by rw [h2]; norm_num, by rw [h3]; norm_num⟩

theorem valid_scale {τ : MonoTerm} (h : τ.Valid) {c : ℝ} (hc : 0 < c) :
    (monoScale c τ).Valid := by
  obtain ⟨hC, rest⟩ := h
  exact ⟨mul_pos hc hC, rest⟩

theorem sqrt_list_sum_le (L : List ℝ) (h : ∀ a ∈ L, 0 ≤ a) :
    Real.sqrt L.sum ≤ (L.map Real.sqrt).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.map_cons]
    have ha : 0 ≤ a := h a (by simp)
    have hL : 0 ≤ L.sum := List.sum_nonneg (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have h2 : Real.sqrt (a + L.sum) ≤ Real.sqrt a + Real.sqrt L.sum := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have e1 := Real.sq_sqrt ha
      have e2 := Real.sq_sqrt hL
      have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg L.sum)
      nlinarith
    linarith

/-- **The residual of R2 after the proved steps (1), (2), (5), (6).** -/
def R2Residual : Prop :=
  ∀ ψ, Bump ψ → SmoothingMainPremise ψ ∧ CrossMainPremise ψ ∧ VarianceMainPremise ψ ∧
    KernelReductionPremise ψ

theorem sum_eval_nonneg {L : List MonoTerm} (hL : ∀ τ ∈ L, τ.Valid) (t : ℝ) :
    0 ≤ (L.map (fun τ => τ.eval t)).sum :=
  List.sum_nonneg (fun a ha => by
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 ha
    exact (mono_eval_pos (hL τ hτ) t).le)

private lemma divD_pos' {c e : ℝ} (hc : 0 < c) (he : 0 < e) : 0 < WP57.divD c e := by
  unfold WP57.divD
  have hx1 : (2 : ℝ) ^ (-e / c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < e / c := div_pos he hc
    rw [neg_div]; linarith)
  exact Real.rpow_pos_of_pos (by linarith) _

/-- Equal-product bound: `|eqProdConv| ≤ x (log x)^{-A} · τ_eq.eval (log log x)` for a single
valid `MonoTerm` (`a₁ = 3/20`). -/
private theorem eqProdConv_monoterm {σ κ c₀ A B : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1 / 100)
    (hκσ : κ ≤ σ / 100) (hc₀ : 0 < c₀) (hB : 0 ≤ B) :
    ∃ τ : MonoTerm, τ.Valid ∧
      ∀ (N : ℕ) (x U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
        DistRanges σ κ c₀ N x U V Q S R → 1 < x →
        DistSequences N x U B (auxPrecision A B) α β γ₁ γ₂ γ₃ →
        |eqProdConv N U V Q S R α β γ₁ γ₂ γ₃| ≤
          x * Real.log x ^ (-A) * τ.eval (Real.log (Real.log x)) := by
  have hB1 : 0 < B + 1 := by linarith
  have he : (0 : ℝ) < 1 / 10 := by norm_num
  set D : ℝ := WP57.divD (B + 1) (1 / 10) with hD_def
  have hD_pos : 0 < D := divD_pos' hB1 he
  set K0 : ℝ := (16 * c₀ ^ (-(7 / 32 : ℝ))) ^ (1 / 10 : ℝ) with hK0_def
  have hK0_pos : 0 < K0 := by positivity
  set Ceq : ℝ := 27 * K0 * D with hCeq_def
  have hCeq_pos : 0 < Ceq := by positivity
  set τ : MonoTerm := ⟨Ceq, A, 0, 0, 3 / 20, 0, 0⟩ with hτ_def
  have hτ_valid : τ.Valid :=
    ⟨hCeq_pos, le_rfl, le_rfl, by norm_num, le_rfl, le_rfl, Or.inl (by norm_num)⟩
  refine ⟨τ, hτ_valid, fun N x U V Q S R α β γ₁ γ₂ γ₃ hRng hx hSeq => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hRHS_nonneg : 0 ≤ x * Real.log x ^ (-A) * τ.eval (Real.log (Real.log x)) :=
    mul_nonneg (mul_nonneg hx0.le (Real.rpow_nonneg hlogpos.le _)) (mono_eval_pos hτ_valid _).le
  by_cases hQne : (dyadic Q).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hQne
    simpa [eqProdConv, hQne] using hRHS_nonneg
  by_cases hSne : (dyadic S).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simpa [eqProdConv, hSne] using hRHS_nonneg
  by_cases hRne : (dyadic R).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    simpa [eqProdConv, hRne] using hRHS_nonneg
  by_cases hUne : (dyadic U).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne
    simpa [eqProdConv, hUne] using hRHS_nonneg
  by_cases hVne : (dyadic V).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hVne
    simpa [eqProdConv, hVne] using hRHS_nonneg
  have hhalf : ∀ {Y : ℝ}, (dyadic Y).Nonempty → 1 / 2 < Y := by
    intro Y ⟨m, hm⟩
    obtain ⟨h0, h1, h2⟩ := mem_dyadic_bounds hm
    have hm1 : 1 ≤ m := by exact_mod_cast lt_of_lt_of_le h0 h1
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hQ : 1 / 2 < Q := hhalf hQne
  have hS : 1 / 2 < S := hhalf hSne
  have hR' : 1 / 2 < R := hhalf hRne
  have hU : 1 / 2 < U := hhalf hUne
  have hcard_le : ∀ {Y : ℝ}, 1 / 2 < Y → ((dyadic Y).card : ℝ) ≤ 3 * Y := by
    intro Y hY
    have h1 := card_Ico_le_real (A := ⌈Y⌉₊) (B := ⌈2 * Y⌉₊) (U := Y) (by linarith)
      (Nat.le_ceil Y) (Nat.ceil_lt_add_one (by linarith)).le
    unfold dyadic; linarith
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (mul_pos hc₀ hx0) hRng.hc₀
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_R
  have hQ_lt_U : Q < U := by
    have h1 : x ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    exact lt_of_lt_of_le hRng.a1 (mul_le_of_le_one_right (by linarith) h1)
  have ha2 : U ^ 2 * S * R ^ 2 < x := by
    have h1 : x ^ (1 - 8 * σ) < x := by
      calc x ^ (1 - 8 * σ) < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
        _ = x := Real.rpow_one x
    exact lt_trans hRng.a2 h1
  have hb1 : (N : ℝ) ^ (7 / 32 : ℝ) * U * Q * S ^ 5 * R ^ 2 < x ^ (2 : ℝ) := by
    have h1 : x ^ (2 - 15 * σ) < x ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
    have h2 : (N : ℝ) ^ (7 / 32 : ℝ) * U * Q * S ^ 5 * R ^ 2 < x ^ (2 - 15 * σ) := hRng.b1
    exact lt_trans h2 h1
  have hS5 : S ^ 5 ≤ 16 * c₀ ^ (-(7 / 32 : ℝ)) * x ^ (57 / 32 : ℝ) := by
    have hNpow : (c₀ * x) ^ (7 / 32 : ℝ) ≤ (N : ℝ) ^ (7 / 32 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hRng.hc₀ (by norm_num)
    rw [Real.mul_rpow hc₀.le hx0.le] at hNpow
    have hUQ : (1 / 4 : ℝ) ≤ U * Q := by nlinarith only [hU, hQ]
    have hR2 : (1 / 4 : ℝ) ≤ R ^ 2 := by nlinarith only [hR']
    have hUQR : (1 / 16 : ℝ) ≤ U * Q * R ^ 2 := by nlinarith only [hUQ, hR2]
    have hprod : c₀ ^ (7 / 32 : ℝ) * x ^ (7 / 32 : ℝ) * (1 / 16 : ℝ) * S ^ 5 ≤ x ^ (2 : ℝ) := by
      have hA : c₀ ^ (7 / 32 : ℝ) * x ^ (7 / 32 : ℝ) * (1 / 16 : ℝ) ≤
          (N : ℝ) ^ (7 / 32 : ℝ) * (U * Q * R ^ 2) :=
        mul_le_mul hNpow hUQR (by norm_num) (by positivity)
      have hB' : (N : ℝ) ^ (7 / 32 : ℝ) * (U * Q * R ^ 2) * S ^ 5 ≤ x ^ (2 : ℝ) := by
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hA (by positivity)) hB'
    have hdiv : c₀ ^ (7 / 32 : ℝ) * x ^ (7 / 32 : ℝ) * (1 / 16 : ℝ) > 0 := by positivity
    have hinv : (c₀ ^ (7 / 32 : ℝ) * x ^ (7 / 32 : ℝ) * (1 / 16 : ℝ))⁻¹ * x ^ (2 : ℝ) =
        16 * c₀ ^ (-(7 / 32 : ℝ)) * x ^ (57 / 32 : ℝ) := by
      rw [mul_inv, mul_inv, ← Real.rpow_neg hc₀.le, ← Real.rpow_neg hx0.le]
      have hx57 : x ^ (-(7 / 32 : ℝ)) * x ^ (2 : ℝ) = x ^ (57 / 32 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      calc (c₀ ^ (-(7 / 32 : ℝ)) * x ^ (-(7 / 32 : ℝ))) * (1 / 16 : ℝ)⁻¹ * x ^ (2 : ℝ)
          = 16 * c₀ ^ (-(7 / 32 : ℝ)) * (x ^ (-(7 / 32 : ℝ)) * x ^ (2 : ℝ)) := by norm_num; ring
        _ = 16 * c₀ ^ (-(7 / 32 : ℝ)) * x ^ (57 / 32 : ℝ) := by rw [hx57]
    have hmul := mul_le_mul_of_nonneg_left hprod (inv_pos.2 hdiv).le
    rwa [← mul_assoc, inv_mul_cancel₀ hdiv.ne', one_mul, hinv] at hmul
  have hS_le : S ≤ K0 ^ 2 * x ^ (57 / 160 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hS5 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    have hLHS : (S ^ 5) ^ (1 / 5 : ℝ) = S := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      rw [this, Real.rpow_one]
    have hK0_sq : K0 ^ 2 = (16 * c₀ ^ (-(7 / 32 : ℝ))) ^ (1 / 5 : ℝ) := by
      rw [hK0_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 5 := by norm_num
      rw [this]
    have hx57_eq : (x ^ (57 / 32 : ℝ)) ^ (1 / 5 : ℝ) = x ^ (57 / 160 : ℝ) := by
      rw [← Real.rpow_mul hx0.le]
      have : (57 / 32 : ℝ) * (1 / 5 : ℝ) = 57 / 160 := by norm_num
      rw [this]
    have hRHS : (16 * c₀ ^ (-(7 / 32 : ℝ)) * x ^ (57 / 32 : ℝ)) ^ (1 / 5 : ℝ) =
        K0 ^ 2 * x ^ (57 / 160 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hK0_sq, hx57_eq]
    rwa [hLHS, hRHS] at h1
  have hQSR : Q * S * R ≤ K0 * x ^ (7 / 10 : ℝ) := by
    have hsq : (Q * S * R) ^ 2 ≤ K0 ^ 2 * x ^ (217 / 160 : ℝ) := by
      have h1 : (Q * S * R) ^ 2 ≤ (U ^ 2 * S * R ^ 2) * S := by
        have hQ2 : Q ^ 2 ≤ U ^ 2 := by nlinarith only [hQ, hQ_lt_U]
        have hSR : 0 ≤ S ^ 2 * R ^ 2 := by positivity
        nlinarith only [hQ2, hSR]
      have h2 : (U ^ 2 * S * R ^ 2) * S ≤ x * (K0 ^ 2 * x ^ (57 / 160 : ℝ)) :=
        mul_le_mul ha2.le hS_le (by linarith) hx0.le
      have h3 : x * (K0 ^ 2 * x ^ (57 / 160 : ℝ)) = K0 ^ 2 * x ^ (217 / 160 : ℝ) := by
        have hx217 : x * x ^ (57 / 160 : ℝ) = x ^ (217 / 160 : ℝ) := by
          calc x * x ^ (57 / 160 : ℝ) = x ^ (1 : ℝ) * x ^ (57 / 160 : ℝ) := by rw [Real.rpow_one]
            _ = x ^ ((1 : ℝ) + 57 / 160) := (Real.rpow_add hx0 _ _).symm
            _ = x ^ (217 / 160 : ℝ) := by congr 1; norm_num
        rw [mul_left_comm, hx217]
      linarith
    have hsq2 : (Q * S * R) ^ 2 ≤ (K0 * x ^ (7 / 10 : ℝ)) ^ 2 := by
      have hx217 : x ^ (217 / 160 : ℝ) ≤ x ^ (7 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      have h75 : (K0 * x ^ (7 / 10 : ℝ)) ^ 2 = K0 ^ 2 * x ^ (7 / 5 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (7 / 10 : ℝ)) 2, ← Real.rpow_mul hx0.le]
        have : (7 / 10 : ℝ) * ((2 : ℕ) : ℝ) = 7 / 5 := by norm_num
        rw [this]
      rw [h75]
      exact le_trans hsq (mul_le_mul_of_nonneg_left hx217 (sq_nonneg K0))
    have hpos1 : (0 : ℝ) < Q * S * R := by positivity
    have hpos2 : (0 : ℝ) < K0 * x ^ (7 / 10 : ℝ) := by positivity
    nlinarith only [hsq2, hpos1, hpos2]
  have htauN : tau N ^ (B + 1) ≤ D * x ^ (3 / 20 : ℝ) := by
    have h1 := WP57.tau_rpow_le (c := B + 1) (e := 1 / 10) hB1 he hN_pos.ne'
    have hN32 : (N : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
      le_trans hRng.hN (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
    have h2 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ x ^ (3 / 20 : ℝ) := by
      calc (N : ℝ) ^ (1 / 10 : ℝ) ≤ (x ^ (3 / 2 : ℝ)) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN32 he.le
        _ = x ^ (3 / 20 : ℝ) := by
            rw [← Real.rpow_mul hx0.le]
            have : (3 / 2 : ℝ) * (1 / 10 : ℝ) = 3 / 20 := by norm_num
            rw [this]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hD_pos.le)
  have hRHS_eq : x * Real.log x ^ (-A) * τ.eval (Real.log (Real.log x)) =
      Ceq * x ^ (17 / 20 : ℝ) := by
    simp only [hτ_def, MonoTerm.eval, monomial]
    set t := Real.log (Real.log x)
    have hexpt : Real.exp t = Real.log x := Real.exp_log hlogpos
    have hlogA : Real.log x ^ (-A) = Real.exp (-A * t) := by
      rw [Real.rpow_def_of_pos hlogpos]; congr 1; ring
    have hx17 : x ^ (17 / 20 : ℝ) = x * Real.exp (-(3 / 20) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx0]
      calc Real.exp (Real.log x * (17 / 20))
          = Real.exp (Real.log x + -(3 / 20) * Real.log x) := by congr 1; ring
        _ = Real.exp (Real.log x) * Real.exp (-(3 / 20) * Real.log x) := Real.exp_add _ _
        _ = x * Real.exp (-(3 / 20) * Real.log x) := by rw [Real.exp_log hx0]
    rw [hlogA, hx17]
    calc x * Real.exp (-A * t) *
          (Ceq * Real.exp (A * t + 0 * t ^ 3 + 0 * Real.exp t / t -
            3 / 20 * Real.exp t - 0 * Real.exp t / t ^ 3 - 0 * t ^ 2))
        = Ceq * x * (Real.exp (-A * t) * Real.exp (A * t - 3 / 20 * Real.log x)) := by
          rw [hexpt]; ring_nf
      _ = Ceq * x * Real.exp (-(3 / 20) * Real.log x) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Ceq * (x * Real.exp (-(3 / 20) * Real.log x)) := by ring
  rw [hRHS_eq]
  have hcards : ((dyadic Q).card : ℝ) * ((dyadic S).card : ℝ) * ((dyadic R).card : ℝ) ≤
      27 * (Q * S * R) := by
    have h1 := mul_le_mul (hcard_le hQ) (hcard_le hS) (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 (hcard_le hR') (Nat.cast_nonneg _) (by positivity)
    linarith
  have hx17_eq : x ^ (7 / 10 : ℝ) * x ^ (3 / 20 : ℝ) = x ^ (17 / 20 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; norm_num
  calc |eqProdConv N U V Q S R α β γ₁ γ₂ γ₃|
      ≤ ((dyadic Q).card : ℝ) * ((dyadic S).card : ℝ) * ((dyadic R).card : ℝ) *
          tau N ^ (B + 1) :=
        abs_eqProdConv_le hB hN_pos U V Q S R α β γ₁ γ₂ γ₃
          hSeq.α_bound hSeq.β_bound hSeq.γ₁_bound hSeq.γ₂_bound hSeq.γ₃_bound
    _ ≤ (27 * (Q * S * R)) * (D * x ^ (3 / 20 : ℝ)) :=
        mul_le_mul hcards htauN (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ ≤ (27 * (K0 * x ^ (7 / 10 : ℝ))) * (D * x ^ (3 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQSR (by norm_num)) (by positivity)
    _ = Ceq * (x ^ (7 / 10 : ℝ) * x ^ (3 / 20 : ℝ)) := by rw [hCeq_def]; ring
    _ = Ceq * x ^ (17 / 20 : ℝ) := by rw [hx17_eq]

/-- **Step (6), proved.** -/
theorem dispersionMajorant_of_residual (hR : R2Residual) : DispersionMajorantPremise := by
  intro hC σ κ c₀ A B hσ hσ1 hκ hκσ hc₀ hc₀1 hA hB
  obtain ⟨ψ, hψ, hK⟩ := hC.kernel
  obtain ⟨h1, h2, h3, h4⟩ := hR ψ hψ
  have hP : AdmissibleParams σ κ c₀ A B := ⟨hσ, hσ1, hκ, hκσ, hc₀, hc₀1, hA, hB⟩
  obtain ⟨τeq, hτeq_v, beq⟩ := eqProdConv_monoterm (A := A) hσ hσ1 hκσ hc₀ hB
  obtain ⟨L₁, t₁, v₁, b₁⟩ := h1 σ κ c₀ A B hP
  obtain ⟨L₂, t₂, v₂, b₂⟩ := h2 σ κ c₀ A B hP
  obtain ⟨L₃, t₃, v₃, b₃⟩ := h3 σ κ c₀ A B hP
  obtain ⟨L₄, t₄, v₄, b₄⟩ := h4 hK hC.weil σ κ c₀ A B hP
  set Lall : List MonoTerm := L₁ ++ L₂.map (monoScale 2) ++ L₃ ++ L₄ with hLall
  have vall : ∀ τ ∈ Lall, τ.Valid := by
    intro τ hτ
    simp only [hLall, List.mem_append, List.mem_map] at hτ
    rcases hτ with ((h | ⟨τ', h', rfl⟩) | h) | h
    · exact v₁ τ h
    · exact valid_scale (v₂ τ' h') (by norm_num)
    · exact v₃ τ h
    · exact v₄ τ h
  refine ⟨{ terms := τeq :: Lall.map monoHalf
            valid := ?_
            tbase := max (max t₁ t₂) (max t₃ t₄)
            bound := ?_ }⟩
  · intro τ hτ
    rcases List.mem_cons.1 hτ with rfl | h'
    · exact hτeq_v
    · obtain ⟨τ', h'', rfl⟩ := List.mem_map.1 h'
      exact valid_half (vall τ' h'')
  · intro N x U V Q S R α β γ₁ γ₂ γ₃ hRng ht hx hS
    set t := Real.log (Real.log x)
    have e_eq := beq N x U V Q S R α β γ₁ γ₂ γ₃ hRng hx hS
    have e₁ := b₁ N x U V Q S R α β γ₁ γ₂ γ₃ hRng (by
      exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht) hx hS
    have e₂ := b₂ N x U V Q S R α β γ₁ γ₂ γ₃ hRng (by
      exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht) hx hS
    have e₃ := b₃ N x U V Q S R α β γ₁ γ₂ γ₃ hRng (by
      exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht) hx hS
    have e₄ := b₄ N x U V Q S R α β γ₁ γ₂ γ₃ hRng (by
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht) hx hS
    simp only at e₁ e₂ e₃ e₄
    set E := (x * Real.log x ^ (-A)) ^ 2
    set W := outerMoment Q V B
    have hW : 0 ≤ W := by
      unfold W outerMoment betaMoment
      exact mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hc := dispersion_cauchy hψ.one_on hψ.nonneg (B := B) N U V Q S R α β γ₁ γ₂ γ₃
      hS.γ₁_bound hS.γ₁_cop hS.β_bound
    have hd := dispSum_le_of_mainTerms ψ N U V Q S R α γ₂ γ₃ (S3zero ψ N U V Q S R α γ₂ γ₃)
      (Mgram ψ N U V Q S R α γ₂ γ₃)
    have hsum : (Lall.map (fun τ => τ.eval t)).sum =
        (L₁.map (fun τ => τ.eval t)).sum + 2 * (L₂.map (fun τ => τ.eval t)).sum +
          (L₃.map (fun τ => τ.eval t)).sum + (L₄.map (fun τ => τ.eval t)).sum := by
      simp only [hLall, List.map_append, List.sum_append, List.map_map]
      have : (L₂.map ((fun τ => τ.eval t) ∘ monoScale 2)).sum =
          2 * (L₂.map (fun τ => τ.eval t)).sum := by
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro τ _
        exact monoScale_eval 2 τ t
      rw [this]
    have hsq : neqProdConv N U V Q S R α β γ₁ γ₂ γ₃ ^ 2 ≤
        E * (Lall.map (fun τ => τ.eval t)).sum := by
      rw [hsum]
      have hab := abs_sub_comm (S3zero ψ N U V Q S R α γ₂ γ₃) (Mgram ψ N U V Q S R α γ₂ γ₃)
      calc _ ≤ W * dispSum ψ N U V Q S R α γ₂ γ₃ := hc
        _ ≤ W * (|Scong ψ N U V Q S R α γ₂ γ₃ - S3zero ψ N U V Q S R α γ₂ γ₃| +
              |S3zero ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| +
              2 * |Scross ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| +
              |Smain ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃|) :=
            mul_le_mul_of_nonneg_left hd hW
        _ ≤ _ := by nlinarith
    have hxL : 0 ≤ x * Real.log x ^ (-A) := by
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    have hall0 : ∀ a ∈ Lall.map (fun τ => τ.eval t), 0 ≤ a := fun a ha => by
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 ha
      exact (mono_eval_pos (vall τ hτ) t).le
    have hneq_bound : |neqProdConv N U V Q S R α β γ₁ γ₂ γ₃| ≤
        x * Real.log x ^ (-A) * ((Lall.map monoHalf).map (fun τ => τ.eval t)).sum := by
      calc |neqProdConv N U V Q S R α β γ₁ γ₂ γ₃|
          ≤ Real.sqrt (E * (Lall.map (fun τ => τ.eval t)).sum) := Real.abs_le_sqrt hsq
        _ = (x * Real.log x ^ (-A)) * Real.sqrt (Lall.map (fun τ => τ.eval t)).sum := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hxL]
        _ ≤ (x * Real.log x ^ (-A)) * ((Lall.map (fun τ => τ.eval t)).map Real.sqrt).sum :=
            mul_le_mul_of_nonneg_left (sqrt_list_sum_le _ hall0) hxL
        _ = x * Real.log x ^ (-A) * ((Lall.map monoHalf).map (fun τ => τ.eval t)).sum := by
            congr 1
            simp only [List.map_map]
            congr 1
            apply List.map_congr_left
            intro τ hτ
            simp only [Function.comp]
            exact (monoHalf_eval τ (vall τ hτ).1.le t).symm
    rw [localConvolution_eq_add_eqProd]
    simp only [List.map_cons, List.sum_cons]
    calc |eqProdConv N U V Q S R α β γ₁ γ₂ γ₃ + neqProdConv N U V Q S R α β γ₁ γ₂ γ₃|
        ≤ |eqProdConv N U V Q S R α β γ₁ γ₂ γ₃| + |neqProdConv N U V Q S R α β γ₁ γ₂ γ₃| :=
          abs_add_le _ _
      _ ≤ x * Real.log x ^ (-A) * τeq.eval t +
            x * Real.log x ^ (-A) * ((Lall.map monoHalf).map (fun τ => τ.eval t)).sum :=
          add_le_add e_eq hneq_bound
      _ = x * Real.log x ^ (-A) *
            (τeq.eval t + ((Lall.map monoHalf).map (fun τ => τ.eval t)).sum) := by ring

/-- **R2 discharged to its residual:** with R1, `DistLocalPremise` follows from the
automorphic premises, `SpectralToKernelPremise` and `R2Residual`. -/
theorem distLocal_of_spectral_R2 (hS : SpectralPremises) (h1 : SpectralToKernelPremise)
    (h2 : R2Residual) : DistLocalPremise :=
  distLocal_of_spectral hS h1 (dispersionMajorant_of_residual h2)

end GoldbachBelowTwo.Distribution.R2
