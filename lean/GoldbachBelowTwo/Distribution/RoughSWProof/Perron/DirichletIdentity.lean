import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.Final

/-!
# Piece (b): the Dirichlet-series identity (proves `RoughSWDirichletIdentity`)

For a finite set `D` of primes let `a_D(n) = 1_{no prime factor of n lies in D} χ(n)`
(completely multiplicative on `n ≠ 0`). For `Re s > 1`:
* `LSeries a_D s = L(s,χ) ∏_{p∈D}(1 - χ(p)p^{-s})` (Euler product, `LSeries_twistA_eq`);
* `LSeries (a_D μ) s = (LSeries a_D s)⁻¹` (convolution `a_D ⍟ a_D μ = δ`).
With `D = deletedPrimes w k`, `a_D(n) = 1_{(n,k)=1} 1_{P^-(n)>w} χ(n)` for `n ≠ 0`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open Complex GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof
open scoped LSeries.notation

/-- `1` if no prime factor of `n` lies in `D`. -/
noncomputable def allowedInd (D : Finset ℕ) (n : ℕ) : ℂ := by
  classical exact if ∀ p ∈ n.primeFactors, p ∉ D then 1 else 0

theorem allowedInd_mul (D : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    allowedInd D (m * n) = allowedInd D m * allowedInd D n := by
  classical
  unfold allowedInd
  rw [Nat.primeFactors_mul hm hn]
  by_cases h1 : ∀ p ∈ m.primeFactors, p ∉ D <;> by_cases h2 : ∀ p ∈ n.primeFactors, p ∉ D
  · rw [if_pos, if_pos h1, if_pos h2, mul_one]
    intro p hp; rcases Finset.mem_union.1 hp with h | h
    exacts [h1 p h, h2 p h]
  · rw [if_neg, if_pos h1, if_neg h2, mul_zero]
    intro H; exact h2 (fun p hp => H p (Finset.mem_union_right _ hp))
  · rw [if_neg, if_neg h1, zero_mul]
    intro H; exact h1 (fun p hp => H p (Finset.mem_union_left _ hp))
  · rw [if_neg, if_neg h1, zero_mul]
    intro H; exact h1 (fun p hp => H p (Finset.mem_union_left _ hp))

theorem allowedInd_one (D : Finset ℕ) : allowedInd D 1 = 1 := by
  classical
  unfold allowedInd; simp

theorem allowedInd_prime (D : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    allowedInd D p = if p ∈ D then 0 else 1 := by
  classical
  unfold allowedInd
  rw [Nat.Prime.primeFactors hp]
  by_cases h : p ∈ D <;> simp [h]

theorem norm_allowedInd_le (D : Finset ℕ) (n : ℕ) : ‖allowedInd D n‖ ≤ 1 := by
  classical
  unfold allowedInd; split_ifs <;> simp

/-- The twisted coefficient `a_D(n) = 1_D(n) χ(n)`. -/
noncomputable def twistA {j : ℕ} (χ : DirichletCharacter ℂ j) (D : Finset ℕ) (n : ℕ) : ℂ :=
  allowedInd D n * χ n

theorem twistA_mul {j : ℕ} (χ : DirichletCharacter ℂ j) (D : Finset ℕ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) : twistA χ D (m * n) = twistA χ D m * twistA χ D n := by
  unfold twistA
  rw [allowedInd_mul D hm hn, Nat.cast_mul, map_mul]; ring

theorem norm_twistA_le {j : ℕ} (χ : DirichletCharacter ℂ j) (D : Finset ℕ) (n : ℕ) :
    ‖twistA χ D n‖ ≤ 1 := by
  unfold twistA
  rw [norm_mul]
  exact mul_le_one₀ (norm_allowedInd_le D n) (norm_nonneg _) (χ.norm_le_one _)

/-- The completely multiplicative summand `n ↦ a_D(n) n^{-s}`. -/
noncomputable def twistHom {j : ℕ} (χ : DirichletCharacter ℂ j) (D : Finset ℕ) {s : ℂ}
    (hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := allowedInd D n * dirichletSummandHom χ hs n
  map_zero' := by simp
  map_one' := by simp [allowedInd_one]
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [allowedInd_mul D hm hn, map_mul]; ring

theorem twistHom_apply {j : ℕ} (χ : DirichletCharacter ℂ j) (D : Finset ℕ) {s : ℂ}
    (hs : s ≠ 0) (n : ℕ) :
    twistHom χ D hs n = allowedInd D n * (χ n * (n : ℂ) ^ (-s)) := rfl

theorem norm_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem one_sub_ne_zero {j : ℕ} (χ : DirichletCharacter ℂ j) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 < s.re) : 1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : χ p * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_cpow_neg_lt_one hp hs
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

/-- **Euler product with deleted factors.** -/
theorem LSeries_twistA_eq {j : ℕ} [NeZero j] (χ : DirichletCharacter ℂ j) (D : Finset ℕ)
    (hD : ∀ p ∈ D, p.Prime) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistA χ D) s =
      DirichletCharacter.LFunction χ s * ∏ p ∈ D, (1 - χ p * (p : ℂ) ^ (-s)) := by
  classical
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have hsum : Summable (fun n => ‖twistHom χ D hs0 n‖) := by
    refine (summable_dirichletSummand χ hs).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [twistHom_apply, norm_mul]
    have : ‖dirichletSummandHom χ hs0 n‖ = ‖χ n * (n : ℂ) ^ (-s)‖ := rfl
    rw [← this]
    calc ‖allowedInd D n‖ * ‖dirichletSummandHom χ hs0 n‖
        ≤ 1 * ‖dirichletSummandHom χ hs0 n‖ :=
          mul_le_mul_of_nonneg_right (norm_allowedInd_le D n) (norm_nonneg _)
      _ = _ := one_mul _
  have hA := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  set e : Nat.Primes → ℂ := fun p => if (p : ℕ) ∈ D then (1 - χ p * (p : ℂ) ^ (-s))⁻¹ else 1
    with he
  have hE : HasProd e (∏ p ∈ D, (1 - χ p * (p : ℂ) ^ (-s))⁻¹) := by
    have h : HasProd e (∏ b ∈ D.subtype Nat.Prime, e b) := hasProd_prod_of_ne_finset_one
      (fun b hb => by
        have : (b : ℕ) ∉ D := fun h => hb (Finset.mem_subtype.2 h)
        simp [he, this])
    convert h using 1
    symm
    convert Finset.prod_subtype_of_mem (s := D)
      (fun p : ℕ => if p ∈ D then (1 - χ p * (p : ℂ) ^ (-s))⁻¹ else 1) hD using 1
    exact Finset.prod_congr rfl (fun p hp => by simp [hp])
  have hM := hA.mul hE
  have hfun : (fun p : Nat.Primes => (1 - twistHom χ D hs0 p)⁻¹ * e p) =
      fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹ := by
    funext p
    rw [twistHom_apply, allowedInd_prime D p.prop]
    by_cases hp : (p : ℕ) ∈ D <;> simp [he, hp]
  rw [hfun] at hM
  have hL := DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  have huniq := hM.unique hL
  have htsum : ∑' n : ℕ, twistHom χ D hs0 n = LSeries (twistA χ D) s := by
    unfold LSeries
    refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, twistHom_apply, twistA, Complex.cpow_neg, div_eq_mul_inv]
    ring
  rw [htsum] at huniq
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, ← huniq, Finset.prod_inv_distrib,
    mul_assoc, inv_mul_cancel₀, mul_one]
  exact Finset.prod_ne_zero_iff.2 (fun p hp => one_sub_ne_zero χ (hD p hp) hs)

open ArithmeticFunction in
open scoped ArithmeticFunction.Moebius in
/-- **The Möbius twist inverts.** -/
theorem LSeries_twistA_mul_mu {j : ℕ} (χ : DirichletCharacter ℂ j) (D : Finset ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (twistA χ D) s * LSeries (twistA χ D * ↗μ) s = 1 := by
  have h1 : LSeriesSummable (twistA χ D) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_twistA_le χ D n) hs
  have h2 : LSeriesSummable (twistA χ D * ↗μ) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    rw [Pi.mul_apply, norm_mul]
    have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    exact mul_le_one₀ (norm_twistA_le χ D n) (norm_nonneg _) hμ
  rw [← LSeries_convolution' h1 h2]
  have hconv : (twistA χ D) ⍟ (twistA χ D * ↗μ) = δ := by
    have h1μ : (1 : ℕ → ℂ) ⍟ (fun n => ((μ n : ℤ) : ℂ)) = δ := by
      rw [LSeries.one_convolution_eq_zeta_convolution, ← one_eq_delta]
      simp_rw [← natCoe_apply, ← intCoe_apply, coe_mul, coe_zeta_mul_coe_moebius]
    have hdist : (twistA χ D) ⍟ (twistA χ D * ↗μ) =
        twistA χ D * ((1 : ℕ → ℂ) ⍟ (fun n => ((μ n : ℤ) : ℂ))) := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.convolution_def]
      simp only [Pi.mul_apply, LSeries.convolution_def, Finset.mul_sum, Pi.one_apply]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpn, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have ha : p.1 ≠ 0 := fun h => by rw [h, zero_mul] at hpn; exact hn0 (hpn.symm)
      have hb : p.2 ≠ 0 := fun h => by rw [h, mul_zero] at hpn; exact hn0 (hpn.symm)
      rw [← hpn, twistA_mul χ D ha hb]
      ring
    rw [hdist, h1μ]
    exact LSeries.mul_delta (by simp [twistA, allowedInd_one])
  rw [hconv, LSeries_delta, Pi.one_apply]

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
