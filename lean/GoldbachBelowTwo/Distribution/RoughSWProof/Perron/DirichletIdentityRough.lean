import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.DirichletIdentity

/-!
# Piece (b) for the rough coefficients: `RoughSWDirichletIdentity` holds

`∑ g(n) 1_{P^-(n)>w,(n,k)=1} χ(n) n^{-s} = (L(s,χ) ∏_{p ≤ w or (p∣k, p>w)}(1-χ(p)p^{-s}))^{±1}`
on `Re s > 1`, for `g = 1` (`+1`) and `g = μ` (`-1`). No premise.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open Complex GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof
open scoped LSeries.notation

theorem deletedPrimes_prime (w : ℝ) (k : ℕ) : ∀ p ∈ deletedPrimes w k, p.Prime := by
  intro p hp
  rcases Finset.mem_union.1 hp with h | h
  · exact Nat.prime_of_mem_primesBelow h
  · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 h).1

theorem allowed_deleted_iff {w : ℝ} (hw : 0 ≤ w) {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, p ∉ deletedPrimes w k) ↔ n.Coprime k ∧ RoughAbove w n := by
  constructor
  · intro H
    have hrough : RoughAbove w n := by
      intro p hp
      have hpD := H p hp
      have : p ∉ (⌊w⌋₊ + 1).primesBelow := fun h => hpD (Finset.mem_union_left _ h)
      have hle : ¬ p < ⌊w⌋₊ + 1 := fun h =>
        this (Nat.mem_primesBelow.2 ⟨h, Nat.prime_of_mem_primeFactors hp⟩)
      exact (Nat.floor_lt hw).1 (by omega)
    refine ⟨?_, hrough⟩
    by_contra hc
    obtain ⟨q, hq, hqn, hqk⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    have hqn' : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩
    have hqk' : q ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqk, hk.ne'⟩
    exact H q hqn' (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqk', hrough q hqn'⟩))
  · rintro ⟨hc, hr⟩ p hp hpD
    rcases Finset.mem_union.1 hpD with h | h
    · have h1 : p < ⌊w⌋₊ + 1 := Nat.lt_of_mem_primesBelow h
      have h2 : p ≤ ⌊w⌋₊ := by omega
      have : (p : ℝ) ≤ w := (Nat.le_floor_iff hw).1 h2
      linarith [hr p hp]
    · have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 h).1
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, Nat.prime_of_mem_primeFactors hp, hpn, hpk⟩ hc

theorem roughCoeff_eq {g : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w) {k : ℕ} (hk : 0 < k) {j : ℕ}
    (χ : DirichletCharacter ℂ j) {n : ℕ} (hn : n ≠ 0) :
    roughCoeff g w k χ n = twistA χ (deletedPrimes w k) n * (g n : ℂ) := by
  classical
  unfold roughCoeff twistA allowedInd roughSeq
  by_cases hc : n.Coprime k <;> by_cases hr : RoughAbove w n
  · rw [if_pos ((allowed_deleted_iff hw hk hn).2 ⟨hc, hr⟩)]
    have e1 : (if n.Coprime k then g n else 0) = g n := if_pos hc
    simp [hr, e1]; ring
  · rw [if_neg (fun h => hr ((allowed_deleted_iff hw hk hn).1 h).2)]
    simp [hc, hr]
  · rw [if_neg (fun h => hc ((allowed_deleted_iff hw hk hn).1 h).1)]
    simp [hc, hr]
  · rw [if_neg (fun h => hc ((allowed_deleted_iff hw hk hn).1 h).1)]
    simp [hc, hr]

/-- **Piece (b) proved.** -/
theorem roughSWDirichletIdentity : RoughSWDirichletIdentity := by
  intro j _ χ k hk g hg w hw s hs
  have hw0 : 0 ≤ w := le_trans (Real.exp_pos 4).le hw
  have hA := LSeries_twistA_eq χ (deletedPrimes w k) (deletedPrimes_prime w k) hs
  rcases hg with rfl | rfl
  · have hsg : swSign (fun _ : ℕ => (1 : ℝ)) = 1 := by unfold swSign; simp
    unfold roughDirichletFn
    rw [hsg, zpow_one, LSeries_congr (fun hn => roughCoeff_eq hw0 hk χ hn) s]
    simpa [eulerDeleted] using hA
  · have hne : (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)) ≠ fun _ => 1 := by
      intro h; have := congrFun h 0; simp at this
    have hsg : swSign (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)) = -1 := by
      unfold swSign; simp only [hne, if_false]
    unfold roughDirichletFn
    rw [hsg, zpow_neg, zpow_one, LSeries_congr (fun hn => roughCoeff_eq hw0 hk χ hn) s]
    have hM := LSeries_twistA_mul_mu χ (deletedPrimes w k) hs
    have he : LSeries (fun n => twistA χ (deletedPrimes w k) n *
        (((ArithmeticFunction.moebius n : ℝ)) : ℂ)) s =
        LSeries (twistA χ (deletedPrimes w k) * ↗ArithmeticFunction.moebius) s := by
      refine LSeries_congr (fun {n} _ => ?_) s
      simp
    rw [he, eq_inv_of_mul_eq_one_right hM, hA]
    rfl

/-- **The contour premise from the two remaining residual premises.** -/
theorem roughSWContourPremise_of_perron_shift (hP : RoughSWPerronPremise)
    (hS : RoughSWShiftPremise) : Contour.RoughSWContourPremise :=
  roughSWContourPremise_of_pieces hP roughSWDirichletIdentity hS

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
