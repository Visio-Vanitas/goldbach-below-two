import GoldbachBelowTwo.Sieve.SelbergDiagonalization.Weights
import GoldbachBelowTwo.Distribution.WP57.SelbergMarkov

/-!
# WP-7 (T10): Markov lower bound for the ported Selberg normaliser `selbergJ`

`selbergJ g P ξ ≥ ∏_{p∈P}(1−g(p))^{-1} · (1 − ∑_{p∈P} g(p) log p / log ξ)`
(`transfer.tex`: "Markov's inequality retains more than `0.4` of this product").
-/

namespace GoldbachBelowTwo.Distribution.WP57

open GoldbachBelowTwo.Sieve

theorem selbergJ_ge_markov {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {xi : ℕ} (hxi : 2 ≤ xi) :
    (∏ p ∈ P, (1 - g p)⁻¹) * (1 - (∑ p ∈ P, Real.log p * g p) / Real.log xi) ≤
      selbergJ g P xi := by
  have hlam : 0 < Real.log xi := Real.log_pos (by exact_mod_cast hxi)
  have key := markov_selberg P g (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => ⟨(hg p hp).1.le, (hg p hp).2⟩)
    (fun p hp => Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)) hlam
  refine key.trans ?_
  set F : Finset (Finset ℕ) := P.powerset.filter (fun S : Finset ℕ => ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log xi)
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) F := by
    intro S hS T hT hST
    have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
      hP p (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hp)
    have hTp : ∀ p ∈ T, p.Prime := fun p hp =>
      hP p (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)
    rw [← Nat.primeFactors_prod hSp, ← Nat.primeFactors_prod hTp]
    exact congrArg Nat.primeFactors hST
  have heq : ∑ S ∈ F, ∏ p ∈ S, (g p / (1 - g p)) =
      ∑ d ∈ F.image (fun S => ∏ p ∈ S, p), selbergH g d := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
      hP p (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hp)
    simp [selbergH, Nat.primeFactors_prod hSp]
  rw [heq]
  unfold selbergJ
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [mem_D_xi_iff]
    refine ⟨⟨S, hS.1, rfl⟩, ?_⟩
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => hP p (hS.1 hp)
    have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hSp p hp).pos
    have hlog : Real.log (∏ p ∈ S, (p : ℝ)) ≤ Real.log xi := by
      rw [Real.log_prod (fun p hp => by exact_mod_cast (hSp p hp).ne_zero)]
      exact hS.2
    have := (Real.log_le_log_iff hpos (by exact_mod_cast (by omega : 0 < xi))).mp hlog
    rw [← Nat.cast_prod] at this
    exact_mod_cast this
  · intro d hd _
    exact selbergH_nonneg hg (primeFactors_subset_of_mem_D_xi hP hd)

end GoldbachBelowTwo.Distribution.WP57
