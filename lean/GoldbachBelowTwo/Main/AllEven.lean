import GoldbachBelowTwo.Core.Split
import GoldbachBelowTwo.Core.SingularSeries
import GoldbachBelowTwo.External.Premises
import GoldbachBelowTwo.Arithmetic.ExpBounds

/-!
# Theorem 4.1: every even `N ≥ 4` has `D_{2499/2500}(N) > 0`
-/

open Real

namespace GoldbachBelowTwo

/-- A verified Goldbach pair gives `D_b(N) > 0` with `r = 1`. -/
theorem D_pos_of_goldbach (b : ℝ) {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p + q = N) :
    0 < D b N := by
  classical
  unfold D
  apply Finset.card_pos.2
  refine ⟨p, ?_⟩
  have hq2 := hq.two_le
  have hpN : p < N := by omega
  have hNp : N - p = q := by omega
  rw [Finset.mem_filter, Finset.mem_range, hNp]
  exact ⟨hpN, hp, factorOK_of_prime b hq⟩

/-- `c · H_N < D` with `c > 0` and `N ≥ 4` gives `D > 0`. -/
theorem D_pos_of_lower {b c : ℝ} {N : ℕ} (h4 : 4 ≤ N) (hc : 0 < c) (h : c * H N < D b N) :
    0 < D b N := by
  have hH : 0 < H N := H_pos (by omega)
  have : (0 : ℝ) < c * H N := mul_pos hc hH
  exact_mod_cast this.trans h

theorem all_even (P : AllEvenPremises) (N : ℕ) (hN : Even N) (h4 : 4 ≤ N) : 0 < D bAll N := by
  by_cases hlog : Real.log N < 4283 / 100
  · have hle := le_of_log_lt (by omega) hlog
    obtain ⟨p, q, hp, hq, hpq⟩ := P.goldbach_verified N hN h4 hle
    exact D_pos_of_goldbach bAll hp hq hpq
  · rw [not_lt] at hlog
    rcases le_or_gt (Real.log N) 980 with h980 | h980
    · exact D_pos_of_lower h4 (by norm_num) (P.cells N hN hlog h980)
    · rcases le_or_gt (Real.log N) 4600 with h46 | h46
      · exact D_pos_of_lower h4 (by norm_num) (P.bridge N hN h980.le h46)
      · exact D_pos_of_lower h4 (by norm_num) (P.half_line N hN h46.le)

theorem all_even_liLiu (P : AllEvenPremises) (N : ℕ) (hN : Even N) (h4 : 4 ≤ N) :
    LiLiu bAll N :=
  (liLiu_iff_D_pos bAll N).2 (all_even P N hN h4)

end GoldbachBelowTwo
