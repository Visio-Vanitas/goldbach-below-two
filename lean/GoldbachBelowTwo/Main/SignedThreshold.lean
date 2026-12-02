import GoldbachBelowTwo.Core.Split
import GoldbachBelowTwo.External.Premises
import GoldbachBelowTwo.Arithmetic.Comparison170
import GoldbachBelowTwo.Certificates.SignedWeight.Bound

/-!
# Theorem 3.12: an explicit threshold for `1 + 1.70`

For every even `N ≥ E_7(14000)`, `D_{0.699998}(N) > (3439258/10^12) H_N`.
-/

open Real

namespace GoldbachBelowTwo

/-- Tower lower bound, proved for symbolic arguments so that no tower is ever evaluated. -/
theorem E_add_two_ge_ten (j t : ℕ) : 10 ≤ E (j + 2) t := by
  rw [E.eq_2 t (j + 1)]
  have h6 : 1 ≤ E (j + 1) t := by
    rw [E.eq_2 t j]; exact Nat.one_le_pow _ _ (by norm_num)
  exact Nat.le_self_pow (by omega) 10

theorem E7_ge_two : 2 ≤ E 7 14000 := le_trans (by norm_num) (E_add_two_ge_ten 5 14000)

/-- Pointwise counting: `18 D_{1,2}(N) ≥ Σ w - Σ_{≥3 factors} w⁺`. -/
theorem eighteen_D12_ge (N : ℕ) (w : ℕ → ℝ) (hw : ∀ m, TwoFactor m → w m ≤ 18) :
    primeSum N w - positivePartSum N w ≤ 18 * (D12 N : ℝ) := by
  classical
  unfold primeSum positivePartSum D12
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => TwoFactor (N - p))]
  rw [Finset.filter_filter, Finset.filter_filter]
  have h1 : ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ TwoFactor (N - p)), w (N - p)
      ≤ ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ TwoFactor (N - p)), (18 : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact hw _ (Finset.mem_filter.1 hp).2.2
  have h2 : ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ ¬ TwoFactor (N - p)), w (N - p)
      ≤ ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ ¬ TwoFactor (N - p)),
          max (w (N - p)) 0 := by
    apply Finset.sum_le_sum
    intro p _
    exact le_max_left _ _
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem signed_pointwise (P : SignedSievePremises) (N : ℕ) (hN : Even N)
    (hN0 : E 7 14000 ≤ N) : (3439258 / 10 ^ 12 : ℝ) * H N < D b170 N := by
  have hH : 0 < H N := H_pos (le_trans E7_ge_two hN0)
  have hrows := P.rows_lower N hN hN0
  have hpos := P.positive_upper N hN hN0
  have h18 := eighteen_D12_ge N (SignedWeight.signedWeight N) (SignedWeight.signedWeight_le_18 N)
  have hsplit : (D12 N : ℝ) = D b170 N + B b170 N := by
    exact_mod_cast D12_eq_D_add_B b170 N
  have hbad := P.excluded_upper N hN hN0
  have hcmp := comparison170
  have hpre := Cert.prelog_eq
  have hbud := error_budget
  have h1 := P.eRow_le
  have h2 := P.ePosBad_le
  have hfee : Cert.finiteFee = 1 / 25000 := rfl
  -- never let arithmetic tactics see the tower `E 7 14000`
  clear hN0 hN
  have hs : 0 < (Cert.rowsLower - Cert.positiveCost - Cert.microCharge) / 18 - P.eRow - P.ePos
      - P.eBad - Cert.badPrice * Real.log (500000 / 349999) - 3439258 / 10 ^ 12 := by
    linarith
  have := mul_pos hs hH
  linarith

theorem signed_liLiu (P : SignedSievePremises) (N : ℕ) (hN : Even N)
    (hN0 : E 7 14000 ≤ N) : LiLiu b170 N := by
  have hH : 0 < H N := H_pos (le_trans E7_ge_two hN0)
  have h := signed_pointwise P N hN hN0
  clear hN0 hN
  have hD : (0 : ℝ) < D b170 N := by
    have : (0 : ℝ) < 3439258 / 10 ^ 12 * H N := by positivity
    linarith
  exact (liLiu_iff_D_pos b170 N).2 (by exact_mod_cast hD)

end GoldbachBelowTwo
