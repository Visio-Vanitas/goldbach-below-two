import GoldbachBelowTwo.Certificates.SignedWeight.Defs
import GoldbachBelowTwo.Core.Defs

/-!
# `signedWeight ≤ 18` on primes and products of two primes (paper §2.6)

A prime or a product of two primes has at most two distinct prime factors, so its label
pattern is a list of at most two labels `< 25`. The finite check over all such lists
(`1 + 25 + 25²` ordered lists, covering the `25 + C(26,2) = 350` unordered patterns) is done
by the kernel on exact integer arithmetic.
-/

namespace GoldbachBelowTwo.SignedWeight

theorem bandLabel_lt (N p : ℕ) : bandLabel N p < 25 := by
  unfold bandLabel
  have := Finset.card_filter_le (Finset.range 24) (fun k => ((bandStart (k + 1) : ℚ) : ℝ) ≤ logRatio N p)
  simp only [Finset.card_range] at this
  omega

/-- The finite check on single labels. -/
theorem check_single : ∀ a, a < 25 → patternUnits [a] ≤ 18 * (weightDen : ℤ) := by
  decide +kernel

/-- The finite check on (ordered) pairs of labels. -/
theorem check_pair : ∀ a, a < 25 → ∀ b, b < 25 → patternUnits [a, b] ≤ 18 * (weightDen : ℤ) := by
  decide +kernel

theorem patternUnits_le (l : List ℕ) (hl : l.length ≤ 2) (hlt : ∀ x ∈ l, x < 25) :
    patternUnits l ≤ 18 * (weightDen : ℤ) := by
  match l, hl, hlt with
  | [], _, _ => decide
  | [a], _, h => exact check_single a (h a (by simp))
  | [a, b], _, h => exact check_pair a (h a (by simp)) b (h b (by simp))
  | _ :: _ :: _ :: _, hl, _ => simp at hl

theorem length_labels_le (N m : ℕ) (hm : TwoFactor m) : (labels N m).length ≤ 2 := by
  unfold labels
  rw [List.length_map]
  refine le_trans (List.dedup_sublist _).length_le ?_
  rcases hm with hp | ⟨r, q, hr, hq, -, rfl⟩
  · simp [Nat.primeFactorsList_prime hp]
  · rw [(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq]

/-- §2.6: on a prime or a product of two primes the signed weight is at most 18. -/
theorem signedWeight_le_18 : ∀ N m, TwoFactor m → signedWeight N m ≤ 18 := by
  intro N m hm
  unfold signedWeight
  split_ifs
  · have h := patternUnits_le (labels N m) (length_labels_le N m hm) (by
      intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact bandLabel_lt N p)
    have hd : (0 : ℝ) < (weightDen : ℝ) := by norm_num [weightDen]
    rw [div_le_iff₀ hd]
    exact_mod_cast h
  · norm_num

end GoldbachBelowTwo.SignedWeight
