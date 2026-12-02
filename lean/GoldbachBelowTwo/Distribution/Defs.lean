import Mathlib

/-!
# Distribution in progressions: basic objects (paper §3.1)

* `apSum s α d a k`  = `∑_{n ∈ s, n ≡ a (d), (n,k)=1} α n`;
* `copSum s α m`     = `∑_{n ∈ s, (n,m)=1} α n`;
* `apDisc s α d a k` = `apSum s α d a k - copSum s α (k*d) / φ(d)`, the left side of the
  auxiliary progression estimate (`distribution.tex`, eq. `dist-aux`).

Proved here (all elementary, no premise):
* `sum_reduced_apSum` / `sum_reduced_apDisc` : summing over the reduced classes gives the
  coprime mean, so the discrepancies average to zero (used for "the average over reduced
  classes" in the Bordignon–Starichkova step);
* `le_two_mul_totient_sq` : `n ≤ 2 φ(n)^2`, i.e. `φ(j) ≥ √(j/2)` (used in Lemma
  `dist-rough-sw` for large moduli);
* `card_filter_modEq_Ico_le` : an interval of length `ℓ` contains at most `(ℓ-1)/j + 1`
  integers of a fixed class mod `j`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution

/-- `∑_{n ∈ s, n ≡ a (mod d), (n,k)=1} α n`. -/
noncomputable def apSum (s : Finset ℕ) (α : ℕ → ℝ) (d a k : ℕ) : ℝ :=
  ∑ n ∈ s.filter (fun n => n ≡ a [MOD d] ∧ n.Coprime k), α n

/-- `∑_{n ∈ s, (n,m)=1} α n`. -/
noncomputable def copSum (s : Finset ℕ) (α : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ s.filter (fun n => n.Coprime m), α n

/-- The progression discrepancy of `dist-aux`:
`∑_{n≡a (d), (n,k)=1} α n - φ(d)⁻¹ ∑_{(n,kd)=1} α n`. -/
noncomputable def apDisc (s : Finset ℕ) (α : ℕ → ℝ) (d a k : ℕ) : ℝ :=
  apSum s α d a k - copSum s α (k * d) / (Nat.totient d : ℝ)

/-- The reduced residues mod `d`. -/
def reduced (d : ℕ) : Finset ℕ := (range d).filter (fun a => a.Coprime d)

theorem card_reduced (d : ℕ) : (reduced d).card = Nat.totient d := by
  unfold reduced; rw [Nat.totient]
  congr 1
  ext a
  simp [Nat.coprime_comm]

/-- Summing the class sums over the reduced classes gives the coprime sum. -/
theorem sum_reduced_apSum (s : Finset ℕ) (α : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∑ a ∈ reduced d, apSum s α d a k = copSum s α (k * d) := by
  unfold apSum copSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have h1 : ∀ a ∈ reduced d, (if (n ≡ a [MOD d] ∧ n.Coprime k) then α n else 0) =
      if n % d = a then (if n.Coprime k then α n else 0) else 0 := by
    intro a ha
    have ha' : a < d := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hiff : n ≡ a [MOD d] ↔ n % d = a := by
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt ha']
    by_cases h : n % d = a <;> by_cases h' : n.Coprime k <;> simp [hiff, h, h']
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
  have hmem : n % d ∈ reduced d ↔ n.Coprime d := by
    simp only [reduced, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hd, true_and]
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  have hc : n.Coprime (k * d) ↔ n.Coprime k ∧ n.Coprime d := Nat.coprime_mul_iff_right
  rw [if_congr hmem rfl rfl, if_congr hc rfl rfl]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- The discrepancies average to zero over the reduced classes. -/
theorem sum_reduced_apDisc (s : Finset ℕ) (α : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∑ a ∈ reduced d, apDisc s α d a k = 0 := by
  unfold apDisc
  rw [Finset.sum_sub_distrib, sum_reduced_apSum s α hd k, Finset.sum_const, card_reduced,
    nsmul_eq_mul]
  have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 hd
  field_simp
  ring

/-- `n ≤ c(n) φ(n)^2` with `c(n) = 2` for even `n`, `1` for odd `n`. -/
theorem le_totient_sq_aux (n : ℕ) : n ≤ (if 2 ∣ n then 2 else 1) * Nat.totient n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p e hp he =>
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Nat.totient_prime_pow hp he, Nat.add_sub_cancel]
    have hpe : 1 ≤ p ^ e' := Nat.one_le_pow _ _ hp.pos
    by_cases h2 : p = 2
    · subst h2
      have : 2 ∣ 2 ^ (e' + 1) := dvd_pow_self 2 (by omega)
      rw [if_pos this, pow_succ]
      norm_num
      nlinarith
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hnd : ¬ 2 ∣ p ^ (e' + 1) := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h)
        exact h2 this.symm
      rw [if_neg hnd, one_mul, pow_succ, mul_pow]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      have hq : (q + 3 - 1) = q + 2 := by omega
      rw [hq]
      have hsq : q + 3 ≤ (q + 2) ^ 2 := by nlinarith
      calc (q + 3) ^ e' * (q + 3) ≤ ((q + 3) ^ e') ^ 2 * (q + 2) ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) hsq
        _ = ((q + 3) ^ e') ^ 2 * (q + 2) ^ 2 := rfl
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    have hnot : ¬ (2 ∣ a ∧ 2 ∣ b) := by
      rintro ⟨h1, h2⟩
      have := Nat.dvd_gcd h1 h2
      rw [hab] at this
      omega
    have hiff : 2 ∣ a * b ↔ 2 ∣ a ∨ 2 ∣ b := Nat.Prime.dvd_mul Nat.prime_two
    by_cases h1 : 2 ∣ a <;> by_cases h2 : 2 ∣ b
    · exact absurd ⟨h1, h2⟩ hnot
    · rw [if_pos (hiff.2 (Or.inl h1))]
      rw [if_pos h1] at iha; rw [if_neg h2] at ihb
      calc a * b ≤ (2 * Nat.totient a ^ 2) * (1 * Nat.totient b ^ 2) := Nat.mul_le_mul iha ihb
        _ = 2 * (Nat.totient a * Nat.totient b) ^ 2 := by ring
    · rw [if_pos (hiff.2 (Or.inr h2))]
      rw [if_neg h1] at iha; rw [if_pos h2] at ihb
      calc a * b ≤ (1 * Nat.totient a ^ 2) * (2 * Nat.totient b ^ 2) := Nat.mul_le_mul iha ihb
        _ = 2 * (Nat.totient a * Nat.totient b) ^ 2 := by ring
    · rw [if_neg (by rw [hiff]; tauto)]
      rw [if_neg h1] at iha; rw [if_neg h2] at ihb
      calc a * b ≤ (1 * Nat.totient a ^ 2) * (1 * Nat.totient b ^ 2) := Nat.mul_le_mul iha ihb
        _ = 1 * (Nat.totient a * Nat.totient b) ^ 2 := by ring

/-- `n ≤ 2 φ(n)^2`, i.e. `φ(n) ≥ √(n/2)`. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * Nat.totient n ^ 2 := by
  refine le_trans (le_totient_sq_aux n) (Nat.mul_le_mul_right _ ?_)
  split_ifs <;> norm_num

/-- Real form: `√j ≤ √2 · φ(j)`. -/
theorem sqrt_le_sqrt_two_mul_totient (j : ℕ) :
    Real.sqrt j ≤ Real.sqrt 2 * Nat.totient j := by
  have h : (j : ℝ) ≤ 2 * (Nat.totient j : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq j
  calc Real.sqrt j ≤ Real.sqrt (2 * (Nat.totient j : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt 2 * Nat.totient j := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]

/-- At most `(B-A-1)/j + 1` integers of `[A, B)` lie in a fixed class mod `j`. -/
theorem card_filter_modEq_Ico_le (A B j h : ℕ) (hj : 0 < j) :
    ((Finset.Ico A B).filter (fun n => n ≡ h [MOD j])).card ≤ (B - A - 1) / j + 1 := by
  have := Finset.card_le_card_of_injOn (fun n => (n - A) / j)
    (s := (Finset.Ico A B).filter (fun n => n ≡ h [MOD j])) (t := range ((B - A - 1) / j + 1))
    (by
      intro n hn
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (n - A) / j ≤ (B - A - 1) / j := Nat.div_le_div_right (by omega)
      omega)
    (by
      intro n1 hn1 n2 hn2 heq
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hn1 hn2
      simp only at heq
      have hm : n1 ≡ n2 [MOD j] := hn1.2.trans hn2.2.symm
      have hm' : n1 - A ≡ n2 - A [MOD j] := by
        have e1 : n1 - A + A = n1 := by omega
        have e2 : n2 - A + A = n2 := by omega
        rw [← e1, ← e2] at hm
        exact Nat.ModEq.add_right_cancel' A hm
      have d1 := Nat.div_add_mod (n1 - A) j
      have d2 := Nat.div_add_mod (n2 - A) j
      unfold Nat.ModEq at hm'
      rw [heq, hm'] at d1
      omega)
  simpa using this

/-- Real-valued version of the class count on an interval `[A,B)` inside `[U, 2U]`. -/
theorem card_filter_modEq_Ico_le_real {A B j h : ℕ} {U : ℝ} (hU : 0 ≤ U) (hj : 0 < j) (hA : U ≤ A)
    (hB : (B : ℝ) ≤ 2 * U + 1) :
    (((Finset.Ico A B).filter (fun n => n ≡ h [MOD j])).card : ℝ) ≤ U / j + 1 := by
  have h1 := card_filter_modEq_Ico_le A B j h hj
  have h2 : (((B - A - 1) / j : ℕ) : ℝ) ≤ ((B - A - 1 : ℕ) : ℝ) / j := Nat.cast_div_le
  have h3 : ((B - A - 1 : ℕ) : ℝ) ≤ U := by
    by_cases hBA : A + 1 ≤ B
    · have : B - A - 1 = B - (A + 1) := by omega
      rw [this, Nat.cast_sub hBA]
      push_cast
      linarith
    · have : B - A - 1 = 0 := by omega
      rw [this]
      simpa using hU
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  calc (((Finset.Ico A B).filter (fun n => n ≡ h [MOD j])).card : ℝ)
      ≤ (((B - A - 1) / j + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ U / j + 1 := by
      push_cast
      have : ((B - A - 1 : ℕ) : ℝ) / j ≤ U / j := div_le_div_of_nonneg_right h3 hjpos.le
      linarith

/-- An interval `[A,B)` inside `[U,2U]` has at most `U + 1` integers. -/
theorem card_Ico_le_real {A B : ℕ} {U : ℝ} (hU : 0 ≤ U) (hA : U ≤ A) (hB : (B : ℝ) ≤ 2 * U + 1) :
    ((Finset.Ico A B).card : ℝ) ≤ U + 1 := by
  rw [Nat.card_Ico]
  by_cases hBA : A ≤ B
  · rw [Nat.cast_sub hBA]; linarith
  · have : B - A = 0 := by omega
    rw [this]
    simp only [Nat.cast_zero]
    linarith

end GoldbachBelowTwo.Distribution
