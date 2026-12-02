import GoldbachBelowTwo.Analytic.AllEvenLoss
import GoldbachBelowTwo.Analytic.AllEvenOddHarmonic

/-!
# The closed-form lower bound (ae:den) for `G_*(Q)` (paper §4.1)

`G_*(Q) ≥ 3((log Q - .845)²/8 + .45 (log Q - .845))` for `log Q > .845`.

The paper's argument has three steps.
1. The double odd harmonic sum `oddDouble x ≥ log₊²x/8 + .45 log₊ x` (proved in
   `AllEvenOddHarmonic`).
2. Grouping by radical: with the auxiliary squarefree `s ∣ 2·3·5·…·23` weighted by
   `w(2) = 1`, `w(ℓ) = 1/(ℓ(ℓ-2))`,
   `G_*(Q) ≥ ∑_s w(s) ∑_{suv ≤ Q, u,v odd} 1/(uv) = ∑_s w(s) oddDouble(Q/s)`.
   This is isolated as `GstarGroupingPremise` (the local mass identity
   `(1 + 1/(ℓ(ℓ-2)))(1-1/ℓ)^{-2} - 1 = 2/(ℓ-2)` is proved as `aux_local_mass`).
3. Jensen (tangent line of the convex `φ(t) = t₊²/8 + .45 t₊`), with total auxiliary weight
   `W > 3` and `∑_s w(s) log s ≤ .845 W` (both proved here).
-/

open Real

namespace GoldbachBelowTwo

/-- The auxiliary primes `2, 3, …, 23`. (Irreducible: elaborating goals mentioning this
literal otherwise hits the recursion limit.) -/
@[irreducible] def auxPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

/-- Auxiliary weight: `1` at `2`, `1/(ℓ(ℓ-2))` at odd `ℓ`. -/
noncomputable def auxW (ℓ : ℕ) : ℝ := if ℓ = 2 then 1 else 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))

/-- `∑_{A ⊆ S} ∏_{ℓ ∈ A} w(ℓ)`. -/
noncomputable def auxMass (S : Finset ℕ) : ℝ := ∑ A ∈ S.powerset, ∏ ℓ ∈ A, auxW ℓ

/-- `∑_{A ⊆ S} (∏_{ℓ ∈ A} w(ℓ)) log (∏_{ℓ ∈ A} ℓ)`. -/
noncomputable def auxLogMass (S : Finset ℕ) : ℝ :=
  ∑ A ∈ S.powerset, (∏ ℓ ∈ A, auxW ℓ) * Real.log (∏ ℓ ∈ A, (ℓ : ℝ))

/-- The auxiliary sum `∑_{s ∣ 2·3·…·23} w(s) ∑_{suv ≤ Q, u,v odd} 1/(uv)`. -/
noncomputable def auxSum (Q : ℝ) : ℝ :=
  ∑ A ∈ auxPrimes.powerset, (∏ ℓ ∈ A, auxW ℓ) * oddDouble (Q / ∏ ℓ ∈ A, (ℓ : ℝ))

/-- **Grouping by radical** (paper, the step before Jensen): `G_*(Q)` dominates the
auxiliary sum. Left as a premise. -/
def GstarGroupingPremise : Prop := ∀ Q : ℝ, auxSum Q ≤ Gstar Q

/-- Local mass at an auxiliary odd prime:
`(1 + 1/(ℓ(ℓ-2)))(1 - 1/ℓ)^{-2} - 1 = 2/(ℓ-2)`. -/
theorem aux_local_mass (ℓ : ℝ) (hℓ : 2 < ℓ) :
    (1 + 1 / (ℓ * (ℓ - 2))) * (1 - 1 / ℓ)⁻¹ ^ 2 - 1 = 2 / (ℓ - 2) := by
  have h0 : ℓ ≠ 0 := by positivity
  have h1 : ℓ - 1 ≠ 0 := by intro h; linarith
  have h2 : ℓ - 2 ≠ 0 := by intro h; linarith
  have e : (1 - 1 / ℓ) = (ℓ - 1) / ℓ := by field_simp
  rw [e, inv_div]
  field_simp
  ring

/-- Local mass at a non-auxiliary odd prime: `(1 - 1/ℓ)^{-2} - 1 ≤ 2/(ℓ-2)`. -/
theorem nonaux_local_mass_le (ℓ : ℝ) (hℓ : 2 < ℓ) :
    (1 - 1 / ℓ)⁻¹ ^ 2 - 1 ≤ 2 / (ℓ - 2) := by
  have h := aux_local_mass ℓ hℓ
  have hpos : 0 ≤ 1 / (ℓ * (ℓ - 2)) := by
    apply div_nonneg zero_le_one; nlinarith
  have hsq : 0 ≤ (1 - 1 / ℓ)⁻¹ ^ 2 := sq_nonneg _
  nlinarith

theorem auxW_nonneg (ℓ : ℕ) (h : 2 ≤ ℓ) : 0 ≤ auxW ℓ := by
  unfold auxW
  split_ifs with h2
  · norm_num
  · have : (3 : ℝ) ≤ ℓ := by exact_mod_cast (show 3 ≤ ℓ by omega)
    apply div_nonneg zero_le_one; nlinarith

theorem auxMass_insert {ℓ : ℕ} {S : Finset ℕ} (h : ℓ ∉ S) :
    auxMass (insert ℓ S) = (1 + auxW ℓ) * auxMass S := by
  unfold auxMass
  rw [Finset.sum_powerset_insert h, add_mul, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun A hA => ?_)
  have hA' : ℓ ∉ A := fun hl => h (Finset.mem_powerset.mp hA hl)
  rw [Finset.prod_insert hA']

theorem auxLogMass_insert {ℓ : ℕ} {S : Finset ℕ} (h : ℓ ∉ S) (hS : ∀ p ∈ S, p ≠ 0)
    (hℓ : ℓ ≠ 0) :
    auxLogMass (insert ℓ S) =
      (1 + auxW ℓ) * auxLogMass S + auxW ℓ * Real.log ℓ * auxMass S := by
  unfold auxLogMass auxMass
  rw [Finset.sum_powerset_insert h]
  have e : ∑ t ∈ S.powerset, (∏ p ∈ insert ℓ t, auxW p) * Real.log (∏ p ∈ insert ℓ t, (p : ℝ)) =
      ∑ t ∈ S.powerset, (auxW ℓ * ((∏ p ∈ t, auxW p) * Real.log (∏ p ∈ t, (p : ℝ))) +
        auxW ℓ * Real.log ℓ * ∏ p ∈ t, auxW p) := by
    refine Finset.sum_congr rfl (fun A hA => ?_)
    have hA' : ℓ ∉ A := fun hl => h (Finset.mem_powerset.mp hA hl)
    rw [Finset.prod_insert hA', Finset.prod_insert hA']
    have hpos : ∏ p ∈ A, (p : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => by
      exact_mod_cast hS p (Finset.mem_powerset.mp hA hp))
    have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ
    rw [Real.log_mul hℓ' hpos]
    ring
  rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem auxMass_empty : auxMass ∅ = 1 := by simp [auxMass]

theorem auxLogMass_empty : auxLogMass ∅ = 0 := by simp [auxLogMass]

/-! ### Logarithm upper bounds for the primes through 23 -/

theorem log_lt_of_lt_taylor {a x : ℝ} (n : ℕ) (hx : 0 ≤ x) (ha : 0 < a)
    (h : a < ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) : Real.log a < x := by
  rw [Real.log_lt_iff_lt_exp ha]
  exact lt_of_lt_of_le h (Real.sum_le_exp_of_nonneg hx n)

theorem log3_lt : Real.log 3 < 10987 / 10000 :=
  log_lt_of_lt_taylor 14 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
theorem log5_lt : Real.log 5 < 16095 / 10000 :=
  log_lt_of_lt_taylor 14 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
theorem log7_lt : Real.log 7 < 1946 / 1000 :=
  log_lt_of_lt_taylor 14 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
theorem log11_lt : Real.log 11 < 2398 / 1000 :=
  log_lt_of_lt_taylor 16 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
theorem log13_lt : Real.log 13 < 2565 / 1000 :=
  log_lt_of_lt_taylor 16 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
theorem log17_lt : Real.log 17 < 2834 / 1000 :=
  log_lt_of_lt_taylor 16 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
theorem log19_lt : Real.log 19 < 2945 / 1000 :=
  log_lt_of_lt_taylor 16 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
theorem log23_lt : Real.log 23 < 3136 / 1000 :=
  log_lt_of_lt_taylor 16 (by norm_num) (by norm_num) (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

/-! ### Total auxiliary weight and mean logarithm -/

theorem auxPrimes_eq : auxPrimes = insert 2 (insert 3 (insert 5 (insert 7 (insert 11
    (insert 13 (insert 17 (insert 19 (insert 23 ∅)))))))) := by
  unfold auxPrimes; rfl

/-- The total auxiliary weight `W = 2 ∏_{3 ≤ ℓ ≤ 23} (1 + 1/(ℓ(ℓ-2)))`. -/
theorem auxMass_eq : auxMass auxPrimes =
    (1 + auxW 2) * ((1 + auxW 3) * ((1 + auxW 5) * ((1 + auxW 7) * ((1 + auxW 11) *
      ((1 + auxW 13) * ((1 + auxW 17) * ((1 + auxW 19) * ((1 + auxW 23) * 1)))))))) := by
  rw [auxPrimes_eq]
  simp (disch := decide) only [auxMass_insert, auxMass_empty]

/-- **Total auxiliary weight exceeds 3.** -/
theorem auxMass_gt_three : 3 < auxMass auxPrimes := by
  rw [auxMass_eq]
  simp only [auxW]
  norm_num

/-- **Mean logarithm is below .845**: `∑_s w(s) log s ≤ .845 ∑_s w(s)`. -/
theorem auxLogMass_le : auxLogMass auxPrimes ≤ 845 / 1000 * auxMass auxPrimes := by
  rw [auxPrimes_eq]
  simp (disch := decide) only [auxLogMass_insert, auxMass_insert, auxMass_empty,
    auxLogMass_empty]
  simp only [auxW]
  norm_num
  have h2 := Real.log_two_lt_d9
  have h3 := log3_lt
  have h5 := log5_lt
  have h7 := log7_lt
  have h11 := log11_lt
  have h13 := log13_lt
  have h17 := log17_lt
  have h19 := log19_lt
  have h23 := log23_lt
  norm_num at h2
  linarith

/-! ### Jensen via the tangent line -/

/-- Tangent-line bound for `φ(t) = t₊²/8 + .45 t₊` at `t₀ > 0`. -/
theorem phi_tangent {t t0 : ℝ} (ht0 : 0 < t0) :
    t0 ^ 2 / 8 + 45 / 100 * t0 + (t0 / 4 + 45 / 100) * (t - t0) ≤
      max 0 t ^ 2 / 8 + 45 / 100 * max 0 t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left ht]
    nlinarith
  · rw [max_eq_right ht.le]
    nlinarith [sq_nonneg (t - t0)]

/-- Jensen step for a general auxiliary prime set `S`. -/
theorem auxSum_ge_gen (S : Finset ℕ) (hS2 : ∀ p ∈ S, 2 ≤ p) (hW : 3 < auxMass S)
    (hL : auxLogMass S ≤ 845 / 1000 * auxMass S) {Q : ℝ} (hQ : 0 < Q)
    (hlog : 845 / 1000 < Real.log Q) :
    3 * ((Real.log Q - 845 / 1000) ^ 2 / 8 + 45 / 100 * (Real.log Q - 845 / 1000)) ≤
      ∑ A ∈ S.powerset, (∏ ℓ ∈ A, auxW ℓ) * oddDouble (Q / ∏ ℓ ∈ A, (ℓ : ℝ)) := by
  set t0 := Real.log Q - 845 / 1000 with ht0
  have ht0pos : 0 < t0 := by rw [ht0]; linarith
  have hmem : ∀ A ∈ S.powerset, ∀ p ∈ A, 2 ≤ p := by
    intro A hA p hp
    exact hS2 p (Finset.mem_powerset.mp hA hp)
  have hw : ∀ A ∈ S.powerset, 0 ≤ ∏ ℓ ∈ A, auxW ℓ := fun A hA =>
    Finset.prod_nonneg (fun p hp => auxW_nonneg p (hmem A hA p hp))
  have hs : ∀ A ∈ S.powerset, 0 < ∏ ℓ ∈ A, (ℓ : ℝ) := fun A hA =>
    Finset.prod_pos (fun p hp => by
      have := hmem A hA p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      linarith)
  -- pointwise lower bound
  have hpt : ∀ A ∈ S.powerset,
      (∏ ℓ ∈ A, auxW ℓ) * (t0 ^ 2 / 8 + 45 / 100 * t0 +
        (t0 / 4 + 45 / 100) * ((Real.log Q - Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) - t0)) ≤
      (∏ ℓ ∈ A, auxW ℓ) * oddDouble (Q / ∏ ℓ ∈ A, (ℓ : ℝ)) := by
    intro A hA
    apply mul_le_mul_of_nonneg_left _ (hw A hA)
    have h1 := phi_tangent (t := Real.log Q - Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) ht0pos
    have h2 := oddDouble_ge (div_pos hQ (hs A hA))
    rw [Real.log_div hQ.ne' (hs A hA).ne'] at h2
    linarith
  have hsum := Finset.sum_le_sum hpt
  have e : ∑ A ∈ S.powerset, (∏ ℓ ∈ A, auxW ℓ) * (t0 ^ 2 / 8 + 45 / 100 * t0 +
        (t0 / 4 + 45 / 100) * ((Real.log Q - Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) - t0)) =
      auxMass S * (t0 ^ 2 / 8 + 45 / 100 * t0) +
        (t0 / 4 + 45 / 100) * (845 / 1000 * auxMass S - auxLogMass S) := by
    have e1 : ∀ A ∈ S.powerset, (∏ ℓ ∈ A, auxW ℓ) * (t0 ^ 2 / 8 + 45 / 100 * t0 +
        (t0 / 4 + 45 / 100) * ((Real.log Q - Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) - t0)) =
        (∏ ℓ ∈ A, auxW ℓ) * (t0 ^ 2 / 8 + 45 / 100 * t0) + (t0 / 4 + 45 / 100) *
          (845 / 1000 * (∏ ℓ ∈ A, auxW ℓ) -
            (∏ ℓ ∈ A, auxW ℓ) * Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) := by
      intro A _
      rw [ht0]; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [e] at hsum
  have hphi : 0 < t0 ^ 2 / 8 + 45 / 100 * t0 := by positivity
  have hslope : 0 < t0 / 4 + 45 / 100 := by positivity
  nlinarith

/-- The auxiliary sum dominates `3 φ(log Q - .845)`. -/
theorem auxSum_ge {Q : ℝ} (hQ : 0 < Q) (hlog : 845 / 1000 < Real.log Q) :
    3 * ((Real.log Q - 845 / 1000) ^ 2 / 8 + 45 / 100 * (Real.log Q - 845 / 1000)) ≤
      auxSum Q := by
  have h2 : ∀ p ∈ auxPrimes, 2 ≤ p := by
    intro p hp
    simp only [auxPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have := auxSum_ge_gen auxPrimes h2 auxMass_gt_three auxLogMass_le hQ hlog
  unfold auxSum
  exact this

/-- **(ae:den)** `G_*(Q) ≥ 3((log Q - .845)²/8 + .45(log Q - .845))` for `log Q > .845`,
given the grouping-by-radical step. -/
theorem Gstar_ge (hgroup : GstarGroupingPremise) {Q : ℝ} (hQ : 0 < Q)
    (hlog : 845 / 1000 < Real.log Q) :
    3 * ((Real.log Q - 845 / 1000) ^ 2 / 8 + 45 / 100 * (Real.log Q - 845 / 1000)) ≤
      Gstar Q :=
  le_trans (auxSum_ge hQ hlog) (hgroup Q)

end GoldbachBelowTwo
