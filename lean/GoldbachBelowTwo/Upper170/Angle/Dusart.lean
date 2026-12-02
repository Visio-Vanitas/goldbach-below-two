import GoldbachBelowTwo.Upper170.Angle.PrimeCount

/-!
# Dusart-type bounds for `π(x)`, as a narrow premise, and the pointwise fiber bound

`DusartBounds` is the explicit prime-counting input of Lemma `upper-angle`
(P. Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018);
Thms 5.2 / 6.9 and their corollaries for `π(x)`):

* `π(x) ≤ x/log x · (1 + 1/log x + 2.53816/log² x)` for `x > 1`;
* `π(x) ≥ x/log x · (1 + 1/log x + 2/log² x)` for `x ≥ 88789`.

(The constants are taken as premises: check them against the published statement before
instantiating.) From them, every fiber count of `PrimeCount.lean` is bounded by
`dusU M - dusL (r - 1)` once `r - 1 ≥ 88789`.
-/

open Finset Real

namespace GoldbachBelowTwo.Upper170

/-- Dusart's upper profile `x/log x (1 + 1/log x + 2.53816/log² x)`. -/
noncomputable def dusU (x : ℝ) : ℝ :=
  x / Real.log x * (1 + 1 / Real.log x + 2.53816 / Real.log x ^ 2)

/-- Dusart's lower profile `x/log x (1 + 1/log x + 2/log² x)`. -/
noncomputable def dusL (x : ℝ) : ℝ :=
  x / Real.log x * (1 + 1 / Real.log x + 2 / Real.log x ^ 2)

/-- Explicit prime-counting bounds (Dusart 2018), as a premise. -/
structure DusartBounds : Prop where
  upper : ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ dusU x
  lower : ∀ x : ℝ, 88789 ≤ x → dusL x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)

theorem DusartBounds.upper_nat (hD : DusartBounds) {M : ℕ} (hM : 2 ≤ M) :
    (Nat.primeCounting M : ℝ) ≤ dusU M := by
  have := hD.upper (M : ℝ) (by exact_mod_cast hM)
  rwa [Nat.floor_natCast] at this

theorem DusartBounds.lower_nat (hD : DusartBounds) {M : ℕ} (hM : 88789 ≤ M) :
    dusL M ≤ (Nat.primeCounting M : ℝ) := by
  have := hD.lower (M : ℝ) (by exact_mod_cast hM)
  rwa [Nat.floor_natCast] at this

/-- Pointwise fiber bound: `π(M) - π(r-1) ≤ max 0 (dusU M - dusL (r-1))` for `r - 1 ≥ 88789`. -/
theorem fiber_le_dusart (hD : DusartBounds) {M r : ℕ} (hM : 2 ≤ M) (hr : 88789 ≤ r - 1) :
    ((Nat.primeCounting M - Nat.primeCounting' r : ℕ) : ℝ)
      ≤ max 0 (dusU M - dusL ((r - 1 : ℕ) : ℝ)) := by
  rw [← Nat.primeCounting_sub_one]
  rcases le_or_gt (Nat.primeCounting (r - 1)) (Nat.primeCounting M) with h | h
  · rw [Nat.cast_sub h]
    have h1 := hD.upper_nat hM
    have h2 := hD.lower_nat hr
    exact le_max_of_le_right (by linarith)
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    exact le_max_left _ _

/-- The excluded-pair count, bounded by the prime sum over `r` with the fiber counts made
explicit (`π` differences); combine with `fiber_le_dusart` on the range `r > 88790`. -/
theorem card_excludedPairs_le_real {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ((excludedPairs b N).card : ℝ) ≤ ∑ r ∈ angleSmall N,
      ((Nat.primeCounting (angleTop b N r) - Nat.primeCounting' r : ℕ) : ℝ) := by
  exact_mod_cast card_excludedPairs_le_primeCounting hb N

/-- The residual partial-summation step of Lemma `upper-angle`, as a narrow premise:
the prime sum over `r` of the fiber counts is at most `(N/log N)(∫_θ^{1/2} du/(u(1-u)) + eAng)`.
(Paper: split `r ≤ 88790` (trivial: `M_r ≤ r^{1/b}`), then `fiber_le_dusart` and partial
summation of `dusU(M_r) - dusL(r-1)` over primes `r` against `θ(x)`, compared with
`AngleAntideriv.integral_radial`.) -/
structure AnglePrimeSum (b θ eAng : ℝ) (N : ℕ) : Prop where
  sum_le : (∑ r ∈ angleSmall N,
      ((Nat.primeCounting (angleTop b N r) - Nat.primeCounting' r : ℕ) : ℝ))
    ≤ N / Real.log N * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + eAng)

/-- The `angle` field of `ExcludedSieveInputs`, from the prime-sum premise. -/
theorem angle_of_primeSum {b θ eAng : ℝ} (hb : 0 < b) {N : ℕ} (h : AnglePrimeSum b θ eAng N) :
    ((excludedPairs b N).card : ℝ)
      ≤ N / Real.log N * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + eAng) :=
  (card_excludedPairs_le_real hb N).trans h.sum_le

end GoldbachBelowTwo.Upper170
