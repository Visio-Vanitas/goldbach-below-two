import GoldbachBelowTwo.Upper170.FamilySieve
import GoldbachBelowTwo.Upper170.ExcludedPairs
import GoldbachBelowTwo.Core.SingularSeries
import GoldbachBelowTwo.Certificates.Data

/-!
# The excluded semiprimes: `B_b(N) ≤ (K ∫_θ^{1/2} du/(u(1-u)) + ε) H_N` (paper §3.5)

`ExcludedSieveInputs b θ K N` collects, for one `N`, exactly the analytic inputs of
`upper.tex` (Prop. `upper-bad`), as narrow fields:

* `upper`     : the upper sieve `λ` (any; Chan's ordered sieve in the paper) majorizes the
                prime indicator of `N - rq` on the excluded pairs, up to a correction `s`
                (complements below the sifting range);
* `density`   : the sieve mean on each pair is at most `(K + eDens) C_N / log N`
                (`K` = the certified upper-sieve coefficient, `Cert.badPrice` for `1+1.70`);
* `remainder` : the progression remainder of the pair family against `λ` is `≤ eRem H_N`
                (distribution premise, paper: Section `distribution` applied to the
                convolution of the two prime indicators against this sieve);
* `small`     : the corrections sum to `≤ eSmall H_N`;
* `angle`     : Lemma `upper-angle`: `#pairs ≤ (N / log N) (∫_θ^{1/2} du/(u(1-u)) + eAng)`
                (Dusart, Thms 5.2, 6.9, partial summation).

`excluded_upper_of_inputs` proves the bound (with `eBad` the explicit combination
`errTotal`); `excluded_upper_angle_of_inputs` produces exactly the field
`SignedFinePremises.excluded_upper_angle`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open Classical in
structure ExcludedSieveInputs (b θ K : ℝ) (N : ℕ) where
  Ds : Finset ℕ
  lam : ℕ → ℝ
  s : ℕ × ℕ → ℝ
  eDens : ℝ
  eRem : ℝ
  eSmall : ℝ
  eAng : ℝ
  K_add_nonneg : 0 ≤ K + eDens
  upper : ∀ x ∈ excludedPairs b N,
    (if (N - x.1 * x.2).Prime then (1 : ℝ) else 0) ≤ divSumOn Ds lam (N - x.1 * x.2) + s x
  density : ∀ x ∈ excludedPairs b N,
    mainDensity Ds lam (x.1 * x.2) ≤ (K + eDens) * (CN N / Real.log N)
  remainder : familyRem N (excludedPairs b N) (fun x => x.1 * x.2) (fun _ => 1) Ds lam
    ≤ eRem * H N
  small : ∑ x ∈ excludedPairs b N, s x ≤ eSmall * H N
  angle : ((excludedPairs b N).card : ℝ)
    ≤ N / Real.log N * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + eAng)

namespace ExcludedSieveInputs

variable {b θ K : ℝ} {N : ℕ}

/-- The total error (units `H_N`). -/
noncomputable def errTotal (I : ExcludedSieveInputs b θ K N) : ℝ :=
  K * I.eAng + I.eDens * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + I.eAng) + I.eRem + I.eSmall

theorem H_eq (N : ℕ) : H N = CN N / Real.log N * (N / Real.log N) := by
  unfold H; rw [div_mul_div_comm, ← sq]

/-- **Prop. `upper-bad` (form used in §3.5), from the inputs.** -/
theorem excluded_upper_of_inputs (I : ExcludedSieveInputs b θ K N) :
    (B b N : ℝ) ≤ (K * (∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + I.errTotal) * H N := by
  classical
  set A := excludedPairs b N
  set J := ∫ u in θ..(1 / 2), 1 / (u * (1 - u))
  have hB := B_le_pairs b N
  have hF := family_upper_unif N A (fun x => x.1 * x.2) (fun _ => 1)
    (fun x => if (N - x.1 * x.2).Prime then (1 : ℝ) else 0) I.s I.Ds I.lam
    ((K + I.eDens) * (CN N / Real.log N)) (fun _ _ => zero_le_one) I.upper I.density
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hF
  have hc : 0 ≤ (K + I.eDens) * (CN N / Real.log N) :=
    mul_nonneg I.K_add_nonneg (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N))
  have hmain : (K + I.eDens) * (CN N / Real.log N) * (A.card : ℝ)
      ≤ (K + I.eDens) * (CN N / Real.log N) * (N / Real.log N * (J + I.eAng)) :=
    mul_le_mul_of_nonneg_left I.angle hc
  have hrw : (K + I.eDens) * (CN N / Real.log N) * (N / Real.log N * (J + I.eAng))
      = (K * J + K * I.eAng + I.eDens * (J + I.eAng)) * H N := by
    rw [H_eq]; ring
  have hr := I.remainder
  have hs := I.small
  unfold errTotal
  rw [hrw] at hmain
  nlinarith

end ExcludedSieveInputs

/-- The `1 + 1.70` instance: the field `SignedFinePremises.excluded_upper_angle`, from
per-`N` inputs with `K = Cert.badPrice`, `θ = 349999/849999` and a uniform error `eBad`. -/
theorem excluded_upper_angle_of_inputs (eBad : ℝ)
    (inp : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      ExcludedSieveInputs b170 (349999 / 849999) Cert.badPrice N)
    (herr : ∀ N hN hN0, (inp N hN hN0).errTotal ≤ eBad)
    (hH : ∀ N : ℕ, E 7 14000 ≤ N → 0 ≤ H N) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (B b170 N : ℝ) ≤
        (Cert.badPrice * (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))) + eBad)
          * H N := by
  intro N hN hN0
  have h := (inp N hN hN0).excluded_upper_of_inputs
  have h2 := mul_le_mul_of_nonneg_right (herr N hN hN0) (hH N hN0)
  nlinarith

end GoldbachBelowTwo.Upper170
