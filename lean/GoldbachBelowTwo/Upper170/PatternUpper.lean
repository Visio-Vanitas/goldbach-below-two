import GoldbachBelowTwo.Upper170.FamilySieve
import GoldbachBelowTwo.Upper170.PrimeCover
import GoldbachBelowTwo.Upper170.ExcludedUpper
import GoldbachBelowTwo.External.Pos170Premises

/-!
# Per-pattern upper bounds for the positive part of `1 + 1.70`, generically (paper §3.5)

One generic theorem replaces the 15,629 numeric premises `Pos170Premises.pattern_upper`.
For a pattern `e` and an `N`, `PatternSieveInputs e N` asks for:

* a weighted family `A` of factorization tuples (`List ℕ`) with values `m a` and weights
  `ω a ≥ 0` that **covers** the pattern weight: `phi e N (N-p)` (on rough `N-p` with
  `sortedLabels = e.b`) is at most the total weight of the tuples with `m a = N - p`;
* an upper sieve `λ` on `Ds` majorizing the prime indicator of `N - m a` up to `s a`;
* `main`: the sieve main term `∑_a ω_a ∑_d λ_d 1_{(m a,d)=1}/φ(d) ≤ (cost e + eMain) H_N`.
  This is where the pattern-specific numbers enter (`K`, `d`, `local`, the subinterval
  masses): see `main_of_uniform` for the form `κ · mass ≤ cost + eMain`;
* `remainder` (distribution premise) `≤ eRem H_N`, and `small` `≤ eSmall H_N`.

`patSum_le_of_inputs` gives `patSum e N ≤ (cost e + eMain + eRem + eSmall) H_N`, and
`pattern_upper_of_inputs` the exact field `Pos170Premises.pattern_upper`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open Pos170 SignedWeight

open Classical in
/-- The per-prime summand of `patSum e N`, as a function of `n = N - p`. -/
noncomputable def patF (e : PosPat) (N n : ℕ) : ℝ :=
  if IsRough N n ∧ sortedLabels N n = e.b then phi e N n else 0

open Classical in
structure PatternSieveInputs (e : PosPat) (N : ℕ) where
  A : Finset (List ℕ)
  m : List ℕ → ℕ
  ω : List ℕ → ℝ
  Ds : Finset ℕ
  lam : ℕ → ℝ
  s : List ℕ → ℝ
  eMain : ℝ
  eRem : ℝ
  eSmall : ℝ
  ω_nonneg : ∀ a ∈ A, 0 ≤ ω a
  cover : ∀ p ∈ primesNT N, patF e N (N - p) ≤ ∑ a ∈ A.filter (fun a => m a = N - p), ω a
  upper : ∀ a ∈ A, (if (N - m a).Prime then (1 : ℝ) else 0) ≤ divSumOn Ds lam (N - m a) + s a
  main : ∑ a ∈ A, ω a * mainDensity Ds lam (m a) ≤ ((e.cost : ℝ) + eMain) * H N
  remainder : familyRem N A m ω Ds lam ≤ eRem * H N
  small : ∑ a ∈ A, ω a * s a ≤ eSmall * H N

theorem patSum_eq (e : PosPat) (N : ℕ) :
    patSum e N = ∑ p ∈ primesNT N, patF e N (N - p) := rfl

theorem mem_primesNT {N p : ℕ} (h : p ∈ primesNT N) : p.Prime ∧ p < N := by
  unfold primesNT at h
  simp only [Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.2.1, h.1⟩

namespace PatternSieveInputs

variable {e : PosPat} {N : ℕ}

/-- **Generic per-pattern upper bound.** -/
theorem patSum_le_of_inputs (I : PatternSieveInputs e N) :
    patSum e N ≤ ((e.cost : ℝ) + (I.eMain + I.eRem + I.eSmall)) * H N := by
  have h1 := sum_primes_le_family N (primesNT N) (fun p hp => mem_primesNT hp) (patF e N)
    I.A I.m I.ω I.ω_nonneg I.cover
  have h2 := family_upper N I.A I.m I.ω (fun a => if (N - I.m a).Prime then (1 : ℝ) else 0)
    I.s I.Ds I.lam I.ω_nonneg I.upper
  rw [patSum_eq]
  have := I.main; have := I.remainder; have := I.small
  nlinarith

/-- The `main` field from a uniform sieve density `κ ≤ Kc C_N / log N`, a family mass
`∑ ω ≤ mass · N / log N`, and the certificate inequality `Kc · mass ≤ cost + eMain`
(the pattern-specific numbers). -/
theorem main_of_uniform (A : Finset (List ℕ)) (m : List ℕ → ℕ) (ω : List ℕ → ℝ)
    (Ds : Finset ℕ) (lam : ℕ → ℝ) (Kc mass eMain : ℝ) (hω : ∀ a ∈ A, 0 ≤ ω a)
    (hKc : 0 ≤ Kc)
    (hκ : ∀ a ∈ A, mainDensity Ds lam (m a) ≤ Kc * (CN N / Real.log N))
    (hmass : ∑ a ∈ A, ω a ≤ mass * (N / Real.log N))
    (hcert : Kc * mass ≤ (e.cost : ℝ) + eMain) (hH : 0 ≤ H N) :
    ∑ a ∈ A, ω a * mainDensity Ds lam (m a) ≤ ((e.cost : ℝ) + eMain) * H N := by
  have hc : 0 ≤ Kc * (CN N / Real.log N) :=
    mul_nonneg hKc (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N))
  calc ∑ a ∈ A, ω a * mainDensity Ds lam (m a)
      ≤ ∑ a ∈ A, ω a * (Kc * (CN N / Real.log N)) :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hκ a ha) (hω a ha)
    _ = Kc * (CN N / Real.log N) * ∑ a ∈ A, ω a := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ Kc * (CN N / Real.log N) * (mass * (N / Real.log N)) :=
        mul_le_mul_of_nonneg_left hmass hc
    _ = Kc * mass * H N := by
          rw [ExcludedSieveInputs.H_eq]; ring
    _ ≤ ((e.cost : ℝ) + eMain) * H N := mul_le_mul_of_nonneg_right hcert hH

end PatternSieveInputs

/-- The field `Pos170Premises.pattern_upper` from per-pattern, per-`N` inputs whose errors
are bounded by `errPat e.b`. -/
theorem pattern_upper_of_inputs (errPat : List ℕ → ℝ)
    (inp : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N → PatternSieveInputs e N)
    (herr : ∀ e he N hN hN0,
      (inp e he N hN hN0).eMain + (inp e he N hN hN0).eRem + (inp e he N hN hN0).eSmall
        ≤ errPat e.b) :
    ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      patSum e N ≤ ((e.cost : ℝ) + errPat e.b) * H N := by
  intro e he N hN hN0
  have hH : 0 ≤ H N := (H_pos (le_trans Pos170Premises.two_le_E7 hN0)).le
  have h := (inp e he N hN hN0).patSum_le_of_inputs
  have h2 := mul_le_mul_of_nonneg_right (herr e he N hN hN0) hH
  nlinarith

end GoldbachBelowTwo.Upper170
