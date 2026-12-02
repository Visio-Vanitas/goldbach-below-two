import GoldbachBelowTwo.Upper170.ExcludedSieve
import GoldbachBelowTwo.Upper170.MicroComplete
import GoldbachBelowTwo.Certificates.Bad170

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Complete `excluded_upper_angle` discharge for `1 + 1.70` (Chan's 8-layer ordered sieve)

Discharges the `excluded_upper_angle` hypothesis of `Main/SignedThresholdPos.lean` (lines 19–22)
and the log-form `excluded_upper` hypothesis of `Pos170Premises.toSignedSievePremises` from:
* `DusartBounds` (via `Upper170.angle_field_170`);
* `TransferPPStatement deepColumn` (via `Upper170.excluded_upper_of_ordered_sieve`);
* `Bad170.badPrice_eq` (the kernel-verified 8-layer Chan arithmetic replay & outward rounding);
* `ChanOrderedSieveCert`, a minimal Class-B certificate structure supplying Chan's 8-layer
  `OrderedExcludedSieve eDens N` with `0 ≤ eDens ≤ 10⁻⁸⁰`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Distribution

/-! ### Section 1: Link to `Bad170.badPrice_eq` (Chan 8-layer arithmetic replay) -/

/-- Exact rational ideal numerator of Chan's 8-layer excluded-pair sieve (in units `10⁻¹⁵`),
matching `Bad170.badPrice_eq`. -/
def chanIdealNum : ℕ :=
  6634649736931880 - (689989129550 + (880630758098 - 699451324537) + 2551067488)

/-- Unrounded Chan 8-layer upper-sieve density with multiplicative adjustment
`(1 + 10⁻⁹⁹) / (1 - 10⁻⁷)` and additive tail `3 · 10⁻⁹⁰` (exact rational input to
`Bad170.rounded`). -/
def chanIdealAdjustedQ : ℚ :=
  (chanIdealNum : ℚ) / 10 ^ 15 * (1 + 1 / 10 ^ 99) / (1 - 1 / 10 ^ 7) + 3 / 10 ^ 90

/-- **Outward-rounding validity**: the unrounded 8-layer Chan formula is bounded above by
`Cert.badPrice`, proved directly from `Bad170.badPrice_eq` and `Int.le_ceil`. -/
theorem chanIdealAdjusted_le_badPrice :
    ((chanIdealAdjustedQ : ℚ) : ℝ) ≤ Cert.badPrice := by
  have hQ : chanIdealAdjustedQ ≤ (Bad170.rounded chanIdealNum : ℚ) / 10 ^ 12 := by
    have hpos : (0 : ℚ) < 10 ^ 12 := by norm_num
    rw [le_div_iff₀ hpos]
    unfold Bad170.rounded chanIdealAdjustedQ
    exact Int.le_ceil _
  have hR : ((chanIdealAdjustedQ : ℚ) : ℝ) ≤ ((Bad170.rounded chanIdealNum : ℚ) : ℝ) / 10 ^ 12 := by
    have := (Rat.cast_le (K := ℝ)).2 hQ
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using this
  have hbp : Cert.badPrice = ((Bad170.rounded chanIdealNum : ℚ) : ℝ) / 10 ^ 12 :=
    Bad170.badPrice_eq
  linarith only [hR, hbp]

/-! ### Section 2: Minimal Class-B certificate & `excluded_upper_angle` discharge -/

/-- Minimal Class-B certificate for Chan's 8-layer ordered upper sieve on excluded semiprimes
`B b170 N`, with density error `0 ≤ eDens ≤ 10⁻⁸⁰`. -/
structure ChanOrderedSieveCert where
  eDens : ℝ
  eDens_nonneg : 0 ≤ eDens
  eDens_le : eDens ≤ 1 / 10 ^ 80
  sieve : ∀ N : ℕ, Even N → E 7 14000 ≤ N → OrderedExcludedSieve eDens N

namespace ChanOrderedSieveCert

/-- Constructor linking directly to `Bad170.badPrice_eq`: if an ordered upper sieve meets the
unrounded 8-layer Chan ideal density `chanIdealAdjustedQ + eDens`, outward rounding
(`chanIdealAdjusted_le_badPrice`) automatically upgrades it to `Cert.badPrice + eDens`. -/
noncomputable def ofIdealDensity (eDens : ℝ) (he0 : 0 ≤ eDens) (hele : eDens ≤ 1 / 10 ^ 80)
    (Q P' : ℕ → Finset ℕ) (Φ : ℕ → Finset ℕ → Prop) (decΦ : ∀ N, DecidablePred (Φ N))
    (split : ∀ N, Even N → E 7 14000 ≤ N → PrimeSplit (Q N) (P' N))
    (tree : ∀ N, Even N → E 7 14000 ≤ N → OrderedUpperTree (Φ N))
    (sift_eq : ∀ N, Even N → E 7 14000 ≤ N →
      Q N ∪ P' N = shiftedPrimesBelow N ⌈(N : ℝ) ^ (1 / 5 : ℝ)⌉₊)
    (support_lt : ∀ N, Even N → E 7 14000 ≤ N →
      ∀ d, @riLam (Q N) (P' N) (Φ N) (decΦ N) d ≠ 0 → d < N)
    (atoms : ℕ → List ModAtom)
    (atoms_eq : ∀ N, Even N → E 7 14000 ≤ N →
      ∀ d ∈ (Finset.range N).filter (fun d => d.Coprime N),
        @riLam (Q N) (P' N) (Φ N) (decΦ N) d = (excludedPPChart (atoms N)).lam d)
    (atoms_adm : ∀ N, Even N → E 7 14000 ≤ N →
      ∀ a ∈ atoms N, a.Admissible N deepColumn.ζ deepColumn.K)
    (atoms_norm : ∀ N, Even N → E 7 14000 ≤ N →
      (excludedPPChart (atoms N)).norm ≤ deepColumn.F)
    (ideal_density : ∀ N, Even N → E 7 14000 ≤ N →
      unrestrictedDensity ((Finset.range N).filter (fun d => d.Coprime N))
          (@riLam (Q N) (P' N) (Φ N) (decΦ N))
        ≤ (((chanIdealAdjustedQ : ℚ) : ℝ) + eDens) * (CN N / Real.log N)) :
    ChanOrderedSieveCert where
  eDens := eDens
  eDens_nonneg := he0
  eDens_le := hele
  sieve := fun N hN hN0 =>
    { Q := Q N
      P' := P' N
      Φ := Φ N
      decΦ := decΦ N
      split := split N hN hN0
      tree := tree N hN hN0
      sift_eq := sift_eq N hN hN0
      support_lt := support_lt N hN hN0
      atoms := atoms N
      atoms_eq := atoms_eq N hN hN0
      atoms_adm := atoms_adm N hN hN0
      atoms_norm := atoms_norm N hN hN0
      unrestricted_density := by
        have h1 := ideal_density N hN hN0
        have h2 := chanIdealAdjusted_le_badPrice
        have hfac : 0 ≤ CN N / Real.log N :=
          div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N)
        have h3 : (((chanIdealAdjustedQ : ℚ) : ℝ) + eDens) * (CN N / Real.log N)
            ≤ (Cert.badPrice + eDens) * (CN N / Real.log N) :=
          mul_le_mul_of_nonneg_right (by linarith only [h2]) hfac
        exact le_trans h1 h3 }

end ChanOrderedSieveCert

/-- Total excluded-pair error `eBad` produced by `ChanOrderedSieveCert`. -/
noncomputable def eBadChan (C : ChanOrderedSieveCert) : ℝ := C.eDens + 1 / 10 ^ 90

theorem eBadChan_nonneg (C : ChanOrderedSieveCert) : 0 ≤ eBadChan C := by
  unfold eBadChan
  have h1 := C.eDens_nonneg
  positivity

theorem eBadChan_le (C : ChanOrderedSieveCert) : eBadChan C ≤ 2 / 10 ^ 80 := by
  unfold eBadChan
  have h1 := C.eDens_le
  have h2 : (1 / (10 : ℝ) ^ 90) ≤ 1 / (10 : ℝ) ^ 80 := inv_pow10_le (by omega)
  have h3 : (1 / (10 : ℝ) ^ 80 : ℝ) + 1 / (10 : ℝ) ^ 80 = 2 / (10 : ℝ) ^ 80 := by ring
  linarith only [h1, h2, h3]

theorem eBadChan_le_1e79 (C : ChanOrderedSieveCert) : eBadChan C ≤ 1 / 10 ^ 79 := by
  have h1 := eBadChan_le C
  have h2 : (2 : ℝ) * (1 / (10 : ℝ) ^ 80) ≤ 1 / (10 : ℝ) ^ 79 :=
    mul_inv_pow10_le (a := 80) (b := 79) (by omega) (by norm_num)
  have h3 : (2 : ℝ) / (10 : ℝ) ^ 80 = 2 * (1 / (10 : ℝ) ^ 80) := by ring
  linarith only [h1, h2, h3]

/-- **Main excluded-pair upper bound (`excluded_upper_angle`)**, matching the exact signature
required by `Main/SignedThresholdPos.lean` (lines 19–22). -/
theorem excluded_upper_angle_of_cert (hD : DusartBounds) (hPP : TransferPPStatement deepColumn)
    (C : ChanOrderedSieveCert) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (B b170 N : ℝ) ≤
        (Cert.badPrice * (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u)))
          + eBadChan C) * H N :=
  excluded_upper_of_ordered_sieve hD hPP C.eDens_nonneg C.sieve

/-- Equivalent logarithmic form of `excluded_upper_angle_of_cert`, matching the exact signature
required by `Pos170Premises.toSignedSievePremises`. -/
theorem excluded_upper_log_of_cert (hD : DusartBounds) (hPP : TransferPPStatement deepColumn)
    (C : ChanOrderedSieveCert) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (B b170 N : ℝ) ≤ (Cert.badPrice * Real.log (500000 / 349999) + eBadChan C) * H N := by
  intro N hN hN0
  have h := excluded_upper_angle_of_cert hD hPP C N hN hN0
  rwa [AngleIntegral.angle_integral_170] at h

end GoldbachBelowTwo.Upper170
