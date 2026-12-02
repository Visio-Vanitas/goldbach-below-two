import GoldbachBelowTwo.Lower170.Wire.AllRows.PresieveLower
import GoldbachBelowTwo.Lower170.Decomp.Buchstab

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Wiring the 8 Table-1 double-marked rows via the second Buchstab step

Covers the eight replaced positive double-marked rows of `Rows170.table1`:
`[0,5], [0,6], [4,5], [5,5], [5,6], [6,6], [5,7], [6,7]` (paper `signed-weights.tex` lines 34–58).

For each marked pair `S ∈ markedFam key N` and cutoffs `w₁ N S` (first Buchstab step) and
`w₂ N S r` (second Buchstab step for the third mark `r`), we prove the exact two-stage identity:

```
S(markedI N S, P)
  = S(markedI N S, P_{< w₁})
    - ∑_{r ∈ P, w₁ ≤ r}
        ( S(markedI N (insert r S), P_{< min(w₂, r)})
        - ∑_{ℓ ∈ P, w₂ ≤ ℓ < r} S(markedI N (insert ℓ (insert r S)), P_{< ℓ}) )
```

using `markedI_buchstab` and `sieveCount_filter_dvd_eq` from `Lower170/Decomp/Buchstab.lean`.
Applying presieved lower sieve (`w₀ = 2^50`) to the 2-mark parent `S_2(w₁)`, presieved upper sieve
to the 3-mark child `S_3(min(w₂, r))`, and presieved lower sieve (automatically `0` where
`D₄ < ℓ^2`) to the 4-mark grandchild `S_4(ℓ)` yields `presieveTable1Decomp'` / `table1RowPreAt`:
`SieveDecomp (rowSum key) 1 (rowIntegral key) (η key) (δ key)` with zero exceptional cost.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

section BuchstabTwoStage

/-- Sifting primes `< w`. -/
noncomputable def siftPrimesBelow (N : ℕ) (w : ℝ) : Finset ℕ :=
  (siftPrimes N).filter (fun q : ℕ => (q : ℝ) < w)

/-- Sifting primes `≥ w`. -/
noncomputable def siftPrimesGe (N : ℕ) (w : ℝ) : Finset ℕ :=
  (siftPrimes N).filter (fun q : ℕ => w ≤ (q : ℝ))

/-- Sifting primes `< r` (as naturals). -/
noncomputable def siftPrimesLt (N : ℕ) (r : ℕ) : Finset ℕ :=
  (siftPrimes N).filter (fun q => q < r)

/-- Sifting primes with `w ≤ q < r` (fourth-mark range in the second Buchstab step). -/
noncomputable def siftPrimesIco (N : ℕ) (w : ℝ) (r : ℕ) : Finset ℕ :=
  (siftPrimes N).filter (fun q : ℕ => w ≤ (q : ℝ) ∧ q < r)

/-- Sifting primes with `q < min w r` (truncated third-mark sifting set `P_{<u}`). -/
noncomputable def siftPrimesBelowLt (N : ℕ) (w : ℝ) (r : ℕ) : Finset ℕ :=
  (siftPrimes N).filter (fun q : ℕ => (q : ℝ) < min w (r : ℝ))

theorem siftPrimesBelowLt_eq_siftP {N : ℕ} (hN : 1 < N) (w : ℝ) {r : ℕ} (hr : r ∈ siftPrimes N) :
    siftPrimesBelowLt N w r = siftP 1 N (min w (r : ℝ)) := by
  have hrz : (r : ℝ) < zRough N := siftPrimes_lt_zRough hN hr
  have hmin : min (min w (r : ℝ)) (zRough N) = min w (r : ℝ) :=
    min_eq_left (le_trans (min_le_right _ _) hrz.le)
  have h := siftPrimes_filter_lt_eq_siftP hN (min w (r : ℝ))
  rw [hmin] at h
  exact h

/-- A sifting prime `r ∈ siftPrimes N` cannot belong to a set `S` of rough primes. -/
theorem siftPrimes_not_mem_of_rough {N : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q) {r : ℕ} (hr : r ∈ siftPrimes N) :
    r ∉ S := fun hrS => by
  have h1 := hS r hrS
  have h2 := (Finset.mem_filter.1 hr).2.2.2
  linarith

/-- **Stage-1 Buchstab identity** on a rough marked set `S`: introduces the third mark `r`. -/
theorem markedI_buchstab_first {N : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q) (w₁ : ℝ) :
    sieveCount (markedI N S) (fun _ => 1) (siftPrimes N) =
      sieveCount (markedI N S) (fun _ => 1) (siftPrimesBelow N w₁)
      - ∑ r ∈ siftPrimesGe N w₁,
          sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesLt N r) := by
  rw [markedI_buchstab N S w₁]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrP : r ∈ siftPrimes N := (Finset.mem_filter.1 hr).1
  have hrPrime : r.Prime := (Finset.mem_filter.1 hrP).2.1
  have hrNotS : r ∉ S := siftPrimes_not_mem_of_rough hS hrP
  have hP : ∀ q ∈ siftPrimesLt N r, q.Prime ∧ q ≠ r := fun q hq => by
    have hq' := Finset.mem_filter.1 hq
    exact ⟨(Finset.mem_filter.1 hq'.1).2.1, ne_of_lt hq'.2⟩
  exact sieveCount_filter_dvd_eq N hrNotS hrPrime hP

/-- **Stage-2 Buchstab identity** (`signed-weights.tex` eq. for `S_3(v) = S_3(u) - ∑ S_4(log_N ℓ)`):
for a rough marked set `S` and third mark `r ∈ siftPrimes N`, lowering the cutoff from `r` to
`min w₂ r` introduces the fourth mark `ℓ ∈ siftPrimesIco N w₂ r`. -/
theorem markedI_buchstab_second {N : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q) {r : ℕ} (w₂ : ℝ) :
    sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesLt N r) =
      sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesBelowLt N w₂ r)
      - ∑ ℓ ∈ siftPrimesIco N w₂ r,
          sieveCount (markedI N (insert ℓ (insert r S))) (fun _ => 1) (siftPrimesLt N ℓ) := by
  have hsub : siftPrimesBelowLt N w₂ r ⊆ siftPrimesLt N r := by
    intro q hq
    obtain ⟨hqP, hqmin⟩ := Finset.mem_filter.1 hq
    refine Finset.mem_filter.2 ⟨hqP, ?_⟩
    exact_mod_cast (lt_min_iff.1 hqmin).2
  have hsdiff : siftPrimesLt N r \ siftPrimesBelowLt N w₂ r = siftPrimesIco N w₂ r := by
    ext q
    simp only [siftPrimesLt, siftPrimesBelowLt, siftPrimesIco, Finset.mem_sdiff, Finset.mem_filter,
      lt_min_iff, not_and, not_lt]
    constructor
    · rintro ⟨⟨hqP, hqr⟩, hnot⟩
      have hqr' : (q : ℝ) < (r : ℝ) := by exact_mod_cast hqr
      refine ⟨hqP, ?_, hqr⟩
      by_contra hlt
      push Not at hlt
      exact absurd hqr' (not_lt.mpr (hnot hqP hlt))
    · rintro ⟨hqP, hqw, hqr⟩
      refine ⟨⟨hqP, hqr⟩, fun _ hlt => ?_⟩
      linarith
  have hgt : ∀ p ∈ siftPrimesLt N r \ siftPrimesBelowLt N w₂ r,
      ∀ q ∈ siftPrimesBelowLt N w₂ r, q < p := by
    intro p hp q hq
    rw [hsdiff] at hp
    have hpw : w₂ ≤ (p : ℝ) := (Finset.mem_filter.1 hp).2.1
    have hqw : (q : ℝ) < w₂ := (lt_min_iff.1 (Finset.mem_filter.1 hq).2).1
    exact_mod_cast lt_of_lt_of_le hqw hpw
  have hbuch := buchstab_identity (markedI N (insert r S)) (fun _ => 1)
    (siftPrimesBelowLt N w₂ r) (siftPrimesLt N r) hsub hgt
  rw [hsdiff] at hbuch
  rw [hbuch]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' := Finset.mem_filter.1 hℓ
  have hℓP : ℓ ∈ siftPrimes N := hℓ'.1
  have hℓPrime : ℓ.Prime := (Finset.mem_filter.1 hℓP).2.1
  have hℓr : ℓ < r := hℓ'.2.2
  have hℓNotIn : ℓ ∉ insert r S := by
    rw [Finset.mem_insert]
    rintro (rfl | hℓS)
    · exact Nat.lt_irrefl _ hℓr
    · exact siftPrimes_not_mem_of_rough hS hℓP hℓS
  have hfilt : (siftPrimesLt N r).filter (· < ℓ) = siftPrimesLt N ℓ := by
    ext q
    simp only [siftPrimesLt, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqP, -⟩, hqℓ⟩; exact ⟨hqP, hqℓ⟩
    · rintro ⟨hqP, hqℓ⟩; exact ⟨⟨hqP, lt_trans hqℓ hℓr⟩, hqℓ⟩
  rw [hfilt]
  have hP : ∀ q ∈ siftPrimesLt N ℓ, q.Prime ∧ q ≠ ℓ := fun q hq => by
    have hq' := Finset.mem_filter.1 hq
    exact ⟨(Finset.mem_filter.1 hq'.1).2.1, ne_of_lt hq'.2⟩
  exact sieveCount_filter_dvd_eq N hℓNotIn hℓPrime hP

/-- **Combined two-stage Buchstab identity** on a rough marked set `S`:
`S_2(z) = S_2(w₁) - ∑_{r ≥ w₁} (S_3(min(w₂ r, r)) - ∑_{w₂ r ≤ ℓ < r} S_4(ℓ))`. -/
theorem markedI_buchstab_two {N : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q) (w₁ : ℝ) (w₂ : ℕ → ℝ) :
    sieveCount (markedI N S) (fun _ => 1) (siftPrimes N) =
      sieveCount (markedI N S) (fun _ => 1) (siftPrimesBelow N w₁)
      - ∑ r ∈ siftPrimesGe N w₁,
          (sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesBelowLt N (w₂ r) r)
           - ∑ ℓ ∈ siftPrimesIco N (w₂ r) r,
               sieveCount (markedI N (insert ℓ (insert r S))) (fun _ => 1) (siftPrimesLt N ℓ)) := by
  rw [markedI_buchstab_first hS w₁]
  congr 1
  refine Finset.sum_congr rfl fun r _ => markedI_buchstab_second hS (w₂ r)

end BuchstabTwoStage

section PresieveTable1

/-- Stage-1 (2-mark parent, lower sieve) main term. -/
noncomputable def mainB2 (ε : ℝ) (w₁ D₂ : ℕ → Finset ℕ → ℝ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  mainPreLowerGen ε (min (w₁ N S) (zRough N)) (D₂ N S) (markedI N S) (siftPrimesBelow N (w₁ N S))

/-- Stage-1 (2-mark parent, lower sieve) remainder. -/
noncomputable def remB2 (w₀ : ℕ) (w₁ D₂ : ℕ → Finset ℕ → ℝ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  wRem (markedI N S) (fun _ => 1) gShift (siftPrimesBelow N (w₁ N S))
    (lamPreLowerGen w₀ (min (w₁ N S) (zRough N)) (siftPrimesBelow N (w₁ N S)) (D₂ N S))

/-- Stage-2 (3-mark child `S_3(u)`, upper sieve) main term. -/
noncomputable def mainB3 (ε : ℝ) (w₂ D₃ : ℕ → Finset ℕ → ℕ → ℝ) (N : ℕ) (S : Finset ℕ) (r : ℕ) : ℝ :=
  mainPreUpperGen ε (min (w₂ N S r) (r : ℝ)) (D₃ N S r)
    (markedI N (insert r S)) (siftPrimesBelowLt N (w₂ N S r) r)

/-- Stage-2 (3-mark child `S_3(u)`, upper sieve) remainder. -/
noncomputable def remB3 (w₀ : ℕ) (w₂ D₃ : ℕ → Finset ℕ → ℕ → ℝ) (N : ℕ) (S : Finset ℕ) (r : ℕ) : ℝ :=
  wRem (markedI N (insert r S)) (fun _ => 1) gShift (siftPrimesBelowLt N (w₂ N S r) r)
    (lamPreUpperGen w₀ (siftPrimesBelowLt N (w₂ N S r) r) (D₃ N S r))

/-- Stage-2 (4-mark grandchild `S_4(log_N ℓ)`, lower sieve) main term. -/
noncomputable def mainB4 (ε : ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ) (N : ℕ) (S : Finset ℕ) (r ℓ : ℕ) : ℝ :=
  mainPreLowerGen ε (ℓ : ℝ) (D₄ N S r ℓ)
    (markedI N (insert ℓ (insert r S))) (siftPrimesLt N ℓ)

/-- Stage-2 (4-mark grandchild `S_4(log_N ℓ)`, lower sieve) remainder. -/
noncomputable def remB4 (w₀ : ℕ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ) (N : ℕ) (S : Finset ℕ) (r ℓ : ℕ) : ℝ :=
  wRem (markedI N (insert ℓ (insert r S))) (fun _ => 1) gShift (siftPrimesLt N ℓ)
    (lamPreLowerGen w₀ (ℓ : ℝ) (siftPrimesLt N ℓ) (D₄ N S r ℓ))

/-- Combined two-stage Buchstab main term for a Table-1 marked pair `S`. -/
noncomputable def mainTable1 (ε : ℝ) (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (N : ℕ) (S : Finset ℕ) : ℝ :=
  mainB2 ε w₁ D₂ N S -
    ∑ r ∈ siftPrimesGe N (w₁ N S),
      (mainB3 ε w₂ D₃ N S r - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r, mainB4 ε D₄ N S r ℓ)

/-- Combined two-stage Buchstab remainder for a Table-1 marked pair `S`. -/
noncomputable def remTable1 (w₀ : ℕ) (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (N : ℕ) (S : Finset ℕ) : ℝ :=
  remB2 w₀ w₁ D₂ N S -
    ∑ r ∈ siftPrimesGe N (w₁ N S),
      (remB3 w₀ w₂ D₃ N S r - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r, remB4 w₀ D₄ N S r ℓ)

/-- Per-set presieved two-stage Buchstab lower bound on `markedI N S`. -/
theorem sieveCount_ge_table1_pre {key : List ℕ} {N : ℕ} (hN : InRange N)
    {S : Finset ℕ} (hS : S ∈ markedFam key N) (hM : MertensRSPremise)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : 1 < w₁ N S) (hD₂ : 0 < D₂ N S)
    (hw₂ : ∀ r ∈ siftPrimesGe N (w₁ N S), 1 < w₂ N S r)
    (hD₃ : ∀ r ∈ siftPrimesGe N (w₁ N S), min (w₂ N S r) (r : ℝ) ≤ D₃ N S r)
    (hD₄ : ∀ r ∈ siftPrimesGe N (w₁ N S), ∀ ℓ ∈ siftPrimesIco N (w₂ N S r) r, 0 < D₄ N S r ℓ) :
    mainTable1 (1 / 1000) w₁ w₂ D₂ D₃ D₄ N S + remTable1 w₀ w₁ w₂ D₂ D₃ D₄ N S
      ≤ sieveCount (markedI N S) (fun _ => 1) (siftPrimes N) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hN1 : 1 < N := by omega
  have hz2 : 2 ≤ zRough N := two_le_zRough hN4
  have hSrough : ∀ q ∈ S, ((roughExp : ℚ) : ℝ) ≤ logRatio N q :=
    fun q hq => ((mem_markedFam hS).1 q hq).2.2
  -- Stage 1: 2-mark lower sieve on `P₂ = siftPrimesBelow N (w₁ N S)`
  have hP2_eq : siftPrimesBelow N (w₁ N S) = siftP 1 N (min (w₁ N S) (zRough N)) :=
    siftPrimes_filter_lt_eq_siftP hN1 (w₁ N S)
  have hM2 : AllLevelsMertensCond gShift
      ((siftPrimesBelow N (w₁ N S)).filter (fun p => ¬ p < w₀)) (1 + 1 / 1000) := by
    rw [hP2_eq]; exact mertens_siftP_high_w₀ hM hN _
  have h2 : mainB2 (1 / 1000) w₁ D₂ N S + remB2 w₀ w₁ D₂ N S ≤
      sieveCount (markedI N S) (fun _ => 1) (siftPrimesBelow N (w₁ N S)) :=
    sieveCount_ge_preGen w₀ (lt_min hw₁ (by linarith)) hD₂ (by norm_num) le_rfl
      (fun _ hq => siftPrimes_local hN.1 (Finset.mem_filter.1 hq).1)
      (fun _ hq => lt_min (Finset.mem_filter.1 hq).2
        (siftPrimes_lt_zRough hN1 (Finset.mem_filter.1 hq).1))
      hM2
  -- Stage 2: per third mark `r`, upper sieve on `S_3(min w₂ r)` minus lower sieve on `S_4(ℓ)`
  have h34 : ∀ r ∈ siftPrimesGe N (w₁ N S),
      sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesBelowLt N (w₂ N S r) r)
        - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
            sieveCount (markedI N (insert ℓ (insert r S))) (fun _ => 1) (siftPrimesLt N ℓ)
      ≤ (mainB3 (1 / 1000) w₂ D₃ N S r - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r, mainB4 (1 / 1000) D₄ N S r ℓ)
        + (remB3 w₀ w₂ D₃ N S r - ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r, remB4 w₀ D₄ N S r ℓ) := by
    intro r hr
    have hrP : r ∈ siftPrimes N := (Finset.mem_filter.1 hr).1
    have hrPrime : r.Prime := (Finset.mem_filter.1 hrP).2.1
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hrPrime.one_lt
    have hP3_eq : siftPrimesBelowLt N (w₂ N S r) r = siftP 1 N (min (w₂ N S r) (r : ℝ)) :=
      siftPrimesBelowLt_eq_siftP hN1 (w₂ N S r) hrP
    have hM3 : AllLevelsMertensCond gShift
        ((siftPrimesBelowLt N (w₂ N S r) r).filter (fun p => ¬ p < w₀)) (1 + 1 / 1000) := by
      rw [hP3_eq]; exact mertens_siftP_high_w₀ hM hN _
    have h3 : sieveCount (markedI N (insert r S)) (fun _ => 1) (siftPrimesBelowLt N (w₂ N S r) r)
        ≤ mainB3 (1 / 1000) w₂ D₃ N S r + remB3 w₀ w₂ D₃ N S r :=
      sieveCount_le_preGen w₀ (lt_min (hw₂ r hr) hr1) (hD₃ r hr) (by norm_num) le_rfl
        (fun _ hq => siftPrimes_local hN.1 (Finset.mem_filter.1 hq).1)
        (fun _ hq => (Finset.mem_filter.1 hq).2) hM3
    have h4 : ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
          (mainB4 (1 / 1000) D₄ N S r ℓ + remB4 w₀ D₄ N S r ℓ)
        ≤ ∑ ℓ ∈ siftPrimesIco N (w₂ N S r) r,
            sieveCount (markedI N (insert ℓ (insert r S))) (fun _ => 1) (siftPrimesLt N ℓ) := by
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hℓP : ℓ ∈ siftPrimes N := (Finset.mem_filter.1 hℓ).1
      have hℓPrime : ℓ.Prime := (Finset.mem_filter.1 hℓP).2.1
      have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓPrime.one_lt
      have hP4_eq : siftPrimesLt N ℓ = siftP 1 N (ℓ : ℝ) :=
        siftPrimes_filter_nat_lt_eq_siftP hN1 hℓP
      have hM4 : AllLevelsMertensCond gShift
          ((siftPrimesLt N ℓ).filter (fun p => ¬ p < w₀)) (1 + 1 / 1000) := by
        rw [hP4_eq]; exact mertens_siftP_high_w₀ hM hN _
      exact sieveCount_ge_preGen w₀ hℓ1 (hD₄ r hr ℓ hℓ) (by norm_num) le_rfl
        (fun _ hq => siftPrimes_local hN.1 (Finset.mem_filter.1 hq).1)
        (fun _ hq => by exact_mod_cast (Finset.mem_filter.1 hq).2) hM4
    rw [Finset.sum_add_distrib] at h4
    linarith
  have hsum := Finset.sum_le_sum h34
  rw [Finset.sum_add_distrib] at hsum
  rw [markedI_buchstab_two hSrough (w₁ N S) (w₂ N S)]
  unfold mainTable1 remTable1
  linarith

/-- Core two-stage Buchstab decomposition for a positive double-marked row (without `excSum`). -/
noncomputable def presieveTable1Core (key : List ℕ) (hk : MarkedKey key)
    (hM : MertensRSPremise)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 1 < w₁ N S)
    (hD₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 0 < D₂ N S)
    (hw₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S), 1 < w₂ N S r)
    (hD₃ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      min (w₂ N S r) (r : ℝ) ≤ D₃ N S r)
    (hD₄ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      ∀ ℓ ∈ siftPrimesIco N (w₂ N S r) r, 0 < D₄ N S r ℓ)
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, remTable1 w₀ w₁ w₂ D₂ D₃ D₄ N S| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤ ∑ S ∈ markedFam key N, mainTable1 (1 / 1000) w₁ w₂ D₂ D₃ D₄ N S) :
    SieveDecomp (fun N => rowSum key N - excSum key N) 1 Iint η δ where
  fam := markedFam key
  cnt N S := sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
  main := mainTable1 (1 / 1000) w₁ w₂ D₂ D₃ D₄
  rem := remTable1 w₀ w₁ w₂ D₂ D₃ D₄
  decomp N _ := by rw [rowSum_eq_sieveCount hk N]; ring
  sieve N hN S hS := by
    have h := sieveCount_ge_table1_pre hN hS hM w₁ w₂ D₂ D₃ D₄
      (hw₁ N hN S hS) (hD₂ N hN S hS) (hw₂ N hN S hS) (hD₃ N hN S hS) (hD₄ N hN S hS)
    simpa using h
  remainder := remainder
  mainTerm N hN := by simpa using mainTerm N hN
  sign := Or.inl rfl

/-- **Wire (Table-1 row, concrete `w₀ = 2^50`, `ε = 1/1000`)**: zero exceptional cost
(`excSum key N ≥ 0`). -/
noncomputable def presieveTable1Decomp' (key : List ℕ) (hk : MarkedKey key)
    (hM : MertensRSPremise)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 1 < w₁ N S)
    (hD₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 0 < D₂ N S)
    (hw₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S), 1 < w₂ N S r)
    (hD₃ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      min (w₂ N S r) (r : ℝ) ≤ D₃ N S r)
    (hD₄ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      ∀ ℓ ∈ siftPrimesIco N (w₂ N S r) r, 0 < D₄ N S r ℓ)
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, remTable1 w₀ w₁ w₂ D₂ D₃ D₄ N S| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤ ∑ S ∈ markedFam key N, mainTable1 (1 / 1000) w₁ w₂ D₂ D₃ D₄ N S) :
    SieveDecomp (rowSum key) 1 Iint η δ := by
  have h := (presieveTable1Core key hk hM w₁ w₂ D₂ D₃ D₄ hw₁ hD₂ hw₂ hD₃ hD₄
    remainder mainTerm).addExc (empty_not_mem_markedFam hk) (fun N _ => by
      show -(0 * H N) ≤ 1 * excSum key N
      simpa using excSum_nonneg hk N)
  rw [add_zero] at h
  exact h

/-- Table-1 double-marked row `key` wired into `SieveDecomp (rowSum key) 1`. -/
noncomputable def table1RowPreAt (key : List ℕ) (hk : MarkedKey key) (hM : MertensRSPremise)
    (w₁ : ℕ → Finset ℕ → ℝ) (w₂ : ℕ → Finset ℕ → ℕ → ℝ)
    (D₂ : ℕ → Finset ℕ → ℝ) (D₃ : ℕ → Finset ℕ → ℕ → ℝ) (D₄ : ℕ → Finset ℕ → ℕ → ℕ → ℝ)
    (hw₁ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 1 < w₁ N S)
    (hD₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, 0 < D₂ N S)
    (hw₂ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S), 1 < w₂ N S r)
    (hD₃ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      min (w₂ N S r) (r : ℝ) ≤ D₃ N S r)
    (hD₄ : ∀ N, InRange N → ∀ S ∈ markedFam key N, ∀ r ∈ siftPrimesGe N (w₁ N S),
      ∀ ℓ ∈ siftPrimesIco N (w₂ N S r) r, 0 < D₄ N S r ℓ)
    (rowIntegral η δ : List ℕ → ℝ)
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, remTable1 w₀ w₁ w₂ D₂ D₃ D₄ N S| ≤ δ key * H N)
    (mainTerm : ∀ N, InRange N →
      (rowIntegral key - η key) * H N ≤
        ∑ S ∈ markedFam key N, mainTable1 (1 / 1000) w₁ w₂ D₂ D₃ D₄ N S) :
    SieveDecomp (rowSum key) 1 (rowIntegral key) (η key) (δ key) :=
  presieveTable1Decomp' key hk hM w₁ w₂ D₂ D₃ D₄ hw₁ hD₂ hw₂ hD₃ hD₄ remainder mainTerm

end PresieveTable1

end GoldbachBelowTwo.Lower170.Wire
