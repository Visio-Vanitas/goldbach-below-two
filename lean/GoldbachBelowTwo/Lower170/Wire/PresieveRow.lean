import GoldbachBelowTwo.Lower170.Wire.PresieveWeights
import GoldbachBelowTwo.Lower170.Wire.ExcBound
import GoldbachBelowTwo.Lower170.Wire.MertensSift
import GoldbachBelowTwo.Lower170.Wire.Level

/-!
# Wire (4): `SieveDecomp` of the upper marked rows with a presieve (rows `[0]`, `[1]`, `[2]`)

The sifting primes `siftPrimes N` are split at `w₀` into `siftLow N w₀` (presieved) and
`siftHigh N w₀` (Rosser–Iwaniec truncation at `D N S`); the weights are the explicit
`riLam (siftLow N w₀) (siftHigh N w₀) (DPlus (D N S))` (level `∏ siftLow · D N S`).

`presieveRowDecompUpper` (generic `w₀`, `ε`, `D`): premises Mertens on `siftHigh`,
`zRough ≤ D`, `remainder`, `mainTerm`; the exceptional term is discharged (`ηx = 10^{-100}`).

`presieveRowDecompUpper'` (concrete): `w₀ = 2^50`, `ε = 1/1000`, `D = levelD θ`; premises
`MertensRSPremise`, `θ ≥ |key|·589/2000 + 100/1149`, `remainder`, `mainTerm` only.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-- The presieved upper weights of the marked set `S`. -/
noncomputable def lamPre (w₀ : ℕ) (D : ℕ → Finset ℕ → ℝ) (N : ℕ) (S : Finset ℕ) : ℕ → ℝ :=
  riLam (siftLow N w₀) (siftHigh N w₀) (DPlus (D N S))

/-- Main term of the marked set `S`. -/
noncomputable def mainPre (ε : ℝ) (D : ℕ → Finset ℕ → ℝ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  sieveMass (markedI N S) (fun _ => 1) *
    (eulerProd gShift (siftPrimes N) *
      (buchstabF cBuchstab (Real.log (D N S) / Real.log (zRough N)) + 25000 * ε))

theorem siftPrimes_prime {N : ℕ} : ∀ p ∈ siftPrimes N, p.Prime :=
  fun _ hp => (Finset.mem_filter.1 hp).2.1

/-- The per-set upper sieve inequality with the presieve. -/
theorem sieveCount_le_pre {key : List ℕ} (_hk : MarkedKey key) {N : ℕ} (hN : InRange N)
    {S : Finset ℕ} (_hS : S ∈ markedFam key N) (w₀ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (D : ℕ → Finset ℕ → ℝ) (hM : AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hzD : zRough N ≤ D N S) :
    sieveCount (markedI N S) (fun _ => 1) (siftPrimes N) ≤
      mainPre ε D N S + wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lamPre w₀ D N S) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hz2 := two_le_zRough hN4
  have hsplit := primeSplit_filter (siftPrimes_prime (N := N)) w₀
  have hQP := filter_union_split (P := siftPrimes N) w₀
  have hD1 : 1 < D N S := by linarith
  have hw := upperWeights_riLam_split hsplit hQP hD1
  have h1 := sieveCount_le_of_upperWeights (markedI N S) (fun _ => 1) gShift (siftPrimes N)
    (fun _ => zero_le_one) hw
  have hd := wDensity_upper_split hsplit hQP gShift (z := zRough N) (D := D N S) (by linarith)
    hzD hε0 hε
    (fun p hp => siftPrimes_lt_zRough (by omega) (Finset.mem_filter.1 hp).1)
    (fun p hp => by
      have := (siftPrimes_local hN.1 hp).2; exact ⟨this.1, this.2.le⟩) hM
  have hX : 0 ≤ sieveMass (markedI N S) (fun _ => (1 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => zero_le_one
  have := mul_le_mul_of_nonneg_left hd hX
  unfold mainPre lamPre
  exact le_trans h1 (by unfold siftLow siftHigh; linarith)

/-- Core: the row without the exceptional term. -/
noncomputable def presieveRowCore (key : List ℕ) (hk : MarkedKey key) (w₀ : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hzD : ∀ N, InRange N → ∀ S ∈ markedFam key N, zRough N ≤ D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ D N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → ∑ S ∈ markedFam key N, mainPre ε D N S ≤ -((Iint - η) * H N)) :
    SieveDecomp (fun N => rowSum key N - excSum key N) (-1) Iint η δ where
  fam := markedFam key
  cnt N S := sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
  main := mainPre ε D
  rem N S := wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lamPre w₀ D N S)
  decomp N _ := by rw [rowSum_eq_sieveCount hk N]; ring
  sieve N hN S hS := by
    have := sieveCount_le_pre hk hN hS w₀ hε0 hε D (hMertens N hN) (hzD N hN S hS)
    linarith
  remainder := remainder
  mainTerm N hN := by have := mainTerm N hN; linarith
  sign := Or.inr rfl

/-- **Wire (4), generic**: the upper marked row, exceptional term included at cost `ηx`. -/
noncomputable def presieveRowDecompUpper (key : List ℕ) (hk : MarkedKey key) (w₀ : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hzD : ∀ N, InRange N → ∀ S ∈ markedFam key N, zRough N ≤ D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ D N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → ∑ S ∈ markedFam key N, mainPre ε D N S ≤ -((Iint - η) * H N)) :
    SieveDecomp (rowSum key) (-1) Iint (η + ηx) δ :=
  (presieveRowCore key hk w₀ hε0 hε D hMertens hzD remainder mainTerm).addExc
    (empty_not_mem_markedFam hk) (fun N hN => by
      have := excSum_le_ηx_H hk hN; linarith)

/-- **Wire (4), concrete**: `w₀ = 2^50`, `ε = 1/1000`, `D = levelD θ`. Residual premises:
`MertensRSPremise` (cited), the exponent condition on `θ`, `remainder`, `mainTerm`. -/
noncomputable def presieveRowDecompUpper' (key : List ℕ) (hk : MarkedKey key)
    (hM : MertensRSPremise) {θ : ℝ} (hθ : (key.length : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ)
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      ∑ S ∈ markedFam key N, mainPre (1 / 1000) (levelD θ) N S ≤ -((Iint - η) * H N)) :
    SieveDecomp (rowSum key) (-1) Iint (η + ηx) δ :=
  presieveRowDecompUpper key hk w₀ (by norm_num) le_rfl (levelD θ)
    (fun N hN => mertens_siftHigh_w₀ hM hN)
    (fun N hN S hS => zRough_le_levelD hk hθ
      (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)) hS)
    remainder mainTerm

/-- Rows `[0]`, `[1]`, `[2]` (sign `-1`, single label: `θ ≥ 589/2000 + 100/1149`). -/
noncomputable abbrev row0Pre (hM : MertensRSPremise) {θ : ℝ}
    (hθ : (1 : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ) :=
  @presieveRowDecompUpper' [0] markedKey_0 hM θ (by simpa using hθ)
noncomputable abbrev row1Pre (hM : MertensRSPremise) {θ : ℝ}
    (hθ : (1 : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ) :=
  @presieveRowDecompUpper' [1] markedKey_1 hM θ (by simpa using hθ)
noncomputable abbrev row2Pre (hM : MertensRSPremise) {θ : ℝ}
    (hθ : (1 : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ) :=
  @presieveRowDecompUpper' [2] markedKey_2 hM θ (by simpa using hθ)

end GoldbachBelowTwo.Lower170.Wire
