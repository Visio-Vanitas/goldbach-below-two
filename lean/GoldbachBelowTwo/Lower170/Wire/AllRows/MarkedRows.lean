import GoldbachBelowTwo.Lower170.Wire.AllRows.PresieveLower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Wiring all standard marked rows (`sign = -1` upper sieve and `sign = +1` lower sieve)

* Upper (`sign = -1`, all 16 single-marked `[i]` and all 86 triple-marked `[i,j,k]` rows):
  `presieveRowDecompUpperExact'` and `rowPreUpperAt` use the exact band upper-endpoint sum
  `keyUpperExp key + 100/1149 ≤ θ` (max `379/800 + 100/1149 ≈ 0.5608 < 4/7`).
* Lower (`sign = +1`, all 75 non-Table-1 double-marked `[i,j]` rows and `[0,0,0,1]`):
  `presieveRowDecompLower`, `presieveRowDecompLower'`, and `rowPreLowerAt` use presieved lower
  weights `lamPreLower` (`riLam Q P' (DMinus D)` when `zRough^2 ≤ D`, else `0`) with zero
  exceptional cost (`excSum key N ≥ 0`).
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-- Presieved upper marked row using the exact band-sum exponent `keyUpperExp key`. -/
noncomputable def presieveRowDecompUpperExact' (key : List ℕ) (hk : MarkedKey key)
    (hM : MertensRSPremise) {θ : ℝ} (hθ : ((keyUpperExp key : ℚ) : ℝ) + 100 / 1149 ≤ θ)
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      ∑ S ∈ markedFam key N, mainPre (1 / 1000) (levelD θ) N S ≤ -((Iint - η) * H N)) :
    SieveDecomp (rowSum key) (-1) Iint (η + ηx) δ :=
  presieveRowDecompUpper key hk w₀ (by norm_num) le_rfl (levelD θ)
    (fun N hN => mertens_siftHigh_w₀ hM hN)
    (fun N hN S hS => zRough_le_levelD_exact hk hθ
      (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)) hS)
    remainder mainTerm

/-- Upper marked row `key` with `ηx` shifted into `η key`. -/
noncomputable def rowPreUpperAt (key : List ℕ) (hk : MarkedKey key) (hM : MertensRSPremise)
    {θ : ℝ} (hθ : ((keyUpperExp key : ℚ) : ℝ) + 100 / 1149 ≤ θ)
    (rowIntegral η δ : List ℕ → ℝ)
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ key * H N)
    (mainTerm : ∀ N, InRange N →
      ∑ S ∈ markedFam key N, mainPre (1 / 1000) (levelD θ) N S
        ≤ -((rowIntegral key - (η key - ηx)) * H N)) :
    SieveDecomp (rowSum key) (-1) (rowIntegral key) (η key) (δ key) :=
  SieveDecomp.ofSubAdd (presieveRowDecompUpperExact' key hk hM hθ remainder mainTerm)

/-- Presieved lower weights for a marked set `S` (switches to `0` when `D N S < zRough N ^ 2`). -/
noncomputable def lamPreLower (w₀ : ℕ) (D : ℕ → Finset ℕ → ℝ) (N : ℕ) (S : Finset ℕ) : ℕ → ℝ :=
  lamPreLowerGen w₀ (zRough N) (siftPrimes N) (D N S)

/-- Presieved lower main term of the marked set `S`. -/
noncomputable def mainPreLower (ε : ℝ) (D : ℕ → Finset ℕ → ℝ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  mainPreLowerGen ε (zRough N) (D N S) (markedI N S) (siftPrimes N)

/-- Per-set presieved lower sieve inequality for `markedI N S`. -/
theorem sieveCount_ge_pre {key : List ℕ} (_hk : MarkedKey key) {N : ℕ} (hN : InRange N)
    {S : Finset ℕ} (_hS : S ∈ markedFam key N) (w₀ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (D : ℕ → Finset ℕ → ℝ) (hM : AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hD0 : 0 < D N S) :
    mainPreLower ε D N S
      + wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lamPreLower w₀ D N S)
      ≤ sieveCount (markedI N S) (fun _ => 1) (siftPrimes N) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hz2 := two_le_zRough hN4
  exact sieveCount_ge_preGen w₀ (by linarith) hD0 hε0 hε
    (fun _ hq => siftPrimes_local hN.1 hq)
    (fun _ hq => siftPrimes_lt_zRough (by omega) hq) hM

/-- Core lower marked row without the exceptional term. -/
noncomputable def presieveRowCoreLower (key : List ℕ) (hk : MarkedKey key) (w₀ : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hD0 : ∀ N, InRange N → ∀ S ∈ markedFam key N, 0 < D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ D N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ ∑ S ∈ markedFam key N, mainPreLower ε D N S) :
    SieveDecomp (fun N => rowSum key N - excSum key N) 1 Iint η δ where
  fam := markedFam key
  cnt N S := sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
  main := mainPreLower ε D
  rem N S := wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lamPreLower w₀ D N S)
  decomp N _ := by rw [rowSum_eq_sieveCount hk N]; ring
  sieve N hN S hS := by
    have h := sieveCount_ge_pre hk hN hS w₀ hε0 hε D (hMertens N hN) (hD0 N hN S hS)
    simpa using h
  remainder := remainder
  mainTerm N hN := by simpa using mainTerm N hN
  sign := Or.inl rfl

/-- **Wire (lower marked row, generic)**: `excSum key N ≥ 0`, so zero exceptional cost. -/
noncomputable def presieveRowDecompLower (key : List ℕ) (hk : MarkedKey key) (w₀ : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hD0 : ∀ N, InRange N → ∀ S ∈ markedFam key N, 0 < D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ D N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ ∑ S ∈ markedFam key N, mainPreLower ε D N S) :
    SieveDecomp (rowSum key) 1 Iint η δ := by
  have h := (presieveRowCoreLower key hk w₀ hε0 hε D hMertens hD0 remainder mainTerm).addExc
    (empty_not_mem_markedFam hk) (fun N _ => by
      show -(0 * H N) ≤ 1 * excSum key N
      simpa using excSum_nonneg hk N)
  rw [add_zero] at h
  exact h

/-- **Wire (lower marked row, concrete)**: `w₀ = 2^50`, `ε = 1/1000`, `D = levelD θ`
(valid for ALL `θ : ℝ` since `0 < levelD θ N S` unconditionally). -/
noncomputable def presieveRowDecompLower' (key : List ℕ) (hk : MarkedKey key)
    (hM : MertensRSPremise) (θ : ℝ) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD θ) N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤ ∑ S ∈ markedFam key N, mainPreLower (1 / 1000) (levelD θ) N S) :
    SieveDecomp (rowSum key) 1 Iint η δ :=
  presieveRowDecompLower key hk w₀ (by norm_num) le_rfl (levelD θ)
    (fun N hN => mertens_siftHigh_w₀ hM hN)
    (fun N hN S hS => levelD_pos
      (lt_of_lt_of_le (by norm_num : 0 < 4096) (le_trans E7_ge hN.2))
      (fun q hq => ((mem_markedFam hS).1 q hq).2.1.pos) θ)
    remainder mainTerm

/-- Lower marked row `key` (zero exceptional cost). -/
noncomputable def rowPreLowerAt (key : List ℕ) (hk : MarkedKey key) (hM : MertensRSPremise)
    (θ : ℝ) (rowIntegral η δ : List ℕ → ℝ)
    (remainder : ∀ N, InRange N →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD θ) N S)| ≤ δ key * H N)
    (mainTerm : ∀ N, InRange N →
      (rowIntegral key - η key) * H N ≤
        ∑ S ∈ markedFam key N, mainPreLower (1 / 1000) (levelD θ) N S) :
    SieveDecomp (rowSum key) 1 (rowIntegral key) (η key) (δ key) :=
  presieveRowDecompLower' key hk hM θ remainder mainTerm

end GoldbachBelowTwo.Lower170.Wire
