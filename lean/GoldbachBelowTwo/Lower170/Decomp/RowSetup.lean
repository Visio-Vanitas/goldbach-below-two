import GoldbachBelowTwo.Lower170.Decomp.Sifted
import GoldbachBelowTwo.Lower170.Decomp.SetupM

/-!
# Step (3): the `LinearSieveSetupM` of a single-stage marked row

For a marked key, `markedSetup` is the full `LinearSieveSetupM (rowSum key) ε D₀`:
* `fam = markedFam key N`, `I = markedI N S`, `P = siftPrimes N` (primes `< N^{100/1149}`
  not dividing `N`), `g = gShift` (`g q = 1/(q-1)`), `z = N^{100/1149}`, level `D` (data);
* `exc = excSum key N` (the primes `p ∣ N`), `decomp` from `rowSum_eq_sieveCount` (proved);
* `primes_lt`, `two_le_z`, `empty_not_mem`, and the local part of `MertensDim`
  (`q` prime, `0 ≤ g q < 1`) proved.

Residual premises: the all-levels Mertens condition `AllLevelsMertensCond gShift (siftPrimes N)
(1 + ε)` and the level conditions `N^{100/1149} ≤ D N S`, `D₀ ≤ D N S`.

`markedRowDecompUpper` / `markedRowDecompLower` (proved) feed it to
`linearSieveUpperM/LowerM_of_fundamental` and give the `SieveDecomp` of the row; the
remaining premises are the remainder (distribution) and main-term (transfer) statements and
the exceptional bound `excSum key N ≤ ηx·H_N` (upper rows only; `excSum ≥ 0` is proved).
`row0Decomp`, `row1Decomp`, `row2Decomp` instantiate the three tightest rows.
-/

namespace GoldbachBelowTwo.Lower170.Decomp

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge

/-- The roughness cutoff `N^{100/1149}`. -/
noncomputable def zRough (N : ℕ) : ℝ := (N : ℝ) ^ ((100 : ℝ) / 1149)

/-- Sifting density of `(N-p)/d` for `q ∤ N`: `1/(q-1)`. -/
noncomputable def gShift (q : ℕ) : ℝ := 1 / ((q : ℝ) - 1)

theorem four_le_E : ∀ j t, 4 ≤ t → 4 ≤ E j t := by
  intro j t ht
  induction j with
  | zero => rw [E.eq_1]; exact ht
  | succ j ih =>
    rw [E.eq_2]
    exact le_trans ih (Nat.lt_pow_self (by norm_num)).le

theorem le_E_succ (j t : ℕ) (ht : 4 ≤ t) : 4096 ≤ E (j + 1) t := by
  rw [E.eq_2]
  exact le_trans (by norm_num : 4096 ≤ 10 ^ 4) (Nat.pow_le_pow_right (by norm_num) (four_le_E j t ht))

theorem E7_ge : 4096 ≤ E 7 14000 := le_E_succ 6 14000 (by norm_num)

theorem roughExp_cast : ((roughExp : ℚ) : ℝ) = (100 : ℝ) / 1149 := by
  simp [roughExp]

theorem two_le_zRough {N : ℕ} (hN : 4096 ≤ N) : 2 ≤ zRough N := by
  unfold zRough
  have hN' : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (4096 : ℝ) ^ ((100 : ℝ) / 1149) ≤ (N : ℝ) ^ ((100 : ℝ) / 1149) :=
    Real.rpow_le_rpow (by norm_num) hN' (by norm_num)
  have h2 : (4096 : ℝ) ^ ((100 : ℝ) / 1149) = (2 : ℝ) ^ ((12 : ℝ) * (100 / 1149)) := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((12 : ℝ) * (100 / 1149)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h3
  linarith

theorem siftPrimes_lt_zRough {N : ℕ} (hN : 1 < N) {q : ℕ} (hq : q ∈ siftPrimes N) :
    (q : ℝ) < zRough N := by
  obtain ⟨-, hqP, -, hql⟩ := Finset.mem_filter.1 hq
  rw [roughExp_cast] at hql
  unfold logRatio at hql
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
  have hN0 : (0 : ℝ) < N := by positivity
  rw [div_lt_iff₀ hlN] at hql
  unfold zRough
  rw [← Real.log_lt_log_iff hq0 (Real.rpow_pos_of_pos hN0 _), Real.log_rpow hN0]
  linarith

theorem siftPrimes_local {N : ℕ} (hNe : Even N) {q : ℕ} (hq : q ∈ siftPrimes N) :
    q.Prime ∧ 0 ≤ gShift q ∧ gShift q < 1 := by
  obtain ⟨-, hqP, hqN, -⟩ := Finset.mem_filter.1 hq
  have hq2 : q ≠ 2 := by rintro rfl; exact hqN (even_iff_two_dvd.1 hNe)
  have hq3 : (3 : ℝ) ≤ q := by have := hqP.two_le; exact_mod_cast (by omega : 3 ≤ q)
  refine ⟨hqP, ?_, ?_⟩
  · unfold gShift; apply div_nonneg <;> linarith
  · unfold gShift; rw [div_lt_one (by linarith)]; linarith

theorem rowValueAt_nonneg {key : List ℕ} (hk : MarkedKey key) (N m : ℕ) :
    0 ≤ rowValueAt key (labels N m) := by
  rw [rowValueAt_labels hk]; exact Int.natCast_nonneg _

theorem excSum_nonneg {key : List ℕ} (hk : MarkedKey key) (N : ℕ) : 0 ≤ excSum key N := by
  classical
  unfold excSum
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact_mod_cast rowValueAt_nonneg hk N (N - p)
  · exact le_refl _

/-- **The setup of a single-stage marked row** (Mertens route). -/
noncomputable def markedSetup (key : List ℕ) (hk : MarkedKey key) {ε D₀ : ℝ}
    (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftPrimes N) (1 + ε))
    (hzD : ∀ N, InRange N → ∀ S ∈ markedFam key N, zRough N ≤ D N S)
    (hD₀ : ∀ N, InRange N → ∀ S ∈ markedFam key N, D₀ ≤ D N S) :
    LinearSieveSetupM (rowSum key) ε D₀ where
  fam := markedFam key
  I := markedI
  P N _ := siftPrimes N
  g _ _ := gShift
  D := D
  z N _ := zRough N
  exc := excSum key
  decomp N _ := rowSum_eq_sieveCount hk N
  empty_not_mem := empty_not_mem_markedFam hk
  dim N hN _ _ := ⟨fun _ hq => siftPrimes_local hN.1 hq, hMertens N hN⟩
  primes_lt N hN _ _ _ hq :=
    siftPrimes_lt_zRough (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)) hq
  two_le_z N hN _ _ := two_le_zRough (le_trans E7_ge hN.2)
  z_le_D := hzD
  D₀_le := hD₀

/-- **Upper-sieve marked rows** (`sign = -1`, e.g. `[0]`, `[1]`, `[2]`): the `SieveDecomp`
from the fundamental-lemma linear sieve (`linearSieveUpperM_of_fundamental`). -/
noncomputable def markedRowDecompUpper (key : List ℕ) (hk : MarkedKey key) {ε D₀ : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftPrimes N) (1 + ε))
    (hzD : ∀ N, InRange N → ∀ S ∈ markedFam key N, zRough N ≤ D N S)
    (hD₀ : ∀ N, InRange N → ∀ S ∈ markedFam key N, D₀ ≤ D N S) {Iint η δ ηx : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ markedFam key N, UpperWeights (siftPrimes N) (D N S) (lam S) ∧
        WFUpperRI (siftPrimes N) (D N S) (lam S)) →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lam S)|
        ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      ∑ S ∈ markedFam key N, sieveMass (markedI N S) (fun _ => 1) *
          (eulerProd gShift (siftPrimes N) *
            (buchstabF cBuchstab (Real.log (D N S) / Real.log (zRough N)) + 25000 * ε))
        ≤ -((Iint - η) * H N))
    (excBound : ∀ N, InRange N → excSum key N ≤ ηx * H N) :
    SieveDecomp (rowSum key) (-1) Iint (η + ηx) δ :=
  (markedSetup key hk D hMertens hzD hD₀).toSieveDecompUpperM
    (linearSieveUpperM_of_fundamental (D₀ := D₀) hε0 hε) remainder mainTerm excBound

/-- **Lower-sieve marked rows** (`sign = +1`); no exceptional cost (`excSum ≥ 0`). -/
noncomputable def markedRowDecompLower (key : List ℕ) (hk : MarkedKey key) {ε D₀ : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftPrimes N) (1 + ε))
    (hzD : ∀ N, InRange N → ∀ S ∈ markedFam key N, zRough N ≤ D N S)
    (hD₀ : ∀ N, InRange N → ∀ S ∈ markedFam key N, D₀ ≤ D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ markedFam key N, LowerWeights (siftPrimes N) (D N S) (lam S) ∧
        WFLowerRI (siftPrimes N) (D N S) (lam S)) →
      |∑ S ∈ markedFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lam S)|
        ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤
      ∑ S ∈ markedFam key N, sieveMass (markedI N S) (fun _ => 1) *
          (eulerProd gShift (siftPrimes N) *
            (buchstabf cBuchstab (Real.log (D N S) / Real.log (zRough N)) + -(25000 * ε)))) :
    SieveDecomp (rowSum key) 1 Iint (η + 0) δ :=
  (markedSetup key hk D hMertens hzD hD₀).toSieveDecompLowerM
    (linearSieveLowerM_of_fundamental (D₀ := D₀) hε0 hε) remainder mainTerm
    (fun N _ => by
      show -(0 * H N) ≤ excSum key N
      simpa using excSum_nonneg hk N)

theorem markedKey_single {i : ℕ} (hi : i < 16) : MarkedKey [i] :=
  ⟨by simp, by simp, by simp, by simpa using hi⟩

theorem markedKey_pair {i j : ℕ} (hij : i ≤ j) (hj : j < 16) : MarkedKey [i, j] :=
  ⟨by simpa using hij, by simp, by simp, by simp; omega⟩

theorem markedKey_0 : MarkedKey [0] := markedKey_single (by norm_num)
theorem markedKey_1 : MarkedKey [1] := markedKey_single (by norm_num)
theorem markedKey_2 : MarkedKey [2] := markedKey_single (by norm_num)

/-- Row `[1]` (sign `-1`). -/
noncomputable abbrev row1Decomp (ε D₀ : ℝ) := @markedRowDecompUpper [1] markedKey_1 ε D₀
/-- Row `[0]` (sign `-1`). -/
noncomputable abbrev row0Decomp (ε D₀ : ℝ) := @markedRowDecompUpper [0] markedKey_0 ε D₀
/-- Row `[2]` (sign `-1`). -/
noncomputable abbrev row2Decomp (ε D₀ : ℝ) := @markedRowDecompUpper [2] markedKey_2 ε D₀

end GoldbachBelowTwo.Lower170.Decomp
