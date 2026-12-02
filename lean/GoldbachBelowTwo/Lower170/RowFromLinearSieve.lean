import GoldbachBelowTwo.Lower170.LinearSieveHyp
import GoldbachBelowTwo.Lower170.RowTheory

/-!
# `SieveDecomp` from the linear sieve hypothesis

Discharges the `sieve` field of `SieveDecomp` from `LinearSieveLower` (rows with sign `+1`,
and the roughness count) and `LinearSieveUpper` (rows with sign `-1`). What remains are:

* `LinearSieveSetup` — for each marked set `S` the sifting problem `(I, P, g, D, z)` with the
  dimension condition and the level conditions, and the Buchstab/combinatorial decomposition
  `T(N) = Σ_S S(I_S, P_S)` (unit weights);
* `remainder` — a distribution statement: for *every* admissible (`WF`) choice of the sieve
  weights, the summed remainder is `≤ δ·H_N` (from `TransferPPStatement` on the row's chart);
* `mainTerm` — `Σ_S X_S V_S (f(s_S) - ε) ≥ (I - η) H_N` (outer transfer of the main terms to the
  row integral).
-/

namespace GoldbachBelowTwo.Lower170

open GoldbachBelowTwo GoldbachBelowTwo.Sieve

/-- The sifting problems of the marked sets of a count `T`. -/
structure LinearSieveSetup (T : ℕ → ℝ) (K D₀ : ℝ) where
  fam : ℕ → Finset (Finset ℕ)
  I : ℕ → Finset ℕ → Finset ℕ
  P : ℕ → Finset ℕ → Finset ℕ
  g : ℕ → Finset ℕ → ℕ → ℝ
  D : ℕ → Finset ℕ → ℝ
  z : ℕ → Finset ℕ → ℝ
  decomp : ∀ N, InRange N → T N = ∑ S ∈ fam N, sieveCount (I N S) (fun _ => 1) (P N S)
  dim : ∀ N, InRange N → ∀ S ∈ fam N, DimOne (g N S) (P N S) K
  primes_lt : ∀ N, InRange N → ∀ S ∈ fam N, ∀ p ∈ P N S, (p : ℝ) < z N S
  two_le_z : ∀ N, InRange N → ∀ S ∈ fam N, 2 ≤ z N S
  z_le_D : ∀ N, InRange N → ∀ S ∈ fam N, z N S ≤ D N S
  D₀_le : ∀ N, InRange N → ∀ S ∈ fam N, D₀ ≤ D N S

namespace LinearSieveSetup

variable {T : ℕ → ℝ} {K D₀ : ℝ} (L : LinearSieveSetup T K D₀)

/-- `X_S · V_S · (f(s_S) - ε)` (or `+ ε` with `F`). -/
noncomputable def mainWith (φ : ℝ → ℝ) (c : ℝ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  sieveMass (L.I N S) (fun _ => 1) *
    (eulerProd (L.g N S) (L.P N S) * (φ (Real.log (L.D N S) / Real.log (L.z N S)) + c))

open Classical in
/-- Lower-sieve rows (`σ = 1`): the linear lower sieve, the distribution premise for all
admissible weights and the main-term transfer give a `SieveDecomp`. -/
noncomputable def toSieveDecompLower {WF} {f : ℝ → ℝ} {ε : ℝ}
    (hL : LinearSieveLower WF f ε K D₀) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ L.fam N, LowerWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S)) →
      |∑ S ∈ L.fam N, wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (lam S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ ∑ S ∈ L.fam N, L.mainWith f (-ε) N S) :
    SieveDecomp T 1 Iint η δ where
  fam := L.fam
  cnt N S := sieveCount (L.I N S) (fun _ => 1) (L.P N S)
  main := L.mainWith f (-ε)
  rem N S := if h : InRange N ∧ S ∈ L.fam N then
      wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
        (Classical.choose (hL.sieveCount_ge (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.D N S)
          (L.z N S) (fun _ => zero_le_one) (L.dim N h.1 S h.2) (L.primes_lt N h.1 S h.2)
          (L.two_le_z N h.1 S h.2) (L.z_le_D N h.1 S h.2) (L.D₀_le N h.1 S h.2)))
    else 0
  decomp := L.decomp
  sieve N hN S hS := by
    simp only [one_mul, dif_pos (And.intro hN hS)]
    have h := Classical.choose_spec (hL.sieveCount_ge (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
      (L.D N S) (L.z N S) (fun _ => zero_le_one) (L.dim N hN S hS) (L.primes_lt N hN S hS)
      (L.two_le_z N hN S hS) (L.z_le_D N hN S hS) (L.D₀_le N hN S hS))
    unfold mainWith
    have := h.2.2
    simp only [sub_eq_add_neg] at this
    linarith
  remainder N hN := by
    let lam : Finset ℕ → ℕ → ℝ := fun S => if h : S ∈ L.fam N then
      Classical.choose (hL.sieveCount_ge (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.D N S)
          (L.z N S) (fun _ => zero_le_one) (L.dim N hN S h) (L.primes_lt N hN S h)
          (L.two_le_z N hN S h) (L.z_le_D N hN S h) (L.D₀_le N hN S h)) else fun _ => 0
    have hl : ∀ S ∈ L.fam N, LowerWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S) := by
      intro S hS
      simp only [lam, dif_pos hS]
      have h := Classical.choose_spec (hL.sieveCount_ge (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
        (L.D N S) (L.z N S) (fun _ => zero_le_one) (L.dim N hN S hS) (L.primes_lt N hN S hS)
        (L.two_le_z N hN S hS) (L.z_le_D N hN S hS) (L.D₀_le N hN S hS))
      exact ⟨h.1, h.2.1⟩
    have := remainder N hN lam hl
    convert this using 2
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [lam, dif_pos (And.intro hN hS), dif_pos hS]
  mainTerm N hN := by simpa using mainTerm N hN
  sign := Or.inl rfl

open Classical in
/-- Upper-sieve rows (`σ = -1`). The main-term premise is an upper bound
`Σ_S X_S V_S (F(s_S) + ε) ≤ (-I + η) H_N`, i.e. `I ≤ -(row upper price)`. -/
noncomputable def toSieveDecompUpper {WF} {F : ℝ → ℝ} {ε : ℝ}
    (hU : LinearSieveUpper WF F ε K D₀) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ L.fam N, UpperWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S)) →
      |∑ S ∈ L.fam N, wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (lam S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → ∑ S ∈ L.fam N, L.mainWith F ε N S ≤ -((Iint - η) * H N)) :
    SieveDecomp T (-1) Iint η δ where
  fam := L.fam
  cnt N S := sieveCount (L.I N S) (fun _ => 1) (L.P N S)
  main := L.mainWith F ε
  rem N S := if h : InRange N ∧ S ∈ L.fam N then
      wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
        (Classical.choose (hU.sieveCount_le (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.D N S)
          (L.z N S) (fun _ => zero_le_one) (L.dim N h.1 S h.2) (L.primes_lt N h.1 S h.2)
          (L.two_le_z N h.1 S h.2) (L.z_le_D N h.1 S h.2) (L.D₀_le N h.1 S h.2)))
    else 0
  decomp := L.decomp
  sieve N hN S hS := by
    simp only [dif_pos (And.intro hN hS)]
    have h := Classical.choose_spec (hU.sieveCount_le (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
      (L.D N S) (L.z N S) (fun _ => zero_le_one) (L.dim N hN S hS) (L.primes_lt N hN S hS)
      (L.two_le_z N hN S hS) (L.z_le_D N hN S hS) (L.D₀_le N hN S hS))
    unfold mainWith
    have := h.2.2
    linarith
  remainder N hN := by
    let lam : Finset ℕ → ℕ → ℝ := fun S => if h : S ∈ L.fam N then
      Classical.choose (hU.sieveCount_le (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.D N S)
          (L.z N S) (fun _ => zero_le_one) (L.dim N hN S h) (L.primes_lt N hN S h)
          (L.two_le_z N hN S h) (L.z_le_D N hN S h) (L.D₀_le N hN S h)) else fun _ => 0
    have hl : ∀ S ∈ L.fam N, UpperWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S) := by
      intro S hS
      simp only [lam, dif_pos hS]
      have h := Classical.choose_spec (hU.sieveCount_le (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
        (L.D N S) (L.z N S) (fun _ => zero_le_one) (L.dim N hN S hS) (L.primes_lt N hN S hS)
        (L.two_le_z N hN S hS) (L.z_le_D N hN S hS) (L.D₀_le N hN S hS))
      exact ⟨h.1, h.2.1⟩
    have := remainder N hN lam hl
    convert this using 2
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [lam, dif_pos (And.intro hN hS), dif_pos hS]
  mainTerm N hN := by
    have := mainTerm N hN
    linarith
  sign := Or.inr rfl

end LinearSieveSetup

end GoldbachBelowTwo.Lower170
