import GoldbachBelowTwo.Lower170.RowFromLinearSieve
import GoldbachBelowTwo.Lower170.Bridge.LinearSieveMertens

/-!
# `LinearSieveSetupM`: sifting problems with the Mertens condition, and an exceptional term

Variant of `LinearSieveSetup` (`Lower170/RowFromLinearSieve.lean`):
* the dimension condition is `Bridge.MertensDim g P ε` (route `LinearSieveLowerM/UpperM` of
  `Lower170/Bridge/LinearSieveMertens.lean`, proved outright from the fundamental lemma);
* the decomposition carries an explicit exceptional term:
  `T N = Σ_{S ∈ fam N} S(I_S, P_S) + exc N` (for the marked rows, `exc` is the contribution of
  the primes `p ∣ N`).

`SieveDecomp.addExc` (proved) re-inserts the exceptional term as one extra member (`∅`) of the
family, at the cost `ηx` with `σ·exc N ≥ -ηx·H_N`. `toSieveDecompLowerM/UpperM` (proved) give
`SieveDecomp T σ I (η + ηx) δ`.
-/

namespace GoldbachBelowTwo.Lower170

open GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170.Bridge

open Classical in
/-- Re-insert an exceptional term `exc` (as the member `∅` of the family). -/
noncomputable def SieveDecomp.addExc {T exc : ℕ → ℝ} {σ I η δ ηx : ℝ}
    (D : SieveDecomp (fun N => T N - exc N) σ I η δ) (h0 : ∀ N, ∅ ∉ D.fam N)
    (hx : ∀ N, InRange N → -(ηx * H N) ≤ σ * exc N) : SieveDecomp T σ I (η + ηx) δ where
  fam N := insert ∅ (D.fam N)
  cnt N S := if S = ∅ then exc N else D.cnt N S
  main N S := if S = ∅ then exc N else D.main N S
  rem N S := if S = ∅ then 0 else D.rem N S
  decomp N hN := by
    rw [Finset.sum_insert (h0 N), if_pos rfl]
    have h := D.decomp N hN
    have hs : ∑ S ∈ D.fam N, (if S = ∅ then exc N else D.cnt N S) = ∑ S ∈ D.fam N, D.cnt N S :=
      Finset.sum_congr rfl fun S hS => if_neg fun (h : S = ∅) => h0 N (h ▸ hS)
    rw [hs, ← h]; ring
  sieve N hN S hS := by
    by_cases he : S = ∅
    · simp [he]
    · simp only [if_neg he]
      exact D.sieve N hN S ((Finset.mem_insert.1 hS).resolve_left he)
  remainder N hN := by
    rw [Finset.sum_insert (h0 N), if_pos rfl, zero_add]
    have hs : ∑ S ∈ D.fam N, (if S = ∅ then (0 : ℝ) else D.rem N S) = ∑ S ∈ D.fam N, D.rem N S :=
      Finset.sum_congr rfl fun S hS => if_neg fun (h : S = ∅) => h0 N (h ▸ hS)
    rw [hs]; exact D.remainder N hN
  mainTerm N hN := by
    rw [Finset.sum_insert (h0 N), if_pos rfl]
    have hs : ∑ S ∈ D.fam N, (if S = ∅ then exc N else D.main N S) = ∑ S ∈ D.fam N, D.main N S :=
      Finset.sum_congr rfl fun S hS => if_neg fun (h : S = ∅) => h0 N (h ▸ hS)
    rw [hs, mul_add]
    have := D.mainTerm N hN
    have := hx N hN
    linarith
  sign := D.sign

/-- Sifting problems of the marked sets of a count `T`, Mertens-condition form, with an
exceptional term. -/
structure LinearSieveSetupM (T : ℕ → ℝ) (ε D₀ : ℝ) where
  fam : ℕ → Finset (Finset ℕ)
  I : ℕ → Finset ℕ → Finset ℕ
  P : ℕ → Finset ℕ → Finset ℕ
  g : ℕ → Finset ℕ → ℕ → ℝ
  D : ℕ → Finset ℕ → ℝ
  z : ℕ → Finset ℕ → ℝ
  exc : ℕ → ℝ
  decomp : ∀ N, InRange N → T N = ∑ S ∈ fam N, sieveCount (I N S) (fun _ => 1) (P N S) + exc N
  empty_not_mem : ∀ N, ∅ ∉ fam N
  dim : ∀ N, InRange N → ∀ S ∈ fam N, MertensDim (g N S) (P N S) ε
  primes_lt : ∀ N, InRange N → ∀ S ∈ fam N, ∀ p ∈ P N S, (p : ℝ) < z N S
  two_le_z : ∀ N, InRange N → ∀ S ∈ fam N, 2 ≤ z N S
  z_le_D : ∀ N, InRange N → ∀ S ∈ fam N, z N S ≤ D N S
  D₀_le : ∀ N, InRange N → ∀ S ∈ fam N, D₀ ≤ D N S

namespace LinearSieveSetupM

variable {T : ℕ → ℝ} {ε D₀ : ℝ} (L : LinearSieveSetupM T ε D₀)

/-- `X_S · V_S · (φ(s_S) + c)`. -/
noncomputable def mainWith (φ : ℝ → ℝ) (c : ℝ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  sieveMass (L.I N S) (fun _ => 1) *
    (eulerProd (L.g N S) (L.P N S) * (φ (Real.log (L.D N S) / Real.log (L.z N S)) + c))

theorem exists_lower {WF} {f : ℝ → ℝ} {err : ℝ} (hL : LinearSieveLowerM WF f err ε D₀)
    {N : ℕ} (hN : InRange N) {S : Finset ℕ} (hS : S ∈ L.fam N) :
    ∃ lam : ℕ → ℝ, LowerWeights (L.P N S) (L.D N S) lam ∧ WF (L.P N S) (L.D N S) lam ∧
      L.mainWith f (-err) N S + wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) lam
        ≤ sieveCount (L.I N S) (fun _ => 1) (L.P N S) := by
  obtain ⟨lam, hw, hwf, hd⟩ := hL (L.P N S) (L.g N S) (L.D N S) (L.z N S) (L.dim N hN S hS)
    (L.primes_lt N hN S hS) (L.two_le_z N hN S hS) (L.z_le_D N hN S hS) (L.D₀_le N hN S hS)
  refine ⟨lam, hw, hwf, le_trans ?_
    (sieveCount_ge_of_lowerWeights (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
      (fun _ => zero_le_one) hw)⟩
  have hX : 0 ≤ sieveMass (L.I N S) (fun _ => (1 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => zero_le_one
  have := mul_le_mul_of_nonneg_left hd hX
  unfold mainWith
  rw [← sub_eq_add_neg]
  linarith

theorem exists_upper {WF} {F : ℝ → ℝ} {err : ℝ} (hU : LinearSieveUpperM WF F err ε D₀)
    {N : ℕ} (hN : InRange N) {S : Finset ℕ} (hS : S ∈ L.fam N) :
    ∃ lam : ℕ → ℝ, UpperWeights (L.P N S) (L.D N S) lam ∧ WF (L.P N S) (L.D N S) lam ∧
      sieveCount (L.I N S) (fun _ => 1) (L.P N S)
        ≤ L.mainWith F err N S + wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) lam := by
  obtain ⟨lam, hw, hwf, hd⟩ := hU (L.P N S) (L.g N S) (L.D N S) (L.z N S) (L.dim N hN S hS)
    (L.primes_lt N hN S hS) (L.two_le_z N hN S hS) (L.z_le_D N hN S hS) (L.D₀_le N hN S hS)
  refine ⟨lam, hw, hwf, le_trans
    (sieveCount_le_of_upperWeights (L.I N S) (fun _ => 1) (L.g N S) (L.P N S)
      (fun _ => zero_le_one) hw) ?_⟩
  have hX : 0 ≤ sieveMass (L.I N S) (fun _ => (1 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => zero_le_one
  have := mul_le_mul_of_nonneg_left hd hX
  unfold mainWith
  linarith

open Classical in
/-- The weights chosen for each marked set (lower sieve). -/
noncomputable def lamLower {WF} {f : ℝ → ℝ} {err : ℝ} (hL : LinearSieveLowerM WF f err ε D₀)
    (N : ℕ) (S : Finset ℕ) : ℕ → ℝ :=
  if h : InRange N ∧ S ∈ L.fam N then Classical.choose (L.exists_lower hL h.1 h.2) else 0

open Classical in
/-- The weights chosen for each marked set (upper sieve). -/
noncomputable def lamUpper {WF} {F : ℝ → ℝ} {err : ℝ} (hU : LinearSieveUpperM WF F err ε D₀)
    (N : ℕ) (S : Finset ℕ) : ℕ → ℝ :=
  if h : InRange N ∧ S ∈ L.fam N then Classical.choose (L.exists_upper hU h.1 h.2) else 0

theorem lamLower_spec {WF} {f : ℝ → ℝ} {err : ℝ} (hL : LinearSieveLowerM WF f err ε D₀)
    {N : ℕ} (hN : InRange N) {S : Finset ℕ} (hS : S ∈ L.fam N) :
    LowerWeights (L.P N S) (L.D N S) (L.lamLower hL N S) ∧
      WF (L.P N S) (L.D N S) (L.lamLower hL N S) ∧
      L.mainWith f (-err) N S + wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.lamLower hL N S)
        ≤ sieveCount (L.I N S) (fun _ => 1) (L.P N S) := by
  unfold lamLower
  rw [dif_pos ⟨hN, hS⟩]
  exact Classical.choose_spec (L.exists_lower hL hN hS)

theorem lamUpper_spec {WF} {F : ℝ → ℝ} {err : ℝ} (hU : LinearSieveUpperM WF F err ε D₀)
    {N : ℕ} (hN : InRange N) {S : Finset ℕ} (hS : S ∈ L.fam N) :
    UpperWeights (L.P N S) (L.D N S) (L.lamUpper hU N S) ∧
      WF (L.P N S) (L.D N S) (L.lamUpper hU N S) ∧
      sieveCount (L.I N S) (fun _ => 1) (L.P N S)
        ≤ L.mainWith F err N S + wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.lamUpper hU N S) := by
  unfold lamUpper
  rw [dif_pos ⟨hN, hS⟩]
  exact Classical.choose_spec (L.exists_upper hU hN hS)

/-- Lower-sieve rows, the exceptional term removed (`T - exc`). -/
noncomputable def toSieveDecompLowerCore {WF} {f : ℝ → ℝ} {err : ℝ}
    (hL : LinearSieveLowerM WF f err ε D₀) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ L.fam N, LowerWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S)) →
      |∑ S ∈ L.fam N, wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (lam S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ ∑ S ∈ L.fam N, L.mainWith f (-err) N S) :
    SieveDecomp (fun N => T N - L.exc N) 1 Iint η δ where
  fam := L.fam
  cnt N S := sieveCount (L.I N S) (fun _ => 1) (L.P N S)
  main := L.mainWith f (-err)
  rem N S := wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.lamLower hL N S)
  decomp N hN := by rw [L.decomp N hN]; ring
  sieve N hN S hS := by
    simp only [one_mul]; exact (L.lamLower_spec hL hN hS).2.2
  remainder N hN := remainder N hN (L.lamLower hL N)
    (fun S hS => ⟨(L.lamLower_spec hL hN hS).1, (L.lamLower_spec hL hN hS).2.1⟩)
  mainTerm N hN := by simpa using mainTerm N hN
  sign := Or.inl rfl

/-- Upper-sieve rows, the exceptional term removed (`T - exc`). -/
noncomputable def toSieveDecompUpperCore {WF} {F : ℝ → ℝ} {err : ℝ}
    (hU : LinearSieveUpperM WF F err ε D₀) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ L.fam N, UpperWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S)) →
      |∑ S ∈ L.fam N, wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (lam S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → ∑ S ∈ L.fam N, L.mainWith F err N S ≤ -((Iint - η) * H N)) :
    SieveDecomp (fun N => T N - L.exc N) (-1) Iint η δ where
  fam := L.fam
  cnt N S := sieveCount (L.I N S) (fun _ => 1) (L.P N S)
  main := L.mainWith F err
  rem N S := wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (L.lamUpper hU N S)
  decomp N hN := by rw [L.decomp N hN]; ring
  sieve N hN S hS := by
    have := (L.lamUpper_spec hU hN hS).2.2; linarith
  remainder N hN := remainder N hN (L.lamUpper hU N)
    (fun S hS => ⟨(L.lamUpper_spec hU hN hS).1, (L.lamUpper_spec hU hN hS).2.1⟩)
  mainTerm N hN := by have := mainTerm N hN; linarith
  sign := Or.inr rfl

/-- **Lower-sieve rows** (`σ = 1`), Mertens route; `exc ≥ -ηx·H_N`. -/
noncomputable def toSieveDecompLowerM {WF} {f : ℝ → ℝ} {err : ℝ}
    (hL : LinearSieveLowerM WF f err ε D₀) {Iint η δ ηx : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ L.fam N, LowerWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S)) →
      |∑ S ∈ L.fam N, wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (lam S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ ∑ S ∈ L.fam N, L.mainWith f (-err) N S)
    (excBound : ∀ N, InRange N → -(ηx * H N) ≤ L.exc N) :
    SieveDecomp T 1 Iint (η + ηx) δ :=
  (L.toSieveDecompLowerCore hL remainder mainTerm).addExc L.empty_not_mem
    (fun N hN => by simpa using excBound N hN)

/-- **Upper-sieve rows** (`σ = -1`), Mertens route; `exc ≤ ηx·H_N`. -/
noncomputable def toSieveDecompUpperM {WF} {F : ℝ → ℝ} {err : ℝ}
    (hU : LinearSieveUpperM WF F err ε D₀) {Iint η δ ηx : ℝ}
    (remainder : ∀ N, InRange N → ∀ lam : Finset ℕ → ℕ → ℝ,
      (∀ S ∈ L.fam N, UpperWeights (L.P N S) (L.D N S) (lam S) ∧ WF (L.P N S) (L.D N S) (lam S)) →
      |∑ S ∈ L.fam N, wRem (L.I N S) (fun _ => 1) (L.g N S) (L.P N S) (lam S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → ∑ S ∈ L.fam N, L.mainWith F err N S ≤ -((Iint - η) * H N))
    (excBound : ∀ N, InRange N → L.exc N ≤ ηx * H N) :
    SieveDecomp T (-1) Iint (η + ηx) δ :=
  (L.toSieveDecompUpperCore hU remainder mainTerm).addExc L.empty_not_mem
    (fun N hN => by have := excBound N hN; linarith)

end LinearSieveSetupM

end GoldbachBelowTwo.Lower170
