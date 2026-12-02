import GoldbachBelowTwo.External.Premises
import GoldbachBelowTwo.Core.Split
import GoldbachBelowTwo.Distribution.Numerics

/-!
# Bridge from §3.1–3.2 to `SignedSievePremises` (no edits to `External/Premises.lean`)

1. `transfer_count` — **Prop. `transfer-count`, counting core (proved).** A weight `w` with
   `w ≤ 1` on squarefree complements with one or two prime factors and `w ≤ 0` on other squarefree
   complements `> 1` gives `D_b(N) ≥ (D − ε − U_b) H_N`, where `D H_N ≤ ∑_p w(N−p)`, `ε H_N`
   bounds the positive part of `w` on the non-squarefree/unit complements, and `U_b H_N` bounds
   `B_b(N)`. (Uses `D_{1,2} = D_b + B_b`, `Core/Split.lean`.)
2. `SplitSignedPremises` — a finer form of the three analytic fields of `SignedSievePremises`:
   each error is split into a *root-charged* part (pricing, quadrature, angular endpoint —
   §2.6/§3.3–3.5) and the *common* §3.1–3.2 part, which is bounded by its five named components
   (progression, marked integration, ordinary terminal density, truncation, squares/units)
   with the paper's individual bounds. `SplitSignedPremises.toSignedSievePremises` derives the
   original structure, proving that the common errors (`< 10^{-4499}`) fit in the budget.
-/

open Real

namespace GoldbachBelowTwo.Distribution

open GoldbachBelowTwo

open Classical in
/-- Positive part of `w(N−p)` over primes `p < N` whose complement is not a squarefree
integer `> 1` (the unit and the non-squarefree exceptions of Prop. `transfer-count`). -/
noncomputable def exceptionalSum (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ ¬ (Squarefree (N - p) ∧ 1 < N - p)),
    max (w (N - p)) 0

/-- `∑_p w(N−p) ≤ D_{1,2}(N) + exceptionalSum`. -/
theorem primeSum_le_D12_add (N : ℕ) (w : ℕ → ℝ)
    (h1 : ∀ n, Squarefree n → TwoFactor n → w n ≤ 1)
    (h0 : ∀ n, Squarefree n → 1 < n → ¬ TwoFactor n → w n ≤ 0) :
    primeSum N w ≤ D12 N + exceptionalSum N w := by
  classical
  unfold primeSum exceptionalSum D12
  set P := (Finset.range N).filter Nat.Prime
  set good : ℕ → Prop := fun p => Squarefree (N - p) ∧ 1 < N - p
  rw [← Finset.sum_filter_add_sum_filter_not P good]
  have hbad : (P.filter (fun p => ¬ good p)) =
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ (Squarefree (N - p) ∧ 1 < N - p)) := by
    ext p; simp [P, good, Finset.mem_filter, and_assoc]
  rw [hbad]
  have hgood : ∑ p ∈ P.filter good, w (N - p) ≤
      (((Finset.range N).filter (fun p => p.Prime ∧ TwoFactor (N - p))).card : ℝ) := by
    calc ∑ p ∈ P.filter good, w (N - p)
        ≤ ∑ p ∈ P.filter good, (if TwoFactor (N - p) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          simp only [Finset.mem_filter, good] at hp
          split_ifs with h
          · exact h1 _ hp.2.1 h
          · exact h0 _ hp.2.1 hp.2.2 h
      _ = (((P.filter good).filter (fun p => TwoFactor (N - p))).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
      _ ≤ (((Finset.range N).filter (fun p => p.Prime ∧ TwoFactor (N - p))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun p hp => by
            simp only [Finset.mem_filter, P] at hp ⊢
            exact ⟨hp.1.1.1, hp.1.1.2, hp.2⟩)
  have hbad' : ∑ p ∈ (Finset.range N).filter
      (fun p => p.Prime ∧ ¬ (Squarefree (N - p) ∧ 1 < N - p)), w (N - p) ≤
      ∑ p ∈ (Finset.range N).filter
      (fun p => p.Prime ∧ ¬ (Squarefree (N - p) ∧ 1 < N - p)), max (w (N - p)) 0 :=
    Finset.sum_le_sum (fun p _ => le_max_left _ _)
  linarith

/-- **Prop. `transfer-count` (counting core, proved).** -/
theorem transfer_count (N : ℕ) (w : ℕ → ℝ) (b : ℝ)
    (h1 : ∀ n, Squarefree n → TwoFactor n → w n ≤ 1)
    (h0 : ∀ n, Squarefree n → 1 < n → ¬ TwoFactor n → w n ≤ 0)
    {Dlow ε Ub : ℝ} (hsum : Dlow * H N ≤ primeSum N w)
    (hexc : exceptionalSum N w ≤ ε * H N) (hB : (B b N : ℝ) ≤ Ub * H N) :
    (Dlow - ε - Ub) * H N ≤ D b N := by
  have h := primeSum_le_D12_add N w h1 h0
  have hsplit : (D12 N : ℝ) = D b N + B b N := by exact_mod_cast D12_eq_D_add_B b N
  nlinarith

/-- `10^{-k}`, kept opaque so that structures mentioning it do not unfold huge literals. -/
@[irreducible] noncomputable def tenPowNeg (k : ℕ) : ℝ := 1 / 10 ^ k

theorem tenPowNeg_eq (k : ℕ) : tenPowNeg k = 1 / 10 ^ k := by unfold tenPowNeg; rfl

/-- The five common error components of Prop. `transfer-count` (deep column, units `H_N`). -/
structure CommonErrors (kProg kMark kDens kTrunc kSq : ℕ) where
  eProg : ℝ
  eMark : ℝ
  eDens : ℝ
  eTrunc : ℝ
  eSq : ℝ
  hProg : eProg < tenPowNeg kProg
  hMark : eMark < tenPowNeg kMark
  hDens : eDens < tenPowNeg kDens
  hTrunc : eTrunc < tenPowNeg kTrunc
  hSq : eSq < tenPowNeg kSq

/-- The paper's deep-column instance (exponents `9000, 9000, 4500, 14000, 9000`). The
literals are passed as parameters: the kernel would otherwise unfold `10^9000` while checking
a structure declaration. -/
abbrev DeepCommonErrors := CommonErrors 9000 9000 4500 14000 9000

noncomputable def CommonErrors.total {a b c d e : ℕ} (c : CommonErrors a b c d e) : ℝ :=
  c.eProg + c.eMark + c.eDens + c.eTrunc + c.eSq

set_option maxRecDepth 200000 in
theorem CommonErrors.total_lt (c : DeepCommonErrors) : c.total < tenPowNeg 4499 := by
  have h1 := c.hProg
  have h2 := c.hMark
  have h3 := c.hDens
  have h4 := c.hTrunc
  have h5 := c.hSq
  rw [tenPowNeg_eq] at h1 h2 h3 h4 h5 ⊢
  unfold CommonErrors.total
  exact common_errors_total h1 h2 h3 h4 h5

/-- Finer premises: root-charged errors and the common §3.1–3.2 errors separated. -/
structure SplitSignedPremises (kc : ℕ) where
  eRowRoot : ℝ
  ePosRoot : ℝ
  eBadRoot : ℝ
  common : DeepCommonErrors
  common_nonneg : 0 ≤ common.total
  /-- the root-charged row error leaves room `10^{-4499}` in the row budget -/
  eRowRoot_le : eRowRoot + tenPowNeg kc ≤ eRowBudget
  /-- likewise for positive part and excluded pairs (room `2·10^{-4499}`) -/
  ePosBadRoot_le : ePosRoot + eBadRoot + 2 * tenPowNeg kc ≤ ePosBadBudget
  rows_main : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    (Cert.rowsLower - 18 * eRowRoot - common.total) * H N
      ≤ primeSum N (SignedWeight.signedWeight N)
  positive_main : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    positivePartSum N (SignedWeight.signedWeight N)
      ≤ (Cert.positiveCost + Cert.microCharge + 18 * ePosRoot + common.total) * H N
  excluded_main : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    (B b170 N : ℝ) ≤ (Cert.badPrice * Real.log (500000 / 349999) + eBadRoot + common.total) * H N

/-- **Bridge:** the finer premises give `SignedSievePremises`. -/
noncomputable def SplitSignedPremises.toSignedSievePremises (P : SplitSignedPremises 4499) :
    SignedSievePremises where
  eRow := P.eRowRoot + P.common.total / 18
  ePos := P.ePosRoot + P.common.total / 18
  eBad := P.eBadRoot + P.common.total
  eRow_le := by
    have := P.common.total_lt
    have := P.eRowRoot_le
    have h0 := P.common_nonneg
    linarith
  ePosBad_le := by
    have := P.common.total_lt
    have := P.ePosBadRoot_le
    have h0 := P.common_nonneg
    linarith
  rows_lower := fun N hN hN₀ => by
    have := P.rows_main N hN hN₀
    calc (Cert.rowsLower - 18 * (P.eRowRoot + P.common.total / 18)) * H N
        = (Cert.rowsLower - 18 * P.eRowRoot - P.common.total) * H N := by ring
      _ ≤ _ := this
  positive_upper := fun N hN hN₀ => by
    have := P.positive_main N hN hN₀
    calc positivePartSum N (SignedWeight.signedWeight N)
        ≤ (Cert.positiveCost + Cert.microCharge + 18 * P.ePosRoot + P.common.total) * H N := this
      _ = (Cert.positiveCost + Cert.microCharge + 18 * (P.ePosRoot + P.common.total / 18)) * H N := by
        ring
  excluded_upper := fun N hN hN₀ => by
    have := P.excluded_main N hN hN₀
    calc (B b170 N : ℝ)
        ≤ (Cert.badPrice * Real.log (500000 / 349999) + P.eBadRoot + P.common.total) * H N := this
      _ = (Cert.badPrice * Real.log (500000 / 349999) + (P.eBadRoot + P.common.total)) * H N := by
        ring

set_option exponentiation.threshold 10000 in
/-- The root budgets can absorb the common errors: the budgets have room
(`eRowBudget > 10^{-4499}`, `ePosBadBudget > 2·10^{-4499}`). -/
theorem budgets_have_room :
    tenPowNeg 4499 < eRowBudget ∧ 2 * tenPowNeg 4499 < ePosBadBudget := by
  rw [tenPowNeg_eq]
  unfold eRowBudget ePosBadBudget
  constructor <;> norm_num

end GoldbachBelowTwo.Distribution
