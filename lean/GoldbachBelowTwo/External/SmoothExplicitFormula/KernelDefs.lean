import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import GoldbachBelowTwo.External.ZeroTheorem

/-!
# Smoothed prime sums in progressions (port of k2, `TranscendentSmoothBridgeK2`, Part 1)

Ported verbatim (namespace `BuchstabSwitchingK2.External` ↦ `GoldbachBelowTwo.K2.External`)
from the k2 project (`k2/BuchstabSwitchingK2/External/TranscendentSmoothBridgeK2.lean`, Part 1,
and `KernelSieveAssemblyK2.lean`, `sum_log_primes_dvd_le_log`), same Lean `v4.36.0` and Mathlib
pin `fc4f59e5`. Only the definitions needed by the smoothed explicit formula layer are kept; the
sieve assembly of k2 (which depends on k2's `Main`) is not ported.

The GRH predicate is **our** pinned `GoldbachBelowTwo.DirichletLNonvanishingRightOfHalf`
(`External/ZeroTheorem.lean`), which is verbatim k2's predicate; so no bridge lemma is needed
(`dirichletLNonvanishingRightOfHalf_eq` below is `rfl`).
-/

namespace GoldbachBelowTwo.K2.External

open scoped BigOperators

/-- k2's GRH predicate is *definitionally* our pinned one. -/
abbrev DirichletLNonvanishingRightOfHalf : Prop :=
  GoldbachBelowTwo.DirichletLNonvanishingRightOfHalf

theorem dirichletLNonvanishingRightOfHalf_eq :
    DirichletLNonvanishingRightOfHalf = GoldbachBelowTwo.DirichletZeroTheorem := rfl

/-! ### Part 1: Admissible Smooth Positivity Kernels & Smoothed Explicit Formula -/

/-- Admissibility predicate for a non-negative compactly supported `C_c^2((0, 1))` smoothing
kernel `Φ : ℝ → ℝ` with support inside `[δ, 1 - δ]` and positive integral mass on `[0, 1]`. -/
structure SmoothedKernelAdmissible (Φ : ℝ → ℝ) (δ : ℝ) : Prop where
  delta_pos : 0 < δ
  delta_lt_half : δ < 1 / 2
  nonneg : ∀ u : ℝ, 0 ≤ Φ u
  supp_lo : ∀ u : ℝ, u < δ → Φ u = 0
  supp_hi : ∀ u : ℝ, 1 - δ < u → Φ u = 0
  contDiff_two : ContDiff ℝ 2 Φ
  l1_pos : 0 < ∫ u in (0 : ℝ)..1, Φ u

/-- Smooth non-negative prime-shift weight `W_Φ(N, n) = (log n) * Φ(n / N)`. -/
noncomputable def smoothedPrimeWeight (Φ : ℝ → ℝ) (N n : ℕ) : ℝ :=
  Real.log (n : ℝ) * Φ ((n : ℝ) / (N : ℝ))

/-- Non-negativity of `smoothedPrimeWeight Φ N n` for all `N, n : ℕ` whenever `0 ≤ Φ`. -/
theorem smoothedPrimeWeight_nonneg {Φ : ℝ → ℝ} {δ : ℝ}
    (hΦ : SmoothedKernelAdmissible Φ δ) (N n : ℕ) :
    0 ≤ smoothedPrimeWeight Φ N n := by
  unfold smoothedPrimeWeight
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    exact mul_nonneg (Real.log_nonneg hn1) (hΦ.nonneg _)

/-- Any kernel satisfying `SmoothedKernelAdmissible Φ δ` vanishes on `[0, y)` once `(y : ℝ) ≤ δ * N`. -/
theorem smoothed_weight_eq_zero_below_y {Φ : ℝ → ℝ} {δ : ℝ}
    (hΦ : SmoothedKernelAdmissible Φ δ) {N y p : ℕ}
    (hN : 0 < N) (hy : (y : ℝ) ≤ δ * (N : ℝ)) (hp : p < y) :
    Real.log (p : ℝ) * Φ ((p : ℝ) / (N : ℝ)) = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_lt_y : (p : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hp
  have hdiv_lt : (p : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    exact lt_of_lt_of_le hp_lt_y hy
  rw [hΦ.supp_lo _ hdiv_lt, mul_zero]

/-- Smoothed Chebyshev prime sum in an arithmetic progression `p ≡ a (mod d)`:
`θ_Φ(x; d, a) = ∑_{p ≤ ⌊x⌋, p prime, p ≡ a (mod d)} (log p) Φ(p / x)`. -/
noncomputable def smoothedThetaAP (Φ : ℝ → ℝ) (x : ℝ) (d a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a),
    Real.log (p : ℝ) * Φ ((p : ℝ) / x)

/-- Signed smoothed arithmetic-progression remainder `θ_Φ(x; d, a) - (∫₀¹ Φ) * x / φ(d)`. -/
noncomputable def smoothedRemAP (Φ : ℝ → ℝ) (x : ℝ) (d a : ℕ) : ℝ :=
  smoothedThetaAP Φ x d a - (∫ u in (0 : ℝ)..1, Φ u) * x / (Nat.totient d : ℝ)

/-- Smoothed explicit formula premise under `DirichletLNonvanishingRightOfHalf`:
for an admissible smooth kernel `Φ` with explicit-formula constants `(κ₁, κ₀)`, for all
`x ≥ X₀`, `1 ≤ d ≤ √x`, and `Nat.Coprime a d`,
`|θ_Φ(x; d, a) - (∫₀¹ Φ(u) du) · x / φ(d)| ≤ (κ₁ log d + κ₀) √x`
(eliminating sharp contour-truncation `(log x)²` losses). -/
def SmoothExplicitFormulaPremise (Φ : ℝ → ℝ) (X₀ κ₁ κ₀ : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ x : ℝ, X₀ ≤ x → ∀ d a : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d →
      |smoothedRemAP Φ x d a| ≤ (κ₁ * Real.log (d : ℝ) + κ₀) * Real.sqrt x

section PrimeDivisors

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) :
    ∀ (s : Finset ℕ), p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨q, hqs, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

private lemma prod_primes_dvd_of_forall_dvd {N : ℕ} :
    ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ p ∣ N) → (∏ p ∈ s, p) ∣ N := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p s hp ih =>
    intro hs
    have hp_info := hs p (Finset.mem_insert_self p s)
    have hP_dvd : (∏ q ∈ s, q) ∣ N := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine hp_info.1.coprime_iff_not_dvd.mpr ?_
      intro hpdvd
      rcases prime_dvd_finset_prod hp_info.1 s hpdvd with ⟨q, hqs, hpq⟩
      have hq_info := hs q (Finset.mem_insert_of_mem hqs)
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_info.1 hq_info.1).mp hpq
      exact hp (hpeq ▸ hqs)
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_info.2 hP_dvd

/-- Self-contained prime-divisor logarithm bound: for `N ≥ 1`, any Finset `s` of prime divisors
of `N` satisfies `∑ p ∈ s, log p ≤ log N`. -/
lemma sum_log_primes_dvd_le_log {N : ℕ} (hN : 1 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ N) :
    ∑ p ∈ s, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hprod_dvd : (∏ p ∈ s, p) ∣ N := prod_primes_dvd_of_forall_dvd s hs
  have hprod_pos_nat : 0 < ∏ p ∈ s, p :=
    Finset.prod_pos fun p hp => (hs p hp).1.pos
  have hprod_le_nat : (∏ p ∈ s, p) ≤ N := Nat.le_of_dvd hN hprod_dvd
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ s, p : ℕ) : ℝ) := Nat.cast_pos.mpr hprod_pos_nat
  have hprod_le : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hprod_le_nat
  have hlog_eq : ∑ p ∈ s, Real.log (p : ℝ) = Real.log ((∏ p ∈ s, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp => (Nat.cast_pos.mpr (hs p hp).1.pos).ne']
  rw [hlog_eq]
  exact Real.log_le_log hprod_pos hprod_le

end PrimeDivisors

end GoldbachBelowTwo.K2.External
