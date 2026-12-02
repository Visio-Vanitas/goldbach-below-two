import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The external Dirichlet zero theorem (paper ref. `[zero]`, item 3)

The only genuinely external analytic input of §3.1–3.2 of the paper is

> `L(s, χ) ≠ 0` for every Dirichlet character `χ` (every modulus, primitive or not) and
> every `Re s > 1/2`, apart from the pole of the principal character.

(paper, `distribution.tex`, paragraph before Lemma `dist-rough-sw`; reference `[zero]` =
A. V. Sutherland, *Verification files for the Lean proof of the Riemann Hypothesis*,
https://math.mit.edu/~drew/grh/, item 3, theorem `LFunction_ne_zero_of_half_lt_re`).

`DirichletZeroTheorem` below is that statement **verbatim** (same binders, same Mathlib
notions `DirichletCharacter`, `DirichletCharacter.LFunction`), so the published theorem
closes it by `exact LFunction_ne_zero_of_half_lt_re` once that development is importable
under our Mathlib pin. It is also verbatim the k2 project's
`DirichletLNonvanishingRightOfHalf`.

It is the form actually used by the paper: the proof of Lemma `dist-rough-sw` (and of
`sw-review.md`, eq. (1)) only needs `log L(s,χ)` to be analytic on the discs
`|s - (3/2 + iv)| < 1`, i.e. zero-freeness on `Re s > 1/2`, for every character
including imprimitive ones (the deleted Euler factors are then handled by hand).
No zero-density estimate is used anywhere in §3.1–3.2; Bordignon–Starichkova, Lemma 3,
is GRH-conditional and is fed by the same theorem (see `Distribution/Statements.lean`).

Proved here (no premise):
* `zeroTheorem_one_le_re` – the part `Re s ≥ 1` (Mathlib, de la Vallée Poussin/Hadamard);
* `zeroTheorem_of_criticalLine` – item 4 of `[zero]` (zeros in the critical strip lie on
  `Re s = 1/2`) implies item 3;
* consequences of the premise: `riemannZeta_ne_zero`, `ZeroFreeHalfPlane` monotonicity.
-/

namespace GoldbachBelowTwo

open Complex

/-- Dirichlet GRH in the half-plane form, **verbatim** the pinned predicate
`DirichletLNonvanishingRightOfHalf` of `lsernau/grh-lean`
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, `grh-compact/src/Statements.lean`), as used
by the user's k2 project (`k2/Challenge.lean`,
`k2/BuchstabSwitching/External/CharacterSums/DirichletGRH.lean`), and verbatim the statement of
theorem `LFunction_ne_zero_of_half_lt_re` (`[zero]`, item 3). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- **Dirichlet zero theorem** (`[zero]`, item 3) = Dirichlet GRH (half-plane form): for every
modulus `N ≥ 1` and every Dirichlet character `χ` mod `N`, primitive or not, `L(χ, s) ≠ 0`
whenever `Re s > 1/2`; the one excluded case is the trivial character at its pole `s = 1`. -/
def DirichletZeroTheorem : Prop := DirichletLNonvanishingRightOfHalf

theorem dirichletZeroTheorem_iff_grh :
    DirichletZeroTheorem ↔ DirichletLNonvanishingRightOfHalf := Iff.rfl

/-- Item 4 of `[zero]`: zeros in the critical strip lie on the critical line. -/
def DirichletCriticalLineTheorem : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Zero-free half plane `Re s > σ₀` for all Dirichlet `L`-functions (parametrised form). -/
def ZeroFreeHalfPlane (σ₀ : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    σ₀ < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem dirichletZeroTheorem_iff : DirichletZeroTheorem ↔ ZeroFreeHalfPlane (1 / 2) := Iff.rfl

/-- Zero-free half planes are monotone in `σ₀`. -/
theorem ZeroFreeHalfPlane.mono {σ₀ σ₁ : ℝ} (h : ZeroFreeHalfPlane σ₀) (hσ : σ₀ ≤ σ₁) :
    ZeroFreeHalfPlane σ₁ := by
  intro N _ χ s hs hχ
  exact h N χ s (lt_of_le_of_lt hσ hs) hχ

/-- The unconditional part (Mathlib): no zeros on `Re s ≥ 1`. -/
theorem zeroTheorem_one_le_re (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : 1 ≤ s.re) (hχ : χ ≠ 1 ∨ s ≠ 1) : DirichletCharacter.LFunction χ s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχ hs

/-- `[zero]` item 4 (critical-line form) implies item 3, using Mathlib's `Re s ≥ 1` theorem. -/
theorem zeroTheorem_of_criticalLine (h : DirichletCriticalLineTheorem) : DirichletZeroTheorem := by
  intro N _ χ s hs hχ
  by_cases h1 : 1 ≤ s.re
  · exact zeroTheorem_one_le_re N χ s h1 hχ
  · intro hL
    have := h N χ s (by linarith) (lt_of_not_ge h1) hL
    linarith

/-- Under the zero theorem, `ζ(s) ≠ 0` for `Re s > 1/2`, `s ≠ 1` (character mod 1). -/
theorem DirichletZeroTheorem.riemannZeta_ne_zero (h : DirichletZeroTheorem) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have := h 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at this

/-- The form used in Lemma `dist-rough-sw`: a nonprincipal character has no zero on the
closed strip `3/4 ≤ Re s` (all heights). -/
theorem DirichletZeroTheorem.ne_zero_of_three_quarters_le (h : DirichletZeroTheorem)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  h N χ s (by linarith) (Or.inl hχ)

/-- k2's `CitedPremisesK2.DirichletLZerosOnLine` form (item 4) also gives it. -/
theorem grh_of_criticalLine (h : DirichletCriticalLineTheorem) : DirichletLNonvanishingRightOfHalf :=
  zeroTheorem_of_criticalLine h

end GoldbachBelowTwo
