import Mathlib

/-!
# Kloosterman sums and the Weil–Estermann bound (spectral inputs, part 1)

* `kloosterman m n c` = `S(m,n;c) = ∑_{x ∈ (ℤ/c)ˣ} e((m x + n x̄)/c)`.
* **Proved here** (elementary): `S(m,n;c) = S(n,m;c)` (`kloosterman_comm`),
  `S(-m,-n;c) = S(m,n;c)` (`kloosterman_neg`; used in `kernel.md` to make the extracted
  index positive), and the trivial bound `|S(m,n;c)| ≤ φ(c)` (`norm_kloosterman_le_totient`).
* **Premise** `WeilKloostermanBound`: `|S(m,n;c)| ≤ τ(c) (m,n,c)^{1/2} c^{1/2}`
  (Weil 1948 for prime `c`; Estermann 1961 / elementary for prime powers; twisted
  multiplicativity; see Iwaniec–Kowalski, *Analytic Number Theory*, Cor. 11.12, and
  Knightly–Li, Mem. AMS 224 (2013), Thm. 9.3).

  *Can it be proved cheaply?* No. Mathlib (pin `fc4f59e5`) has Gauss and Jacobi sums but
  no Kloosterman sums and no Riemann hypothesis for curves over finite fields. The prime
  case is equivalent to RH for the curves `y^p - y = ...` / the Kloosterman sheaf (Weil;
  elementary proofs by Stepanov's method run to tens of pages). The reduction to prime
  powers by twisted multiplicativity and the prime-power evaluation for `k ≥ 2` are
  elementary and formalizable, so the premise could be narrowed to *prime* moduli
  `|S(m,n;p)| ≤ 2√p` for `p ∤ (m,n)`; that narrowing is left for later.
* `kloostermanInfOne z m n c`: the cusp-pair sum `S_{∞,1}(m,n; c√z)` of `Γ₀(z)` for the
  cusps `∞` and `1` with Chan's scaling matrix `σ₁ = (√z, 0; √z, 1/√z)`, *defined* by the
  identity of Drappeau (arXiv 1504.05549) Lemma 4.3 with `r = z`, `s = 1`, trivial
  character: `S_{∞,1}(m,n;c√z) = e(n/z) S(mz, n; c)` for `(c,z) = 1`, and
  `C(∞,1) = {c√z : (c,z)=1}`.
-/

open Complex Finset

namespace GoldbachBelowTwo.Spectral

/-- The Kloosterman sum `S(m,n;c)`. -/
noncomputable def kloosterman (m n : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m : ZMod c) * (x : ZMod c) +
    (n : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c))

theorem kloosterman_comm (m n : ℤ) (c : ℕ) [NeZero c] :
    kloosterman m n c = kloosterman n m c := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun x => ?_)
  simp only [Equiv.inv_apply, inv_inv]
  rw [add_comm]

theorem kloosterman_neg (m n : ℤ) (c : ℕ) [NeZero c] :
    kloosterman (-m) (-n) c = kloosterman m n c := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => ?_)
  simp only [Equiv.neg_apply, inv_neg, Units.val_neg, Int.cast_neg]
  congr 1
  ring

theorem norm_kloosterman_le_totient (m n : ℤ) (c : ℕ) [NeZero c] :
    ‖kloosterman m n c‖ ≤ Nat.totient c := by
  unfold kloosterman
  refine le_trans (norm_sum_le _ _) ?_
  simp only [AddChar.norm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [ZMod.card_units_eq_totient]

/-- **Premise (Weil–Estermann).** `|S(m,n;c)| ≤ τ(c) (m,n,c)^{1/2} c^{1/2}` for all `c ≥ 1`. -/
def WeilKloostermanBound : Prop :=
  ∀ (m n : ℤ) (c : ℕ) [NeZero c], ‖kloosterman m n c‖ ≤
    (c.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd m n) c) * Real.sqrt c

/-- The cusp-pair Kloosterman sum `S_{∞,1}(m,n;c√z) = e(n/z) S(m, n z̄; c)` (Drappeau L4.3,
`r = 1`, `s = z`, scaling matrix `σ₁ = (√z, 0; √z, 1/√z)`); only used for `(c,z) = 1`. -/
noncomputable def kloostermanInfOne (z : ℕ) (m n : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  Complex.exp (2 * Real.pi * I * (n : ℂ) / (z : ℂ)) *
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar
      ((m : ZMod c) * (x : ZMod c) + (n : ZMod c) * ((z : ZMod c) * (x : ZMod c))⁻¹)

/-- `e(k/c)` for a residue `k` modulo `c` (no `NeZero` instance needed). -/
noncomputable def ePhase (c : ℕ) (k : ZMod c) : ℂ :=
  Complex.exp (2 * Real.pi * I * (((k.val : ℝ) / c : ℝ) : ℂ))

end GoldbachBelowTwo.Spectral
