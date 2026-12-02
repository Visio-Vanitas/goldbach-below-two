import GoldbachBelowTwo.Distribution.R2.Cauchy

/-!
# R2, step 5: coprimality and divisor bookkeeping (divisor.md, coprime.md)

Proved elementary facts used to evaluate the three dispersion sums:
* `congInd_eq_mul_coprime`: for `(N,d)=1`, `nm ≡ N (d)` forces `(nm,d)=1`.
* `coprimeInd_mul`, `mainInd_mul`: `1_{(nm,d)=1} = 1_{(n,d)=1} 1_{(m,d)=1}`.
* `congr_iff_class`: for `(n,d)=1` the condition `nm ≡ N (d)` is a single class of `m` mod `d`
  (the Poisson input of `S_cong`, `S_cross`).
* `congr_compat`: two congruences `n₁m ≡ N (d₁)`, `n₂m ≡ N (d₂)` force
  `n₁ ≡ n₂ (gcd(d₁,d₂))` — the support condition of the zero frequency `S3zero`.
* `gcd_mul_prime_of_congr`: divisor.md "粗糙公因子": `p | v`, `v ≡ a (ℓ)`, `(a,ℓ)=1` give
  `p ∤ ℓ` and `(v, ℓp) = p`.
* `tau_mul_le`: `τ(ab) ≤ τ(a) τ(b)`.
-/

open Finset Real
open scoped Pointwise

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution

theorem coprime_of_congr {N v d : ℕ} (hN : N.Coprime d) (h : v ≡ N [MOD d]) : v.Coprime d := by
  unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq h]; exact hN

theorem congInd_eq_mul_coprime {N v d : ℕ} (hN : N.Coprime d) :
    congInd N v d = congInd N v d * (if v.Coprime d then 1 else 0) := by
  unfold congInd
  by_cases h : v ≡ N [MOD d]
  · simp [h, coprime_of_congr hN h]
  · simp [h]

theorem coprimeInd_mul (n m d : ℕ) :
    (if (n * m).Coprime d then (1 : ℝ) else 0) =
      (if n.Coprime d then 1 else 0) * (if m.Coprime d then 1 else 0) := by
  have key := @Nat.coprime_mul_iff_left n m d
  split_ifs <;> simp_all

theorem mainInd_mul (n m d : ℕ) :
    mainInd (n * m) d =
      (if n.Coprime d then 1 else 0) * (if m.Coprime d then 1 else 0) / (Nat.totient d : ℝ) := by
  unfold mainInd; rw [coprimeInd_mul]

theorem congr_iff_class {N n d : ℕ} (hd : 0 < d) (hn : n.Coprime d) :
    ∃ c : ℕ, c < d ∧ ∀ m : ℕ, n * m ≡ N [MOD d] ↔ m ≡ c [MOD d] := by
  have : NeZero d := ⟨hd.ne'⟩
  set u : ZMod d := (n : ZMod d)⁻¹ * N with hu_def
  refine ⟨u.val, ZMod.val_lt u, fun m => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
    Nat.cast_mul]
  have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).2 hn
  constructor
  · intro h; rw [hu_def, ← h, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  · intro h; rw [h, hu_def, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

theorem congr_compat {N n₁ n₂ m d₁ d₂ : ℕ} (hN : N.Coprime d₁) (h₁ : n₁ * m ≡ N [MOD d₁])
    (h₂ : n₂ * m ≡ N [MOD d₂]) : n₁ ≡ n₂ [MOD Nat.gcd d₁ d₂] := by
  have g1 : n₁ * m ≡ N [MOD Nat.gcd d₁ d₂] := Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) h₁
  have g2 : n₂ * m ≡ N [MOD Nat.gcd d₁ d₂] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) h₂
  have hc : (n₁ * m).Coprime d₁ := coprime_of_congr hN h₁
  have hm1 : m.Coprime d₁ := Nat.Coprime.coprime_mul_left hc
  have hm : Nat.gcd (Nat.gcd d₁ d₂) m = 1 :=
    (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _) hm1).symm
  exact Nat.ModEq.cancel_right_of_coprime hm (g1.trans g2.symm)

theorem gcd_mul_prime_of_congr {v a ℓ p : ℕ} (hp : p.Prime) (hpv : p ∣ v) (hv : v ≡ a [MOD ℓ])
    (ha : a.Coprime ℓ) : ¬ p ∣ ℓ ∧ Nat.gcd v (ℓ * p) = p := by
  have hvl : Nat.gcd v ℓ = 1 := by rw [Nat.ModEq.gcd_eq hv]; exact ha
  have hpl : ¬ p ∣ ℓ := fun h => by
    have := Nat.dvd_gcd hpv h
    rw [hvl] at this
    exact hp.ne_one (Nat.dvd_one.1 this)
  refine ⟨hpl, ?_⟩
  have hcop : ℓ.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpl).symm
  rw [Nat.Coprime.gcd_mul v hcop, hvl, Nat.gcd_eq_right hpv, one_mul]

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

end GoldbachBelowTwo.Distribution.R2
