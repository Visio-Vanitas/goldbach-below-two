import Mathlib

/-!
# Upper sieve applied to a weighted family (generic, proved)

A finite family `A` with values `m a < N`, nonnegative weights `ω a`, and sieve weights
`λ` supported on a finite set `Ds`. The prime indicator of `N - m a` is majorized by the
divisor sum `∑_{d ∈ Ds, d ∣ N - m a} λ_d` plus a small correction `s a` (`hup`); expanding
and switching sums gives the main term `∑_a ω_a ∑_d λ_d 1_{(m a, d) = 1}/φ(d)` plus the
progression remainder `familyRem` (the quantity a distribution premise bounds).
Nothing here is specific to `λ`: any upper sieve (Selberg `Λ²`, Chan's ordered sieve,
the linear sieve) can be plugged in.
-/

open Finset

namespace GoldbachBelowTwo.Upper170

open Classical in
/-- `∑_{d ∈ Ds, d ∣ n} λ_d`. -/
noncomputable def divSumOn (Ds : Finset ℕ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Ds, if d ∣ n then lam d else 0

open Classical in
/-- The coprime principal density `∑_{d ∈ Ds} λ_d 1_{(m,d)=1} / φ(d)` seen by one element. -/
noncomputable def mainDensity (Ds : Finset ℕ) (lam : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ Ds, lam d * (if m.Coprime d then 1 else 0) / (Nat.totient d : ℝ)

open Classical in
/-- The progression remainder of the family against `λ`:
`∑_d λ_d ∑_a ω_a (1_{d ∣ N - m a} - 1_{(m a, d) = 1}/φ(d))`. -/
noncomputable def familyRem {α : Type*} (N : ℕ) (A : Finset α) (m : α → ℕ) (ω : α → ℝ)
    (Ds : Finset ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Ds, lam d * ∑ a ∈ A, ω a *
    ((if d ∣ N - m a then 1 else 0) - (if (m a).Coprime d then 1 else 0) / (Nat.totient d : ℝ))

/-- Exact identity: weighted divisor sums = main term + remainder. -/
theorem family_identity {α : Type*} (N : ℕ) (A : Finset α) (m : α → ℕ) (ω : α → ℝ)
    (Ds : Finset ℕ) (lam : ℕ → ℝ) :
    ∑ a ∈ A, ω a * divSumOn Ds lam (N - m a)
      = ∑ a ∈ A, ω a * mainDensity Ds lam (m a) + familyRem N A m ω Ds lam := by
  classical
  unfold divSumOn mainDensity familyRem
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Ds) (t := A), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

/-- **Generic upper-sieve bound for a family.** -/
theorem family_upper {α : Type*} (N : ℕ) (A : Finset α) (m : α → ℕ) (ω T s : α → ℝ)
    (Ds : Finset ℕ) (lam : ℕ → ℝ) (hω : ∀ a ∈ A, 0 ≤ ω a)
    (hup : ∀ a ∈ A, T a ≤ divSumOn Ds lam (N - m a) + s a) :
    ∑ a ∈ A, ω a * T a ≤ ∑ a ∈ A, ω a * mainDensity Ds lam (m a)
      + familyRem N A m ω Ds lam + ∑ a ∈ A, ω a * s a := by
  have h1 : ∑ a ∈ A, ω a * T a ≤ ∑ a ∈ A, (ω a * divSumOn Ds lam (N - m a) + ω a * s a) :=
    Finset.sum_le_sum fun a ha => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hup a ha) (hω a ha)
  rw [Finset.sum_add_distrib, family_identity] at h1
  exact h1

/-- Same, with a uniform bound `κ` on the main density of each element. -/
theorem family_upper_unif {α : Type*} (N : ℕ) (A : Finset α) (m : α → ℕ) (ω T s : α → ℝ)
    (Ds : Finset ℕ) (lam : ℕ → ℝ) (κ : ℝ) (hω : ∀ a ∈ A, 0 ≤ ω a)
    (hup : ∀ a ∈ A, T a ≤ divSumOn Ds lam (N - m a) + s a)
    (hκ : ∀ a ∈ A, mainDensity Ds lam (m a) ≤ κ) :
    ∑ a ∈ A, ω a * T a ≤ κ * ∑ a ∈ A, ω a + familyRem N A m ω Ds lam + ∑ a ∈ A, ω a * s a := by
  have h := family_upper N A m ω T s Ds lam hω hup
  have h2 : ∑ a ∈ A, ω a * mainDensity Ds lam (m a) ≤ κ * ∑ a ∈ A, ω a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => by
      rw [mul_comm κ]; exact mul_le_mul_of_nonneg_left (hκ a ha) (hω a ha)
  linarith

end GoldbachBelowTwo.Upper170
