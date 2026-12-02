import GoldbachBelowTwo.External.Spectral.R1.TrivialBounds

/-!
# R1b, step 1: the Ramanujan-sum bound for `poissonKl` at `h = 0`

For `(z, c) = 1`, `poissonKl n z c 0 = c_c(n)` (reindex `x ↦ (z x)⁻¹` on `(ZMod c)ˣ`), and
by Möbius inclusion–exclusion `c_c(n) = ∑_{d | c} μ(d) ∑_{y < c/d} e(n y/(c/d))`, so
```
|c_c(n)| ≤ ∑_{e | (c, n)} e        (n ≠ 0).
```
(This divisor-sum form is what the zero-frequency estimate consumes; it is weaker than
`|c_c(n)| ≤ (c, n)` but gives the same `5 τ(|n|)` after summing over `c`, see `GcdSum.lean`.)
-/

open Complex Finset

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-- `e(m/c)` for an integer residue. -/
theorem ePhase_intCast (c : ℕ) [NeZero c] (m : ℤ) :
    ePhase c (m : ZMod c) = Complex.exp (2 * Real.pi * I * ((m : ℂ) / c)) := by
  unfold ePhase
  have hv : ((m : ZMod c).val : ℤ) = m - c * (m / c) := (ZMod.val_intCast m).trans
    (Int.emod_def m c)
  have h1 : ((m : ZMod c).val : ℂ) = (m : ℂ) - c * ((m / c : ℤ) : ℂ) := by
    have h := congrArg (fun t : ℤ => (t : ℂ)) hv
    push_cast at h; exact h
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(m / c), ?_⟩
  push_cast
  rw [h1]; field_simp; ring

theorem norm_exp_two_pi_I_real (t : ℝ) : ‖Complex.exp (2 * Real.pi * I * (t : ℂ))‖ = 1 := by
  rw [show (2 * (Real.pi : ℂ) * I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Complete geometric sum of `m`-th roots of unity. -/
theorem norm_sum_range_exp_le (m : ℕ) (hm : 0 < m) (n : ℤ) :
    ‖∑ y ∈ range m, Complex.exp (2 * Real.pi * I * ((n : ℂ) * y / m))‖ ≤
      if (m : ℤ) ∣ n then (m : ℝ) else 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  split_ifs with h
  · refine (norm_sum_le _ _).trans ?_
    have : ∀ y ∈ range m, ‖Complex.exp (2 * Real.pi * I * ((n : ℂ) * y / m))‖ = 1 := by
      intro y _
      have := norm_exp_two_pi_I_real ((n : ℝ) * y / m)
      push_cast at this; exact this
    rw [sum_congr rfl this]; simp
  · set r := Complex.exp (2 * Real.pi * I * ((n : ℂ) / m)) with hr
    have hterm : ∀ y : ℕ, Complex.exp (2 * Real.pi * I * ((n : ℂ) * y / m)) = r ^ y := by
      intro y; rw [hr, ← Complex.exp_nat_mul]; congr 1; ring
    simp only [hterm]
    have hr1 : r ≠ 1 := by
      intro h1
      rw [hr, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : (n : ℂ) = k * m := by
        have : (n : ℂ) / m = k := by
          apply mul_left_cancel₀ hpi; rw [hk]; ring
        field_simp at this; linear_combination this
      apply h; refine ⟨k, ?_⟩
      have : (n : ℂ) = ((m * k : ℤ) : ℂ) := by push_cast; rw [hk']; ring
      exact_mod_cast this
    have hrm : r ^ m = 1 := by
      rw [hr, ← Complex.exp_nat_mul]
      rw [show (m : ℂ) * (2 * Real.pi * I * ((n : ℂ) / m)) = n * (2 * Real.pi * I) by
        field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [geom_sum_eq hr1, hrm]; simp

/-- Inclusion–exclusion: the coprimality indicator as a Möbius sum. -/
theorem coprime_indicator (x c : ℕ) (hc : c ≠ 0) :
    (if x.Coprime c then (1 : ℂ) else 0) =
      ∑ d ∈ c.divisors, if d ∣ x then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  rw [← sum_filter]
  have hg : Nat.gcd x c ≠ 0 := Nat.gcd_ne_zero_right hc
  have hfil : c.divisors.filter (· ∣ x) = (Nat.gcd x c).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hc⟩, h1⟩
  rw [hfil]
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd x c))
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ))
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  rw [h]

/-- Sum over the multiples of `d` below `c`. -/
theorem sum_range_filter_dvd (c d : ℕ) (hd : 0 < d) (hdc : d ∣ c) (f : ℕ → ℂ) :
    ∑ x ∈ (range c).filter (d ∣ ·), f x = ∑ y ∈ range (c / d), f (d * y) := by
  refine sum_nbij' (fun x => x / d) (fun y => d * y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    simp only [mem_range]
    exact Nat.div_lt_div_of_lt_of_dvd hdc hx.1
  · intro y hy
    simp only [mem_range] at hy
    simp only [mem_filter, mem_range]
    refine ⟨?_, dvd_mul_right d y⟩
    calc d * y < d * (c / d) := Nat.mul_lt_mul_of_pos_left hy hd
      _ = c := Nat.mul_div_cancel' hdc
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    exact Nat.mul_div_cancel' hx.2
  · intro y _
    exact Nat.mul_div_cancel_left y hd
  · intro x hx
    simp only [mem_filter] at hx
    rw [Nat.mul_div_cancel' hx.2]

/-- The Ramanujan sum `c_c(n) = ∑_{x < c, (x,c)=1} e(nx/c)`, bounded by `∑_{d|c, (c/d) | n} c/d`. -/
theorem norm_ramanujan_le (n : ℤ) (c : ℕ) (hc : 0 < c) :
    ‖∑ x ∈ (range c).filter (·.Coprime c), Complex.exp (2 * Real.pi * I * ((n : ℂ) * x / c))‖
      ≤ ∑ d ∈ c.divisors, if (d : ℤ) ∣ n then (d : ℝ) else 0 := by
  set E : ℕ → ℂ := fun x => Complex.exp (2 * Real.pi * I * ((n : ℂ) * x / c)) with hE
  have h1 : ∑ x ∈ (range c).filter (·.Coprime c), E x =
      ∑ d ∈ c.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ x ∈ (range c).filter (d ∣ ·), E x := by
    rw [sum_filter]
    have : ∀ x ∈ range c, (if x.Coprime c then E x else 0) =
        ∑ d ∈ c.divisors, if d ∣ x then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E x
          else 0 := by
      intro x _
      have h := congrArg (· * E x) (coprime_indicator x c hc.ne')
      simp only [ite_mul, one_mul, zero_mul, sum_mul] at h
      rw [h]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum, sum_filter]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  rw [← Nat.sum_div_divisors c (fun d => if (d : ℤ) ∣ n then (d : ℝ) else 0)]
  refine sum_le_sum fun d hd => ?_
  have hdc : d ∣ c := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hm : 0 < c / d := Nat.div_pos (Nat.le_of_dvd hc hdc) hd0
  rw [norm_mul, sum_range_filter_dvd c d hd0 hdc]
  have hcd : (c : ℂ) = d * (c / d : ℕ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdc]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hEq : ∀ y ∈ range (c / d), E (d * y) =
      Complex.exp (2 * Real.pi * I * ((n : ℂ) * y / (c / d : ℕ))) := by
    intro y _
    simp only [hE]; congr 2; rw [hcd]; push_cast; field_simp
  rw [sum_congr rfl hEq]
  have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hnn : 0 ≤ (if ((c / d : ℕ) : ℤ) ∣ n then ((c / d : ℕ) : ℝ) else 0) := by
    split_ifs <;> positivity
  calc _ ≤ 1 * (if ((c / d : ℕ) : ℤ) ∣ n then ((c / d : ℕ) : ℝ) else 0) :=
        mul_le_mul hmu (norm_sum_range_exp_le _ hm n) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Units of `ZMod c` versus residues `x < c` coprime to `c`. -/
theorem sum_coprime_eq_sum_units (c : ℕ) [NeZero c] (g : ZMod c → ℂ) :
    ∑ x ∈ (range c).filter (·.Coprime c), g x = ∑ u : (ZMod c)ˣ, g u := by
  refine sum_bij' (fun x hx => ZMod.unitOfCoprime x (mem_filter.1 hx).2)
    (fun u _ => (u : ZMod c).val) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact mem_univ _
  · intro u _
    exact mem_filter.2 ⟨mem_range.2 (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro x hx
    rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (mem_range.1 (mem_filter.1 hx).1)]
  · intro u _
    ext; rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro x hx; rw [ZMod.coe_unitOfCoprime]

/-- `poissonKl` at `h = 0` is the Ramanujan sum when `(z, c) = 1`. -/
theorem poissonKl_zero_eq (n : ℤ) (z c : ℕ) [NeZero c] (hz : z.Coprime c) :
    poissonKl n z c 0 = ∑ x ∈ (range c).filter (·.Coprime c),
      Complex.exp (2 * Real.pi * I * ((n : ℂ) * x / c)) := by
  unfold poissonKl
  simp only [Int.cast_zero, zero_mul, zero_add, Nat.cast_mul]
  rw [sum_coprime_eq_sum_units c (fun y => ePhase c ((n : ZMod c) * ((z : ZMod c) * y)⁻¹))]
  set zU : (ZMod c)ˣ := ZMod.unitOfCoprime z hz
  have hzU : (z : ZMod c) = zU := (ZMod.coe_unitOfCoprime z hz).symm
  have hb : Function.Bijective (fun u : (ZMod c)ˣ => (zU * u)⁻¹) :=
    ((Equiv.mulLeft zU).trans (Equiv.inv _)).bijective
  rw [Fintype.sum_bijective _ hb (fun u => ePhase c ((n : ZMod c) * ((z : ZMod c) * u)⁻¹))
    (fun v => ePhase c ((n : ZMod c) * v))]
  · rw [← sum_coprime_eq_sum_units c (fun v => ePhase c ((n : ZMod c) * v))]
    refine sum_congr rfl fun x _ => ?_
    rw [show (n : ZMod c) * (x : ZMod c) = ((n * x : ℤ) : ZMod c) by push_cast; ring,
      ePhase_intCast]
    push_cast; ring_nf
  · intro u
    simp only [hzU, ← Units.val_mul, ZMod.inv_coe_unit]

/-- **Ramanujan bound** for the zero frequency: `|K(0;c)| ≤ ∑_{e | |n|, e | c} e`. -/
theorem norm_poissonKl_zero_le (n : ℤ) (hn : n ≠ 0) (z c : ℕ) (hc : 0 < c)
    (hz : z.Coprime c) :
    ‖poissonKl n z c 0‖ ≤ ∑ e ∈ n.natAbs.divisors, if e ∣ c then (e : ℝ) else 0 := by
  have : NeZero c := ⟨hc.ne'⟩
  rw [poissonKl_zero_eq n z c hz]
  refine (norm_ramanujan_le n c hc).trans (le_of_eq ?_)
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter, Nat.mem_divisors, Int.natCast_dvd]
  have hN : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨⟨b, hN⟩, a⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨⟨b, hc.ne'⟩, a⟩⟩

end GoldbachBelowTwo.Spectral.R1b
