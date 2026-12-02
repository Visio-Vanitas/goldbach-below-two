import GoldbachBelowTwo.Distribution.R2.MainTerms
import GoldbachBelowTwo.Distribution.R2.Bookkeeping
import GoldbachBelowTwo.Distribution.WP57.DivisorBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R2, step 3a: `SmoothingMainPremise ψ` (`Smain - Mgram`)

Discharges `SmoothingMainPremise ψ` for every smooth majorant `ψ` satisfying
`GoldbachBelowTwo.Spectral.Bump ψ`.

## Proof outline
1. **Riemann sum error for `Bump ψ`:** on every unit interval `[k, k+1]` we compare
   `ψ((k+1)/h)` with `∫_{k}^{k+1} ψ(u/h) du` using the Fundamental Theorem of Calculus.
   The errors telescope to `∫_0^{K/h} |ψ'(s)| ds = ∫_{1/2}^{5/2} |ψ'(s)| ds ≤ 16`.
2. **Möbius inversion over coprimality:** for `L ≥ 1` and `V > 0`,
   `∑_{1 ≤ m ≤ 5V/2, (m,L)=1} ψ(m/V) - (∫ψ) V φ(L)/L`
   equals `∑_{g ∣ L} μ(g) (∑_{1 ≤ k ≤ ⌊5V/2⌋/g} ψ(k/(V/g)) - (∫ψ)(V/g))`,
   whose absolute value is at most `16 τ(L)`.
3. **Comparison with `outerMoment`:** expanding `Smain - Mgram`, using `1/φ(d) ≤ τ(d)/d`,
   `τ(lcm(d₁,d₂)) ≤ τ(d₁) τ(d₂)`, `q ≥ Q/2` on `supp(ψ(·/Q))`, and the pointwise divisor bound
   `WP57.tau_rpow_le` with `e = 1/(16(B+2))`, the `Q` factors cancel and
   `outerMoment Q V B * |Smain - Mgram| ≤ C(B) · x² · x^(-1/4)`,
   which equals `(x (log x)^{-A})² · τ.eval (log log x)` for a single valid `MonoTerm`
   with `a₁ = 1/4`.
-/

open Finset Real MeasureTheory
open scoped ContDiff

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.SpectralSplit
  GoldbachBelowTwo.Spectral

/-! ### Part 1: Euler–Maclaurin / Riemann-sum error for a `Bump ψ` -/

private lemma deriv_psi_eq_zero_of_lt {ψ : ℝ → ℝ} (hψ : Bump ψ) {t : ℝ} (ht : t < 1 / 2) :
    deriv ψ t = 0 := by
  have hev : ψ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Set.Iio (1 / 2 : ℝ) from ht)] with u hu
    by_contra hne
    have h1 := (hψ.supp u hne).1
    have hu' : u < 1 / 2 := hu
    linarith
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_psi_eq_zero_of_gt {ψ : ℝ → ℝ} (hψ : Bump ψ) {t : ℝ} (ht : 5 / 2 < t) :
    deriv ψ t = 0 := by
  have hev : ψ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi (5 / 2 : ℝ) from ht)] with u hu
    by_contra hne
    have h2 := (hψ.supp u hne).2
    have hu' : 5 / 2 < u := hu
    linarith
  rw [hev.deriv_eq, deriv_const]

private lemma abs_deriv_psi_le {ψ : ℝ → ℝ} (hψ : Bump ψ) (t : ℝ) : |deriv ψ t| ≤ 8 := by
  have h1 := hψ.deriv_bound 1 t
  rw [iteratedDeriv_one] at h1
  norm_num [Nat.factorial] at h1
  exact h1

private lemma continuous_deriv_psi {ψ : ℝ → ℝ} (hψ : Bump ψ) : Continuous (deriv ψ) :=
  hψ.smooth.continuous_deriv (by simp)

private lemma intervalIntegral_abs_deriv_psi_le {ψ : ℝ → ℝ} (hψ : Bump ψ) {b : ℝ}
    (hb : 5 / 2 ≤ b) :
    ∫ s in (0 : ℝ)..b, |deriv ψ s| ≤ 16 := by
  have hcont : Continuous (fun s => |deriv ψ s|) := (continuous_deriv_psi hψ).abs
  have hi1 : IntervalIntegrable (fun s => |deriv ψ s|) volume 0 (1 / 2) :=
    hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => |deriv ψ s|) volume (1 / 2) (5 / 2) :=
    hcont.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun s => |deriv ψ s|) volume (5 / 2) b :=
    hcont.intervalIntegrable _ _
  have hsplit : ∫ s in (0 : ℝ)..b, |deriv ψ s| =
      (∫ s in (0 : ℝ)..(1 / 2 : ℝ), |deriv ψ s|) +
      (∫ s in (1 / 2 : ℝ)..(5 / 2 : ℝ), |deriv ψ s|) +
      (∫ s in (5 / 2 : ℝ)..b, |deriv ψ s|) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hz1 : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), |deriv ψ s| = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
      simp [deriv_psi_eq_zero_of_lt hψ hs.2]
  have hz3 : ∫ s in (5 / 2 : ℝ)..b, |deriv ψ s| = 0 := by
    rw [intervalIntegral.integral_of_le hb, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
      simp [deriv_psi_eq_zero_of_gt hψ hs.1]
  have hm2 : ∫ s in (1 / 2 : ℝ)..(5 / 2 : ℝ), |deriv ψ s| ≤ 16 := by
    calc ∫ s in (1 / 2 : ℝ)..(5 / 2 : ℝ), |deriv ψ s|
        ≤ ∫ _s in (1 / 2 : ℝ)..(5 / 2 : ℝ), (8 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) hi2 intervalIntegrable_const
            fun s _ => abs_deriv_psi_le hψ s
      _ = 16 := by rw [intervalIntegral.integral_const]; norm_num
  rw [hsplit, hz1, hz3]
  linarith

private lemma psiMass_eq_intervalIntegral {ψ : ℝ → ℝ} (hψ : Bump ψ) {b : ℝ} (hb : 5 / 2 ≤ b) :
    psiMass ψ = ∫ t in (0 : ℝ)..b, ψ t := by
  unfold psiMass
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  by_contra hne
  have hs := hψ.supp t hne
  exact ht ⟨by linarith, by linarith⟩

private lemma intervalIntegral_split_nat (f : ℝ → ℝ) (hf : Continuous f) (K : ℕ) :
    ∫ u in (0 : ℝ)..(K : ℝ), f u =
      ∑ k ∈ Finset.range K, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), f u := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma intervalIntegral_split_nat_div (f : ℝ → ℝ) (hf : Continuous f) (h : ℝ) (K : ℕ) :
    ∫ s in (0 : ℝ)..((K : ℝ) / h), f s =
      ∑ k ∈ Finset.range K, ∫ s in ((k : ℝ) / h)..(((k + 1 : ℕ) : ℝ) / h), f s := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma sum_Icc_one_eq_sum_range_succ (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ k ∈ Finset.range K, f (k + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hmem : K + 1 ∉ Finset.Icc 1 K := by simp
    have hset : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert hmem, add_comm]

private lemma unit_cell_error {ψ : ℝ → ℝ} (hψ : Bump ψ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    |ψ (((k + 1 : ℕ) : ℝ) / h) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h)| ≤
      ∫ s in ((k : ℝ) / h)..(((k + 1 : ℕ) : ℝ) / h), |deriv ψ s| := by
  set a : ℝ := (k : ℝ) / h
  set c : ℝ := ((k + 1 : ℕ) : ℝ) / h
  have hcont_ψ : Continuous ψ := hψ.smooth.continuous
  have hcont_d : Continuous (deriv ψ) := continuous_deriv_psi hψ
  have hcont_u : Continuous (fun u : ℝ => ψ (u / h)) := hcont_ψ.comp (continuous_id.div_const h)
  have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  have hconst : ψ c = ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ c := by
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]
  have hdiff : ψ c - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h) =
      ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (ψ c - ψ (u / h)) := by
    conv_lhs => rw [hconst]
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont_u.intervalIntegrable _ _)]
  rw [hdiff]
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpt : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      |ψ c - ψ (u / h)| ≤ ∫ s in a..c, |deriv ψ s| := by
    intro u hu
    have hau : a ≤ u / h := div_le_div_of_nonneg_right hu.1 hh.le
    have huc : u / h ≤ c := div_le_div_of_nonneg_right hu.2 hh.le
    have hftc : ∫ s in (u / h)..c, deriv ψ s = ψ c - ψ (u / h) :=
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hψ.smooth.differentiable (by simp) x)
        (hcont_d.intervalIntegrable _ _)
    rw [← hftc]
    have h1 : |∫ s in (u / h)..c, deriv ψ s| ≤ ∫ s in (u / h)..c, |deriv ψ s| :=
      intervalIntegral.abs_integral_le_integral_abs huc
    have h2 : 0 ≤ ∫ s in a..(u / h), |deriv ψ s| :=
      intervalIntegral.integral_nonneg hau fun s _ => abs_nonneg _
    have h3 : ∫ s in a..c, |deriv ψ s| =
        (∫ s in a..(u / h), |deriv ψ s|) + (∫ s in (u / h)..c, |deriv ψ s|) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.abs.intervalIntegrable _ _) (hcont_d.abs.intervalIntegrable _ _)).symm
    linarith
  calc |∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (ψ c - ψ (u / h))|
      ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), |ψ c - ψ (u / h)| :=
        intervalIntegral.abs_integral_le_integral_abs hk_le
    _ ≤ ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (∫ s in a..c, |deriv ψ s|) :=
        intervalIntegral.integral_mono_on hk_le
          ((continuous_const.sub hcont_u).abs.intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = ∫ s in a..c, |deriv ψ s| := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]

private lemma riemann_sum_bump_error {ψ : ℝ → ℝ} (hψ : Bump ψ) {h : ℝ} (hh : 0 < h)
    {K : ℕ} (hK : 5 * h / 2 ≤ (K : ℝ)) :
    |∑ k ∈ Finset.Icc 1 K, ψ ((k : ℝ) / h) - psiMass ψ * h| ≤ 16 := by
  have hKb : 5 / 2 ≤ (K : ℝ) / h := (le_div_iff₀ hh).2 (by linarith)
  have hmass : psiMass ψ * h = ∫ u in (0 : ℝ)..(K : ℝ), ψ (u / h) := by
    rw [psiMass_eq_intervalIntegral hψ hKb]
    have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (K : ℝ))
      (c := h) (f := ψ) hh.ne'
    simp only [zero_div, smul_eq_mul] at hcomp
    linarith
  have hcont_u : Continuous (fun u : ℝ => ψ (u / h)) :=
    hψ.smooth.continuous.comp (continuous_id.div_const h)
  rw [hmass, sum_Icc_one_eq_sum_range_succ, intervalIntegral_split_nat _ hcont_u K,
    ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range K,
          (ψ (((k + 1 : ℕ) : ℝ) / h) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h))|
      ≤ ∑ k ∈ Finset.range K,
          |ψ (((k + 1 : ℕ) : ℝ) / h) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K,
          ∫ s in ((k : ℝ) / h)..(((k + 1 : ℕ) : ℝ) / h), |deriv ψ s| :=
        Finset.sum_le_sum fun k _ => unit_cell_error hψ hh k
    _ = ∫ s in (0 : ℝ)..((K : ℝ) / h), |deriv ψ s| :=
        (intervalIntegral_split_nat_div _ (continuous_deriv_psi hψ).abs h K).symm
    _ ≤ 16 := intervalIntegral_abs_deriv_psi_le hψ hKb

/-! ### Part 2: Möbius inversion and coprime bump-sum error -/

open ArithmeticFunction in
private lemma coprime_ite_eq_sum_moebius {m L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    (if m.Coprime L then (1 : ℝ) else 0) =
      ∑ g ∈ L.divisors, if g ∣ m then (moebius g : ℝ) else 0 := by
  have hgpos : Nat.gcd m L ≠ 0 := (Nat.gcd_pos_of_pos_left L hm).ne'
  have hfilt : L.divisors.filter (fun g => g ∣ m) = (Nat.gcd m L).divisors := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, hgpos, hL.ne', and_true, ne_eq, not_false_eq_true]
    exact ⟨fun ⟨hL', hm'⟩ => Nat.dvd_gcd hm' hL',
      fun hg => ⟨dvd_trans hg (Nat.gcd_dvd_right m L), dvd_trans hg (Nat.gcd_dvd_left m L)⟩⟩
  rw [← Finset.sum_filter, hfilt]
  have hmob : ∑ g ∈ (Nat.gcd m L).divisors, (moebius g : ℤ) =
      if Nat.gcd m L = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f (Nat.gcd m L))
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h
    rw [Nat.sum_divisorsAntidiagonal
      (fun d q => (moebius d : ℤ) * ((if q = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))] at h
    have hclean : ∑ d ∈ (Nat.gcd m L).divisors,
        (moebius d : ℤ) * ((if Nat.gcd m L / d = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
        ∑ d ∈ (Nat.gcd m L).divisors, (moebius d : ℤ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdle : d ≤ Nat.gcd m L :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_left L hm) (Nat.dvd_of_mem_divisors hd)
      have hq : Nat.gcd m L / d ≠ 0 := (Nat.div_pos hdle hdpos).ne'
      simp [hq]
    rw [hclean] at h
    exact h
  have hcast : ∑ g ∈ (Nat.gcd m L).divisors, (moebius g : ℝ) =
      ((∑ g ∈ (Nat.gcd m L).divisors, (moebius g : ℤ) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hmob]
  unfold Nat.Coprime
  split_ifs <;> simp

open ArithmeticFunction in
private lemma totient_div_eq_sum_moebius {L : ℕ} (hL : 0 < L) :
    (Nat.totient L : ℝ) / (L : ℝ) = ∑ g ∈ L.divisors, (moebius g : ℝ) / (g : ℝ) := by
  have hmob : ∑ g ∈ L.divisors, (moebius g : ℤ) * ((L / g : ℕ) : ℤ) = (Nat.totient L : ℤ) := by
    let φfn : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩
    have hid : φfn * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) =
        (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
      ext n
      rw [ArithmeticFunction.mul_apply]
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        ArithmeticFunction.id_apply, φfn, ArithmeticFunction.coe_mk]
      rw [Nat.sum_divisorsAntidiagonal
        (fun d q => (Nat.totient d : ℤ) * ((if q = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
      by_cases hn : n = 0
      · simp [hn]
      · have hclean : ∑ d ∈ n.divisors,
            (Nat.totient d : ℤ) * ((if n / d = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
            ∑ d ∈ n.divisors, (Nat.totient d : ℤ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)
          have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
          have hq : n / d ≠ 0 := (Nat.div_pos hdle hdpos).ne'
          simp [hq]
        rw [hclean]
        exact_mod_cast Nat.sum_totient n
    have h3 : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
        (ArithmeticFunction.id : ArithmeticFunction ℤ) = φfn := by
      rw [← hid, mul_comm φfn, ← mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, one_mul]
    have hLval := congr_arg (fun f : ArithmeticFunction ℤ => f L) h3
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.id_apply,
      ArithmeticFunction.natCoe_apply, φfn, ArithmeticFunction.coe_mk] at hLval
    rw [Nat.sum_divisorsAntidiagonal (fun d q => (moebius d : ℤ) * (q : ℤ))] at hLval
    exact hLval
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcast : ∑ g ∈ L.divisors, (moebius g : ℝ) * ((L / g : ℕ) : ℝ) = (Nat.totient L : ℝ) := by
    have h := congr_arg (Int.cast (R := ℝ)) hmob
    push_cast at h
    exact h
  rw [← hcast, Finset.sum_div]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgdvd : g ∣ L := Nat.dvd_of_mem_divisors hg
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hg
  have hmul : (g : ℝ) * ((L / g : ℕ) : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hgdvd
  field_simp
  rw [← hmul]
  ring

private lemma sum_filter_dvd_Icc_eq (N g : ℕ) (hg : 0 < g) (f : ℕ → ℝ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => g ∣ m), f m =
      ∑ k ∈ Finset.Icc 1 (N / g), f (g * k) := by
  refine Finset.sum_bij (fun m _ => m / g) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨h1, hN⟩, hdvd⟩ := hm
    have hmg : g ≤ m := Nat.le_of_dvd (by omega) hdvd
    exact ⟨Nat.div_pos hmg hg, Nat.div_le_div_right hN⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter] at hm₁ hm₂
    have e1 := Nat.mul_div_cancel' hm₁.2
    have e2 := Nat.mul_div_cancel' hm₂.2
    rw [← e1, ← e2, heq]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨g * k, ?_, Nat.mul_div_cancel_left k hg⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right g k⟩
    · exact Nat.mul_pos hg hk.1
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg).1 hk.2
  · intro m hm
    simp only [Finset.mem_filter] at hm
    rw [Nat.mul_div_cancel' hm.2]

private lemma sum_bump_div_eq_ceil {ψ : ℝ → ℝ} (hψ : Bump ψ) {V : ℝ} (hV : 0 < V)
    {g : ℕ} (hg : 0 < g) :
    ∑ k ∈ Finset.Icc 1 (⌊5 * V / 2⌋₊ / g), ψ (((g * k : ℕ) : ℝ) / V) =
      ∑ k ∈ Finset.Icc 1 ⌈5 * (V / g) / 2⌉₊, ψ ((k : ℝ) / (V / g)) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hsub : Finset.Icc 1 (⌊5 * V / 2⌋₊ / g) ⊆ Finset.Icc 1 ⌈5 * (V / g) / 2⌉₊ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 : g * k ≤ ⌊5 * V / 2⌋₊ := by
      have := (Nat.le_div_iff_mul_le hg).1 hk.2
      linarith
    have h2 : ((g * k : ℕ) : ℝ) ≤ 5 * V / 2 :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    push_cast at h2
    have h3 : (k : ℝ) ≤ 5 * (V / g) / 2 := by
      rw [show 5 * (V / g) / 2 = (5 * V / 2) / g by ring, le_div_iff₀ hgpos]
      linarith
    have h4 : (k : ℝ) ≤ (⌈5 * (V / g) / 2⌉₊ : ℝ) := le_trans h3 (Nat.le_ceil _)
    exact_mod_cast h4
  have heq_fn : ∀ k : ℕ, ψ (((g * k : ℕ) : ℝ) / V) = ψ ((k : ℝ) / (V / g)) := fun k => by
    congr 1; push_cast; field_simp
  simp_rw [heq_fn]
  refine Finset.sum_subset hsub fun k hk hnot => ?_
  simp only [Finset.mem_Icc] at hk hnot
  have hgt : ⌊5 * V / 2⌋₊ / g < k := by omega
  have hmul_gt : ⌊5 * V / 2⌋₊ < g * k := by
    by_contra hle
    push Not at hle
    have : k ≤ ⌊5 * V / 2⌋₊ / g := (Nat.le_div_iff_mul_le hg).2 (by linarith)
    omega
  have hreal_gt : 5 * V / 2 < ((g * k : ℕ) : ℝ) := by
    have h1 : (⌊5 * V / 2⌋₊ + 1 : ℕ) ≤ g * k := hmul_gt
    have h2 : 5 * V / 2 < (⌊5 * V / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ((⌊5 * V / 2⌋₊ + 1 : ℕ) : ℝ) ≤ ((g * k : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_one] at h3
    linarith
  have harg : 5 / 2 < (k : ℝ) / (V / g) := by
    rw [lt_div_iff₀ (div_pos hV hgpos)]
    push_cast at hreal_gt
    have : 5 / 2 * (V / g) * g = 5 * V / 2 := by field_simp
    have h4 : 5 / 2 * (V / g) * g < (g : ℝ) * (k : ℝ) := by linarith
    nlinarith
  by_contra hne
  have := (hψ.supp _ hne).2
  linarith

private lemma coprime_bump_sum_error {ψ : ℝ → ℝ} (hψ : Bump ψ) {V : ℝ} (hV : 0 < V)
    {L : ℕ} (hL : 0 < L) :
    |(∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊, ψ (m / V) * (if m.Coprime L then 1 else 0)) -
        psiMass ψ * V * (Nat.totient L : ℝ) / (L : ℝ)| ≤ 16 * tau L := by
  have h1 : ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊, ψ (m / V) * (if m.Coprime L then 1 else 0) =
      ∑ g ∈ L.divisors, (ArithmeticFunction.moebius g : ℝ) *
        ∑ k ∈ Finset.Icc 1 ⌈5 * (V / g) / 2⌉₊, ψ ((k : ℝ) / (V / g)) := by
    calc ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊, ψ (m / V) * (if m.Coprime L then 1 else 0)
        = ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
            ∑ g ∈ L.divisors, if g ∣ m then (ArithmeticFunction.moebius g : ℝ) * ψ (m / V) else 0 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmpos : 0 < m := by simp only [Finset.mem_Icc] at hm; omega
          rw [coprime_ite_eq_sum_moebius hmpos hL, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
      _ = ∑ g ∈ L.divisors,
            ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
              if g ∣ m then (ArithmeticFunction.moebius g : ℝ) * ψ (m / V) else 0 :=
          Finset.sum_comm
      _ = ∑ g ∈ L.divisors, (ArithmeticFunction.moebius g : ℝ) *
            ∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => g ∣ m), ψ (m / V) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
      _ = ∑ g ∈ L.divisors, (ArithmeticFunction.moebius g : ℝ) *
            ∑ k ∈ Finset.Icc 1 ⌈5 * (V / g) / 2⌉₊, ψ ((k : ℝ) / (V / g)) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hgpos := Nat.pos_of_mem_divisors hg
          rw [sum_filter_dvd_Icc_eq _ g hgpos (fun m => ψ (m / V)),
            sum_bump_div_eq_ceil hψ hV hgpos]
  have h2 : psiMass ψ * V * (Nat.totient L : ℝ) / (L : ℝ) =
      ∑ g ∈ L.divisors, (ArithmeticFunction.moebius g : ℝ) * (psiMass ψ * (V / g)) := by
    rw [mul_div_assoc, totient_div_eq_sum_moebius hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ g ∈ L.divisors,
          ((ArithmeticFunction.moebius g : ℝ) *
              (∑ k ∈ Finset.Icc 1 ⌈5 * (V / g) / 2⌉₊, ψ ((k : ℝ) / (V / g))) -
            (ArithmeticFunction.moebius g : ℝ) * (psiMass ψ * (V / g)))|
      ≤ ∑ g ∈ L.divisors,
          |(ArithmeticFunction.moebius g : ℝ) *
              ((∑ k ∈ Finset.Icc 1 ⌈5 * (V / g) / 2⌉₊, ψ ((k : ℝ) / (V / g))) -
                psiMass ψ * (V / g))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => ?_)
        rw [mul_sub]
    _ ≤ ∑ _g ∈ L.divisors, (16 : ℝ) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
        have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgpos
        have hmob : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have herr := riemann_sum_bump_error hψ (div_pos hV hgR) (Nat.le_ceil _)
        rw [abs_mul]
        calc |(ArithmeticFunction.moebius g : ℝ)| *
              |∑ k ∈ Finset.Icc 1 ⌈5 * (V / g) / 2⌉₊, ψ ((k : ℝ) / (V / g)) -
                psiMass ψ * (V / g)|
            ≤ 1 * 16 := mul_le_mul hmob herr (abs_nonneg _) (by norm_num)
          _ = 16 := one_mul _
    _ = 16 * tau L := by
        unfold tau
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Part 3: Elementary arithmetic helpers -/

private lemma le_totient_mul_card_divisors (n : ℕ) : n ≤ Nat.totient n * n.divisors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p e hp he =>
    rw [Nat.totient_prime_pow hp he, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have hpe : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    rw [hpe, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : p ≤ (p - 1) * 2 := by omega
    exact le_trans h1 (Nat.mul_le_mul_left (p - 1) (by omega))
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab, Nat.Coprime.card_divisors_mul hab]
    calc a * b ≤ (Nat.totient a * a.divisors.card) * (Nat.totient b * b.divisors.card) :=
          Nat.mul_le_mul iha ihb
      _ = (Nat.totient a * Nat.totient b) * (a.divisors.card * b.divisors.card) := by ring

private lemma inv_totient_le_tau_div {d : ℕ} (hd : 0 < d) :
    1 / (Nat.totient d : ℝ) ≤ tau d / (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd
  rw [div_le_div_iff₀ hφpos hdpos, one_mul, mul_comm]
  unfold tau
  exact_mod_cast le_totient_mul_card_divisors d

private lemma coprime_lcm_iff (m d₁ d₂ : ℕ) :
    m.Coprime (Nat.lcm d₁ d₂) ↔ m.Coprime d₁ ∧ m.Coprime d₂ := by
  constructor
  · intro h
    exact ⟨h.coprime_dvd_right (Nat.dvd_lcm_left d₁ d₂),
      h.coprime_dvd_right (Nat.dvd_lcm_right d₁ d₂)⟩
  · rintro ⟨h1, h2⟩
    exact (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂)

private lemma tau_lcm_le {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    tau (Nat.lcm d₁ d₂) ≤ tau d₁ * tau d₂ := by
  have hsub : (Nat.lcm d₁ d₂).divisors ⊆ (d₁ * d₂).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos hd₁ hd₂).ne' (Nat.lcm_dvd_mul d₁ d₂)
  have h1 : tau (Nat.lcm d₁ d₂) ≤ tau (d₁ * d₂) := by
    unfold tau
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans h1 (tau_mul_le d₁ d₂)

private lemma card_dyadic_le {Y : ℝ} (hY : 1 / 2 < Y) : ((dyadic Y).card : ℝ) ≤ 3 * Y := by
  unfold dyadic
  have h1 := card_Ico_le_real (A := ⌈Y⌉₊) (B := ⌈2 * Y⌉₊) (U := Y) (by linarith)
    (Nat.le_ceil Y) (Nat.ceil_lt_add_one (by linarith)).le
  linarith

private lemma half_lt_of_dyadic_nonempty {Y : ℝ} (h : (dyadic Y).Nonempty) : 1 / 2 < Y := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨h0, h1, h2⟩ := mem_dyadic_bounds hm
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le h0 h1
    exact_mod_cast this
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  linarith

/-! ### Part 4: Algebraic expansion of `Smain - Mgram` -/

private lemma mainPart_sq (U S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) (q m : ℕ) :
    mainPart U S R α γ₂ γ₃ q m ^ 2 =
      ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
        (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
          (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
            (if m.Coprime (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) then 1 else 0)) := by
  unfold mainPart
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  have h1 : mainInd (n₁ * m) (q * k₁.1 * k₁.2) =
      mainInd n₁ (q * k₁.1 * k₁.2) * (if m.Coprime (q * k₁.1 * k₁.2) then 1 else 0) := by
    unfold mainInd; rw [coprimeInd_mul]; ring
  have h2 : mainInd (n₂ * m) (q * k₂.1 * k₂.2) =
      mainInd n₂ (q * k₂.1 * k₂.2) * (if m.Coprime (q * k₂.1 * k₂.2) then 1 else 0) := by
    unfold mainInd; rw [coprimeInd_mul]; ring
  have h3 : (if m.Coprime (q * k₁.1 * k₁.2) then (1 : ℝ) else 0) *
      (if m.Coprime (q * k₂.1 * k₂.2) then 1 else 0) =
      if m.Coprime (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) then 1 else 0 := by
    simp only [coprime_lcm_iff]
    split_ifs <;> simp_all
  rw [h1, h2]
  calc γ₂ k₁.1 * γ₃ k₁.2 * (γ₂ k₂.1 * γ₃ k₂.2) *
        (α n₁ * (mainInd n₁ (q * k₁.1 * k₁.2) * (if m.Coprime (q * k₁.1 * k₁.2) then 1 else 0)) *
          (α n₂ * (mainInd n₂ (q * k₂.1 * k₂.2) * (if m.Coprime (q * k₂.1 * k₂.2) then 1 else 0))))
      = (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
          (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
            ((if m.Coprime (q * k₁.1 * k₁.2) then 1 else 0) *
              (if m.Coprime (q * k₂.1 * k₂.2) then 1 else 0))) := by ring
    _ = _ := by rw [h3]

private lemma Smain_eq (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) :
    Smain ψ N U V Q S R α γ₂ γ₃ =
      ∑ q ∈ smoothQ N Q, ψ (q / Q) *
        ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
          (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
              (∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                ψ (m / V) *
                  (if m.Coprime (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) then 1 else 0))) := by
  unfold Smain smoothPairs outerWeight
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp_rw [mainPart_sq, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  refine Finset.sum_congr rfl fun m _ => by ring

private lemma Smain_sub_Mgram_eq (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) :
    Smain ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃ =
      ∑ q ∈ smoothQ N Q, ψ (q / Q) *
        ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
          (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
              ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                  ψ (m / V) *
                    (if m.Coprime (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) then 1 else 0)) -
                psiMass ψ * V *
                  (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                  (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ))) := by
  rw [Smain_eq]
  unfold Mgram
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n₂ _ => by ring

/-! ### Part 5: Range consequences and the `SmoothingMainPremise` theorem -/

private lemma divD_pos {c e : ℝ} (hc : 0 < c) (he : 0 < e) : 0 < WP57.divD c e := by
  unfold WP57.divD
  have hx1 : (2 : ℝ) ^ (-e / c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < e / c := div_pos he hc
    rw [neg_div]; linarith)
  exact Real.rpow_pos_of_pos (by linarith) _

private lemma ranges_bounds {σ κ c₀ N x U V Q S R : ℝ}
    (hR : DistRanges σ κ c₀ N x U V Q S R) (hσ : 0 < σ) (hx : 1 < x)
    (hU : 1 / 2 < U) (hS : 1 / 2 < S) (hR' : 1 / 2 < R) :
    U < 3 * x ^ (1 / 2 : ℝ) ∧ Q < 3 * x ^ (1 / 2 : ℝ) ∧ S < 16 * x ∧
      R < 3 * x ^ (1 / 2 : ℝ) ∧ V < 2 * x := by
  have hx0 : 0 < x := by linarith
  have hxpow : x ^ (1 - 8 * σ) < x := by
    calc x ^ (1 - 8 * σ) < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
      _ = x := Real.rpow_one x
  have ha2 : U ^ 2 * S * R ^ 2 < x := lt_trans hR.a2 hxpow
  have hSR2 : (1 / 8 : ℝ) < S * R ^ 2 := by nlinarith
  have hU2 : U ^ 2 < 8 * x := by nlinarith
  have hU_lt : U < 3 * x ^ (1 / 2 : ℝ) := by
    have hsq : U ^ 2 < (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by
      have hx12 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc U ^ 2 < 8 * x := hU2
        _ < 9 * x := by linarith
        _ = (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hx12]; norm_num
    nlinarith [Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)]
  have hQ_lt : Q < 3 * x ^ (1 / 2 : ℝ) := by
    have hxneg : x ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    have : Q < U := lt_of_lt_of_le hR.a1 (mul_le_of_le_one_right (by linarith) hxneg)
    linarith
  have hU2R2 : (1 / 16 : ℝ) < U ^ 2 * R ^ 2 := by
    have h1 : (1 / 4 : ℝ) < U ^ 2 := by nlinarith
    have h2 : (1 / 4 : ℝ) < R ^ 2 := by nlinarith
    nlinarith
  have hS_lt : S < 16 * x := by nlinarith
  have hU2S : (1 / 8 : ℝ) < U ^ 2 * S := by nlinarith
  have hR2 : R ^ 2 < 8 * x := by nlinarith
  have hR_lt : R < 3 * x ^ (1 / 2 : ℝ) := by
    have hsq : R ^ 2 < (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by
      have hx12 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc R ^ 2 < 8 * x := hR2
        _ < 9 * x := by linarith
        _ = (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hx12]; norm_num
    nlinarith [Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)]
  have hV_lt : V < 2 * x := by
    have hxUV : x = U * V := hR.hx
    nlinarith
  exact ⟨hU_lt, hQ_lt, hS_lt, hR_lt, hV_lt⟩

private lemma abs_Smain_sub_Mgram_le {ψ : ℝ → ℝ} (hψ : Bump ψ) {N : ℕ} {U V Q S R M : ℝ}
    {α γ₂ γ₃ : ℕ → ℝ} (hU : 1 / 2 < U) (hV : 1 / 2 < V) (hQ : 1 / 2 < Q)
    (hS : 1 / 2 < S) (hR : 1 / 2 < R) (hM : 0 < M)
    (hα : ∀ n, |α n| ≤ 1) (hγ₂ : ∀ n, |γ₂ n| ≤ 1) (hγ₃ : ∀ n, |γ₃ n| ≤ 1)
    (htau : ∀ q ∈ Icc 1 ⌊5 * Q / 2⌋₊, ∀ k ∈ innerPairs S R, tau (q * k.1 * k.2) ≤ M) :
    |Smain ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| ≤
      116640 * M ^ 4 * U ^ 2 / Q := by
  rw [Smain_sub_Mgram_eq]
  have hQ0 : 0 < Q := by linarith
  have hV0 : 0 < V := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  have hcardU : ((dyadic U).card : ℝ) ≤ 3 * U := card_dyadic_le hU
  have hcardSR : ((innerPairs S R).card : ℝ) ≤ 9 * S * R := by
    unfold innerPairs
    rw [Finset.card_product, Nat.cast_mul]
    calc ((dyadic S).card : ℝ) * ((dyadic R).card : ℝ)
        ≤ (3 * S) * (3 * R) :=
          mul_le_mul (card_dyadic_le hS) (card_dyadic_le hR) (Nat.cast_nonneg _) (by positivity)
      _ = 9 * S * R := by ring
  have hq_bound : ∀ q ∈ Icc 1 ⌊5 * Q / 2⌋₊,
      |ψ (q / Q) *
        ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
          (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
              ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                  ψ (m / V) *
                    (if m.Coprime (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) then 1 else 0)) -
                psiMass ψ * V *
                  (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                  (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| ≤
        46656 * M ^ 4 * U ^ 2 / Q ^ 2 := by
    intro q hq
    by_cases hψq : ψ (q / Q) = 0
    · rw [hψq, zero_mul, abs_zero]
      positivity
    · have hq_lo : Q / 2 ≤ (q : ℝ) := by
        have := (hψ.supp (q / Q) hψq).1
        rw [le_div_iff₀ hQ0] at this
        linarith
      have hq_pos : 0 < q := by simp only [Finset.mem_Icc] at hq; omega
      have hψ_le : |ψ (q / Q)| ≤ 1 := by
        rw [abs_of_nonneg (hψ.nonneg _)]
        exact hψ.le_one _
      have hinner_pt : ∀ k₁ ∈ innerPairs S R, ∀ k₂ ∈ innerPairs S R,
          ∀ n₁ ∈ dyadic U, ∀ n₂ ∈ dyadic U,
          |(γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
              ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                  ψ (m / V) *
                    (if m.Coprime (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) then 1 else 0)) -
                psiMass ψ * V *
                  (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                  (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| ≤
            64 * M ^ 4 / (Q * S * R) ^ 2 := by
        intro k₁ hk₁ k₂ hk₂ n₁ _ n₂ _
        set d₁ := q * k₁.1 * k₁.2
        set d₂ := q * k₂.1 * k₂.2
        have hk₁' := Finset.mem_product.1 hk₁
        have hk₂' := Finset.mem_product.1 hk₂
        have hs₁ := (mem_dyadic_bounds hk₁'.1).2.1
        have hr₁ := (mem_dyadic_bounds hk₁'.2).2.1
        have hs₂ := (mem_dyadic_bounds hk₂'.1).2.1
        have hr₂ := (mem_dyadic_bounds hk₂'.2).2.1
        have hd₁_pos : 0 < d₁ := by
          have hs1p : 0 < k₁.1 := by exact_mod_cast lt_of_lt_of_le hS0 hs₁
          have hr1p : 0 < k₁.2 := by exact_mod_cast lt_of_lt_of_le hR0 hr₁
          exact Nat.mul_pos (Nat.mul_pos hq_pos hs1p) hr1p
        have hd₂_pos : 0 < d₂ := by
          have hs2p : 0 < k₂.1 := by exact_mod_cast lt_of_lt_of_le hS0 hs₂
          have hr2p : 0 < k₂.2 := by exact_mod_cast lt_of_lt_of_le hR0 hr₂
          exact Nat.mul_pos (Nat.mul_pos hq_pos hs2p) hr2p
        have hd₁_lo : Q * S * R / 2 ≤ (d₁ : ℝ) := by
          push_cast [d₁]
          have h1 : Q / 2 * S ≤ (q : ℝ) * k₁.1 := mul_le_mul hq_lo hs₁ hS0.le (by positivity)
          have h2 : Q / 2 * S * R ≤ (q : ℝ) * k₁.1 * k₁.2 :=
            mul_le_mul h1 hr₁ hR0.le (by positivity)
          linarith
        have hd₂_lo : Q * S * R / 2 ≤ (d₂ : ℝ) := by
          push_cast [d₂]
          have h1 : Q / 2 * S ≤ (q : ℝ) * k₂.1 := mul_le_mul hq_lo hs₂ hS0.le (by positivity)
          have h2 : Q / 2 * S * R ≤ (q : ℝ) * k₂.1 * k₂.2 :=
            mul_le_mul h1 hr₂ hR0.le (by positivity)
          linarith
        have hmain : ∀ n d : ℕ, 0 < d → Q * S * R / 2 ≤ (d : ℝ) → tau d ≤ M →
            |mainInd n d| ≤ 2 * M / (Q * S * R) := by
          intro n d hd hdlo htd
          unfold mainInd
          rw [abs_div, abs_of_pos (a := (Nat.totient d : ℝ)) (by exact_mod_cast Nat.totient_pos.2 hd)]
          have hite : |(if n.Coprime d then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
          have h1 : |(if n.Coprime d then (1 : ℝ) else 0)| / (Nat.totient d : ℝ) ≤
              1 / (Nat.totient d : ℝ) :=
            div_le_div_of_nonneg_right hite (by positivity)
          have h2 : 1 / (Nat.totient d : ℝ) ≤ tau d / (d : ℝ) := inv_totient_le_tau_div hd
          have h3 : tau d / (d : ℝ) ≤ M / (Q * S * R / 2) := by
            calc tau d / (d : ℝ) ≤ M / (d : ℝ) := div_le_div_of_nonneg_right htd (by positivity)
              _ ≤ M / (Q * S * R / 2) := div_le_div_of_nonneg_left hM.le (by positivity) hdlo
          have h4 : M / (Q * S * R / 2) = 2 * M / (Q * S * R) := by ring
          linarith
        have hm1 := hmain n₁ d₁ hd₁_pos hd₁_lo (htau q hq k₁ hk₁)
        have hm2 := hmain n₂ d₂ hd₂_pos hd₂_lo (htau q hq k₂ hk₂)
        have hLpos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁_pos hd₂_pos
        have herr : |(∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
              ψ (m / V) * (if m.Coprime (Nat.lcm d₁ d₂) then 1 else 0)) -
            psiMass ψ * V * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| ≤
            16 * M ^ 2 := by
          calc _ ≤ 16 * tau (Nat.lcm d₁ d₂) := coprime_bump_sum_error hψ hV0 hLpos
            _ ≤ 16 * (tau d₁ * tau d₂) :=
                mul_le_mul_of_nonneg_left (tau_lcm_le hd₁_pos hd₂_pos) (by norm_num)
            _ ≤ 16 * (M * M) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (htau q hq k₁ hk₁) (htau q hq k₂ hk₂)
                    (Nat.cast_nonneg _) hM.le) (by norm_num)
            _ = 16 * M ^ 2 := by ring
        have hc1 : |γ₂ k₁.1 * γ₃ k₁.2 * α n₁| ≤ 1 := by
          rw [abs_mul, abs_mul]
          calc |γ₂ k₁.1| * |γ₃ k₁.2| * |α n₁|
              ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hγ₂ _) (hγ₃ _) (abs_nonneg _) (by norm_num))
                (hα _) (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        have hc2 : |γ₂ k₂.1 * γ₃ k₂.2 * α n₂| ≤ 1 := by
          rw [abs_mul, abs_mul]
          calc |γ₂ k₂.1| * |γ₃ k₂.2| * |α n₂|
              ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hγ₂ _) (hγ₃ _) (abs_nonneg _) (by norm_num))
                (hα _) (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        rw [abs_mul ((γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * _), abs_mul (γ₂ k₁.1 * γ₃ k₁.2 * α n₁),
          abs_mul (mainInd n₁ d₁ * _), abs_mul (mainInd n₁ d₁)]
        calc |γ₂ k₁.1 * γ₃ k₁.2 * α n₁| * |γ₂ k₂.1 * γ₃ k₂.2 * α n₂| *
              (|mainInd n₁ d₁| * |mainInd n₂ d₂| *
                |(∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                    ψ (m / V) * (if m.Coprime (Nat.lcm d₁ d₂) then 1 else 0)) -
                  psiMass ψ * V * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)|)
            ≤ 1 * 1 * ((2 * M / (Q * S * R)) * (2 * M / (Q * S * R)) * (16 * M ^ 2)) := by
              refine mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) (by norm_num)) ?_
                (by positivity) (by norm_num)
              exact mul_le_mul (mul_le_mul hm1 hm2 (abs_nonneg _) (by positivity)) herr
                (abs_nonneg _) (by positivity)
          _ = 64 * M ^ 4 / (Q * S * R) ^ 2 := by ring
      rw [abs_mul]
      have hsum_le :
          |∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
            (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
              (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                    ψ (m / V) *
                      (if m.Coprime (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) then 1 else 0)) -
                  psiMass ψ * V *
                    (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                    (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| ≤
          ((innerPairs S R).card : ℝ) * ((innerPairs S R).card : ℝ) *
            ((dyadic U).card : ℝ) * ((dyadic U).card : ℝ) * (64 * M ^ 4 / (Q * S * R) ^ 2) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ k₁ ∈ innerPairs S R, _
            ≤ ∑ _k₁ ∈ innerPairs S R,
                (((innerPairs S R).card : ℝ) *
                  (((dyadic U).card : ℝ) *
                    (((dyadic U).card : ℝ) * (64 * M ^ 4 / (Q * S * R) ^ 2)))) := by
              refine Finset.sum_le_sum fun k₁ hk₁ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              calc ∑ k₂ ∈ innerPairs S R, _
                  ≤ ∑ _k₂ ∈ innerPairs S R,
                      (((dyadic U).card : ℝ) *
                        (((dyadic U).card : ℝ) * (64 * M ^ 4 / (Q * S * R) ^ 2))) := by
                    refine Finset.sum_le_sum fun k₂ hk₂ =>
                      le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                    calc ∑ n₁ ∈ dyadic U, _
                        ≤ ∑ _n₁ ∈ dyadic U,
                            (((dyadic U).card : ℝ) * (64 * M ^ 4 / (Q * S * R) ^ 2)) := by
                          refine Finset.sum_le_sum fun n₁ hn₁ =>
                            le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                          calc ∑ n₂ ∈ dyadic U, _
                              ≤ ∑ _n₂ ∈ dyadic U, (64 * M ^ 4 / (Q * S * R) ^ 2) :=
                                Finset.sum_le_sum fun n₂ hn₂ => hinner_pt k₁ hk₁ k₂ hk₂ n₁ hn₁ n₂ hn₂
                            _ = ((dyadic U).card : ℝ) * (64 * M ^ 4 / (Q * S * R) ^ 2) := by
                                rw [Finset.sum_const, nsmul_eq_mul]
                      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      calc |ψ (q / Q)| * _
          ≤ 1 * (((innerPairs S R).card : ℝ) * ((innerPairs S R).card : ℝ) *
              ((dyadic U).card : ℝ) * ((dyadic U).card : ℝ) * (64 * M ^ 4 / (Q * S * R) ^ 2)) :=
            mul_le_mul hψ_le hsum_le (abs_nonneg _) (by norm_num)
        _ ≤ 1 * ((9 * S * R) * (9 * S * R) * (3 * U) * (3 * U) *
              (64 * M ^ 4 / (Q * S * R) ^ 2)) := by
            rw [one_mul, one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul
              (mul_le_mul (mul_le_mul hcardSR hcardSR (Nat.cast_nonneg _) (by positivity))
                hcardU (Nat.cast_nonneg _) (by positivity))
              hcardU (Nat.cast_nonneg _) (by positivity)
        _ = 46656 * M ^ 4 * U ^ 2 / Q ^ 2 := by field_simp; ring
  have hcardQ : ((Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) ≤ 5 * Q / 2 := by
    rw [Nat.card_Icc]
    have : ⌊5 * Q / 2⌋₊ + 1 - 1 = ⌊5 * Q / 2⌋₊ := by omega
    rw [this]
    exact Nat.floor_le (by linarith)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)) ?_
  calc ∑ q ∈ Icc 1 ⌊5 * Q / 2⌋₊, _
      ≤ ∑ _q ∈ Icc 1 ⌊5 * Q / 2⌋₊, (46656 * M ^ 4 * U ^ 2 / Q ^ 2) :=
        Finset.sum_le_sum hq_bound
    _ = ((Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) * (46656 * M ^ 4 * U ^ 2 / Q ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * Q / 2) * (46656 * M ^ 4 * U ^ 2 / Q ^ 2) :=
        mul_le_mul_of_nonneg_right hcardQ (by positivity)
    _ = 116640 * M ^ 4 * U ^ 2 / Q := by field_simp; ring

/-- **Step (3a), proved:** `SmoothingMainPremise ψ` holds for every bump function `ψ`. -/
theorem smoothingMain_of_bump {ψ : ℝ → ℝ} (hψ : Bump ψ) : SmoothingMainPremise ψ := by
  intro σ κ c₀ A B hP
  obtain ⟨hσ, _, _, _, _, _, _, hB⟩ := hP
  set e : ℝ := 1 / (16 * (B + 2)) with he_def
  have he : 0 < e := by positivity
  set D1 : ℝ := WP57.divD 1 e with hD1_def
  have hD1 : 0 < D1 := divD_pos (by norm_num) he
  set C0 : ℝ := D1 * (1600 : ℝ) ^ e with hC0_def
  have hC0 : 0 < C0 := by positivity
  set Cconst : ℝ := 3149280 * C0 ^ (2 * B + 4) with hCconst_def
  have hCconst : 0 < Cconst := by positivity
  set τ : MonoTerm := ⟨Cconst, 2 * A, 0, 0, 1 / 4, 0, 0⟩ with hτ_def
  have hτ_valid : τ.Valid := by
    refine ⟨hCconst, le_rfl, le_rfl, by norm_num, le_rfl, le_rfl, Or.inl (by norm_num)⟩
  refine ⟨[τ], 0, fun τ' hτ' => by simp only [List.mem_singleton] at hτ'; rwa [hτ'], ?_⟩
  intro N x U V Q S R α β γ₁ γ₂ γ₃ hRng _ hx hSeq
  have hRHS_nonneg : 0 ≤ (x * Real.log x ^ (-A)) ^ 2 * τ.eval (Real.log (Real.log x)) :=
    mul_nonneg (sq_nonneg _) (mul_pos hCconst (Real.exp_pos _)).le
  -- Handle degenerate empty-box cases where LHS = 0.
  by_cases hQne : (dyadic Q).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hQne
    simpa [outerMoment, hQne] using hRHS_nonneg
  by_cases hVne : (dyadic V).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hVne
    simpa [outerMoment, betaMoment, hVne] using hRHS_nonneg
  by_cases hUne : (dyadic U).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne
    simpa [Smain, Mgram, mainPart, hUne] using hRHS_nonneg
  by_cases hSne : (dyadic S).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simpa [Smain, Mgram, mainPart, innerPairs, hSne] using hRHS_nonneg
  by_cases hRne : (dyadic R).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    simpa [Smain, Mgram, mainPart, innerPairs, hRne] using hRHS_nonneg
  -- Non-degenerate case: all five dyadic ranges are nonempty, hence > 1/2.
  have hQ : 1 / 2 < Q := half_lt_of_dyadic_nonempty hQne
  have hV : 1 / 2 < V := half_lt_of_dyadic_nonempty hVne
  have hU : 1 / 2 < U := half_lt_of_dyadic_nonempty hUne
  have hS : 1 / 2 < S := half_lt_of_dyadic_nonempty hSne
  have hR' : 1 / 2 < R := half_lt_of_dyadic_nonempty hRne
  obtain ⟨hU_lt, hQ_lt, hS_lt, hR_lt, hV_lt⟩ := ranges_bounds hRng hσ hx hU hS hR'
  have hx0 : 0 < x := by linarith
  set M : ℝ := C0 * x ^ (2 * e) with hM_def
  have hM : 0 < M := by positivity
  have htau_le : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ 1600 * x ^ 2 → tau n ≤ M := by
    intro n hn hnb
    have h1 := WP57.tau_rpow_le (c := 1) (e := e) (by norm_num) he hn.ne'
    rw [Real.rpow_one] at h1
    have h2 : (n : ℝ) ^ e ≤ (1600 * x ^ 2) ^ e :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hnb he.le
    have h3 : (1600 * x ^ 2) ^ e = (1600 : ℝ) ^ e * x ^ (2 * e) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg x), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx0.le]
      norm_num
    calc tau n ≤ D1 * (n : ℝ) ^ e := h1
      _ ≤ D1 * (1600 * x ^ 2) ^ e := mul_le_mul_of_nonneg_left h2 hD1.le
      _ = M := by rw [h3, hM_def, hC0_def]; ring
  have htau_qsr : ∀ q ∈ Icc 1 ⌊5 * Q / 2⌋₊, ∀ k ∈ innerPairs S R,
      tau (q * k.1 * k.2) ≤ M := by
    intro q hq k hk
    have hq_pos : 0 < q := by simp only [Finset.mem_Icc] at hq; omega
    have hq_le : (q : ℝ) ≤ 5 * Q / 2 := by
      simp only [Finset.mem_Icc] at hq
      exact le_trans (by exact_mod_cast hq.2) (Nat.floor_le (by linarith))
    have hk' := Finset.mem_product.1 hk
    have hs_b := mem_dyadic_bounds hk'.1
    have hr_b := mem_dyadic_bounds hk'.2
    have hs_pos : 0 < k.1 := by exact_mod_cast lt_of_lt_of_le hs_b.1 hs_b.2.1
    have hr_pos : 0 < k.2 := by exact_mod_cast lt_of_lt_of_le hr_b.1 hr_b.2.1
    have hd_pos : 0 < q * k.1 * k.2 := Nat.mul_pos (Nat.mul_pos hq_pos hs_pos) hr_pos
    have hx12 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    have hq_up : (q : ℝ) ≤ 15 / 2 * x ^ (1 / 2 : ℝ) := by linarith
    have hs_up : (k.1 : ℝ) ≤ 32 * x := by linarith
    have hr_up : (k.2 : ℝ) ≤ 6 * x ^ (1 / 2 : ℝ) := by linarith
    have hd_up : ((q * k.1 * k.2 : ℕ) : ℝ) ≤ 1600 * x ^ 2 := by
      push_cast
      calc (q : ℝ) * k.1 * k.2
          ≤ (15 / 2 * x ^ (1 / 2 : ℝ)) * (32 * x) * (6 * x ^ (1 / 2 : ℝ)) :=
            mul_le_mul
              (mul_le_mul hq_up hs_up (Nat.cast_nonneg _) (by positivity))
              hr_up (Nat.cast_nonneg _) (by positivity)
        _ = 1440 * x * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
        _ = 1440 * x ^ 2 := by rw [hx12]; ring
        _ ≤ 1600 * x ^ 2 := by nlinarith [sq_nonneg x]
    exact htau_le _ hd_pos hd_up
  have hSmain_err : |Smain ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| ≤
      116640 * M ^ 4 * U ^ 2 / Q :=
    abs_Smain_sub_Mgram_le hψ hU hV hQ hS hR' hM
      hSeq.α_bound hSeq.γ₂_bound hSeq.γ₃_bound htau_qsr
  have houter : outerMoment Q V B ≤ 9 * Q * V * M ^ (2 * B) := by
    unfold outerMoment betaMoment
    have hbeta : ∑ m ∈ dyadic V, tau m ^ (2 * B) ≤ 3 * V * M ^ (2 * B) := by
      calc ∑ m ∈ dyadic V, tau m ^ (2 * B)
          ≤ ∑ _m ∈ dyadic V, M ^ (2 * B) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmb := mem_dyadic_bounds hm
            have hmpos : 0 < m := by exact_mod_cast lt_of_lt_of_le hmb.1 hmb.2.1
            have hmle : (m : ℝ) ≤ 1600 * x ^ 2 := by
              have : (m : ℝ) < 4 * x := by linarith
              have : x ≤ x ^ 2 := by nlinarith
              linarith
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (htau_le m hmpos hmle) (by linarith)
        _ = ((dyadic V).card : ℝ) * M ^ (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * V) * M ^ (2 * B) :=
            mul_le_mul_of_nonneg_right (card_dyadic_le hV) (by positivity)
    calc ((dyadic Q).card : ℝ) * ∑ m ∈ dyadic V, tau m ^ (2 * B)
        ≤ (3 * Q) * (3 * V * M ^ (2 * B)) :=
          mul_le_mul (card_dyadic_le hQ) hbeta
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = 9 * Q * V * M ^ (2 * B) := by ring
  have houter0 : 0 ≤ outerMoment Q V B := by
    unfold outerMoment betaMoment
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hMpow : M ^ (2 * B) * M ^ 4 = C0 ^ (2 * B + 4) * x ^ (1 / 4 : ℝ) := by
    have h4 : M ^ (4 : ℕ) = M ^ (4 : ℝ) := (Real.rpow_natCast M 4).symm
    rw [h4, ← Real.rpow_add hM, hM_def, Real.mul_rpow hC0.le (by positivity),
      ← Real.rpow_mul hx0.le]
    congr 2
    rw [he_def]
    have hB2 : B + 2 ≠ 0 := by linarith
    field_simp
    ring
  have hxpow : x * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ 2 * x ^ (-(1 / 4) : ℝ) := by
    calc x * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)
        = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + 1 / 2 + 1 / 4) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      _ = x ^ ((2 : ℝ) + -(1 / 4)) := by congr 1; norm_num
      _ = x ^ (2 : ℝ) * x ^ (-(1 / 4) : ℝ) := Real.rpow_add hx0 _ _
      _ = x ^ 2 * x ^ (-(1 / 4) : ℝ) := by rw [Real.rpow_two]
  have hRHS_eq : (x * Real.log x ^ (-A)) ^ 2 *
      ([τ].map (fun τ => τ.eval (Real.log (Real.log x)))).sum =
      Cconst * x ^ 2 * x ^ (-(1 / 4) : ℝ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hτ_def,
      MonoTerm.eval, monomial]
    set t := Real.log (Real.log x)
    have hlogpos : 0 < Real.log x := Real.log_pos hx
    have hexpt : Real.exp t = Real.log x := Real.exp_log hlogpos
    have hlogA : (Real.log x ^ (-A)) ^ 2 = Real.exp (-2 * A * t) := by
      rw [Real.rpow_def_of_pos hlogpos, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hxneg : x ^ (-(1 / 4) : ℝ) = Real.exp (-(1 / 4) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx0]
      ring_nf
    rw [mul_pow, hlogA, hxneg]
    calc x ^ 2 * Real.exp (-2 * A * t) *
          (Cconst * Real.exp (2 * A * t + 0 * t ^ 3 + 0 * Real.exp t / t -
            1 / 4 * Real.exp t - 0 * Real.exp t / t ^ 3 - 0 * t ^ 2))
        = Cconst * x ^ 2 *
            (Real.exp (-2 * A * t) * Real.exp (2 * A * t - 1 / 4 * Real.log x)) := by
          rw [hexpt]; ring_nf
      _ = Cconst * x ^ 2 * Real.exp (-(1 / 4) * Real.log x) := by
          rw [← Real.exp_add]
          congr 2
          ring
  rw [hRHS_eq]
  have hQne0 : Q ≠ 0 := by linarith
  calc outerMoment Q V B * |Smain ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃|
      ≤ (9 * Q * V * M ^ (2 * B)) * (116640 * M ^ 4 * U ^ 2 / Q) :=
        mul_le_mul houter hSmain_err (abs_nonneg _) (by positivity)
    _ = 1049760 * (U * V) * U * (M ^ (2 * B) * M ^ 4) := by field_simp; ring
    _ = 1049760 * x * U * (C0 ^ (2 * B + 4) * x ^ (1 / 4 : ℝ)) := by rw [← hRng.hx, hMpow]
    _ ≤ 1049760 * x * (3 * x ^ (1 / 2 : ℝ)) * (C0 ^ (2 * B + 4) * x ^ (1 / 4 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hU_lt.le (by positivity)
    _ = Cconst * (x * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by rw [hCconst_def]; ring
    _ = Cconst * x ^ 2 * x ^ (-(1 / 4) : ℝ) := by rw [hxpow]; ring

end GoldbachBelowTwo.Distribution.R2
