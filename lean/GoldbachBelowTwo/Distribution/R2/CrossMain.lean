import GoldbachBelowTwo.Distribution.R2.MainTerms
import GoldbachBelowTwo.Distribution.R2.Bookkeeping
import GoldbachBelowTwo.Distribution.WP57.DivisorBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R2, step 3b: `CrossMainPremise ψ` (`Scross - Mgram`)

Discharges `CrossMainPremise ψ` for every smooth majorant `ψ` satisfying
`GoldbachBelowTwo.Spectral.Bump ψ`.

## Proof outline
1. **Shifted Riemann sum error for `Bump ψ`:** on every unit cell `[k, k+1]` and any offset
   `θ ∈ [0, 1]`, `|ψ((k+θ)/h) - ∫_k^{k+1} ψ(u/h) du| ≤ ∫_{k/h}^{(k+1)/h} |ψ'(s)| ds`.
   Summing over `k < ⌈5h/2⌉₊` gives `|∑_{m ≡ r (D)} ψ(m/V) - (∫ψ) V/D| ≤ 16` for any `1 ≤ r ≤ D`.
2. **Coprime-filtered Möbius inversion, CRT, and equal-product adjustment:**
   for `d₁, d₂, n₁ > 0` with `N.Coprime d₁`:
   - Replacing `congIndNe N (n₁ * m) d₁` by `congInd N (n₁ * m) d₁` changes at most one `m`
     (the unique solution of `n₁ * m = N`), costing at most `|mainInd n₂ d₂| ≤ |mainInd n₂ d₂| τ(d₂)`.
   - If `¬ n₁.Coprime d₁`, then `n₁ m ≡ N [MOD d₁]` has no solutions (`coprime_of_congr`),
     matching `mainInd n₁ d₁ = 0`.
   - If `n₁.Coprime d₁`, `congr_iff_class` gives `c < d₁` with `c.Coprime d₁` and
     `n₁ m ≡ N [MOD d₁] ↔ m ≡ c [MOD d₁]`. On this class `m.Coprime d₁` is automatic, so
     `1_{(m, d₂) = 1} = ∑_{g ∣ d₂, (g, d₁) = 1} μ(g) 1_{g ∣ m}`.
   - By `Nat.chineseRemainder`, each `g` combines into a single class mod `d₁ * g`.
   - The main term sums to `(∫ψ) (V / d₁) ∑_{g ∣ d₂, (g, d₁) = 1} μ(g)/g
     = (∫ψ) V φ(lcm d₁ d₂) / (lcm d₁ d₂ · φ(d₁))`, matching `Mgram` identically.
   - The total error per `(q, k₁, k₂, n₁, n₂)` tuple is at most `|mainInd n₂ d₂| · 17 τ(d₂)`.
3. **Range saving & `ErrorMajorant`:** summing over `q ∈ smoothQ N Q`, `k₁, k₂`, `n₁, n₂` and
   multiplying by `outerMoment Q V B` yields `C · (U V) · (U Q S R) · M^{2B + 2}`.
   The exact identity `U Q S R = (Q / U) · (U² S R²) / R` with `DistRanges.a1`, `DistRanges.a2`,
   and `R > 1/2` gives `U Q S R < 2 x^{1 - 9σ}`. Choosing `e = σ / (2(B + 2))` in
   `WP57.tau_rpow_le` bounds `M^{2B + 2} ≤ C₀^{2B + 2} x^{2σ}`, producing a single valid
   `MonoTerm` with `a₁ = 7σ > 0`.
-/

open Finset Real MeasureTheory
open scoped ContDiff

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.SpectralSplit
  GoldbachBelowTwo.Spectral

/-! ### Part 1: Shifted Euler–Maclaurin / Riemann-sum error for a `Bump ψ` -/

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

private lemma unit_cell_error_shifted {ψ : ℝ → ℝ} (hψ : Bump ψ) {h θ : ℝ} (hh : 0 < h)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (k : ℕ) :
    |ψ (((k : ℝ) + θ) / h) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h)| ≤
      ∫ s in ((k : ℝ) / h)..(((k + 1 : ℕ) : ℝ) / h), |deriv ψ s| := by
  set a : ℝ := (k : ℝ) / h
  set c : ℝ := ((k + 1 : ℕ) : ℝ) / h
  set p : ℝ := ((k : ℝ) + θ) / h
  have hcont_ψ : Continuous ψ := hψ.smooth.continuous
  have hcont_d : Continuous (deriv ψ) := continuous_deriv_psi hψ
  have hcont_u : Continuous (fun u : ℝ => ψ (u / h)) := hcont_ψ.comp (continuous_id.div_const h)
  have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  have hconst : ψ p = ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ p := by
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]
  have hdiff : ψ p - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h) =
      ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (ψ p - ψ (u / h)) := by
    conv_lhs => rw [hconst]
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont_u.intervalIntegrable _ _)]
  rw [hdiff]
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hap : a ≤ p := div_le_div_of_nonneg_right (by linarith) hh.le
  have hpc : p ≤ c := div_le_div_of_nonneg_right (by push_cast; linarith) hh.le
  have hpt : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      |ψ p - ψ (u / h)| ≤ ∫ s in a..c, |deriv ψ s| := by
    intro u hu
    have hau : a ≤ u / h := div_le_div_of_nonneg_right hu.1 hh.le
    have huc : u / h ≤ c := div_le_div_of_nonneg_right hu.2 hh.le
    have hftc : ∫ s in (u / h)..p, deriv ψ s = ψ p - ψ (u / h) :=
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hψ.smooth.differentiable (by simp) x)
        (hcont_d.intervalIntegrable _ _)
    rw [← hftc]
    rcases le_total (u / h) p with hle | hle
    · have h1 : |∫ s in (u / h)..p, deriv ψ s| ≤ ∫ s in (u / h)..p, |deriv ψ s| :=
        intervalIntegral.abs_integral_le_integral_abs hle
      have h2 : 0 ≤ ∫ s in a..(u / h), |deriv ψ s| :=
        intervalIntegral.integral_nonneg hau fun _ _ => abs_nonneg _
      have h3 : 0 ≤ ∫ s in p..c, |deriv ψ s| :=
        intervalIntegral.integral_nonneg hpc fun _ _ => abs_nonneg _
      have h4 : ∫ s in a..c, |deriv ψ s| =
          (∫ s in a..(u / h), |deriv ψ s|) + (∫ s in (u / h)..p, |deriv ψ s|) +
            (∫ s in p..c, |deriv ψ s|) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont_d.abs.intervalIntegrable _ _) (hcont_d.abs.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont_d.abs.intervalIntegrable _ _) (hcont_d.abs.intervalIntegrable _ _)]
      linarith
    · rw [intervalIntegral.integral_symm, abs_neg]
      have h1 : |∫ s in p..(u / h), deriv ψ s| ≤ ∫ s in p..(u / h), |deriv ψ s| :=
        intervalIntegral.abs_integral_le_integral_abs hle
      have h2 : 0 ≤ ∫ s in a..p, |deriv ψ s| :=
        intervalIntegral.integral_nonneg hap fun _ _ => abs_nonneg _
      have h3 : 0 ≤ ∫ s in (u / h)..c, |deriv ψ s| :=
        intervalIntegral.integral_nonneg huc fun _ _ => abs_nonneg _
      have h4 : ∫ s in a..c, |deriv ψ s| =
          (∫ s in a..p, |deriv ψ s|) + (∫ s in p..(u / h), |deriv ψ s|) +
            (∫ s in (u / h)..c, |deriv ψ s|) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont_d.abs.intervalIntegrable _ _) (hcont_d.abs.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont_d.abs.intervalIntegrable _ _) (hcont_d.abs.intervalIntegrable _ _)]
      linarith
  calc |∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (ψ p - ψ (u / h))|
      ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), |ψ p - ψ (u / h)| :=
        intervalIntegral.abs_integral_le_integral_abs hk_le
    _ ≤ ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (∫ s in a..c, |deriv ψ s|) :=
        intervalIntegral.integral_mono_on hk_le
          ((continuous_const.sub hcont_u).abs.intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = ∫ s in a..c, |deriv ψ s| := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul, one_mul]

private lemma shifted_riemann_sum_bump_error {ψ : ℝ → ℝ} (hψ : Bump ψ) {h θ : ℝ} (hh : 0 < h)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {K : ℕ} (hK : 5 * h / 2 ≤ (K : ℝ)) :
    |∑ k ∈ Finset.range K, ψ (((k : ℝ) + θ) / h) - psiMass ψ * h| ≤ 16 := by
  have hKb : 5 / 2 ≤ (K : ℝ) / h := (le_div_iff₀ hh).2 (by linarith)
  have hmass : psiMass ψ * h = ∫ u in (0 : ℝ)..(K : ℝ), ψ (u / h) := by
    rw [psiMass_eq_intervalIntegral hψ hKb]
    have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (K : ℝ))
      (c := h) (f := ψ) hh.ne'
    simp only [zero_div, smul_eq_mul] at hcomp
    linarith
  have hcont_u : Continuous (fun u : ℝ => ψ (u / h)) :=
    hψ.smooth.continuous.comp (continuous_id.div_const h)
  rw [hmass, intervalIntegral_split_nat _ hcont_u K, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range K,
          (ψ (((k : ℝ) + θ) / h) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h))|
      ≤ ∑ k ∈ Finset.range K,
          |ψ (((k : ℝ) + θ) / h) - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ψ (u / h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K,
          ∫ s in ((k : ℝ) / h)..(((k + 1 : ℕ) : ℝ) / h), |deriv ψ s| :=
        Finset.sum_le_sum fun k _ => unit_cell_error_shifted hψ hh hθ0 hθ1 k
    _ = ∫ s in (0 : ℝ)..((K : ℝ) / h), |deriv ψ s| :=
        (intervalIntegral_split_nat_div _ (continuous_deriv_psi hψ).abs h K).symm
    _ ≤ 16 := intervalIntegral_abs_deriv_psi_le hψ hKb

private lemma ap_recon {D r m : ℕ} (hrD : r ≤ D) (hm1 : 1 ≤ m) (hmod : m ≡ r [MOD D]) :
    r ≤ m ∧ D ∣ (m - r) := by
  unfold Nat.ModEq at hmod
  rcases eq_or_lt_of_le hrD with hEq | hrlt
  · subst hEq
    rw [Nat.mod_self] at hmod
    have hDm : r ∣ m := Nat.dvd_of_mod_eq_zero hmod
    have hle : r ≤ m := Nat.le_of_dvd (by omega) hDm
    exact ⟨hle, Nat.dvd_sub hDm (dvd_refl r)⟩
  · rw [Nat.mod_eq_of_lt hrlt] at hmod
    have hdiv := Nat.div_add_mod m D
    rw [hmod] at hdiv
    exact ⟨by omega, ⟨m / D, by omega⟩⟩

private lemma ap_bump_sum_error {ψ : ℝ → ℝ} (hψ : Bump ψ) {V : ℝ} (hV : 0 < V)
    {D r : ℕ} (hD : 0 < D) (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    |(∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ r [MOD D]), ψ (m / V)) -
        psiMass ψ * (V / (D : ℝ))| ≤ 16 := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set h : ℝ := V / (D : ℝ)
  have hh : 0 < h := div_pos hV hDR
  set θ : ℝ := (r : ℝ) / (D : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hDR).2 (by exact_mod_cast hrD)
  set K : ℕ := ⌈5 * h / 2⌉₊
  have hrecon_all : ∀ m, 1 ≤ m → m ≡ r [MOD D] → r + (m - r) / D * D = m := by
    intro m hm1 hmod
    have hrm := ap_recon hrD hm1 hmod
    have := Nat.div_mul_cancel hrm.2
    omega
  have hstep_sum :
      ∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ r [MOD D]), ψ (m / V) =
        ∑ k ∈ (Finset.range K).filter (fun k => r + k * D ≤ ⌊5 * V / 2⌋₊),
          ψ (((k : ℝ) + θ) / h) := by
    refine Finset.sum_bij (fun m _ => (m - r) / D) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
      obtain ⟨⟨hm1, hmV⟩, hmod⟩ := hm
      have hrecon := hrecon_all m hm1 hmod
      refine ⟨?_, by omega⟩
      have hreal : ((m - r) / D : ℕ) * (D : ℝ) < 5 * V / 2 := by
        have h1 : (m : ℝ) ≤ 5 * V / 2 :=
          le_trans (by exact_mod_cast hmV) (Nat.floor_le (by linarith))
        have h2 : (r : ℝ) + (((m - r) / D : ℕ) : ℝ) * (D : ℝ) = (m : ℝ) := by
          exact_mod_cast hrecon
        have hrpos : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      have hlt : (((m - r) / D : ℕ) : ℝ) < 5 * h / 2 := by
        have : 5 * h / 2 = (5 * V / 2) / (D : ℝ) := by simp only [h]; ring
        rw [this, lt_div_iff₀ hDR]
        exact hreal
      have hltK : (((m - r) / D : ℕ) : ℝ) < (K : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
      exact_mod_cast hltK
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      rw [← hrecon_all m₁ hm₁.1.1 hm₁.2, ← hrecon_all m₂ hm₂.1.1 hm₂.2, heq]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨r + k * D, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, hk.2⟩, ?_⟩
        unfold Nat.ModEq
        rw [Nat.add_mul_mod_self_right]
      · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hD]
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hrecon := hrecon_all m hm.1.1 hm.2
      congr 1
      have hm_eq : (m : ℝ) = (r : ℝ) + (((m - r) / D : ℕ) : ℝ) * (D : ℝ) := by
        exact_mod_cast hrecon.symm
      rw [hm_eq]
      simp only [h, θ]
      field_simp
      ring
  have hfull :
      ∑ k ∈ (Finset.range K).filter (fun k => r + k * D ≤ ⌊5 * V / 2⌋₊),
          ψ (((k : ℝ) + θ) / h) =
        ∑ k ∈ Finset.range K, ψ (((k : ℝ) + θ) / h) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
    simp only [Finset.mem_filter, hk, true_and] at hnot
    have hgt : ⌊5 * V / 2⌋₊ < r + k * D := by omega
    have hreal_gt : 5 * V / 2 < ((r + k * D : ℕ) : ℝ) := by
      have h1 : (⌊5 * V / 2⌋₊ + 1 : ℕ) ≤ r + k * D := hgt
      have h2 : 5 * V / 2 < (⌊5 * V / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊5 * V / 2⌋₊ + 1 : ℕ) : ℝ) ≤ ((r + k * D : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_one] at h3
      linarith
    have harg : 5 / 2 < ((k : ℝ) + θ) / h := by
      have heq : ((k : ℝ) + θ) / h = ((r + k * D : ℕ) : ℝ) / V := by
        push_cast; simp only [h, θ]; field_simp; ring
      rw [heq, lt_div_iff₀ hV]
      linarith
    by_contra hne
    have := (hψ.supp _ hne).2
    linarith
  rw [hstep_sum, hfull]
  exact shifted_riemann_sum_bump_error hψ hh hθ0 hθ1 (Nat.le_ceil _)

/-! ### Part 2: Coprime-filtered Möbius inversion, CRT, and single-tuple cross-term error -/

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
private lemma coprime_ite_eq_sum_moebius_coprime {m d₁ d₂ : ℕ}
    (hm : 0 < m) (hd₂ : 0 < d₂) (hm1 : m.Coprime d₁) :
    (if m.Coprime d₂ then (1 : ℝ) else 0) =
      ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
        if g ∣ m then (moebius g : ℝ) else 0 := by
  rw [coprime_ite_eq_sum_moebius hm hd₂]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot => ?_
  simp only [Finset.mem_filter, hg, true_and] at hnot
  have hndvd : ¬ g ∣ m := fun hdvd => hnot (hm1.coprime_dvd_left hdvd)
  exact ite_eq_right hndvd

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

open ArithmeticFunction in
private lemma sum_moebius_coprime_div {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁), (moebius g : ℝ) / (g : ℝ) =
      ((Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
        ((d₁ : ℝ) / (Nat.totient d₁ : ℝ)) := by
  set S : Finset ℕ := d₂.primeFactors \ d₁.primeFactors
  set w : ℕ := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1
  have hw_pos : 0 < w := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  have hw_dvd : w ∣ d₂ := by
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ d₂) → (∏ p ∈ T, p) ∣ d₂ := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons p T hpT ih =>
        intro hT
        rw [Finset.prod_cons]
        have hp := hT p (Finset.mem_cons_self p T)
        have hT' : ∀ q ∈ T, q.Prime ∧ q ∣ d₂ := fun q hq => hT q (Finset.mem_cons_of_mem hq)
        have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp.1 (hT' q hq).1).2 (fun h => hpT (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hT')
    exact hgen S fun p hp =>
      ⟨hS_prime p hp, Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1⟩
  have hw_cop : w.Coprime d₁ := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp_prime := hS_prime p hp
    have hp_ndvd : ¬ p ∣ d₁ := by
      intro hdvd
      exact (Finset.mem_sdiff.1 hp).2 (Nat.mem_primeFactors.2 ⟨hp_prime, hdvd, hd₁.ne'⟩)
    exact (Nat.Prime.coprime_iff_not_dvd hp_prime).2 hp_ndvd
  have hsub : w.divisors ⊆ d₂.divisors.filter (fun g => g.Coprime d₁) := by
    intro g hg
    have hgdvd : g ∣ w := Nat.dvd_of_mem_divisors hg
    simp only [Finset.mem_filter, Nat.mem_divisors, hd₂.ne', ne_eq, not_false_eq_true, and_true]
    exact ⟨dvd_trans hgdvd hw_dvd, hw_cop.coprime_dvd_left hgdvd⟩
  have hsum_eq :
      ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁), (moebius g : ℝ) / (g : ℝ) =
        ∑ g ∈ w.divisors, (moebius g : ℝ) / (g : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun g hg hnot => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at hg hnot
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0] at hg; exact hd₂.ne' (zero_dvd_iff.1 hg.1.1)
    have hnsq : ¬ Squarefree g := by
      intro hsq
      have hgp : g.primeFactors ⊆ S := by
        intro p hp
        have hp' := Nat.mem_primeFactors.1 hp
        refine Finset.mem_sdiff.2 ⟨Nat.mem_primeFactors.2 ⟨hp'.1, dvd_trans hp'.2.1 hg.1.1, hd₂.ne'⟩, ?_⟩
        intro hpd1
        have h1 : p ∣ d₁ := Nat.dvd_of_mem_primeFactors hpd1
        have h2 : p ∣ Nat.gcd g d₁ := Nat.dvd_gcd hp'.2.1 h1
        rw [hg.2] at h2
        exact hp'.1.ne_one (Nat.dvd_one.1 h2)
      have hge : ∏ p ∈ g.primeFactors, p = g := Nat.prod_primeFactors_of_squarefree hsq
      have hgdvd_w : g ∣ w := by
        rw [← hge]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hgp
      exact hnot ⟨hgdvd_w, hw_pos.ne'⟩
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp
  rw [hsum_eq, ← totient_div_eq_sum_moebius hw_pos]
  -- Now compare `φ(w)/w` with `(φ(lcm d₁ d₂)/lcm d₁ d₂) * (d₁/φ(d₁))` via Euler products in `ℚ`.
  set L := Nat.lcm d₁ d₂
  have hL_pos : 0 < L := Nat.lcm_pos hd₁ hd₂
  have hpf_w : w.primeFactors = S := by
    have hdvd_prod : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → ∀ p : ℕ, p.Prime → p ∣ (∏ q ∈ T, q) →
        p ∈ T := by
      intro T
      induction T using Finset.cons_induction with
      | empty =>
        intro _ p hp hdvd
        rw [Finset.prod_empty] at hdvd
        exact absurd (Nat.dvd_one.1 hdvd) hp.ne_one
      | cons q T hqT ih =>
        intro hT p hp hdvd
        rw [Finset.prod_cons] at hdvd
        rcases hp.dvd_mul.1 hdvd with h1 | h2
        · have heq := (Nat.prime_dvd_prime_iff_eq hp (hT q (Finset.mem_cons_self q T))).1 h1
          exact heq ▸ Finset.mem_cons_self q T
        · exact Finset.mem_cons_of_mem (ih (fun r hr => hT r (Finset.mem_cons_of_mem hr)) p hp h2)
    ext p
    simp only [Nat.mem_primeFactors, hw_pos.ne', ne_eq, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, hdvd⟩ => hdvd_prod S hS_prime p hp hdvd,
      fun hpS => ⟨hS_prime p hpS, Finset.dvd_prod_of_mem _ hpS⟩⟩
  have hpf_L : L.primeFactors = d₁.primeFactors ∪ S := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, Finset.mem_sdiff, hL_pos.ne', hd₁.ne',
      hd₂.ne', ne_eq, not_false_eq_true, and_true, S]
    constructor
    · rintro ⟨hp, hdvd⟩
      by_cases h1 : p ∣ d₁
      · exact Or.inl ⟨hp, h1⟩
      · have hmul : p ∣ d₁ * d₂ := dvd_trans hdvd (Nat.lcm_dvd_mul d₁ d₂)
        have h2 : p ∣ d₂ := (hp.dvd_mul.1 hmul).resolve_left h1
        exact Or.inr ⟨⟨hp, h2⟩, fun h => h1 h.2⟩
    · rintro (⟨hp, h1⟩ | ⟨⟨hp, h2⟩, _⟩)
      · exact ⟨hp, dvd_trans h1 (Nat.dvd_lcm_left d₁ d₂)⟩
      · exact ⟨hp, dvd_trans h2 (Nat.dvd_lcm_right d₁ d₂)⟩
  have hQ_ratio : ∀ n : ℕ, 0 < n →
      (Nat.totient n : ℚ) / (n : ℚ) = ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
    intro n hn
    have hnp : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Nat.totient_eq_mul_prod_factors, mul_div_cancel_left₀ _ hnp]
  have hdisj : Disjoint d₁.primeFactors S := disjoint_sdiff_self_right
  have hQ_eq : (Nat.totient L : ℚ) / (L : ℚ) =
      ((Nat.totient d₁ : ℚ) / (d₁ : ℚ)) * ((Nat.totient w : ℚ) / (w : ℚ)) := by
    rw [hQ_ratio L hL_pos, hQ_ratio d₁ hd₁, hQ_ratio w hw_pos, hpf_L, hpf_w,
      Finset.prod_union hdisj]
  have hR_eq : (Nat.totient L : ℝ) / (L : ℝ) =
      ((Nat.totient d₁ : ℝ) / (d₁ : ℝ)) * ((Nat.totient w : ℝ) / (w : ℝ)) := by
    have h := congr_arg (Rat.cast (K := ℝ)) hQ_eq
    push_cast at h
    exact h
  have hd1R : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
  have hφ1R : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd₁
  rw [hR_eq]
  field_simp

private lemma crt_class_Icc {d₁ g c : ℕ} (hd₁ : 0 < d₁) (hg : 0 < g) (hcop : g.Coprime d₁) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ d₁ * g ∧
      ∀ m : ℕ, (m ≡ c [MOD d₁] ∧ g ∣ m) ↔ m ≡ r [MOD d₁ * g] := by
  have hD : 0 < d₁ * g := Nat.mul_pos hd₁ hg
  set z : ℕ := (Nat.chineseRemainder hcop.symm c 0).val
  have hz1 : z ≡ c [MOD d₁] := (Nat.chineseRemainder hcop.symm c 0).property.1
  have hz2 : z ≡ 0 [MOD g] := (Nat.chineseRemainder hcop.symm c 0).property.2
  set r0 : ℕ := z % (d₁ * g)
  set r : ℕ := if r0 = 0 then d₁ * g else r0
  have hr0_lt : r0 < d₁ * g := Nat.mod_lt z hD
  have hr1 : 1 ≤ r := by
    simp only [r]
    split_ifs with h
    · exact hD
    · omega
  have hrD : r ≤ d₁ * g := by
    simp only [r]
    split_ifs <;> omega
  have hrz : r ≡ z [MOD d₁ * g] := by
    simp only [r, r0]
    split_ifs with h
    · unfold Nat.ModEq; rw [Nat.mod_self, h]
    · exact Nat.mod_modEq z (d₁ * g)
  refine ⟨r, hr1, hrD, fun m => ?_⟩
  constructor
  · rintro ⟨hm1, hm2⟩
    have hm2' : m ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.2 hm2
    have hmz : m ≡ z [MOD d₁ * g] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).1 ⟨hm1.trans hz1.symm, hm2'.trans hz2.symm⟩
    exact hmz.trans hrz.symm
  · intro hmr
    have hmz : m ≡ z [MOD d₁ * g] := hmr.trans hrz
    have ⟨hm1, hm2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).2 hmz
    exact ⟨hm1.trans hz1, Nat.modEq_zero_iff_dvd.1 (hm2.trans hz2)⟩

private lemma cross_m_sum_error {ψ : ℝ → ℝ} (hψ : Bump ψ) {V : ℝ} (hV : 0 < V)
    {N d₁ d₂ n₁ n₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hNd₁ : N.Coprime d₁) :
    |(∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
        ψ (m / V) * (congInd N (n₁ * m) d₁ * mainInd (n₂ * m) d₂)) -
      mainInd n₁ d₁ * mainInd n₂ d₂ *
        (psiMass ψ * V * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| ≤
      |mainInd n₂ d₂| * (16 * tau d₂) := by
  by_cases hn₁ : n₁.Coprime d₁
  · obtain ⟨c, _, hc_iff⟩ := congr_iff_class hd₁ hn₁
    have hc_cop : c.Coprime d₁ := by
      have hnc : n₁ * c ≡ N [MOD d₁] := (hc_iff c).2 rfl
      exact Nat.Coprime.coprime_mul_left (coprime_of_congr hNd₁ hnc)
    have hmain1 : mainInd n₁ d₁ = 1 / (Nat.totient d₁ : ℝ) := by
      unfold mainInd; rw [ite_eq_left hn₁]
    have hLHS :
        ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
          ψ (m / V) * (congInd N (n₁ * m) d₁ * mainInd (n₂ * m) d₂) =
        mainInd n₂ d₂ *
          ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
            (ArithmeticFunction.moebius g : ℝ) *
              ∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ c [MOD d₁] ∧ g ∣ m),
                ψ (m / V) := by
      have hfactor : ∀ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
          ψ (m / V) * (congInd N (n₁ * m) d₁ * mainInd (n₂ * m) d₂) =
          mainInd n₂ d₂ *
            (if m ≡ c [MOD d₁] then
              ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
                if g ∣ m then (ArithmeticFunction.moebius g : ℝ) * ψ (m / V) else 0
            else 0) := by
        intro m hm
        have hmpos : 0 < m := by simp only [Finset.mem_Icc] at hm; omega
        have hm2 : mainInd (n₂ * m) d₂ = mainInd n₂ d₂ * (if m.Coprime d₂ then 1 else 0) := by
          unfold mainInd; rw [coprimeInd_mul]; ring
        rw [hm2]
        unfold congInd
        by_cases hmc : m ≡ c [MOD d₁]
        · have hnm : n₁ * m ≡ N [MOD d₁] := (hc_iff m).2 hmc
          have hm1 : m.Coprime d₁ := by
            unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hmc]; exact hc_cop
          rw [ite_eq_left hnm, ite_eq_left hmc, coprime_ite_eq_sum_moebius_coprime hmpos hd₂ hm1]
          have hmul : ψ (m / V) * (1 * (mainInd n₂ d₂ *
              ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
                if g ∣ m then (ArithmeticFunction.moebius g : ℝ) else 0)) =
              mainInd n₂ d₂ *
                (∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
                  (if g ∣ m then (ArithmeticFunction.moebius g : ℝ) else 0) * ψ (m / V)) := by
            rw [← Finset.sum_mul]; ring
          rw [hmul]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
        · have hnm : ¬ (n₁ * m ≡ N [MOD d₁]) := mt (hc_iff m).1 hmc
          rw [ite_eq_right hnm, ite_eq_right hmc]
          ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      congr 1
      have hinner :
          ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
            (if m ≡ c [MOD d₁] then
              ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
                if g ∣ m then (ArithmeticFunction.moebius g : ℝ) * ψ (m / V) else 0
            else 0) =
          ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
            ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
              if m ≡ c [MOD d₁] ∧ g ∣ m then (ArithmeticFunction.moebius g : ℝ) * ψ (m / V) else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmc : m ≡ c [MOD d₁]
        · simp [hmc]
        · simp [hmc]
      rw [hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hRHS :
        mainInd n₁ d₁ * mainInd n₂ d₂ *
          (psiMass ψ * V * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
        mainInd n₂ d₂ *
          ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
            (ArithmeticFunction.moebius g : ℝ) * (psiMass ψ * (V / ((d₁ * g : ℕ) : ℝ))) := by
      have hd1R : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
      have hφ1R : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd₁
      have hsum_mob := sum_moebius_coprime_div hd₁ hd₂
      have hrew :
          ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
            (ArithmeticFunction.moebius g : ℝ) * (psiMass ψ * (V / ((d₁ * g : ℕ) : ℝ))) =
          (psiMass ψ * V / (d₁ : ℝ)) *
            ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
              (ArithmeticFunction.moebius g : ℝ) / (g : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        push_cast; ring
      rw [hrew, hsum_mob, hmain1]
      field_simp
    rw [hLHS, hRHS, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Finset.sum_sub_distrib]
    calc |∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
            ((ArithmeticFunction.moebius g : ℝ) *
                (∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ c [MOD d₁] ∧ g ∣ m),
                  ψ (m / V)) -
              (ArithmeticFunction.moebius g : ℝ) * (psiMass ψ * (V / ((d₁ * g : ℕ) : ℝ))))|
        ≤ ∑ g ∈ d₂.divisors.filter (fun g => g.Coprime d₁),
            |(ArithmeticFunction.moebius g : ℝ) *
              ((∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ c [MOD d₁] ∧ g ∣ m),
                  ψ (m / V)) -
                psiMass ψ * (V / ((d₁ * g : ℕ) : ℝ)))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ => ?_)
          rw [mul_sub]
      _ ≤ ∑ _g ∈ d₂.divisors.filter (fun g => g.Coprime d₁), (16 : ℝ) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg_mem := Finset.mem_filter.1 hg
          have hgpos : 0 < g := Nat.pos_of_mem_divisors hg_mem.1
          obtain ⟨r, hr1, hrD, hr_iff⟩ := crt_class_Icc hd₁ hgpos hg_mem.2 (c := c)
          have hfilt_eq :
              (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ c [MOD d₁] ∧ g ∣ m) =
                (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ r [MOD d₁ * g]) := by
            ext m
            simp only [Finset.mem_filter, hr_iff]
          rw [hfilt_eq, abs_mul]
          have hmob : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have herr := ap_bump_sum_error hψ hV (Nat.mul_pos hd₁ hgpos) hr1 hrD
          calc |(ArithmeticFunction.moebius g : ℝ)| *
                |(∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => m ≡ r [MOD d₁ * g]),
                    ψ (m / V)) -
                  psiMass ψ * (V / ((d₁ * g : ℕ) : ℝ))|
              ≤ 1 * 16 := mul_le_mul hmob herr (abs_nonneg _) (by norm_num)
            _ = 16 := one_mul _
      _ ≤ ∑ _g ∈ d₂.divisors, (16 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by norm_num
      _ = 16 * tau d₂ := by
          unfold tau; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have hmain1 : mainInd n₁ d₁ = 0 := by unfold mainInd; simp [hn₁]
    have hsum0 :
        ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
          ψ (m / V) * (congInd N (n₁ * m) d₁ * mainInd (n₂ * m) d₂) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hnc : ¬ (n₁ * m ≡ N [MOD d₁]) := fun h =>
        hn₁ (Nat.Coprime.coprime_mul_right (coprime_of_congr hNd₁ h))
      unfold congInd
      rw [ite_eq_right hnc]
      ring
    rw [hsum0, hmain1]
    simp only [zero_mul, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

private lemma congInd_sub_congIndNe (N v d : ℕ) :
    congInd N v d - congIndNe N v d = if v = N then 1 else 0 := by
  unfold congInd congIndNe
  by_cases heq : v = N
  · subst heq
    simp [Nat.ModEq.refl]
  · by_cases hmod : v ≡ N [MOD d]
    · simp [heq, hmod]
    · simp [heq, hmod]

private lemma cross_m_sum_error_ne {ψ : ℝ → ℝ} (hψ : Bump ψ) {V : ℝ} (hV : 0 < V)
    {N d₁ d₂ n₁ n₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hn₁ : 0 < n₁) (hNd₁ : N.Coprime d₁) :
    |(∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
        ψ (m / V) * (congIndNe N (n₁ * m) d₁ * mainInd (n₂ * m) d₂)) -
      mainInd n₁ d₁ * mainInd n₂ d₂ *
        (psiMass ψ * V * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| ≤
      |mainInd n₂ d₂| * (17 * tau d₂) := by
  set S_ne := ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
      ψ (m / V) * (congIndNe N (n₁ * m) d₁ * mainInd (n₂ * m) d₂)
  set S_all := ∑ m ∈ Finset.Icc 1 ⌊5 * V / 2⌋₊,
      ψ (m / V) * (congInd N (n₁ * m) d₁ * mainInd (n₂ * m) d₂)
  set M_term := mainInd n₁ d₁ * mainInd n₂ d₂ *
      (psiMass ψ * V * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
  have hdiff_ne : |S_ne - S_all| ≤ |mainInd n₂ d₂| := by
    rw [abs_sub_comm]
    have hrew : S_all - S_ne =
        ∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => n₁ * m = N),
          ψ (m / V) * mainInd (n₂ * m) d₂ := by
      simp only [S_all, S_ne]
      rw [← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : ψ (m / V) * (congInd N (n₁ * m) d₁ * mainInd (n₂ * m) d₂) -
          ψ (m / V) * (congIndNe N (n₁ * m) d₁ * mainInd (n₂ * m) d₂) =
          (congInd N (n₁ * m) d₁ - congIndNe N (n₁ * m) d₁) *
            (ψ (m / V) * mainInd (n₂ * m) d₂) := by ring
      rw [h1, congInd_sub_congIndNe]
      split_ifs <;> ring
    rw [hrew]
    have hcard : ((Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => n₁ * m = N)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun m₁ hm₁ m₂ hm₂ => ?_
      have e1 : n₁ * m₁ = N := (Finset.mem_filter.1 hm₁).2
      have e2 : n₁ * m₂ = N := (Finset.mem_filter.1 hm₂).2
      exact Nat.eq_of_mul_eq_mul_left hn₁ (e1.trans e2.symm)
    have hpt : ∀ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => n₁ * m = N),
        |ψ (m / V) * mainInd (n₂ * m) d₂| ≤ |mainInd n₂ d₂| := by
      intro m _
      have hψ_le : |ψ (m / V)| ≤ 1 := by
        rw [abs_of_nonneg (hψ.nonneg _)]; exact hψ.le_one _
      have hm_le : |mainInd (n₂ * m) d₂| ≤ |mainInd n₂ d₂| := by
        have hfac : mainInd (n₂ * m) d₂ = mainInd n₂ d₂ * (if m.Coprime d₂ then 1 else 0) := by
          unfold mainInd; rw [coprimeInd_mul]; ring
        rw [hfac, abs_mul]
        have hite : |(if m.Coprime d₂ then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        calc |mainInd n₂ d₂| * |(if m.Coprime d₂ then (1 : ℝ) else 0)|
            ≤ |mainInd n₂ d₂| * 1 := mul_le_mul_of_nonneg_left hite (abs_nonneg _)
          _ = |mainInd n₂ d₂| := mul_one _
      rw [abs_mul]
      calc |ψ (m / V)| * |mainInd (n₂ * m) d₂|
          ≤ 1 * |mainInd n₂ d₂| := mul_le_mul hψ_le hm_le (abs_nonneg _) zero_le_one
        _ = |mainInd n₂ d₂| := one_mul _
    calc |∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => n₁ * m = N),
            ψ (m / V) * mainInd (n₂ * m) d₂|
        ≤ ∑ m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => n₁ * m = N),
            |ψ (m / V) * mainInd (n₂ * m) d₂| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ (Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => n₁ * m = N),
            |mainInd n₂ d₂| := Finset.sum_le_sum hpt
      _ = (((Finset.Icc 1 ⌊5 * V / 2⌋₊).filter (fun m => n₁ * m = N)).card : ℝ) *
            |mainInd n₂ d₂| := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * |mainInd n₂ d₂| :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (abs_nonneg _)
      _ = |mainInd n₂ d₂| := one_mul _
  have h1tau : |mainInd n₂ d₂| ≤ |mainInd n₂ d₂| * tau d₂ :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_tau hd₂)
  have hmain := cross_m_sum_error hψ hV hd₁ hd₂ hNd₁ (n₁ := n₁) (n₂ := n₂)
  calc |S_ne - M_term| = |(S_ne - S_all) + (S_all - M_term)| := by ring_nf
    _ ≤ |S_ne - S_all| + |S_all - M_term| := abs_add_le _ _
    _ ≤ |mainInd n₂ d₂| * tau d₂ + |mainInd n₂ d₂| * (16 * tau d₂) :=
        add_le_add (le_trans hdiff_ne h1tau) hmain
    _ = |mainInd n₂ d₂| * (17 * tau d₂) := by ring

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

/-- The exact range saving `U Q S R < 2 x^{1 - 9σ}` from `a1`, `a2`, and `R > 1/2`. -/
private lemma uqsr_lt {σ κ c₀ N x U V Q S R : ℝ}
    (hRng : DistRanges σ κ c₀ N x U V Q S R) (hx : 1 < x)
    (hU : 1 / 2 < U) (hQ : 1 / 2 < Q) (hS : 1 / 2 < S) (hR' : 1 / 2 < R) :
    U * Q * S * R < 2 * x ^ (1 - 9 * σ) := by
  have hx0 : 0 < x := by linarith
  have hU0 : 0 < U := by linarith
  have hR0 : 0 < R := by linarith
  have hQU : Q / U < x ^ (-σ) := (div_lt_iff₀ hU0).2 (by linarith [hRng.a1])
  have hinvR : 1 / R < 2 := by
    rw [div_lt_iff₀ hR0]; linarith
  have hprod : (Q / U) * (U ^ 2 * S * R ^ 2) < x ^ (-σ) * x ^ (1 - 8 * σ) :=
    mul_lt_mul'' hQU hRng.a2 (by positivity) (by positivity)
  have hexp : x ^ (-σ) * x ^ (1 - 8 * σ) = x ^ (1 - 9 * σ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hid : U * Q * S * R = ((Q / U) * (U ^ 2 * S * R ^ 2)) * (1 / R) := by
    field_simp
  rw [hid]
  calc ((Q / U) * (U ^ 2 * S * R ^ 2)) * (1 / R)
      < (x ^ (-σ) * x ^ (1 - 8 * σ)) * 2 :=
        mul_lt_mul'' hprod hinvR (by positivity) (by positivity)
    _ = 2 * x ^ (1 - 9 * σ) := by rw [hexp]; ring

/-! ### Part 4: Algebraic expansion of `Scross - Mgram` and the `CrossMainPremise` theorem -/

private lemma congPart_mul_mainPart (N : ℕ) (U S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) (q m : ℕ) :
    congPart N U S R α γ₂ γ₃ q m * mainPart U S R α γ₂ γ₃ q m =
      ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
        (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
          (congIndNe N (n₁ * m) (q * k₁.1 * k₁.2) * mainInd (n₂ * m) (q * k₂.1 * k₂.2)) := by
  unfold congPart mainPart
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => by ring

private lemma Scross_eq (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) :
    Scross ψ N U V Q S R α γ₂ γ₃ =
      ∑ q ∈ smoothQ N Q, ψ (q / Q) *
        ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
          (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            (∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
              ψ (m / V) *
                (congIndNe N (n₁ * m) (q * k₁.1 * k₁.2) * mainInd (n₂ * m) (q * k₂.1 * k₂.2))) := by
  unfold Scross smoothPairs outerWeight
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp_rw [congPart_mul_mainPart, mul_assoc, ← Finset.mul_sum]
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

private lemma Scross_sub_Mgram_eq (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) :
    Scross ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃ =
      ∑ q ∈ smoothQ N Q, ψ (q / Q) *
        ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
          (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                ψ (m / V) *
                  (congIndNe N (n₁ * m) (q * k₁.1 * k₁.2) * mainInd (n₂ * m) (q * k₂.1 * k₂.2))) -
              mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                (psiMass ψ * V *
                  (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                  (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ))) := by
  rw [Scross_eq]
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

private lemma abs_Scross_sub_Mgram_le {ψ : ℝ → ℝ} (hψ : Bump ψ) {N : ℕ} {U V Q S R M : ℝ}
    {α γ₂ γ₃ : ℕ → ℝ} (hU : 1 / 2 < U) (hV : 1 / 2 < V) (hQ : 1 / 2 < Q)
    (hS : 1 / 2 < S) (hR : 1 / 2 < R) (hM : 0 < M)
    (hα : ∀ n, |α n| ≤ 1) (hγ₂ : ∀ n, |γ₂ n| ≤ 1) (hγ₃ : ∀ n, |γ₃ n| ≤ 1)
    (hγ₂_cop : ∀ n, γ₂ n ≠ 0 → n.Coprime N) (hγ₃_cop : ∀ n, γ₃ n ≠ 0 → n.Coprime N)
    (htau : ∀ q ∈ Icc 1 ⌊5 * Q / 2⌋₊, ∀ k ∈ innerPairs S R, tau (q * k.1 * k.2) ≤ M) :
    |Scross ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| ≤
      61965 * M ^ 2 * U ^ 2 * S * R := by
  rw [Scross_sub_Mgram_eq]
  have hU0 : 0 < U := by linarith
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
  have hq_bound : ∀ q ∈ smoothQ N Q,
      |ψ (q / Q) *
        ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
          (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                ψ (m / V) *
                  (congIndNe N (n₁ * m) (q * k₁.1 * k₁.2) * mainInd (n₂ * m) (q * k₂.1 * k₂.2))) -
              mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                (psiMass ψ * V *
                  (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                  (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| ≤
        24786 * M ^ 2 * U ^ 2 * S * R / Q := by
    intro q hq
    have hq_mem := Finset.mem_filter.1 hq
    have hq_icc : q ∈ Icc 1 ⌊5 * Q / 2⌋₊ := hq_mem.1
    have hq_cop : q.Coprime N := hq_mem.2
    by_cases hψq : ψ (q / Q) = 0
    · rw [hψq, zero_mul, abs_zero]
      positivity
    · have hq_lo : Q / 2 ≤ (q : ℝ) := by
        have := (hψ.supp (q / Q) hψq).1
        rw [le_div_iff₀ hQ0] at this
        linarith
      have hq_pos : 0 < q := by simp only [Finset.mem_Icc] at hq_icc; omega
      have hψ_le : |ψ (q / Q)| ≤ 1 := by
        rw [abs_of_nonneg (hψ.nonneg _)]
        exact hψ.le_one _
      have hinner_pt : ∀ k₁ ∈ innerPairs S R, ∀ k₂ ∈ innerPairs S R,
          ∀ n₁ ∈ dyadic U, ∀ n₂ ∈ dyadic U,
          |(γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
            ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                ψ (m / V) *
                  (congIndNe N (n₁ * m) (q * k₁.1 * k₁.2) * mainInd (n₂ * m) (q * k₂.1 * k₂.2))) -
              mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                (psiMass ψ * V *
                  (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                  (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| ≤
            34 * M ^ 2 / (Q * S * R) := by
        intro k₁ hk₁ k₂ hk₂ n₁ hn₁ n₂ _
        by_cases hcoef1 : γ₂ k₁.1 * γ₃ k₁.2 = 0
        · rw [hcoef1, zero_mul, zero_mul, zero_mul, abs_zero]
          positivity
        · have hg2_ne : γ₂ k₁.1 ≠ 0 := left_ne_zero_of_mul hcoef1
          have hg3_ne : γ₃ k₁.2 ≠ 0 := right_ne_zero_of_mul hcoef1
          set d₁ := q * k₁.1 * k₁.2
          set d₂ := q * k₂.1 * k₂.2
          have hNd₁ : N.Coprime d₁ :=
            ((hq_cop.mul_left (hγ₂_cop k₁.1 hg2_ne)).mul_left (hγ₃_cop k₁.2 hg3_ne)).symm
          have hk₁' := Finset.mem_product.1 hk₁
          have hk₂' := Finset.mem_product.1 hk₂
          have hs₁ := (mem_dyadic_bounds hk₁'.1).2.1
          have hr₁ := (mem_dyadic_bounds hk₁'.2).2.1
          have hs₂ := (mem_dyadic_bounds hk₂'.1).2.1
          have hr₂ := (mem_dyadic_bounds hk₂'.2).2.1
          have hn₁_pos : 0 < n₁ := by
            exact_mod_cast lt_of_lt_of_le hU0 (mem_dyadic_bounds hn₁).2.1
          have hd₁_pos : 0 < d₁ := by
            have hs1p : 0 < k₁.1 := by exact_mod_cast lt_of_lt_of_le hS0 hs₁
            have hr1p : 0 < k₁.2 := by exact_mod_cast lt_of_lt_of_le hR0 hr₁
            exact Nat.mul_pos (Nat.mul_pos hq_pos hs1p) hr1p
          have hd₂_pos : 0 < d₂ := by
            have hs2p : 0 < k₂.1 := by exact_mod_cast lt_of_lt_of_le hS0 hs₂
            have hr2p : 0 < k₂.2 := by exact_mod_cast lt_of_lt_of_le hR0 hr₂
            exact Nat.mul_pos (Nat.mul_pos hq_pos hs2p) hr2p
          have hd₂_lo : Q * S * R / 2 ≤ (d₂ : ℝ) := by
            push_cast [d₂]
            have h1 : Q / 2 * S ≤ (q : ℝ) * k₂.1 := mul_le_mul hq_lo hs₂ hS0.le (by positivity)
            have h2 : Q / 2 * S * R ≤ (q : ℝ) * k₂.1 * k₂.2 :=
              mul_le_mul h1 hr₂ hR0.le (by positivity)
            linarith
          have hm2 : |mainInd n₂ d₂| ≤ 2 * M / (Q * S * R) := by
            unfold mainInd
            rw [abs_div, abs_of_pos (a := (Nat.totient d₂ : ℝ))
              (by exact_mod_cast Nat.totient_pos.2 hd₂_pos)]
            have hite : |(if n₂.Coprime d₂ then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            have h1 : |(if n₂.Coprime d₂ then (1 : ℝ) else 0)| / (Nat.totient d₂ : ℝ) ≤
                1 / (Nat.totient d₂ : ℝ) :=
              div_le_div_of_nonneg_right hite (by positivity)
            have h2 : 1 / (Nat.totient d₂ : ℝ) ≤ tau d₂ / (d₂ : ℝ) := inv_totient_le_tau_div hd₂_pos
            have h3 : tau d₂ / (d₂ : ℝ) ≤ M / (Q * S * R / 2) := by
              calc tau d₂ / (d₂ : ℝ) ≤ M / (d₂ : ℝ) :=
                    div_le_div_of_nonneg_right (htau q hq_icc k₂ hk₂) (by positivity)
                _ ≤ M / (Q * S * R / 2) := div_le_div_of_nonneg_left hM.le (by positivity) hd₂_lo
            have h4 : M / (Q * S * R / 2) = 2 * M / (Q * S * R) := by ring
            linarith
          have herr :
              |(∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                  ψ (m / V) * (congIndNe N (n₁ * m) d₁ * mainInd (n₂ * m) d₂)) -
                mainInd n₁ d₁ * mainInd n₂ d₂ *
                  (psiMass ψ * V * (Nat.totient (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| ≤
                34 * M ^ 2 / (Q * S * R) := by
            calc _ ≤ |mainInd n₂ d₂| * (17 * tau d₂) :=
                  cross_m_sum_error_ne hψ hV0 hd₁_pos hd₂_pos hn₁_pos hNd₁
              _ ≤ (2 * M / (Q * S * R)) * (17 * M) :=
                  mul_le_mul hm2
                    (mul_le_mul_of_nonneg_left (htau q hq_icc k₂ hk₂) (by norm_num))
                    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by positivity)
              _ = 34 * M ^ 2 / (Q * S * R) := by ring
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
          rw [abs_mul ((γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * _), abs_mul (γ₂ k₁.1 * γ₃ k₁.2 * α n₁)]
          calc |γ₂ k₁.1 * γ₃ k₁.2 * α n₁| * |γ₂ k₂.1 * γ₃ k₂.2 * α n₂| * _
              ≤ 1 * 1 * (34 * M ^ 2 / (Q * S * R)) :=
                mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) (by norm_num)) herr
                  (abs_nonneg _) (by norm_num)
            _ = 34 * M ^ 2 / (Q * S * R) := by ring
      rw [abs_mul]
      have hsum_le :
          |∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
            (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
              ((∑ m ∈ Icc 1 ⌊5 * V / 2⌋₊,
                  ψ (m / V) *
                    (congIndNe N (n₁ * m) (q * k₁.1 * k₁.2) * mainInd (n₂ * m) (q * k₂.1 * k₂.2))) -
                mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                  (psiMass ψ * V *
                    (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                    (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| ≤
          ((innerPairs S R).card : ℝ) * ((innerPairs S R).card : ℝ) *
            ((dyadic U).card : ℝ) * ((dyadic U).card : ℝ) * (34 * M ^ 2 / (Q * S * R)) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ k₁ ∈ innerPairs S R, _
            ≤ ∑ _k₁ ∈ innerPairs S R,
                (((innerPairs S R).card : ℝ) *
                  (((dyadic U).card : ℝ) *
                    (((dyadic U).card : ℝ) * (34 * M ^ 2 / (Q * S * R))))) := by
              refine Finset.sum_le_sum fun k₁ hk₁ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              calc ∑ k₂ ∈ innerPairs S R, _
                  ≤ ∑ _k₂ ∈ innerPairs S R,
                      (((dyadic U).card : ℝ) *
                        (((dyadic U).card : ℝ) * (34 * M ^ 2 / (Q * S * R)))) := by
                    refine Finset.sum_le_sum fun k₂ hk₂ =>
                      le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                    calc ∑ n₁ ∈ dyadic U, _
                        ≤ ∑ _n₁ ∈ dyadic U,
                            (((dyadic U).card : ℝ) * (34 * M ^ 2 / (Q * S * R))) := by
                          refine Finset.sum_le_sum fun n₁ hn₁ =>
                            le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                          calc ∑ n₂ ∈ dyadic U, _
                              ≤ ∑ _n₂ ∈ dyadic U, (34 * M ^ 2 / (Q * S * R)) :=
                                Finset.sum_le_sum fun n₂ hn₂ => hinner_pt k₁ hk₁ k₂ hk₂ n₁ hn₁ n₂ hn₂
                            _ = ((dyadic U).card : ℝ) * (34 * M ^ 2 / (Q * S * R)) := by
                                rw [Finset.sum_const, nsmul_eq_mul]
                      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      calc |ψ (q / Q)| * _
          ≤ 1 * (((innerPairs S R).card : ℝ) * ((innerPairs S R).card : ℝ) *
              ((dyadic U).card : ℝ) * ((dyadic U).card : ℝ) * (34 * M ^ 2 / (Q * S * R))) :=
            mul_le_mul hψ_le hsum_le (abs_nonneg _) (by norm_num)
        _ ≤ 1 * ((9 * S * R) * (9 * S * R) * (3 * U) * (3 * U) *
              (34 * M ^ 2 / (Q * S * R))) := by
            rw [one_mul, one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul
              (mul_le_mul (mul_le_mul hcardSR hcardSR (Nat.cast_nonneg _) (by positivity))
                hcardU (Nat.cast_nonneg _) (by positivity))
              hcardU (Nat.cast_nonneg _) (by positivity)
        _ = 24786 * M ^ 2 * U ^ 2 * S * R / Q := by field_simp; ring
  have hcardQ : ((smoothQ N Q).card : ℝ) ≤ 5 * Q / 2 := by
    have hsub : (smoothQ N Q).card ≤ (Icc 1 ⌊5 * Q / 2⌋₊).card := Finset.card_filter_le _ _
    have hcard : (Icc 1 ⌊5 * Q / 2⌋₊).card = ⌊5 * Q / 2⌋₊ := by
      rw [Nat.card_Icc]; omega
    calc ((smoothQ N Q).card : ℝ)
        ≤ (⌊5 * Q / 2⌋₊ : ℝ) := by exact_mod_cast (hcard ▸ hsub)
      _ ≤ 5 * Q / 2 := Nat.floor_le (by linarith)
  calc |∑ q ∈ smoothQ N Q, _|
      ≤ ∑ q ∈ smoothQ N Q, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ smoothQ N Q, (24786 * M ^ 2 * U ^ 2 * S * R / Q) :=
        Finset.sum_le_sum hq_bound
    _ = ((smoothQ N Q).card : ℝ) * (24786 * M ^ 2 * U ^ 2 * S * R / Q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * Q / 2) * (24786 * M ^ 2 * U ^ 2 * S * R / Q) :=
        mul_le_mul_of_nonneg_right hcardQ (by positivity)
    _ = 61965 * M ^ 2 * U ^ 2 * S * R := by field_simp; ring

/-- **Step (3b), proved:** `CrossMainPremise ψ` holds for every bump function `ψ`. -/
theorem crossMain_of_bump {ψ : ℝ → ℝ} (hψ : Bump ψ) : CrossMainPremise ψ := by
  intro σ κ c₀ A B hP
  obtain ⟨hσ, _, _, _, _, _, _, hB⟩ := hP
  set e : ℝ := σ / (2 * (B + 2)) with he_def
  have he : 0 < e := by positivity
  set D1 : ℝ := WP57.divD 1 e with hD1_def
  have hD1 : 0 < D1 := divD_pos (by norm_num) he
  set C0 : ℝ := D1 * (1600 : ℝ) ^ e with hC0_def
  have hC0 : 0 < C0 := by positivity
  set Cconst : ℝ := 1115370 * C0 ^ (2 * B + 2) with hCconst_def
  have hCconst : 0 < Cconst := by positivity
  set τ : MonoTerm := ⟨Cconst, 2 * A, 0, 0, 7 * σ, 0, 0⟩ with hτ_def
  have hτ_valid : τ.Valid := by
    refine ⟨hCconst, le_rfl, le_rfl, by linarith, le_rfl, le_rfl, Or.inl (by linarith)⟩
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
    simpa [Scross, Mgram, congPart, mainPart, hUne] using hRHS_nonneg
  by_cases hSne : (dyadic S).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simpa [Scross, Mgram, congPart, mainPart, innerPairs, hSne] using hRHS_nonneg
  by_cases hRne : (dyadic R).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    simpa [Scross, Mgram, congPart, mainPart, innerPairs, hRne] using hRHS_nonneg
  -- Non-degenerate case: all five dyadic ranges are nonempty, hence > 1/2.
  have hQ : 1 / 2 < Q := half_lt_of_dyadic_nonempty hQne
  have hV : 1 / 2 < V := half_lt_of_dyadic_nonempty hVne
  have hU : 1 / 2 < U := half_lt_of_dyadic_nonempty hUne
  have hS : 1 / 2 < S := half_lt_of_dyadic_nonempty hSne
  have hR' : 1 / 2 < R := half_lt_of_dyadic_nonempty hRne
  obtain ⟨_, hQ_lt, hS_lt, hR_lt, hV_lt⟩ := ranges_bounds hRng hσ hx hU hS hR'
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
  have hScross_err : |Scross ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| ≤
      61965 * M ^ 2 * U ^ 2 * S * R :=
    abs_Scross_sub_Mgram_le hψ hU hV hQ hS hR' hM
      hSeq.α_bound hSeq.γ₂_bound hSeq.γ₃_bound hSeq.γ₂_cop hSeq.γ₃_cop htau_qsr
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
  have hMpow : M ^ (2 * B) * M ^ 2 ≤ C0 ^ (2 * B + 2) * x ^ (2 * σ) := by
    have h2 : M ^ (2 : ℕ) = M ^ (2 : ℝ) := (Real.rpow_natCast M 2).symm
    rw [h2, ← Real.rpow_add hM, hM_def, Real.mul_rpow hC0.le (by positivity),
      ← Real.rpow_mul hx0.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Real.rpow_le_rpow_of_exponent_le hx.le ?_
    rw [he_def]
    have hB2 : 0 < B + 2 := by linarith
    rw [show 2 * (σ / (2 * (B + 2))) * (2 * B + 2) = σ * (2 * B + 2) / (B + 2) by field_simp]
    rw [div_le_iff₀ hB2]
    nlinarith
  have huqsr : U * Q * S * R ≤ 2 * x ^ (1 - 9 * σ) :=
    (uqsr_lt hRng hx hU hQ hS hR').le
  have hxpow : x * x ^ (1 - 9 * σ) * x ^ (2 * σ) = x ^ 2 * x ^ (-(7 * σ)) := by
    calc x * x ^ (1 - 9 * σ) * x ^ (2 * σ)
        = x ^ (1 : ℝ) * x ^ (1 - 9 * σ) * x ^ (2 * σ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (1 - 9 * σ) + 2 * σ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      _ = x ^ ((2 : ℝ) + -(7 * σ)) := by congr 1; ring
      _ = x ^ (2 : ℝ) * x ^ (-(7 * σ)) := Real.rpow_add hx0 _ _
      _ = x ^ 2 * x ^ (-(7 * σ)) := by rw [Real.rpow_two]
  have hRHS_eq : (x * Real.log x ^ (-A)) ^ 2 *
      ([τ].map (fun τ => τ.eval (Real.log (Real.log x)))).sum =
      Cconst * x ^ 2 * x ^ (-(7 * σ)) := by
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
    have hxneg : x ^ (-(7 * σ)) = Real.exp (-(7 * σ) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx0]
      ring_nf
    rw [mul_pow, hlogA, hxneg]
    calc x ^ 2 * Real.exp (-2 * A * t) *
          (Cconst * Real.exp (2 * A * t + 0 * t ^ 3 + 0 * Real.exp t / t -
            7 * σ * Real.exp t - 0 * Real.exp t / t ^ 3 - 0 * t ^ 2))
        = Cconst * x ^ 2 *
            (Real.exp (-2 * A * t) * Real.exp (2 * A * t - 7 * σ * Real.log x)) := by
          rw [hexpt]; ring_nf
      _ = Cconst * x ^ 2 * Real.exp (-(7 * σ) * Real.log x) := by
          rw [← Real.exp_add]
          congr 2
          ring
  rw [hRHS_eq]
  calc outerMoment Q V B * |Scross ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃|
      ≤ (9 * Q * V * M ^ (2 * B)) * (61965 * M ^ 2 * U ^ 2 * S * R) :=
        mul_le_mul houter hScross_err (abs_nonneg _) (by positivity)
    _ = 557685 * (U * V) * (U * Q * S * R) * (M ^ (2 * B) * M ^ 2) := by ring
    _ = 557685 * x * (U * Q * S * R) * (M ^ (2 * B) * M ^ 2) := by rw [← hRng.hx]
    _ ≤ 557685 * x * (2 * x ^ (1 - 9 * σ)) * (C0 ^ (2 * B + 2) * x ^ (2 * σ)) := by
        refine mul_le_mul ?_ hMpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left huqsr (by positivity)
    _ = Cconst * (x * x ^ (1 - 9 * σ) * x ^ (2 * σ)) := by rw [hCconst_def]; ring
    _ = Cconst * x ^ 2 * x ^ (-(7 * σ)) := by rw [hxpow]; ring

end GoldbachBelowTwo.Distribution.R2
