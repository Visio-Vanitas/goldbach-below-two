import GoldbachBelowTwo.Core.SingularSeries
import GoldbachBelowTwo.Distribution.Threshold

/-!
# WP-3: elementary arithmetic lemmas of §3.2 (all proved, no premise)

Paper references are to `paper/transfer.tex`.

* **T3** (`transfer-parent`).
  `CN_mul_coprime`: `C_{BN} = C_N ∏_{p ∣ B, p > 2} (p-1)/(p-2)` for coprime `B, N`.
  `CN_ratio`: `C_{BN}/(C_N φ(B)) = ∏_{p∣B} (p-2)⁻¹` for odd squarefree `B` coprime to `N`.
  `transfer_parent`: `Θ_Q(Bq₁⋯q_j)/Θ_Q(B) = (1-∑uᵢ)⁻¹ ∏(qᵢ-2)⁻¹`.
* **T4** (`transfer-switch`).
  `switch_ratio`: `φ(B) C_N/(B C_{BN}) = ∏_{p∣B} (p-2)/p`;
  `li_ge`: `li(N) = ∫₂^N dt/log t ≥ N/log N` for `N ≥ 10^4`;
  `switch_coeff_le`: the switched coefficient is `≤ K_up/4`.
* **T1c** (exact-mean change, after Lemma `transfer-pp`).
  `totient_prime_mul_ge`: `φ(pj) ≥ (p-1)φ(j)`;
  `sum_inv_totient_le`: `∑_{d≤N} 1/φ(d) ≤ e(1 + log N)`;
  `sum_inv_totient_not_coprime_le`:
  `∑_{d≤N,(d,n)>1} 1/φ(d) ≤ e k (1+L)/(N^α-1)` when `n` has `≤ k` prime factors, all `≥ N^α`.
* **T12b** (end of proof of Prop. `transfer-count`).
  `unit_nonsquarefree_exception`: `1 + 59N/(4(N^a-1)) < 10^{-300} H_N` for `a = 417/5000`,
  `L = log N ≥ 10000`.
* **T11** (squares and `p ∣ N`, deep column).
  `squares_pDivN_deep`: `10^{1900}(2/τ)^{900}(L/log 2 + N/(N^τ-1)) < 10^{-9000} H_N`,
  `τ = 10^{-320}`, for `log N ≥ 10^{700}` (in particular for `N ≥ E_7(14000)`,
  `squares_pDivN_deep_of_E7`).
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.Elementary

open GoldbachBelowTwo

/-! ## T3: the parent normalization -/

theorem CN_mul_coprime {B N : ℕ} (hB : B ≠ 0) (hN : N ≠ 0) (hcop : B.Coprime N) :
    CN (B * N) = CN N *
      ∏ p ∈ B.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  unfold CN
  rw [Nat.primeFactors_mul hB hN, Finset.filter_union, Finset.prod_union]
  · ring
  · exact Finset.disjoint_filter_filter hcop.disjoint_primeFactors

/-- If `∏_{p ∣ n} p = n` (e.g. `n` squarefree), then `φ(n) = ∏_{p∣n}(p-1)`. -/
theorem totient_eq_prod_of_rad {n : ℕ} (hn : n ≠ 0) (h : ∏ p ∈ n.primeFactors, p = n) :
    (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors n
  rw [h] at h1
  have h' : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) h1
  rw [h', Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

theorem totient_squarefree {B : ℕ} (hB : Squarefree B) :
    (Nat.totient B : ℝ) = ∏ p ∈ B.primeFactors, ((p : ℝ) - 1) :=
  totient_eq_prod_of_rad hB.ne_zero (Nat.prod_primeFactors_of_squarefree hB)

theorem two_lt_of_mem_primeFactors_odd {B p : ℕ} (hB : Odd B) (hp : p ∈ B.primeFactors) :
    2 < p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  rcases hpr.eq_two_or_odd' with h2 | hodd
  · subst h2
    exact absurd (even_iff_two_dvd.2 hdvd) (Nat.not_even_iff_odd.2 hB)
  · have := hpr.two_le
    rcases Nat.lt_or_ge 2 p with h | h
    · exact h
    · have : p = 2 := by omega
      subst this
      exact absurd hodd (by decide)

theorem filter_two_lt_odd {B : ℕ} (hB : Odd B) :
    B.primeFactors.filter (fun p => 2 < p) = B.primeFactors :=
  Finset.filter_true_of_mem (fun _ hp => two_lt_of_mem_primeFactors_odd hB hp)

/-- **T3.** `C_{BN}/(C_N φ(B)) = ∏_{p∣B}(p-2)⁻¹` for odd squarefree `B` coprime to `N`. -/
theorem CN_ratio {B N : ℕ} (hBodd : Odd B) (hBsq : Squarefree B) (hN : N ≠ 0)
    (hcop : B.Coprime N) :
    CN (B * N) / (CN N * (Nat.totient B : ℝ)) = ∏ p ∈ B.primeFactors, 1 / ((p : ℝ) - 2) := by
  rw [CN_mul_coprime hBsq.ne_zero hN hcop, filter_two_lt_odd hBodd, totient_squarefree hBsq,
    mul_div_mul_left _ _ (CN_pos N).ne', ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h2 := two_lt_of_mem_primeFactors_odd hBodd hp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h2
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2' : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp

/-- `Θ_Q(B) = 4 li(N) C_{BN} / (φ(B) log(Q/B))` (`li(N)` is passed as a number). -/
noncomputable def Theta (li Q : ℝ) (N B : ℕ) : ℝ :=
  4 * li * CN (B * N) / ((Nat.totient B : ℝ) * Real.log (Q / B))

theorem two_lt_of_not_dvd_even {q M N : ℕ} (hq : q.Prime) (hN : Even N) (h : ¬ q ∣ M * N) :
    2 < q := by
  rcases Nat.lt_or_ge 2 q with h2 | h2
  · exact h2
  · have : q = 2 := by have := hq.two_le; omega
    subst this
    exact absurd (Dvd.dvd.mul_left (even_iff_two_dvd.1 hN) M) h

/-- **T3, eq. `transfer-parent`.** For distinct primes `qᵢ ∤ BN` (`N` even), with
`uᵢ = log qᵢ / log(Q/B)`:
`Θ_Q(Bq₁⋯q_j)/Θ_Q(B) = (1-∑uᵢ)⁻¹ ∏ (qᵢ-2)⁻¹`. -/
theorem transfer_parent {li Q : ℝ} {N B : ℕ} (qs : Finset ℕ) (hN : Even N) (hN0 : N ≠ 0)
    (hB : B ≠ 0) (hq : ∀ q ∈ qs, q.Prime ∧ ¬ q ∣ B * N) (hQ : 0 < Q)
    (hlog : Real.log (Q / B) ≠ 0)
    (hu : 1 - ∑ q ∈ qs, Real.log q / Real.log (Q / B) ≠ 0) (hli : li ≠ 0) :
    Theta li Q N (B * ∏ q ∈ qs, q) / Theta li Q N B =
      1 / (1 - ∑ q ∈ qs, Real.log q / Real.log (Q / B)) * ∏ q ∈ qs, 1 / ((q : ℝ) - 2) := by
  set P := ∏ q ∈ qs, q with hPdef
  have hqp : ∀ q ∈ qs, q.Prime := fun q h => (hq q h).1
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q h => (hqp q h).ne_zero)
  have hpf : P.primeFactors = qs := Nat.primeFactors_prod hqp
  have hq2 : ∀ q ∈ qs, 2 < q := fun q h => two_lt_of_not_dvd_even (hqp q h) hN (hq q h).2
  have hcopP : P.Coprime (B * N) :=
    Nat.Coprime.prod_left (fun q h => (Nat.Prime.coprime_iff_not_dvd (hqp q h)).2 (hq q h).2)
  have hBN0 : B * N ≠ 0 := mul_ne_zero hB hN0
  -- the singular series
  have hCN : CN (B * P * N) = CN (B * N) * ∏ q ∈ qs, ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    rw [show B * P * N = P * (B * N) by ring, CN_mul_coprime hP0 hBN0 hcopP, hpf,
      Finset.filter_true_of_mem hq2]
  -- the totient
  have hcopBP : B.Coprime P := Nat.Coprime.symm (Nat.Coprime.coprime_mul_right_right hcopP)
  have hφ : (Nat.totient (B * P) : ℝ) = Nat.totient B * ∏ q ∈ qs, ((q : ℝ) - 1) := by
    rw [Nat.totient_mul hcopBP, Nat.cast_mul,
      totient_eq_prod_of_rad hP0 (by rw [hpf]), hpf]
  -- the logarithm
  have hBpos : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP0
  have hlogP : Real.log ((B * P : ℕ) : ℝ) = Real.log B + ∑ q ∈ qs, Real.log q := by
    rw [Nat.cast_mul, Real.log_mul hBpos.ne' hPpos.ne', hPdef, Nat.cast_prod,
      Real.log_prod (fun q h => by exact_mod_cast (hqp q h).ne_zero)]
  have hL : Real.log (Q / ((B * P : ℕ) : ℝ)) = Real.log (Q / B) - ∑ q ∈ qs, Real.log q := by
    have hBP : (0 : ℝ) < ((B * P : ℕ) : ℝ) := by
      have : 0 < B * P := Nat.pos_of_ne_zero (mul_ne_zero hB hP0)
      exact_mod_cast this
    rw [Real.log_div hQ.ne' hBP.ne', hlogP, Real.log_div hQ.ne' hBpos.ne']
    ring
  -- assemble
  have hsum : ∑ q ∈ qs, Real.log q / Real.log (Q / B) =
      (∑ q ∈ qs, Real.log q) / Real.log (Q / B) := by rw [Finset.sum_div]
  rw [hsum] at hu ⊢
  set s := ∑ q ∈ qs, Real.log q
  set ℓ := Real.log (Q / B)
  have hℓs : ℓ - s ≠ 0 := by
    intro h
    apply hu
    rw [show s = ℓ by linarith, div_self hlog]
    ring
  have hA : ∏ q ∈ qs, ((q : ℝ) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun q h => by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq2 q h
      linarith)
  have hBq : ∏ q ∈ qs, ((q : ℝ) - 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun q h => by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq2 q h
      linarith)
  have hφB : (Nat.totient B : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hB)).ne'
  have hC := (CN_pos (B * N)).ne'
  unfold Theta
  rw [hCN, hφ, hL, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
  field_simp
  ring

/-! ## T4: the switched coefficient -/

/-- **T4.** `φ(B) C_N/(B C_{BN}) = ∏_{p∣B} (p-2)/p` for odd squarefree `B` coprime to `N`. -/
theorem switch_ratio {B N : ℕ} (hBodd : Odd B) (hBsq : Squarefree B) (hN : N ≠ 0)
    (hcop : B.Coprime N) :
    (Nat.totient B : ℝ) * CN N / ((B : ℝ) * CN (B * N)) =
      ∏ p ∈ B.primeFactors, ((p : ℝ) - 2) / p := by
  have hBcast : (B : ℝ) = ∏ p ∈ B.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hBsq]
    rw [Nat.cast_prod]
  rw [CN_mul_coprime hBsq.ne_zero hN hcop, filter_two_lt_odd hBodd, totient_squarefree hBsq,
    hBcast, Finset.prod_div_distrib, Finset.prod_div_distrib]
  have h3 : ∀ p ∈ B.primeFactors, (3 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast two_lt_of_mem_primeFactors_odd hBodd hp
  have hA : ∏ p ∈ B.primeFactors, ((p : ℝ) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p hp => by linarith [h3 p hp])
  have hBq : ∏ p ∈ B.primeFactors, ((p : ℝ) - 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p hp => by linarith [h3 p hp])
  have hP : ∏ p ∈ B.primeFactors, (p : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p hp => by linarith [h3 p hp])
  have hC := (CN_pos N).ne'
  field_simp

/-- The switched-ratio product lies in `[0, 1]`. -/
theorem switch_ratio_le_one {B N : ℕ} (hBodd : Odd B) (hBsq : Squarefree B) (hN : N ≠ 0)
    (hcop : B.Coprime N) :
    0 ≤ (Nat.totient B : ℝ) * CN N / ((B : ℝ) * CN (B * N)) ∧
      (Nat.totient B : ℝ) * CN N / ((B : ℝ) * CN (B * N)) ≤ 1 := by
  rw [switch_ratio hBodd hBsq hN hcop]
  have h3 : ∀ p ∈ B.primeFactors, (3 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast two_lt_of_mem_primeFactors_odd hBodd hp
  constructor
  · exact Finset.prod_nonneg (fun p hp => div_nonneg (by linarith [h3 p hp]) (by linarith [h3 p hp]))
  · refine Finset.prod_le_one₀ (fun p hp => div_nonneg (by linarith [h3 p hp])
      (by linarith [h3 p hp])) (fun p hp => ?_)
    rw [div_le_one (by linarith [h3 p hp])]
    linarith

/-- The logarithmic integral `li(N) = ∫₂^N dt / log t`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- **T4, `li(N) ≥ N/L`** (for `N ≥ 10^4`, covering both half-lines). -/
theorem li_ge {x : ℝ} (hx : 10000 ≤ x) : x / Real.log x ≤ li x := by
  have h2x : (2 : ℝ) ≤ x := by linarith
  have hlogpos : ∀ t ∈ Set.uIcc (2 : ℝ) x, 0 < Real.log t := by
    intro t ht
    rw [Set.uIcc_of_le h2x] at ht
    exact Real.log_pos (by linarith [ht.1])
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc 2 x) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun t ht => (hlogpos t ht).ne')
    refine Real.continuousOn_log.mono (fun t ht => ?_)
    have := hlogpos t ht
    intro h0
    simp only [Set.mem_singleton_iff] at h0
    rw [h0, Real.log_zero] at this
    exact lt_irrefl 0 this
  have hcont2 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.uIcc 2 x) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun t ht => (pow_pos (hlogpos t ht) 2).ne')
    refine ContinuousOn.pow (Real.continuousOn_log.mono (fun t ht => ?_)) 2
    have := hlogpos t ht
    intro h0
    simp only [Set.mem_singleton_iff] at h0
    rw [h0, Real.log_zero] at this
    exact lt_irrefl 0 this
  -- FTC for `t / log t`
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt (fun t => t / Real.log t)
      (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    have hl := hlogpos t ht
    have ht0 : t ≠ 0 := by
      rw [Set.uIcc_of_le h2x] at ht; linarith [ht.1]
    have := (hasDerivAt_id' (x := t)).div (Real.hasDerivAt_log ht0) hl.ne'
    convert this using 1
    field_simp
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x :=
    hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 x :=
    hcont2.intervalIntegrable
  have hFTC : ∫ t in (2 : ℝ)..x, (1 / Real.log t - 1 / Real.log t ^ 2) =
      x / Real.log x - 2 / Real.log 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hsplit : li x = (x / Real.log x - 2 / Real.log 2) + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
    rw [← hFTC, ← intervalIntegral.integral_add (hint1.sub hint2) hint2]
    unfold li
    congr 1
    ext t
    ring
  -- lower bound for `∫ 1/log² t`
  have hlogx : 0 < Real.log x := hlogpos x (by rw [Set.uIcc_of_le h2x]; exact ⟨h2x, le_rfl⟩)
  have hmono : (x - 2) * (1 / Real.log x ^ 2) ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
    have := intervalIntegral.integral_mono_on h2x
      (intervalIntegrable_const (c := 1 / Real.log x ^ 2)) hint2 (fun t ht => by
        have hlt := hlogpos t (by rw [Set.uIcc_of_le h2x]; exact ht)
        have hle : Real.log t ≤ Real.log x := Real.log_le_log (by linarith [ht.1]) ht.2
        apply one_div_le_one_div_of_le (pow_pos hlt 2)
        exact pow_le_pow_left₀ hlt.le hle 2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  -- `log² x ≤ 16 √x`
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hssx : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.2 hsx
  have hlog4 : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    have h1 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
      rw [Real.log_sqrt hsx.le, Real.log_sqrt (by linarith)]; ring
    have h2 := Real.log_le_sub_one_of_pos hssx
    linarith
  have hsq : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    have h := pow_le_pow_left₀ hlogx.le hlog4 2
    have : (4 * Real.sqrt (Real.sqrt x)) ^ 2 = 16 * Real.sqrt x := by
      rw [mul_pow, Real.sq_sqrt hsx.le]; norm_num
    linarith
  have hsx100 : 100 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hxsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have hbig : 3 * Real.log x ^ 2 ≤ x - 2 := by nlinarith
  have hl2 : 2 / Real.log 2 ≤ 3 := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]; linarith
  have hfin : 2 / Real.log 2 ≤ (x - 2) * (1 / Real.log x ^ 2) := by
    have hl2pos : 0 < Real.log x ^ 2 := pow_pos hlogx 2
    have : 3 ≤ (x - 2) * (1 / Real.log x ^ 2) := by
      rw [mul_one_div, le_div_iff₀ hl2pos]; linarith
    linarith
  rw [hsplit]
  linarith

/-- **T4, eq. `transfer-switch`.** With `li(N) ≥ N/L`, the positive switched coefficient
`(K/4)·(N/(L li N))·(φ(B)C_N/(B C_{BN}))` is at most `K/4`. -/
theorem switch_coeff_le {B N : ℕ} {K : ℝ} (hK : 0 ≤ K) (hBodd : Odd B) (hBsq : Squarefree B)
    (hN : (10000 : ℝ) ≤ N) (hcop : B.Coprime N) :
    K / 4 * ((N : ℝ) / (Real.log N * li N)) *
      ((Nat.totient B : ℝ) * CN N / ((B : ℝ) * CN (B * N))) ≤ K / 4 := by
  have hN0 : N ≠ 0 := by
    intro h; rw [h] at hN; norm_num at hN
  obtain ⟨h0, h1⟩ := switch_ratio_le_one hBodd hBsq hN0 hcop
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hli := li_ge hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlipos : 0 < li N := lt_of_lt_of_le (div_pos hNpos hlog) hli
  have hfrac : (N : ℝ) / (Real.log N * li N) ≤ 1 := by
    rw [div_le_one (mul_pos hlog hlipos)]
    have := (div_le_iff₀ hlog).1 hli
    linarith
  have hfrac0 : 0 ≤ (N : ℝ) / (Real.log N * li N) := by positivity
  calc K / 4 * ((N : ℝ) / (Real.log N * li N)) *
        ((Nat.totient B : ℝ) * CN N / ((B : ℝ) * CN (B * N)))
      ≤ K / 4 * 1 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) h1 h0 (by positivity)
    _ = K / 4 := by ring

/-! ## T1c: the exact-mean change -/

/-- `φ(pj) ≥ (p-1) φ(j)`. -/
theorem totient_prime_mul_ge {p j : ℕ} (hp : p.Prime) :
    (p - 1) * Nat.totient j ≤ Nat.totient (p * j) := by
  by_cases h : p ∣ j
  · rw [Nat.totient_mul_of_dvd h]; exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]

/-- Reindexing the multiples of `m` in `[1, N]`. -/
theorem sum_filter_dvd_Icc {m N : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => m ∣ d), f d = ∑ j ∈ Icc 1 (N / m), f (m * j) := by
  symm
  refine Finset.sum_nbij' (fun j => m * j) (fun d => d / m) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero hm.ne' (by omega)), ?_⟩, dvd_mul_right m j⟩
    calc m * j ≤ m * (N / m) := Nat.mul_le_mul_left _ hj.2
      _ ≤ N := Nat.mul_div_le N m
  · intro d hd
    simp only [Finset.mem_Icc, Finset.mem_filter] at hd ⊢
    obtain ⟨⟨h1, h2⟩, hdvd⟩ := hd
    refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hm, Nat.div_le_div_right h2⟩
  · intro j _
    exact Nat.mul_div_cancel_left j hm
  · intro d hd
    exact Nat.mul_div_cancel' (Finset.mem_filter.1 hd).2
  · intro j _; rfl

/-- `∑_{d ≤ N, m ∣ d} 1/d ≤ (1 + log N)/m`. -/
theorem sum_inv_multiples_le {m N : ℕ} (hm : 0 < m) :
    ∑ d ∈ (Icc 1 N).filter (fun d => m ∣ d), (d : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ * (1 + Real.log N) := by
  rw [sum_filter_dvd_Icc hm]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : ∑ j ∈ Icc 1 (N / m), (((m * j : ℕ) : ℝ))⁻¹ =
      (m : ℝ)⁻¹ * ∑ j ∈ Icc 1 (N / m), (j : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.cast_mul, mul_inv]
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hm'.le)
  have hh : ∑ j ∈ Icc 1 (N / m), (j : ℝ)⁻¹ = (harmonic (N / m) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [hh]
  refine le_trans (harmonic_le_one_add_log _) ?_
  have : Real.log ((N / m : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / m) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.div_le_self N m)
  linarith

/-- `∑_{n=2}^{N} 1/(n(n-1)) = 1 - 1/N`. -/
theorem sum_inv_mul_pred (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm0' : (m : ℝ) + 1 ≠ 0 := by linarith
    push_cast
    rw [show ((m : ℝ) + 1 - 1) = m by ring]
    field_simp
    ring

/-- `1/φ(d) = (1/d) ∏_{p∣d} (1 + 1/(p-1))`. -/
theorem inv_totient_eq {d : ℕ} (hd : d ≠ 0) :
    (Nat.totient d : ℝ)⁻¹ = (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
  have h1 := Nat.totient_mul_prod_primeFactors d
  have h1' : (Nat.totient d : ℝ) * ∏ p ∈ d.primeFactors, (p : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h1
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have h2 : ∀ p ∈ d.primeFactors, (1 : ℝ) ≤ (p : ℝ) - 1 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have hA : ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p hp => by linarith [h2 p hp])
  have hφ : (Nat.totient d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd)).ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have e : ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) =
      (∏ p ∈ d.primeFactors, (p : ℝ)) / ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := h2 p hp
    field_simp
    ring
  rw [e]
  field_simp
  linarith [h1']

/-- **T1c, the reciprocal-totient sum.** `∑_{d≤N} 1/φ(d) ≤ e (1 + log N)`. -/
theorem sum_inv_totient_le (N : ℕ) :
    ∑ d ∈ Icc 1 N, (Nat.totient d : ℝ)⁻¹ ≤ Real.exp 1 * (1 + Real.log N) := by
  classical
  set P := (Icc 1 N).filter Nat.Prime with hP
  set g : Finset ℕ → ℝ := fun S => ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ with hg
  have hlogN : 0 ≤ 1 + Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hgnn : ∀ S ∈ P.powerset, 0 ≤ g S := by
    intro S hS
    refine Finset.prod_nonneg (fun p hp => inv_nonneg.2 ?_)
    have hpP := Finset.mem_powerset.1 hS hp
    have := (Finset.mem_filter.1 hpP).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  -- step 1: expand each `1/φ(d)` over subsets of its prime factors
  have step1 : ∀ d ∈ Icc 1 N, (Nat.totient d : ℝ)⁻¹ ≤
      ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ d then g S * (d : ℝ)⁻¹ else 0 := by
    intro d hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.1 hd).1; omega
    rw [inv_totient_eq hd0, Finset.prod_one_add, Finset.mul_sum]
    have hsub : d.primeFactors.powerset ⊆ P.powerset := by
      apply Finset.powerset_mono.2
      intro p hp
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hp).one_le, ?_⟩,
        Nat.prime_of_mem_primeFactors hp⟩
      exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_primeFactors hp))
        (Finset.mem_Icc.1 hd).2
    calc ∑ S ∈ d.primeFactors.powerset, (d : ℝ)⁻¹ * ∏ p ∈ S, ((p : ℝ) - 1)⁻¹
        = ∑ S ∈ d.primeFactors.powerset,
            if (∏ p ∈ S, p) ∣ d then g S * (d : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          have hdvd : (∏ p ∈ S, p) ∣ d := by
            have hS' := Finset.mem_powerset.1 hS
            exact Finset.prod_primes_dvd d
              (fun p hp => (Nat.prime_of_mem_primeFactors (hS' hp)).prime)
              (fun p hp => Nat.dvd_of_mem_primeFactors (hS' hp))
          rw [if_pos hdvd, hg, mul_comm]
      _ ≤ ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ d then g S * (d : ℝ)⁻¹ else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S hS _ => ?_)
          split_ifs
          · exact mul_nonneg (hgnn S hS) (inv_nonneg.2 (Nat.cast_nonneg d))
          · exact le_rfl
  -- step 2: swap and use the harmonic bound
  have step2 : ∀ S ∈ P.powerset,
      ∑ d ∈ Icc 1 N, (if (∏ p ∈ S, p) ∣ d then g S * (d : ℝ)⁻¹ else 0) ≤
        (1 + Real.log N) * ∏ p ∈ S, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
    intro S hS
    have hprime : ∀ p ∈ S, p.Prime := fun p hp =>
      (Finset.mem_filter.1 (Finset.mem_powerset.1 hS hp)).2
    have hm : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    calc g S * ∑ d ∈ (Icc 1 N).filter (fun d => (∏ p ∈ S, p) ∣ d), (d : ℝ)⁻¹
        ≤ g S * (((∏ p ∈ S, p : ℕ) : ℝ)⁻¹ * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_left (sum_inv_multiples_le hm) (hgnn S hS)
      _ = (1 + Real.log N) * ∏ p ∈ S, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
          rw [hg, Nat.cast_prod, ← Finset.prod_inv_distrib]
          simp only
          rw [show ∀ a b c : ℝ, a * (b * c) = c * (b * a) by intros; ring,
            ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl (fun p _ => ?_)
          rw [mul_inv]
  -- step 3: the Euler product
  have step3 : ∑ S ∈ P.powerset, ∏ p ∈ S, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ Real.exp 1 := by
    rw [← Finset.prod_one_add]
    have hle : ∏ p ∈ P, (1 + ((p : ℝ) * ((p : ℝ) - 1))⁻¹) ≤
        ∏ p ∈ P, Real.exp (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have := (Finset.mem_filter.1 hp).2.two_le
        have : (2 : ℝ) ≤ p := by exact_mod_cast this
        have : 0 ≤ ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := inv_nonneg.2 (by nlinarith)
        linarith
      · have := Real.add_one_le_exp (((p : ℝ) * ((p : ℝ) - 1))⁻¹)
        linarith
    refine le_trans hle ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      have : P = ∅ := by rw [hP]; rfl
      rw [this]; simp
    have hsub : P ⊆ Icc 2 N := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_Icc.2 ⟨hpp.two_le, (Finset.mem_Icc.1 hpI).2⟩
    calc ∑ p ∈ P, ((p : ℝ) * ((p : ℝ) - 1))⁻¹
        ≤ ∑ n ∈ Icc 2 N, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_)
          have := (Finset.mem_Icc.1 hn).1
          have : (2 : ℝ) ≤ n := by exact_mod_cast this
          exact inv_nonneg.2 (by nlinarith)
      _ = 1 - 1 / N := by
          rw [← sum_inv_mul_pred N hNpos]
          simp only [one_div]
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / N := by positivity
          linarith
  calc ∑ d ∈ Icc 1 N, (Nat.totient d : ℝ)⁻¹
      ≤ ∑ d ∈ Icc 1 N, ∑ S ∈ P.powerset,
          (if (∏ p ∈ S, p) ∣ d then g S * (d : ℝ)⁻¹ else 0) := Finset.sum_le_sum step1
    _ = ∑ S ∈ P.powerset, ∑ d ∈ Icc 1 N,
          (if (∏ p ∈ S, p) ∣ d then g S * (d : ℝ)⁻¹ else 0) := Finset.sum_comm
    _ ≤ ∑ S ∈ P.powerset, (1 + Real.log N) * ∏ p ∈ S, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ :=
          Finset.sum_le_sum step2
    _ = (1 + Real.log N) * ∑ S ∈ P.powerset, ∏ p ∈ S, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
          rw [Finset.mul_sum]
    _ ≤ (1 + Real.log N) * Real.exp 1 := mul_le_mul_of_nonneg_left step3 hlogN
    _ = Real.exp 1 * (1 + Real.log N) := by ring

/-- **T1c.** If `n ≠ 0` has at most `k` prime factors, each at least `N^α > 1`, then
`∑_{d ≤ N, (d,n) > 1} 1/φ(d) ≤ e k (1 + log N)/(N^α - 1)`. -/
theorem sum_inv_totient_not_coprime_le (N n k : ℕ) {α : ℝ} (hn : n ≠ 0)
    (hNα : 1 < (N : ℝ) ^ α) (hp : ∀ p ∈ n.primeFactors, (N : ℝ) ^ α ≤ p)
    (hk : n.primeFactors.card ≤ k) :
    ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Coprime n), (Nat.totient d : ℝ)⁻¹ ≤
      Real.exp 1 * k * (1 + Real.log N) / ((N : ℝ) ^ α - 1) := by
  classical
  set f : ℕ → ℝ := fun d => (Nat.totient d : ℝ)⁻¹ with hf
  have hf0 : ∀ d, 0 ≤ f d := fun d => inv_nonneg.2 (Nat.cast_nonneg _)
  have hD : 0 < (N : ℝ) ^ α - 1 := by linarith
  -- union bound over the prime factors of `n`
  have hA : ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Coprime n), f d ≤
      ∑ p ∈ n.primeFactors, ∑ d ∈ (Icc 1 N).filter (fun d => p ∣ d), f d := by
    calc ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Coprime n), f d
        ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Coprime n),
            ∑ p ∈ n.primeFactors, (if p ∣ d then f d else 0) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          obtain ⟨p, hpp, hpd, hpn⟩ :=
            Nat.Prime.not_coprime_iff_dvd.1 (Finset.mem_filter.1 hd).2
          have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpn, hn⟩
          calc f d = (if p ∣ d then f d else 0) := by rw [if_pos hpd]
            _ ≤ ∑ q ∈ n.primeFactors, (if q ∣ d then f d else 0) :=
                Finset.single_le_sum (f := fun q => if q ∣ d then f d else 0)
                  (fun q _ => by split_ifs <;> simp [hf0]) hpmem
      _ = ∑ p ∈ n.primeFactors, ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Coprime n),
            (if p ∣ d then f d else 0) := Finset.sum_comm
      _ ≤ ∑ p ∈ n.primeFactors, ∑ d ∈ Icc 1 N, (if p ∣ d then f d else 0) := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun d _ _ => by split_ifs <;> simp [hf0])
      _ = ∑ p ∈ n.primeFactors, ∑ d ∈ (Icc 1 N).filter (fun d => p ∣ d), f d := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.sum_filter]
  -- each prime: `∑_{p ∣ d} 1/φ(d) ≤ e(1+log N)/(p-1)`
  have hB : ∀ p ∈ n.primeFactors, ∑ d ∈ (Icc 1 N).filter (fun d => p ∣ d), f d ≤
      Real.exp 1 * (1 + Real.log N) / ((p : ℝ) - 1) := by
    intro p hpmem
    have hpp := Nat.prime_of_mem_primeFactors hpmem
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [sum_filter_dvd_Icc hpp.pos]
    calc ∑ j ∈ Icc 1 (N / p), f (p * j)
        ≤ ∑ j ∈ Icc 1 (N / p), ((p : ℝ) - 1)⁻¹ * f j := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj1 : 0 < j := (Finset.mem_Icc.1 hj).1
          have hφj : (0 : ℝ) < Nat.totient j := by exact_mod_cast Nat.totient_pos.2 hj1
          have hge := totient_prime_mul_ge (j := j) hpp
          have hge' : ((p : ℝ) - 1) * Nat.totient j ≤ Nat.totient (p * j) := by
            have := (Nat.cast_le (α := ℝ)).2 hge
            rwa [Nat.cast_mul, Nat.cast_sub hpp.one_le, Nat.cast_one] at this
          simp only [hf]
          rw [← mul_inv]
          exact inv_anti₀ (mul_pos hp1 hφj) hge'
      _ = ((p : ℝ) - 1)⁻¹ * ∑ j ∈ Icc 1 (N / p), f j := by rw [Finset.mul_sum]
      _ ≤ ((p : ℝ) - 1)⁻¹ * ∑ j ∈ Icc 1 N, f j := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hp1.le)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf0 j)
          intro j hj
          rw [Finset.mem_Icc] at hj ⊢
          exact ⟨hj.1, le_trans hj.2 (Nat.div_le_self N p)⟩
      _ ≤ ((p : ℝ) - 1)⁻¹ * (Real.exp 1 * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le N) (inv_nonneg.2 hp1.le)
      _ = Real.exp 1 * (1 + Real.log N) / ((p : ℝ) - 1) := by ring
  -- each `1/(p-1) ≤ 1/(N^α - 1)`
  have hlogN : 0 ≤ 1 + Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hE : 0 ≤ Real.exp 1 * (1 + Real.log N) := mul_nonneg (Real.exp_pos 1).le hlogN
  calc ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Coprime n), f d
      ≤ ∑ p ∈ n.primeFactors, Real.exp 1 * (1 + Real.log N) / ((p : ℝ) - 1) :=
        le_trans hA (Finset.sum_le_sum hB)
    _ ≤ ∑ _p ∈ n.primeFactors, Real.exp 1 * (1 + Real.log N) / ((N : ℝ) ^ α - 1) := by
        refine Finset.sum_le_sum (fun p hpmem => ?_)
        apply div_le_div_of_nonneg_left hE hD
        linarith [hp p hpmem]
    _ = n.primeFactors.card * (Real.exp 1 * (1 + Real.log N) / ((N : ℝ) ^ α - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * (Real.exp 1 * (1 + Real.log N) / ((N : ℝ) ^ α - 1)) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        exact div_nonneg hE hD.le
    _ = Real.exp 1 * k * (1 + Real.log N) / ((N : ℝ) ^ α - 1) := by ring

/-! ## T12b and T11: the unit, square and `p ∣ N` exceptions -/

/-- `H_N ≥ N/(2 L²)`. -/
theorem H_ge (N : ℕ) : (N : ℝ) / (2 * Real.log N ^ 2) ≤ H N := by
  unfold H
  have hC : (1 / 2 : ℝ) ≤ CN N := le_trans half_le_C2 (C2_le_CN N)
  rcases eq_or_ne (Real.log N) 0 with h0 | h0
  · rw [h0]; simp
  have hL2 : 0 < Real.log N ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hL2]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hN hL2.le)]

set_option exponentiation.threshold 1000 in
/-- `exp(a L) ≥ 10^{303} L²` for `a = 417/5000`, `L ≥ 10^4`. -/
theorem exp_aL_ge {L : ℝ} (hL : 10000 ≤ L) :
    (10 : ℝ) ^ 303 * L ^ 2 ≤ Real.exp (417 / 5000 * L) := by
  have hsplit : Real.exp (417 / 5000 * L) =
      Real.exp ((417 / 5000 - 1 / 240) * L) * Real.exp (L / 240) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : (10 : ℝ) ^ 307 ≤ Real.exp ((417 / 5000 - 1 / 240) * L) := by
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hp : (10 : ℝ) ^ 307 ≤ (27 / 10) ^ 792 := by norm_num
    have hpow : ((27 / 10 : ℝ)) ^ 792 ≤ Real.exp 1 ^ 792 := pow_le_pow_left₀ (by norm_num) he 792
    rw [← Real.exp_nat_mul] at hpow
    have hmono : Real.exp ((792 : ℕ) * 1) ≤ Real.exp ((417 / 5000 - 1 / 240) * L) := by
      apply Real.exp_le_exp.2; push_cast; nlinarith
    linarith
  have h2 : L ^ 2 / 10 ^ 4 ≤ Real.exp (L / 240) := by
    have := Real.pow_div_factorial_le_exp (L / 240) (by linarith) 3
    have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf] at this
    have : L ^ 2 / 10 ^ 4 ≤ (L / 240) ^ 3 / 6 := by
      rw [div_pow, div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      have : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
      nlinarith
    linarith
  rw [hsplit]
  have hL2 : 0 ≤ L ^ 2 / 10 ^ 4 := by positivity
  calc (10 : ℝ) ^ 303 * L ^ 2 = 10 ^ 307 * (L ^ 2 / 10 ^ 4) := by ring
    _ ≤ Real.exp ((417 / 5000 - 1 / 240) * L) * Real.exp (L / 240) :=
        mul_le_mul h1 h2 hL2 (Real.exp_pos _).le

/-- Symbolic core of T12b: if `E ≥ 1000 c L²`, `N ≥ E ≥ 2` and `H ≥ N/(2L²)`, then
`1 + 59N/(4(E-1)) < H/c`. -/
theorem t12b_aux {N E L c H : ℝ} (hc : 0 < c) (hL2 : 0 < L ^ 2) (hE : 1000 * c * L ^ 2 ≤ E)
    (hNE : E ≤ N) (hE2 : 2 ≤ E) (hH : N / (2 * L ^ 2) ≤ H) :
    1 + 59 * N / (4 * (E - 1)) < 1 / c * H := by
  have hcL : 0 < c * L ^ 2 := mul_pos hc hL2
  have hN0 : 0 < N := by linarith
  have hEpos : 0 < E := by linarith
  have hfrac : 59 * N / (4 * (E - 1)) ≤ 59 * N / (2 * E) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have h1 : 59 * N / (2 * E) ≤ N / (4 * (c * L ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 236 * (c * L ^ 2) ≤ 2 * E := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hN0.le]
  have h2 : 1 < N / (4 * (c * L ^ 2)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have h3 : N / (4 * (c * L ^ 2)) + N / (4 * (c * L ^ 2)) = 1 / c * (N / (2 * L ^ 2)) := by
    field_simp; ring
  have h4 : 1 / c * (N / (2 * L ^ 2)) ≤ 1 / c * H :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  linarith

/-- **T12b.** The unit and non-squarefree exceptions at the original root:
`1 + 59N/(4(N^a-1)) < 10^{-300} H_N` for `a = 417/5000` and `L = log N ≥ 10000`. -/
theorem unit_nonsquarefree_exception {N : ℕ} (hL : 10000 ≤ Real.log N) :
    1 + 59 * (N : ℝ) / (4 * ((N : ℝ) ^ (417 / 5000 : ℝ) - 1)) <
      1 / 10 ^ 300 * H N := by
  have hkey : 1000 * (10 : ℝ) ^ 300 * Real.log N ^ 2 ≤ Real.exp (417 / 5000 * Real.log N) := by
    have e : (1000 : ℝ) * 10 ^ 300 = 10 ^ 303 := by
      rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, ← pow_add]
    rw [e]; exact exp_aL_ge hL
  have hc1 : (1 : ℝ) ≤ 10 ^ 300 := one_le_pow₀ (by norm_num)
  generalize (10 : ℝ) ^ 300 = c at hkey hc1 ⊢
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have hNexp : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNpos).symm
  have hNa : (N : ℝ) ^ (417 / 5000 : ℝ) = Real.exp (417 / 5000 * Real.log N) := by
    rw [Real.rpow_def_of_pos hNpos]; ring_nf
  have hL2 : 0 < Real.log N ^ 2 := by positivity
  have hE2 : 2 ≤ Real.exp (417 / 5000 * Real.log N) := by
    have h1 : 1 ≤ Real.log N ^ 2 := by nlinarith
    have : (2 : ℝ) ≤ 1000 * c * Real.log N ^ 2 := by
      have := mul_le_mul hc1 h1 zero_le_one (by linarith)
      nlinarith
    linarith
  have hNE : Real.exp (417 / 5000 * Real.log N) ≤ N := by
    conv_rhs => rw [hNexp]
    apply Real.exp_le_exp.2; nlinarith
  rw [hNa]
  exact t12b_aux (by linarith) hL2 hkey hNE hE2 (H_ge N)

/-- `10^n ≤ exp(3n)`. -/
theorem ten_pow_le_exp (n : ℕ) : (10 : ℝ) ^ n ≤ Real.exp (3 * n) := by
  have h3 : (10 : ℝ) ≤ Real.exp 3 := by
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have : (27 / 10 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
    rw [← Real.exp_nat_mul] at this
    norm_num at this ⊢
    linarith
  calc (10 : ℝ) ^ n ≤ Real.exp 3 ^ n := pow_le_pow_left₀ (by norm_num) h3 n
    _ = Real.exp (3 * n) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The deep constant `8·10^{9000}·10^{1900}(2·10^{320})^{900} ≤ e^{900000}`. -/
theorem deep_const_le :
    8 * (10 : ℝ) ^ 9000 * ((10 : ℝ) ^ 1900 * (2 * (10 : ℝ) ^ 320) ^ 900) ≤
      Real.exp 900000 := by
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have := ten_pow_le_exp 1; norm_num at this; linarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have a1 := ten_pow_le_exp 9000
  have a2 := ten_pow_le_exp 1900
  have a3 := ten_pow_le_exp 320
  have a4 : 2 * (10 : ℝ) ^ 320 ≤ Real.exp 1 * Real.exp (3 * (320 : ℕ)) :=
    mul_le_mul h2 a3 (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add] at a4
  have a5 : (2 * (10 : ℝ) ^ 320) ^ 900 ≤ Real.exp (1 + 3 * (320 : ℕ)) ^ 900 :=
    pow_le_pow_left₀ (by positivity) a4 900
  rw [← Real.exp_nat_mul] at a5
  have b1 : (10 : ℝ) ^ 1900 * (2 * (10 : ℝ) ^ 320) ^ 900 ≤
      Real.exp (3 * (1900 : ℕ)) * Real.exp ((900 : ℕ) * (1 + 3 * (320 : ℕ))) :=
    mul_le_mul a2 a5 (by positivity) (Real.exp_pos _).le
  have b2 : 8 * (10 : ℝ) ^ 9000 ≤ Real.exp 3 * Real.exp (3 * (9000 : ℕ)) :=
    mul_le_mul h8 a1 (by positivity) (Real.exp_pos _).le
  have b3 := mul_le_mul b2 b1 (by positivity) (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at b3
  refine le_trans b3 (Real.exp_le_exp.2 ?_)
  push_cast
  norm_num

/-- Symbolic core of T11. -/
theorem t11_aux {N E L K c H : ℝ} (hK : 0 < K) (hc : 0 < c) (hL1 : 1 ≤ L)
    (hGL2 : 8 * c * K * L ^ 2 ≤ E) (hGL3 : 8 * c * K * L ^ 3 < N) (hE2 : 2 ≤ E)
    (hlog2 : L / Real.log 2 ≤ 2 * L) (hH : N / (2 * L ^ 2) ≤ H) :
    K * (L / Real.log 2 + N / (E - 1)) < 1 / c * H := by
  have hLsq : 0 < L ^ 2 := by positivity
  have hEpos : 0 < E := by linarith
  have hNpos : 0 < N := by
    have : 0 < 8 * c * K * L ^ 3 := by positivity
    linarith
  have hNE : N / (E - 1) ≤ 2 * N / E := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hP1 : K * (2 * L) < 1 / c * (N / (4 * L ^ 2)) := by
    rw [show 1 / c * (N / (4 * L ^ 2)) = N / (4 * c * L ^ 2) by field_simp,
      lt_div_iff₀ (by positivity)]
    have : K * (2 * L) * (4 * c * L ^ 2) = 8 * c * K * L ^ 3 := by ring
    linarith
  have hP2 : K * (2 * N / E) ≤ 1 / c * (N / (4 * L ^ 2)) := by
    rw [show K * (2 * N / E) = N * (2 * K / E) by ring,
      show 1 / c * (N / (4 * L ^ 2)) = N * (1 / (4 * c * L ^ 2)) by field_simp]
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    rw [div_le_div_iff₀ hEpos (by positivity)]
    have : 2 * K * (4 * c * L ^ 2) = 8 * c * K * L ^ 2 := by ring
    linarith
  have hHH : 1 / c * (N / (2 * L ^ 2)) ≤ 1 / c * H :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hsplit : 1 / c * (N / (4 * L ^ 2)) + 1 / c * (N / (4 * L ^ 2)) =
      1 / c * (N / (2 * L ^ 2)) := by field_simp; ring
  calc K * (L / Real.log 2 + N / (E - 1)) ≤ K * (2 * L + 2 * N / E) := by
        apply mul_le_mul_of_nonneg_left _ hK.le; linarith
    _ = K * (2 * L) + K * (2 * N / E) := by ring
    _ < 1 / c * H := by linarith

/-- `900001 + 3 log L ≤ L/t` once `√L ≥ 10^{30} t`, `t ≥ 1`. -/
theorem tauL_aux {L t : ℝ} (ht : 1 ≤ t) (hs : t * 10 ^ 30 ≤ Real.sqrt L) :
    900001 + 3 * Real.log L ≤ L / t := by
  have hs1 : (1 : ℝ) ≤ Real.sqrt L := by nlinarith
  have hsL : 0 < Real.sqrt L := by linarith
  have hL0 : 0 < L := by
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 h)] at hsL
    exact lt_irrefl 0 hsL
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      rw [Real.log_sqrt hL0.le]; ring
    have h2 := Real.log_le_sub_one_of_pos hsL
    linarith
  have hLss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have h30 : (10 : ℝ) ^ 30 ≤ Real.sqrt L / t := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have : L / t = Real.sqrt L * (Real.sqrt L / t) := by
    rw [← mul_div_assoc, hLss]
  rw [this]
  have h10 : (10 : ℝ) ^ 30 = 1000000000000000000000000000000 := by norm_num
  rw [h10] at h30
  nlinarith

set_option linter.constructorNameAsVariable false in
/-- **T11, deep column.** With `τ = 10^{-320}`, on `log N ≥ 10^{700}`:
`10^{1900}(2/τ)^{900}(L/log 2 + N/(N^τ - 1)) < 10^{-9000} H_N`. -/
theorem squares_pDivN_deep {N : ℕ} (hL : (10 : ℝ) ^ 700 ≤ Real.log N) :
    (10 : ℝ) ^ 1900 * (2 / (1 / 10 ^ 320)) ^ 900 *
        (Real.log N / Real.log 2 + N / ((N : ℝ) ^ (1 / 10 ^ 320 : ℝ) - 1)) <
      1 / 10 ^ 9000 * H N := by
  have hG := deep_const_le
  have hL1 : (1 : ℝ) ≤ Real.log N := le_trans (one_le_pow₀ (by norm_num)) hL
  have hs : (10 : ℝ) ^ 320 * 10 ^ 30 ≤ Real.sqrt (Real.log N) := by
    rw [← pow_add, Real.le_sqrt (by positivity) (by linarith only [hL1]), ← pow_mul]
    exact hL
  have ht1 : (1 : ℝ) ≤ 10 ^ 320 := one_le_pow₀ (by norm_num)
  have hc1 : (1 : ℝ) ≤ 10 ^ 9000 := one_le_pow₀ (by norm_num)
  have hK1 : (1 : ℝ) ≤ 10 ^ 1900 := one_le_pow₀ (by norm_num)
  have h2τ : (2 / (1 / 10 ^ 320) : ℝ) = 2 * 10 ^ 320 := by rw [one_div, div_inv_eq_mul]
  rw [h2τ]
  clear hL h2τ
  generalize (10 : ℝ) ^ 320 = t at hG hs ht1 ⊢
  generalize (10 : ℝ) ^ 1900 = a at hG hK1 ⊢
  generalize (10 : ℝ) ^ 9000 = c at hG hc1 ⊢
  set L := Real.log N with hLdef
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h0 : L = 0 := by rw [hLdef, h, Nat.cast_zero, Real.log_zero]
      linarith only [h0, hL1]
    · exact_mod_cast h
  have hNexp : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  have hNτ : (N : ℝ) ^ (1 / t) = Real.exp (L / t) := by
    rw [Real.rpow_def_of_pos hNpos, ← hLdef]; ring_nf
  rw [hNτ]
  have hKpos : 0 < a * (2 * t) ^ 900 := by
    have : 0 < t := by linarith
    positivity
  have hK1' : 1 ≤ a * (2 * t) ^ 900 :=
    one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ (by linarith))
  generalize a * (2 * t) ^ 900 = K at hG hKpos hK1' ⊢
  have hcpos : 0 < c := by linarith
  have hG' : 8 * c * K ≤ Real.exp 900000 := by linarith
  have hτL := tauL_aux ht1 hs
  have hτle : L / t ≤ L := div_le_self (by linarith) ht1
  have hlogLnn : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hL2 : L ^ 2 ≤ Real.exp (2 * Real.log L) := by
    rw [show 2 * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hL3 : L ^ 3 ≤ Real.exp (3 * Real.log L) := by
    rw [show 3 * Real.log L = ((3 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hGL2 : 8 * c * K * L ^ 2 ≤ Real.exp (L / t) := by
    calc 8 * c * K * L ^ 2 ≤ Real.exp 900000 * Real.exp (2 * Real.log L) :=
          mul_le_mul hG' hL2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (900000 + 2 * Real.log L) := by rw [← Real.exp_add]
      _ ≤ Real.exp (L / t) := Real.exp_le_exp.2 (by linarith)
  have hGL3 : 8 * c * K * L ^ 3 < N := by
    calc 8 * c * K * L ^ 3 ≤ Real.exp 900000 * Real.exp (3 * Real.log L) :=
          mul_le_mul hG' hL3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (900000 + 3 * Real.log L) := by rw [← Real.exp_add]
      _ < Real.exp L := Real.exp_lt_exp.2 (by linarith)
      _ = N := hNexp.symm
  have hE2 : 2 ≤ Real.exp (L / t) := by
    have hL21 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    have h1 : 1 ≤ c * K := one_le_mul_of_one_le_of_one_le hc1 hK1'
    have h2 : 1 ≤ c * K * L ^ 2 := one_le_mul_of_one_le_of_one_le h1 hL21
    have : (8 : ℝ) ≤ 8 * c * K * L ^ 2 := by nlinarith
    linarith
  have hlog2 : L / Real.log 2 ≤ 2 * L := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hH := H_ge N
  rw [← hLdef] at hH
  exact t11_aux hKpos hcpos hL1 hGL2 hGL3 hE2 hlog2 hH

/-- On the deep half-line `N ≥ E_7(14000)`: `log N ≥ 10^{700}`. -/
theorem log_ge_of_E7 {N : ℕ} (hN : E 7 14000 ≤ N) : (10 : ℝ) ^ 700 ≤ Real.log N := by
  have h1 := log_gt_E6 hN
  have h2 : E 1 13999 ≤ E 6 13999 := E_mono_index (by norm_num) _
  have h3 : ((E 1 13999 : ℕ) : ℝ) = (10 : ℝ) ^ 13999 := by rw [E_one]; push_cast; rfl
  have h4 : (10 : ℝ) ^ 700 ≤ (10 : ℝ) ^ 13999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h5 : ((E 1 13999 : ℕ) : ℝ) ≤ (E 6 13999 : ℝ) := by exact_mod_cast h2
  rw [h3] at h5
  exact le_trans h4 (le_trans h5 h1.le)

/-- On the deep half-line `N ≥ E_7(14000)`: `log N ≥ 10^4`. -/
theorem log_ge_10000_of_E7 {N : ℕ} (hN : E 7 14000 ≤ N) : (10000 : ℝ) ≤ Real.log N := by
  have h := log_ge_of_E7 hN
  have h4 : (10000 : ℝ) ≤ (10 : ℝ) ^ 700 := by
    rw [show (10000 : ℝ) = 10 ^ 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact le_trans h4 h

set_option maxRecDepth 200000 in
/-- **T11, deep column, on the deep half-line `N ≥ E_7(14000)`.** -/
theorem squares_pDivN_deep_of_E7 {N : ℕ} (hN : E 7 14000 ≤ N) :
    (10 : ℝ) ^ 1900 * (2 / (1 / 10 ^ 320)) ^ 900 *
        (Real.log N / Real.log 2 + N / ((N : ℝ) ^ (1 / 10 ^ 320 : ℝ) - 1)) <
      1 / 10 ^ 9000 * H N :=
  squares_pDivN_deep (N := N) (log_ge_of_E7 hN)

set_option maxRecDepth 20000 in
/-- **T12b on the deep half-line.** -/
theorem unit_nonsquarefree_exception_of_E7 {N : ℕ} (hN : E 7 14000 ≤ N) :
    1 + 59 * (N : ℝ) / (4 * ((N : ℝ) ^ (417 / 5000 : ℝ) - 1)) < 1 / 10 ^ 300 * H N :=
  unit_nonsquarefree_exception (N := N) (log_ge_10000_of_E7 hN)

end GoldbachBelowTwo.Distribution.Elementary
