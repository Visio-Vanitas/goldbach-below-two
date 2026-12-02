import GoldbachBelowTwo.Distribution.Statements
import GoldbachBelowTwo.External.Spectral.KernelPremise

/-!
# WP-8: theorem-level split of Prop. `dist-local` (Chan Prop. 3.2, effective)

```
SpectralPremises (Weil + SpectralData: Kuznetsov ∞/1, Hecke, Kim–Sarnak, Deligne, large sieves)
   │  SpectralToKernelPremise        [residual R1: real analysis + bookkeeping, kernel.md]
   ▼
ConsumedSpectral (Weil + explicit kernel bound kernel.md (1)–(2))
   │  DispersionMajorantPremise      [residual R2: Chan App. A dispersion, medium.md (1)–(10),
   ▼                                    divisor.md, coprime.md, phase.md; uses dist-aux]
∀ parameters, ChanMajorant σ κ c₀ A B   (|conv|·L^A/x ≤ ∑ classified monomials in t = log log x)
   │  ChanMajorant.toStatement       [PROVED here: medium.md (11), four threshold classes]
   ▼
DistLocalStatement σ κ c₀ A B t₀  ⟹  DistLocalPremise   (distLocal_of_spectral, PROVED)
```

Proved here:
* `MonoTerm.eval_le`: every valid monomial is `≤ 1/m₀` beyond its class threshold (the table
  before `medium.md` (11); uses `Threshold.lean`).
* `DistRanges.one_lt_x`: the range conditions force `x > 1` once `log log x ≥ 1`.
* `ChanMajorant.toStatement`: a classified monomial majorant gives `DistLocalStatement` at the
  explicit `t₀ = max(t_base, 1, thresholds)` — this is `medium.md` (11).
* `threshold_le_uniform`, `ChanMajorant.toStatement_uniform`: with the class data recorded
  in `medium-review.md` (`b₃ ≤ 100`, `d ≤ 1000`, positive `a₁ ≥ a_min` (`= σ/12` there),
  `g ≥ 1/2`, `j₂ ≥ 1`, negative `b₁ ≤ -1/4`, `|b₁| ≤ B₁`, `log(m₀C) ≤ K₀`), a single explicit
  threshold `T_unif(a_min, B₁, K₀)` works for every term.
* `distLocal_of_consumed`, `distLocal_of_spectral`: the assembly.
-/

open Real

namespace GoldbachBelowTwo.Distribution.SpectralSplit

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Spectral

/-! ### Monomials and their thresholds (`medium.md` (11)) -/

/-- A monomial `C exp{b₁t + b₃t³ + d eᵗ/t − a₁eᵗ − g eᵗ/t³ − j₂t²}`. -/
structure MonoTerm where
  C : ℝ
  b₁ : ℝ
  b₃ : ℝ
  d : ℝ
  a₁ : ℝ
  g : ℝ
  j₂ : ℝ

noncomputable def MonoTerm.eval (τ : MonoTerm) (t : ℝ) : ℝ :=
  monomial τ.C τ.b₁ τ.b₃ τ.d τ.a₁ τ.g τ.j₂ t

/-- The admissible shapes: positive coefficient, nonnegative exponents except `b₁`, and one of
the four classes (length/spectral/equal-product saving; pure rough saving; smoothing saving;
pure logarithmic saving). -/
def MonoTerm.Valid (τ : MonoTerm) : Prop :=
  0 < τ.C ∧ 0 ≤ τ.b₃ ∧ 0 ≤ τ.d ∧ 0 ≤ τ.a₁ ∧ 0 ≤ τ.g ∧ 0 ≤ τ.j₂ ∧
    (0 < τ.a₁ ∨ (0 < τ.g ∧ τ.d = 0) ∨ (0 < τ.j₂ ∧ τ.b₃ = 0 ∧ τ.d = 0) ∨
      (τ.b₁ < 0 ∧ τ.b₃ = 0 ∧ τ.d = 0))

open Classical in
/-- The first applicable threshold of the table before `medium.md` (11). -/
noncomputable def MonoTerm.threshold (m₀ : ℝ) (τ : MonoTerm) : ℝ :=
  if 0 < τ.a₁ then max (2 * τ.d / τ.a₁) (48 * Kmono m₀ τ.C τ.b₁ τ.b₃ / τ.a₁)
  else if 0 < τ.g ∧ τ.d = 0 then 5040 * Kmono m₀ τ.C τ.b₁ τ.b₃ / τ.g
  else if 0 < τ.j₂ ∧ τ.b₃ = 0 ∧ τ.d = 0 then Kmono m₀ τ.C τ.b₁ 0 / τ.j₂
  else max 0 (Real.log (m₀ * τ.C)) / (-τ.b₁)

theorem MonoTerm.eval_le (τ : MonoTerm) (hτ : τ.Valid) {m₀ t : ℝ} (hm : 0 < m₀) (ht : 1 ≤ t)
    (hth : τ.threshold m₀ ≤ t) : τ.eval t ≤ 1 / m₀ := by
  obtain ⟨hC, hb₃, hd, ha, hg, hj, hcase⟩ := hτ
  unfold MonoTerm.threshold at hth
  unfold MonoTerm.eval
  split_ifs at hth with h1 h2 h3
  · exact monomial_le_case_length hm hC hb₃ hd h1 hg hj ht (le_trans (le_max_left _ _) hth)
      (le_trans (le_max_right _ _) hth)
  · obtain ⟨hg', hd0⟩ := h2
    rw [hd0]
    exact monomial_le_case_rough hm hC hb₃ ha hg' hj ht hth
  · obtain ⟨hj', hb0, hd0⟩ := h3
    rw [hb0, hd0]
    exact monomial_le_case_smooth hm hC ha hg hj' ht hth
  · have hlog : τ.b₁ < 0 ∧ τ.b₃ = 0 ∧ τ.d = 0 := by
      rcases hcase with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact h
    obtain ⟨hb, hb0, hd0⟩ := hlog
    rw [hb0, hd0]
    exact monomial_le_case_log hm hC hb ha hg hj (by linarith) hth

theorem le_foldr_max_of_mem {l : List ℝ} {a : ℝ} (init : ℝ) (h : a ∈ l) :
    a ≤ l.foldr max init := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

theorem init_le_foldr_max (l : List ℝ) (init : ℝ) : init ≤ l.foldr max init := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons]; exact le_trans ih (le_max_right _ _)

theorem foldr_max_le {l : List ℝ} {init T : ℝ} (h : ∀ a ∈ l, a ≤ T) :
    l.foldr max init ≤ max init T := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    refine max_le (le_trans (h x (by simp)) (le_max_right _ _)) ?_
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Summing: if each term of a list is `≤ 1/length`, the sum is `≤ 1`. -/
theorem list_sum_le_one (L : List MonoTerm) (t : ℝ)
    (h : ∀ τ ∈ L, τ.eval t ≤ 1 / (L.length : ℝ)) :
    (L.map (fun τ => τ.eval t)).sum ≤ 1 := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · rw [List.length_eq_zero_iff.1 h0]; simp
  · have hle := List.sum_le_card_nsmul (L.map (fun τ => τ.eval t)) (1 / (L.length : ℝ))
      (fun x hx => by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hx
        exact h τ hτ)
    rw [List.length_map, nsmul_eq_mul] at hle
    have : (L.length : ℝ) * (1 / (L.length : ℝ)) = 1 := by
      have : (0 : ℝ) < L.length := by exact_mod_cast hpos
      field_simp
    linarith

/-! ### `x > 1` from the range conditions -/

theorem DistRanges.one_lt_x {σ κ c₀ x U V Q S R : ℝ} {N : ℕ}
    (h : DistRanges σ κ c₀ N x U V Q S R) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hκ2 : κ < 1 / 2)
    (ht : 1 ≤ Real.log (Real.log x)) : 1 < x := by
  by_contra hx
  have hx' : x ≤ 1 := not_lt.1 hx
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · have hcos : Real.cos ((1 + κ) * Real.pi) < 0 := by
      rw [show (1 + κ) * Real.pi = κ * Real.pi + Real.pi by ring, Real.cos_add_pi]
      have : 0 < Real.cos (κ * Real.pi) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> nlinarith [Real.pi_pos]
      linarith
    have hpow : x ^ (1 + κ) < 0 := by
      rw [Real.rpow_def_of_neg hneg]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) hcos
    have := h.hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · rw [hzero, Real.log_zero, Real.log_zero] at ht
    linarith
  · rcases eq_or_lt_of_le hx' with h1 | h1
    · rw [h1, Real.log_one, Real.log_zero] at ht
      linarith
    · have hlt : x ^ (1 + κ) < 1 := Real.rpow_lt_one hpos.le h1 (by linarith)
      have hN1 : (N : ℝ) < 1 := lt_of_le_of_lt h.hN hlt
      have hN0 : N = 0 := by
        have : N < 1 := by exact_mod_cast hN1
        omega
      have := h.hc₀
      rw [hN0, Nat.cast_zero] at this
      have : 0 < c₀ * x := mul_pos hc₀ hpos
      linarith

/-! ### The classified majorant and `medium.md` (11) -/

/-- **A classified monomial majorant for Prop. `dist-local`** (the output of `medium.md`
(1)–(10) after multiplying by `(log x)^A` and expanding): for every admissible input with
`log log x ≥ t_base`, `|conv| ≤ x (log x)^{-A} ∑_τ τ(log log x)`. -/
structure ChanMajorant (σ κ c₀ A B : ℝ) where
  terms : List MonoTerm
  valid : ∀ τ ∈ terms, τ.Valid
  tbase : ℝ
  bound : ∀ (N : ℕ) (x U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
    DistRanges σ κ c₀ N x U V Q S R → tbase ≤ Real.log (Real.log x) → 1 < x →
    DistSequences N x U B (auxPrecision A B) α β γ₁ γ₂ γ₃ →
    |localConvolution N U V Q S R α β γ₁ γ₂ γ₃| ≤
      x * Real.log x ^ (-A) * (terms.map (fun τ => τ.eval (Real.log (Real.log x)))).sum

/-- The explicit local threshold `t₀ = max(t_base, 1, thresholds)` (`medium.md` (11)). -/
noncomputable def ChanMajorant.t₀ {σ κ c₀ A B : ℝ} (M : ChanMajorant σ κ c₀ A B) : ℝ :=
  (M.terms.map (fun τ => τ.threshold M.terms.length)).foldr max (max M.tbase 1)

/-- **`medium.md` (11), proved:** a classified majorant gives Prop. `dist-local` at `t₀`. -/
theorem ChanMajorant.toStatement {σ κ c₀ A B : ℝ} (M : ChanMajorant σ κ c₀ A B)
    (hc₀ : 0 < c₀) (hκ : 0 < κ) (hκ2 : κ < 1 / 2) :
    DistLocalStatement σ κ c₀ A B M.t₀ := by
  intro N x U V Q S R α β γ₁ γ₂ γ₃ hR ht hS
  have hinit := init_le_foldr_max (M.terms.map (fun τ => τ.threshold M.terms.length))
    (max M.tbase 1)
  have ht0 : M.t₀ ≤ Real.log (Real.log x) := ht
  unfold ChanMajorant.t₀ at ht0
  have hbase : M.tbase ≤ Real.log (Real.log x) :=
    le_trans (le_trans (le_max_left _ _) hinit) ht0
  have h1 : 1 ≤ Real.log (Real.log x) := le_trans (le_trans (le_max_right _ _) hinit) ht0
  have hx := DistRanges.one_lt_x hR hc₀ hκ hκ2 h1
  have hb := M.bound N x U V Q S R α β γ₁ γ₂ γ₃ hR hbase hx hS
  have hsum : (M.terms.map (fun τ => τ.eval (Real.log (Real.log x)))).sum ≤ 1 := by
    apply list_sum_le_one
    intro τ hτ
    have hpos : (0 : ℝ) < M.terms.length := by
      have : 0 < M.terms.length := List.length_pos_of_mem hτ
      exact_mod_cast this
    apply τ.eval_le (M.valid τ hτ) hpos h1
    exact le_trans (le_foldr_max_of_mem _ (List.mem_map.2 ⟨τ, hτ, rfl⟩)) ht0
  have hscale : 0 ≤ x * Real.log x ^ (-A) := by
    have : 0 < Real.log x := Real.log_pos hx
    positivity
  calc |localConvolution N U V Q S R α β γ₁ γ₂ γ₃|
      ≤ x * Real.log x ^ (-A) * (M.terms.map (fun τ => τ.eval (Real.log (Real.log x)))).sum := hb
    _ ≤ x * Real.log x ^ (-A) * 1 := mul_le_mul_of_nonneg_left hsum hscale
    _ = x * Real.log x ^ (-A) := mul_one _

/-- Monotonicity of `DistLocalStatement` in the threshold. -/
theorem DistLocalStatement.mono {σ κ c₀ A B t₀ t₁ : ℝ} (h : DistLocalStatement σ κ c₀ A B t₀)
    (ht : t₀ ≤ t₁) : DistLocalStatement σ κ c₀ A B t₁ :=
  fun N x U V Q S R α β γ₁ γ₂ γ₃ hR hx hS => h N x U V Q S R α β γ₁ γ₂ γ₃ hR (le_trans ht hx) hS

/-! ### Uniform threshold from the class data of `medium-review.md` -/

/-- The class data recorded in `medium-review.md` for the expanded majorant. There:
`a_min = δ/4 = σ/12`, `|b₁| < exp(10^46)`, `log(m₀C) ≤ exp(4·10^47)`, `m₀ ≤ 64`. -/
structure MajorantShape (L : List MonoTerm) (amin B1 K0 : ℝ) : Prop where
  b₃_le : ∀ τ ∈ L, τ.b₃ ≤ 100
  d_le : ∀ τ ∈ L, τ.d ≤ 1000
  b₁_abs : ∀ τ ∈ L, |τ.b₁| ≤ B1
  logC_le : ∀ τ ∈ L, Real.log (L.length * τ.C) ≤ K0
  a₁_ge : ∀ τ ∈ L, 0 < τ.a₁ → amin ≤ τ.a₁
  g_ge : ∀ τ ∈ L, 0 < τ.g → 1 / 2 ≤ τ.g
  j₂_ge : ∀ τ ∈ L, 0 < τ.j₂ → 1 ≤ τ.j₂
  b₁_neg : ∀ τ ∈ L, τ.b₁ < 0 → τ.b₁ ≤ -1 / 4

/-- `T_unif = max(2000/a_min, 48K/a_min, 10080K, 4K₀)` with `K = 101 + B₁ + K₀`. -/
noncomputable def Tunif (amin B1 K0 : ℝ) : ℝ :=
  max (2000 / amin) (max (48 * (101 + B1 + K0) / amin) (max (10080 * (101 + B1 + K0)) (4 * K0)))

theorem threshold_le_uniform {L : List MonoTerm} {amin B1 K0 : ℝ} (hS : MajorantShape L amin B1 K0)
    (hamin : 0 < amin) (hK0 : 0 ≤ K0) (τ : MonoTerm) (hτL : τ ∈ L) (hτ : τ.Valid) :
    τ.threshold L.length ≤ Tunif amin B1 K0 := by
  obtain ⟨hC, hb₃, hd, ha, hg, hj, hcase⟩ := hτ
  have hB1 : 0 ≤ B1 := le_trans (abs_nonneg _) (hS.b₁_abs τ hτL)
  have hKle : ∀ b₃ : ℝ, b₃ ≤ 100 → Kmono L.length τ.C τ.b₁ b₃ ≤ 101 + B1 + K0 := by
    intro b₃ h100
    unfold Kmono
    have e1 : max 0 τ.b₁ ≤ B1 := max_le hB1 (le_trans (le_abs_self _) (hS.b₁_abs τ hτL))
    have e2 : max 0 (Real.log (L.length * τ.C)) ≤ K0 := max_le hK0 (hS.logC_le τ hτL)
    linarith
  have hK0' : ∀ b₃ : ℝ, 0 ≤ b₃ → 0 ≤ Kmono L.length τ.C τ.b₁ b₃ := by
    intro b₃ h0; unfold Kmono
    have := le_max_left 0 τ.b₁
    have := le_max_left 0 (Real.log (L.length * τ.C))
    linarith
  have hKmax0 : 0 ≤ 101 + B1 + K0 := by linarith
  unfold MonoTerm.threshold Tunif
  split_ifs with h1 h2 h3
  · have hA := hS.a₁_ge τ hτL h1
    refine max_le ?_ ?_
    · refine le_trans ?_ (le_max_left _ _)
      exact div_le_div₀ (by norm_num) (by linarith [hS.d_le τ hτL]) hamin hA
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      exact div_le_div₀ (by linarith) (by linarith [hKle τ.b₃ (hS.b₃_le τ hτL)]) hamin hA
  · have hG := hS.g_ge τ hτL h2.1
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have : 5040 * Kmono L.length τ.C τ.b₁ τ.b₃ / τ.g ≤ 5040 * (101 + B1 + K0) / (1 / 2) :=
      div_le_div₀ (by linarith) (by linarith [hKle τ.b₃ (hS.b₃_le τ hτL)]) (by norm_num) hG
    linarith
  · have hJ := hS.j₂_ge τ hτL h3.1
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have : Kmono L.length τ.C τ.b₁ 0 / τ.j₂ ≤ (101 + B1 + K0) / 1 :=
      div_le_div₀ hKmax0 (hKle 0 (by norm_num)) (by norm_num) hJ
    linarith
  · have hb : τ.b₁ < 0 := by
      rcases hcase with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact h.1
    have hb4 := hS.b₁_neg τ hτL hb
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have : max 0 (Real.log (L.length * τ.C)) / (-τ.b₁) ≤ K0 / (1 / 4) :=
      div_le_div₀ hK0 (max_le hK0 (hS.logC_le τ hτL)) (by norm_num) (by linarith)
    linarith

/-- **Explicit threshold:** with the class data of `medium-review.md`, Prop. `dist-local` holds
at `t₀ = max(t_base, 1, T_unif(a_min, B₁, K₀))`. -/
theorem ChanMajorant.toStatement_uniform {σ κ c₀ A B amin B1 K0 : ℝ}
    (M : ChanMajorant σ κ c₀ A B) (hS : MajorantShape M.terms amin B1 K0)
    (hamin : 0 < amin) (hK0 : 0 ≤ K0) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hκ2 : κ < 1 / 2) :
    DistLocalStatement σ κ c₀ A B (max (max M.tbase 1) (Tunif amin B1 K0)) := by
  refine DistLocalStatement.mono (M.toStatement hc₀ hκ hκ2) ?_
  unfold ChanMajorant.t₀
  apply foldr_max_le
  intro a ha
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 ha
  exact threshold_le_uniform hS hamin hK0 τ hτ (M.valid τ hτ)

/-! ### Assembly -/

/-- **Residual R2 (dispersion; not formalised).** From the consumed spectral inputs, Chan's
Appendix A dispersion argument with the explicit bounds of `medium.md` (1)–(10),
`divisor.md`, `coprime.md`, `phase.md`, `multiplicity.md` produces, for every admissible
parameter set, a classified monomial majorant. The `dist-aux` input (GRH side) is a
hypothesis of the majorant's `bound` (through `DistSequences`). -/
def DispersionMajorantPremise : Prop :=
  ConsumedSpectral → ∀ σ κ c₀ A B : ℝ, 0 < σ → σ < 1 / 100 → 0 < κ → κ ≤ σ / 100 →
    0 < c₀ → c₀ ≤ 1 → 0 ≤ A → 0 ≤ B → Nonempty (ChanMajorant σ κ c₀ A B)

/-- **Prop. `dist-local` from the consumed spectral inputs and the dispersion residual.** -/
theorem distLocal_of_consumed (hC : ConsumedSpectral) (hD : DispersionMajorantPremise) :
    DistLocalPremise := by
  intro σ κ c₀ A B hσ hσ1 hκ hκσ hc₀ hc₀1 hA hB
  obtain ⟨M⟩ := hD hC σ κ c₀ A B hσ hσ1 hκ hκσ hc₀ hc₀1 hA hB
  exact ⟨M.t₀, M.toStatement hc₀ hκ (by linarith)⟩

/-- **`distLocal_of_spectral`.** The automorphic premises, residual R1
(`SpectralToKernelPremise`) and residual R2 (`DispersionMajorantPremise`) give
`DistLocalPremise`. -/
theorem distLocal_of_spectral (hS : SpectralPremises) (h1 : SpectralToKernelPremise)
    (h2 : DispersionMajorantPremise) : DistLocalPremise :=
  distLocal_of_consumed (consumedSpectral_of hS h1) h2

end GoldbachBelowTwo.Distribution.SpectralSplit
