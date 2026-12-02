import GoldbachBelowTwo.Analytic.AllEvenC2

/-!
# Squarefree large-sieve denominators and the local loss (paper §4.1, (ae:loss), conversion)

* `sqfreeSum g Q = ∑_{q ≤ Q squarefree} ∏_{ℓ ∣ q} g ℓ`;
  `Gstar Q` (generic weights `1` at `2`, `2/(ℓ-2)` at odd `ℓ`) and `GN N Q`
  (weight `1/(ℓ-1)` at odd `ℓ ∣ N`).
* Weight comparison: lowering the weight at finitely many primes from `g` to `g' ≤ g` costs at
  most the factor `∏ (1+g')/(1+g)` (split `A + g B`, `B ≤ A`).
* `card_primeFactors_gt_mul_log_le`: `#{ℓ ∣ N : ℓ > z} · log z ≤ log N`.
* (ae:loss) `GN N Q · V_N(z) ≥ G_*(Q) · v(z) · exp(-c/((z-2) log z))` for `log N ≤ c`, `z > 2`.
* Conversion: `V_N(z)/C_N ≥ v(z) exp(-c/((z-2) log z))`.
-/

open Real

namespace GoldbachBelowTwo

/-- `∑_{q ≤ Q, q squarefree} ∏_{ℓ ∣ q} g ℓ`. -/
noncomputable def sqfreeSum (g : ℕ → ℝ) (Q : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree, ∏ ℓ ∈ q.primeFactors, g ℓ

/-- Generic large-sieve weight: `1` at `2`, `2/(ℓ-2)` at odd primes. -/
noncomputable def gStar (ℓ : ℕ) : ℝ := if ℓ = 2 then 1 else 2 / ((ℓ : ℝ) - 2)

/-- Weight for `N`: `1` at `2`, `1/(ℓ-1)` at odd `ℓ ∣ N`, `2/(ℓ-2)` at other odd primes. -/
noncomputable def gN (N ℓ : ℕ) : ℝ :=
  if ℓ = 2 then 1 else if ℓ ∣ N then 1 / ((ℓ : ℝ) - 1) else 2 / ((ℓ : ℝ) - 2)

/-- The generic squarefree large-sieve denominator `G_*(Q)`. -/
noncomputable def Gstar (Q : ℝ) : ℝ := sqfreeSum gStar Q

/-- The large-sieve denominator `G_N(Q)`. -/
noncomputable def GN (N : ℕ) (Q : ℝ) : ℝ := sqfreeSum (gN N) Q

/-- `v(z) = ∏_{2 < ℓ ≤ z} (ℓ-2)/(ℓ-1)`. -/
noncomputable def vz (z : ℝ) : ℝ :=
  ∏ ℓ ∈ (Finset.Icc 3 ⌊z⌋₊).filter Nat.Prime, ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)

/-- `V_N(z) = ∏_{2 < ℓ ≤ z, ℓ ∤ N} (ℓ-2)/(ℓ-1)`. -/
noncomputable def VNz (N : ℕ) (z : ℝ) : ℝ :=
  ∏ ℓ ∈ ((Finset.Icc 3 ⌊z⌋₊).filter Nat.Prime).filter (fun ℓ => ¬ ℓ ∣ N),
    ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)

/-- The odd prime divisors of `N`. -/
def oddPF (N : ℕ) : Finset ℕ := N.primeFactors.filter (fun ℓ => 2 < ℓ)

/-- The local ratio `(ℓ-2)/(ℓ-1)`. -/
noncomputable def locRatio (ℓ : ℕ) : ℝ := ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)

/-! ### Splitting off one prime -/

section split

variable (ℓ : ℕ) (Q : ℝ)

/-- Squarefree `q ≤ Q` not divisible by `ℓ`. -/
noncomputable def sqfreeCoprime (Q : ℝ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊Q⌋₊).filter Squarefree).filter (fun q => ¬ ℓ ∣ q)

theorem sqfreeSum_split (g : ℕ → ℝ) (hℓ : ℓ.Prime) :
    sqfreeSum g Q = ∑ q ∈ sqfreeCoprime ℓ Q, ∏ p ∈ q.primeFactors, g p +
      g ℓ * ∑ q ∈ sqfreeCoprime ℓ (Q / ℓ), ∏ p ∈ q.primeFactors, g p := by
  classical
  unfold sqfreeSum sqfreeCoprime
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 ⌊Q⌋₊).filter Squarefree)
    (fun q => ¬ ℓ ∣ q)]
  congr 1
  rw [Finset.mul_sum]
  have hl0 : ℓ ≠ 0 := hℓ.ne_zero
  have hl1 : 1 < ℓ := hℓ.one_lt
  symm
  refine Finset.sum_nbij' (fun q => ℓ * q) (fun q => q / ℓ) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, hsq⟩, hnd⟩ := hq
    rw [Nat.floor_div_natCast] at h2
    refine ⟨⟨⟨by nlinarith, ?_⟩, ?_⟩, by simp⟩
    · have := (Nat.le_div_iff_mul_le hℓ.pos).mp h2
      linarith
    · rw [Nat.squarefree_mul_iff]
      exact ⟨(Nat.Prime.coprime_iff_not_dvd hℓ).mpr hnd, hℓ.squarefree, hsq⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc, not_not] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, hsq⟩, hd⟩ := hq
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m hℓ.pos]
    rw [Nat.squarefree_mul_iff] at hsq
    refine ⟨⟨⟨?_, ?_⟩, hsq.2.2⟩, (Nat.Prime.coprime_iff_not_dvd hℓ).mp hsq.1⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    · rw [Nat.floor_div_natCast]
      exact (Nat.le_div_iff_mul_le hℓ.pos).mpr (by linarith)
  · intro q _
    simp [Nat.mul_div_cancel_left q hℓ.pos]
  · intro q hq
    simp only [Finset.mem_filter, not_not] at hq
    exact Nat.mul_div_cancel' hq.2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨h1, _⟩, _⟩, hnd⟩ := hq
    have hq0 : q ≠ 0 := by omega
    rw [Nat.primeFactors_mul hl0 hq0, hℓ.primeFactors]
    have hnot : ℓ ∉ q.primeFactors := fun h => hnd (Nat.dvd_of_mem_primeFactors h)
    rw [Finset.singleton_union, Finset.prod_insert hnot]

theorem sqfreeCoprime_mono (_hℓ : ℓ.Prime) : sqfreeCoprime ℓ (Q / ℓ) ⊆ sqfreeCoprime ℓ Q := by
  intro q hq
  unfold sqfreeCoprime at hq ⊢
  simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  refine ⟨⟨⟨hq.1.1.1, le_trans hq.1.1.2 ?_⟩, hq.1.2⟩, hq.2⟩
  rw [Nat.floor_div_natCast]
  exact Nat.div_le_self _ _

end split

theorem prod_congr_off {g g' : ℕ → ℝ} {ℓ : ℕ} (heq : ∀ p, p ≠ ℓ → g' p = g p) (Q : ℝ) :
    ∀ q ∈ sqfreeCoprime ℓ Q, ∏ p ∈ q.primeFactors, g' p = ∏ p ∈ q.primeFactors, g p := by
  intro q hq
  unfold sqfreeCoprime at hq
  rw [Finset.mem_filter] at hq
  refine Finset.prod_congr rfl (fun p hp => heq p ?_)
  rintro rfl
  exact hq.2 (Nat.dvd_of_mem_primeFactors hp)

/-- Lowering the weight at a single prime `ℓ` from `g ℓ` to `g' ℓ ≤ g ℓ`. -/
theorem sqfreeSum_compare_one (g g' : ℕ → ℝ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hg : ∀ p, 0 ≤ g p) (hg'0 : 0 ≤ g' ℓ) (hle : g' ℓ ≤ g ℓ) (heq : ∀ p, p ≠ ℓ → g' p = g p)
    (Q : ℝ) :
    (1 + g' ℓ) / (1 + g ℓ) * sqfreeSum g Q ≤ sqfreeSum g' Q := by
  rw [sqfreeSum_split ℓ Q g hℓ, sqfreeSum_split ℓ Q g' hℓ,
    Finset.sum_congr rfl (prod_congr_off heq Q),
    Finset.sum_congr rfl (prod_congr_off heq (Q / ℓ))]
  set A := ∑ q ∈ sqfreeCoprime ℓ Q, ∏ p ∈ q.primeFactors, g p
  set B := ∑ q ∈ sqfreeCoprime ℓ (Q / ℓ), ∏ p ∈ q.primeFactors, g p
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun q _ => Finset.prod_nonneg (fun p _ => hg p))
  have hBA : B ≤ A := Finset.sum_le_sum_of_subset_of_nonneg (sqfreeCoprime_mono ℓ Q hℓ)
    (fun q _ _ => Finset.prod_nonneg (fun p _ => hg p))
  have h1 : 0 < 1 + g ℓ := by linarith [hg ℓ]
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  nlinarith

/-- Lowering weights at a finite set `S` of primes. -/
theorem sqfreeSum_compare (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ (g g' : ℕ → ℝ), (∀ p, 0 ≤ g' p) → (∀ p ∈ S, g' p ≤ g p) → (∀ p, p ∉ S → g' p = g p) →
    ∀ Q : ℝ, (∏ p ∈ S, (1 + g' p) / (1 + g p)) * sqfreeSum g Q ≤ sqfreeSum g' Q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g g' _ _ heq Q
    have : g' = g := funext (fun p => heq p (Finset.notMem_empty p))
    subst this; simp
  | insert ℓ S hℓS ih =>
    intro g g' hg' hle heq Q
    have hg : ∀ p, 0 ≤ g p := by
      intro p
      by_cases hp : p ∈ insert ℓ S
      · exact le_trans (hg' p) (hle p hp)
      · rw [← heq p hp]; exact hg' p
    set h : ℕ → ℝ := fun n => if n = ℓ then g n else g' n with hh
    have hh0 : ∀ p, 0 ≤ h p := by
      intro p; simp only [hh]; split_ifs
      · exact hg p
      · exact hg' p
    have IH := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)) g h hh0
      (fun p hp => by
        have hpl : p ≠ ℓ := fun e => hℓS (e ▸ hp)
        simp only [hh, if_neg hpl]; exact hle p (Finset.mem_insert_of_mem hp))
      (fun p hp => by
        simp only [hh]; split_ifs with e
        · rfl
        · exact heq p (by simp [e, hp])) Q
    have hstep := sqfreeSum_compare_one h g' ℓ (hS ℓ (Finset.mem_insert_self ℓ S)) hh0 (hg' ℓ)
      (by simp only [hh, if_pos rfl]; exact hle ℓ (Finset.mem_insert_self ℓ S))
      (fun p hp => by simp only [hh, if_neg hp]) Q
    have hprodS : ∏ p ∈ S, (1 + h p) / (1 + g p) = ∏ p ∈ S, (1 + g' p) / (1 + g p) :=
      Finset.prod_congr rfl (fun p hp => by
        have hpl : p ≠ ℓ := fun e => hℓS (e ▸ hp)
        simp only [hh, if_neg hpl])
    rw [hprodS] at IH
    have hhl : h ℓ = g ℓ := by simp [hh]
    rw [hhl] at hstep
    rw [Finset.prod_insert hℓS]
    have hr0 : 0 ≤ (1 + g' ℓ) / (1 + g ℓ) := div_nonneg (by linarith [hg' ℓ]) (by linarith [hg ℓ])
    calc (1 + g' ℓ) / (1 + g ℓ) * (∏ p ∈ S, (1 + g' p) / (1 + g p)) * sqfreeSum g Q
        = (1 + g' ℓ) / (1 + g ℓ) * ((∏ p ∈ S, (1 + g' p) / (1 + g p)) * sqfreeSum g Q) := by
          ring
      _ ≤ (1 + g' ℓ) / (1 + g ℓ) * sqfreeSum h Q := mul_le_mul_of_nonneg_left IH hr0
      _ ≤ sqfreeSum g' Q := hstep

theorem gStar_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ gStar p := by
  unfold gStar
  split_ifs with h
  · norm_num
  · have : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast this
    apply div_nonneg <;> linarith

theorem gN_nonneg (N p : ℕ) (hp : p.Prime) : 0 ≤ gN N p := by
  unfold gN
  split_ifs with h h'
  · norm_num
  · have : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast this
    apply div_nonneg <;> linarith
  · have : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast this
    apply div_nonneg <;> linarith

/-- `sqfreeSum` only sees the weights at primes. -/
theorem sqfreeSum_congr_primes {g g' : ℕ → ℝ} (h : ∀ p, p.Prime → g p = g' p) (Q : ℝ) :
    sqfreeSum g Q = sqfreeSum g' Q := by
  unfold sqfreeSum
  refine Finset.sum_congr rfl (fun q _ => Finset.prod_congr rfl (fun p hp => ?_))
  exact h p (Nat.prime_of_mem_primeFactors hp)

/-- `G_N(Q) ≥ G_*(Q) ∏_{ℓ ∣ N, ℓ > 2} (ℓ-2)/(ℓ-1)`. -/
theorem GN_ge {N : ℕ} (hN : N ≠ 0) (Q : ℝ) :
    Gstar Q * ∏ ℓ ∈ oddPF N, locRatio ℓ ≤ GN N Q := by
  classical
  -- work with weights clipped to be nonnegative everywhere (they agree at primes)
  set g : ℕ → ℝ := fun p => if p.Prime then gStar p else 0 with hg
  set g' : ℕ → ℝ := fun p => if p.Prime then gN N p else 0 with hg'
  have hGs : Gstar Q = sqfreeSum g Q :=
    sqfreeSum_congr_primes (fun p hp => by simp [hg, hp]) Q
  have hGN : GN N Q = sqfreeSum g' Q :=
    sqfreeSum_congr_primes (fun p hp => by simp [hg', hp]) Q
  have hS : ∀ p ∈ oddPF N, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hmem : ∀ p ∈ oddPF N, p.Prime ∧ p ∣ N ∧ 2 < p := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h.1, Nat.dvd_of_mem_primeFactors h.1, h.2⟩
  have key := sqfreeSum_compare (oddPF N) hS g g'
    (fun p => by
      simp only [hg']; split_ifs with h1
      · exact gN_nonneg N p h1
      · exact le_rfl)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hmem p hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
      simp only [hg, hg', gN, gStar, if_pos h1, if_neg (show p ≠ 2 by omega), if_pos h2]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith)
    (fun p hp => by
      simp only [hg, hg', gN, gStar]
      split_ifs with h1 h2 h3 <;> try rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h1, h3, hN⟩,
          by have := h1.two_le; omega⟩) hp) Q
  rw [hGs, hGN]
  refine le_trans (le_of_eq ?_) key
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun p hp => ?_)
  obtain ⟨h1, h2, h3⟩ := hmem p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  simp only [hg, hg', gN, gStar, locRatio, if_pos h1, if_neg (show p ≠ 2 by omega), if_pos h2]
  have n2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have n1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have n0 : (p : ℝ) ≠ 0 := by linarith
  have e1 : 1 + 1 / ((p : ℝ) - 1) = p / ((p : ℝ) - 1) := by
    rw [eq_div_iff n1, add_mul, one_div_mul_cancel n1]; ring
  have e2 : 1 + 2 / ((p : ℝ) - 2) = p / ((p : ℝ) - 2) := by
    rw [eq_div_iff n2, add_mul, div_mul_cancel₀ _ n2]; ring
  rw [e1, e2, div_div_div_eq, div_eq_div_iff n1 (mul_ne_zero n1 n0)]
  ring

/-! ### Large prime divisors -/

/-- `#{ℓ ∣ N prime : ℓ > z} · log z ≤ log N`. -/
theorem card_primeFactors_gt_mul_log_le {N : ℕ} (hN : N ≠ 0) {z : ℝ} (hz : 1 < z) :
    ((N.primeFactors.filter (fun ℓ : ℕ => z < (ℓ : ℝ))).card : ℝ) * Real.log z ≤ Real.log N := by
  set T := N.primeFactors.filter (fun ℓ : ℕ => z < (ℓ : ℝ))
  have hdvd : ∏ ℓ ∈ T, ℓ ∣ N := by
    refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) ?_
    exact Nat.prod_primeFactors_dvd N
  have hle : (∏ ℓ ∈ T, ℓ : ℕ) ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  have hzpow : z ^ T.card ≤ ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) := by
    push_cast
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith)
      (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2.le)
  have h2 : z ^ T.card ≤ (N : ℝ) := le_trans hzpow (by exact_mod_cast hle)
  have := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at this

/-- Since `z > 1`, also `#{ℓ ∣ N : ℓ > z} ≤ log N / log z`. -/
theorem card_primeFactors_gt_le {N : ℕ} (hN : N ≠ 0) {z : ℝ} (hz : 1 < z) :
    ((N.primeFactors.filter (fun ℓ : ℕ => z < (ℓ : ℝ))).card : ℝ) ≤ Real.log N / Real.log z := by
  rw [le_div_iff₀ (Real.log_pos hz)]
  exact card_primeFactors_gt_mul_log_le hN hz

/-! ### `v`, `V_N` and the loss factor -/

theorem locRatio_pos {ℓ : ℕ} (h : 2 < ℓ) : 0 < locRatio ℓ := by
  unfold locRatio
  have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h
  apply div_pos <;> linarith

theorem oddPF_mem {N ℓ : ℕ} : ℓ ∈ oddPF N ↔ ℓ.Prime ∧ ℓ ∣ N ∧ N ≠ 0 ∧ 2 < ℓ := by
  unfold oddPF
  rw [Finset.mem_filter, Nat.mem_primeFactors, and_assoc, and_assoc]

/-- `v(z) = V_N(z) ∏_{ℓ ∣ N, 2 < ℓ ≤ z} (ℓ-2)/(ℓ-1)`. -/
theorem vz_eq {N : ℕ} (hN : N ≠ 0) (z : ℝ) :
    vz z = VNz N z * ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ := by
  classical
  unfold vz VNz
  rw [← Finset.prod_filter_not_mul_prod_filter ((Finset.Icc 3 ⌊z⌋₊).filter Nat.Prime)
    (fun ℓ => ℓ ∣ N)]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_Icc, oddPF_mem]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h3, h4, hN, by omega⟩, h2⟩
  · rintro ⟨⟨h3, h4, _, h5⟩, h2⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h4⟩

/-- `∏_{ℓ ∣ N, ℓ > z} (ℓ-2)/(ℓ-1) ≥ exp(-c/((z-2) log z))` for `z > 2`, `log N ≤ c`. -/
theorem prod_large_locRatio_ge {N : ℕ} (hN : N ≠ 0) {z c : ℝ} (hz : 2 < z)
    (hc : Real.log N ≤ c) :
    Real.exp (-(c / ((z - 2) * Real.log z))) ≤
      ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ¬ ℓ ≤ ⌊z⌋₊), locRatio ℓ := by
  classical
  set T := (oddPF N).filter (fun ℓ => ¬ ℓ ≤ ⌊z⌋₊)
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hTmem : ∀ ℓ ∈ T, ℓ.Prime ∧ z < ℓ ∧ 2 < ℓ := by
    intro ℓ hℓ
    have h := Finset.mem_filter.mp hℓ
    have h1 := oddPF_mem.mp h.1
    refine ⟨h1.1, ?_, h1.2.2.2⟩
    have := h.2
    rw [Nat.le_floor_iff hz0] at this
    push Not at this
    exact this
  have hfac : ∀ ℓ ∈ T, Real.exp (-(1 / (z - 2))) ≤ locRatio ℓ := by
    intro ℓ hℓ
    obtain ⟨_, h1, h2⟩ := hTmem ℓ hℓ
    have hl : z - 2 < (ℓ : ℝ) - 2 := by linarith
    have hpos : 0 < (ℓ : ℝ) - 2 := by linarith
    calc Real.exp (-(1 / (z - 2))) ≤ Real.exp (-(1 / ((ℓ : ℝ) - 2))) := by
          apply Real.exp_le_exp.mpr
          have : 1 / ((ℓ : ℝ) - 2) ≤ 1 / (z - 2) :=
            one_div_le_one_div_of_le (by linarith) hl.le
          linarith
      _ ≤ locRatio ℓ := by
          rw [Real.exp_neg]
          unfold locRatio
          have he := Real.add_one_le_exp (1 / ((ℓ : ℝ) - 2))
          rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          have e : (1 / ((ℓ : ℝ) - 2) + 1) = ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) := by
            field_simp; ring
          rw [e] at he
          calc (1 : ℝ) = ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
                rw [div_mul_div_comm, mul_comm, div_self (by
                  have : (0 : ℝ) < ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) := by nlinarith
                  exact this.ne')]
            _ ≤ ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) * Real.exp (1 / ((ℓ : ℝ) - 2)) :=
                mul_le_mul_of_nonneg_left he (div_nonneg hpos.le (by linarith))
  have hprod : Real.exp (-(1 / (z - 2))) ^ T.card ≤ ∏ ℓ ∈ T, locRatio ℓ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hfac
  refine le_trans ?_ hprod
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  -- card T ≤ log N / log z ≤ c / log z
  have hsub : T ⊆ N.primeFactors.filter (fun ℓ : ℕ => z < (ℓ : ℝ)) := by
    intro ℓ hℓ
    have h := hTmem ℓ hℓ
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨h.1, (oddPF_mem.mp (Finset.mem_filter.mp hℓ).1).2.1, hN⟩, h.2.1⟩
  have hcard : (T.card : ℝ) * Real.log z ≤ c := by
    have h1 := card_primeFactors_gt_mul_log_le hN (show 1 < z by linarith)
    have h2 : (T.card : ℝ) ≤ ((N.primeFactors.filter (fun ℓ : ℕ => z < (ℓ : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    nlinarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hz2 : 0 < z - 2 := by linarith
  have : (T.card : ℝ) * (1 / (z - 2)) ≤ c / ((z - 2) * Real.log z) := by
    rw [mul_one_div, div_le_div_iff₀ hz2 (by positivity)]
    nlinarith
  linarith

/-- Splitting the odd prime divisors at `z`. -/
theorem prod_oddPF_split (N : ℕ) (z : ℝ) :
    ∏ ℓ ∈ oddPF N, locRatio ℓ =
      (∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ) *
        ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ¬ ℓ ≤ ⌊z⌋₊), locRatio ℓ :=
  (Finset.prod_filter_mul_prod_filter_not _ _ _).symm

theorem Gstar_nonneg (Q : ℝ) : 0 ≤ Gstar Q := by
  unfold Gstar sqfreeSum
  refine Finset.sum_nonneg (fun q _ => Finset.prod_nonneg (fun p hp => ?_))
  exact gStar_nonneg p (Nat.prime_of_mem_primeFactors hp)

theorem vz_nonneg (z : ℝ) : 0 ≤ vz z := by
  unfold vz
  refine Finset.prod_nonneg (fun ℓ hℓ => ?_)
  have h := (Finset.mem_filter.mp hℓ).1
  rw [Finset.mem_Icc] at h
  have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.1
  apply div_nonneg <;> linarith

/-- **(ae:loss)**, product form:
`G_N(Q) V_N(z) ≥ G_*(Q) v(z) exp(-c/((z-2) log z))` for `z > 2`, `log N ≤ c`. -/
theorem GN_mul_VNz_ge {N : ℕ} (hN : N ≠ 0) (Q : ℝ) {z c : ℝ} (hz : 2 < z)
    (hc : Real.log N ≤ c) :
    Gstar Q * vz z * Real.exp (-(c / ((z - 2) * Real.log z))) ≤ GN N Q * VNz N z := by
  have h1 := GN_ge hN Q
  have h2 := prod_large_locRatio_ge hN hz hc
  have hV : 0 ≤ VNz N z := by
    unfold VNz
    refine Finset.prod_nonneg (fun ℓ hℓ => ?_)
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).1
    rw [Finset.mem_Icc] at h
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.1
    apply div_nonneg <;> linarith
  rw [vz_eq hN z, prod_oddPF_split N z] at *
  have hGs := Gstar_nonneg Q
  set A := ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ
  set B := ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ¬ ℓ ≤ ⌊z⌋₊), locRatio ℓ
  have hA : 0 ≤ A := Finset.prod_nonneg (fun ℓ hℓ =>
    (locRatio_pos (oddPF_mem.mp (Finset.mem_filter.mp hℓ).1).2.2.2).le)
  calc Gstar Q * (VNz N z * A) * Real.exp (-(c / ((z - 2) * Real.log z)))
      ≤ Gstar Q * (VNz N z * A) * B :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Gstar Q * (A * B) * VNz N z := by ring
    _ ≤ GN N Q * VNz N z := mul_le_mul_of_nonneg_right h1 hV

/-- **(ae:loss)**, reciprocal form as displayed in the paper. -/
theorem ae_loss {N : ℕ} (hN : N ≠ 0) {Q z c : ℝ} (hz : 2 < z) (hc : Real.log N ≤ c)
    (hG : 0 < Gstar Q) (hv : 0 < vz z) :
    1 / (GN N Q * VNz N z) ≤ Real.exp (c / ((z - 2) * Real.log z)) / (Gstar Q * vz z) := by
  have h := GN_mul_VNz_ge hN Q hz hc
  have hpos : 0 < Gstar Q * vz z * Real.exp (-(c / ((z - 2) * Real.log z))) := by positivity
  have hpos2 : 0 < GN N Q * VNz N z := lt_of_lt_of_le hpos h
  rw [div_le_div_iff₀ hpos2 (by positivity), one_mul]
  rw [Real.exp_neg] at h
  have he := Real.exp_pos (c / ((z - 2) * Real.log z))
  calc Gstar Q * vz z = Gstar Q * vz z * (Real.exp (c / ((z - 2) * Real.log z)))⁻¹ *
        Real.exp (c / ((z - 2) * Real.log z)) := by field_simp
    _ ≤ GN N Q * VNz N z * Real.exp (c / ((z - 2) * Real.log z)) :=
        mul_le_mul_of_nonneg_right h he.le
    _ = Real.exp (c / ((z - 2) * Real.log z)) * (GN N Q * VNz N z) := by ring

/-- **Conversion**: `V_N(z)/C_N ≥ v(z) exp(-c/((z-2) log z))` for `z > 2`, `log N ≤ c`. -/
theorem VNz_div_CN_ge {N : ℕ} (hN : N ≠ 0) {z c : ℝ} (hz : 2 < z) (hc : Real.log N ≤ c) :
    vz z * Real.exp (-(c / ((z - 2) * Real.log z))) ≤ VNz N z / CN N := by
  have h2 := prod_large_locRatio_ge hN hz hc
  have hCN : CN N = C2 * (∏ ℓ ∈ oddPF N, locRatio ℓ)⁻¹ := by
    unfold CN oddPF
    rw [← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun ℓ _ => ?_)
    unfold locRatio
    rw [inv_div]
  rw [hCN, prod_oddPF_split N z, vz_eq hN z]
  set A := ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ
  set B := ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ¬ ℓ ≤ ⌊z⌋₊), locRatio ℓ
  have hA : 0 < A := Finset.prod_pos (fun ℓ hℓ =>
    locRatio_pos (oddPF_mem.mp (Finset.mem_filter.mp hℓ).1).2.2.2)
  have hB : 0 < B := Finset.prod_pos (fun ℓ hℓ =>
    locRatio_pos (oddPF_mem.mp (Finset.mem_filter.mp hℓ).1).2.2.2)
  have hC := C2_pos
  have hC1 := C2_le_one
  have hVv : 0 ≤ VNz N z := by
    have := vz_nonneg z
    rw [vz_eq hN z] at this
    exact nonneg_of_mul_nonneg_left this hA
  have e : VNz N z / (C2 * (A * B)⁻¹) = VNz N z * A * B * C2⁻¹ := by
    field_simp
  rw [e]
  have hCinv : 1 ≤ C2⁻¹ := one_le_inv₀ hC |>.mpr hC1
  calc VNz N z * A * Real.exp (-(c / ((z - 2) * Real.log z)))
      ≤ VNz N z * A * B := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ VNz N z * A * B * C2⁻¹ := le_mul_of_one_le_right (by positivity) hCinv

end GoldbachBelowTwo
