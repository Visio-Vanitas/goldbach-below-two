import GoldbachBelowTwo.Sieve.Linear.Fundamental
import GoldbachBelowTwo.Distribution.Statements

/-!
# Lemma `transfer-euler`: the sifting primes, their presieve split, and the weights

`siftP B N z` = primes `p < z` with `p ∤ BN`; it is split at `w₀` into the presieve part
`siftQ` (`p < w₀`, full inclusion–exclusion) and the Rosser–Iwaniec part `siftR` (`p ≥ w₀`).
With `λ± = riLam siftQ siftR (DPlus D / DMinus D)` we prove the combinatorial clauses of
`EulerWeights` (`eulerWeights_riLam`): `|λ±| ≤ 1`, support squarefree, `0 < d < N^ℓ`,
`(d, BN) = 1`, and the pointwise sieve inequalities, under `1 < D`, `z ≤ D` and
`(∏ siftQ) · D ≤ N^ℓ`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear

noncomputable section

/-- Primes `p < z` with `p ∤ BN`. -/
def siftP (B N : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ ¬ p ∣ B * N)

/-- Presieve part `p < w₀`. -/
def siftQ (B N : ℕ) (z : ℝ) (w₀ : ℕ) : Finset ℕ := (siftP B N z).filter (fun p => p < w₀)

/-- Rosser–Iwaniec part `p ≥ w₀`. -/
def siftR (B N : ℕ) (z : ℝ) (w₀ : ℕ) : Finset ℕ := (siftP B N z).filter (fun p => ¬ p < w₀)

theorem mem_siftP {B N : ℕ} {z : ℝ} {p : ℕ} :
    p ∈ siftP B N z ↔ p.Prime ∧ (p : ℝ) < z ∧ ¬ p ∣ B * N := by
  unfold siftP
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

theorem siftQ_union (B N : ℕ) (z : ℝ) (w₀ : ℕ) :
    siftQ B N z w₀ ∪ siftR B N z w₀ = siftP B N z :=
  Finset.filter_union_filter_not_eq _ _

theorem primeSplit_sift (B N : ℕ) (z : ℝ) (w₀ : ℕ) :
    PrimeSplit (siftQ B N z w₀) (siftR B N z w₀) where
  primeQ p hp := (mem_siftP.mp (Finset.mem_filter.mp hp).1).1
  primeP p hp := (mem_siftP.mp (Finset.mem_filter.mp hp).1).1
  disj := Finset.disjoint_filter_filter_not _ _ _

theorem siftedInd_eq_coprimeInd (B N : ℕ) (z : ℝ) (w₀ : ℕ) {n : ℕ} (hn : n ≠ 0) :
    siftedInd B N z n = coprimeInd (siftQ B N z w₀) (siftR B N z w₀) n := by
  unfold siftedInd coprimeInd
  rw [siftQ_union]
  have hiff : SiftedBy B N z n ↔ siftP B N z ∩ n.primeFactors = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h p hp
      rw [Finset.mem_inter, mem_siftP, Nat.mem_primeFactors] at hp
      exact h p hp.1.1 hp.1.2.1 hp.1.2.2 hp.2.2.1
    · intro h p hp hpz hpBN hpn
      exact h p (Finset.mem_inter.mpr ⟨mem_siftP.mpr ⟨hp, hpz, hpBN⟩,
        Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩⟩)
  by_cases h : SiftedBy B N z n
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- Support facts for any weights built on the split (both `DPlus` and `DMinus`). -/
theorem riLam_support_sift {B N : ℕ} {z : ℝ} {w₀ : ℕ} {Φ : Finset ℕ → Prop} [DecidablePred Φ]
    {d : ℕ} {X : ℝ} (hd : riLam (siftQ B N z w₀) (siftR B N z w₀) Φ d ≠ 0)
    (hlt : ∀ S ⊆ siftQ B N z w₀, ∀ T ⊆ siftR B N z w₀, Φ T →
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < X) :
    Squarefree d ∧ 0 < d ∧ (d : ℝ) < X ∧ d.Coprime (B * N) := by
  have h := primeSplit_sift B N z w₀
  obtain ⟨hsf, hpos, -⟩ := riLam_support_squarefree h hd
  obtain ⟨S, hS, T, hT, rfl⟩ := riLam_support hd
  have hSQ := Finset.mem_powerset.mp hS
  have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  refine ⟨hsf, hpos, hlt S hSQ T hTP (Finset.mem_filter.mp hT).2, ?_⟩
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hmem : p ∈ siftP B N z := by
    rcases Finset.mem_union.mp hp with h1 | h1
    · exact (Finset.mem_filter.mp (hSQ h1)).1
    · exact (Finset.mem_filter.mp (hTP h1)).1
  obtain ⟨hpr, -, hnd⟩ := mem_siftP.mp hmem
  exact (Nat.Prime.coprime_iff_not_dvd hpr).mpr hnd

/-- **The combinatorial clauses of Lemma `transfer-euler`** for the Rosser–Iwaniec weights. -/
theorem eulerWeights_riLam {B N : ℕ} {v ℓ D : ℝ} (w₀ : ℕ) (hD : 1 < D)
    (hzD : (N : ℝ) ^ v ≤ D)
    (hQD : (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) * D ≤ (N : ℝ) ^ ℓ) :
    EulerWeights B N v ℓ
      (riLam (siftQ B N ((N : ℝ) ^ v) w₀) (siftR B N ((N : ℝ) ^ v) w₀) (DPlus D))
      (riLam (siftQ B N ((N : ℝ) ^ v) w₀) (siftR B N ((N : ℝ) ^ v) w₀) (DMinus D)) := by
  set z := (N : ℝ) ^ v
  have h := primeSplit_sift B N z w₀
  have hQpos : ∀ p ∈ siftQ B N z w₀, 1 ≤ p := fun p hp => (h.primeQ p hp).one_lt.le
  refine ⟨fun d => ⟨riLam_abs_le_one h d, riLam_abs_le_one h d⟩, ?_, ?_, ?_⟩
  · intro d hd
    rcases hd with hd | hd
    · obtain ⟨a, b, c, e⟩ := riLam_support_sift hd (X := (N : ℝ) ^ ℓ) (fun S hS T hT hΦ => by
        have hST : Disjoint S T := Finset.disjoint_of_subset_left hS
          (Finset.disjoint_of_subset_right hT h.disj)
        exact lt_of_lt_of_le (riLam_upper_prod_lt D hD hS hQpos hST hΦ) hQD)
      exact ⟨a, b, c, e⟩
    · obtain ⟨a, b, c, e⟩ := riLam_support_sift hd (X := (N : ℝ) ^ ℓ) (fun S hS T hT hΦ => by
        have hST : Disjoint S T := Finset.disjoint_of_subset_left hS
          (Finset.disjoint_of_subset_right hT h.disj)
        have hPD : ∀ p ∈ siftR B N z w₀, (p : ℝ) < D := fun p hp =>
          lt_of_lt_of_le (mem_siftP.mp (Finset.mem_filter.mp hp).1).2.1 hzD
        exact lt_of_lt_of_le (riLam_lower_prod_lt D hD hS hQpos hST hT hPD hΦ) hQD)
      exact ⟨a, b, c, e⟩
  · intro n hn
    rw [siftedInd_eq_coprimeInd B N z w₀ hn.ne']
    exact riLam_upper_pointwise h D hD.le hn.ne'
  · intro n hn
    rw [siftedInd_eq_coprimeInd B N z w₀ hn.ne']
    exact riLam_lower_pointwise h D hD.le hn.ne'

end

end GoldbachBelowTwo.Distribution.TransferEuler
