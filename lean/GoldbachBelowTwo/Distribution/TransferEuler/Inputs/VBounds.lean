import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.ProductIdentity
import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.C2Tail

/-!
# Two-sided bounds for `V(z)` against `C_{BN} · ∏_{2<p<z} (1 - 1/p)`

With `K = ⌈z⌉₊ ≥ 3`, `Odd(z) = ∏_{2<p<z} (1 - 1/p)` and
`Hi = ∏_{ℓ ∣ BN, ℓ > 2, ℓ ≥ z} (ℓ-1)/(ℓ-2)`:
* `sieveV_mul_le`: `V(z) · (1 - 1/(K-2)) ≤ C_{BN} · Odd(z)`;
* `le_sieveV_mul`: `C_{BN} · Odd(z) ≤ V(z) · Hi`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Sieve

/-- The large-prime correction `∏_{ℓ ∣ BN, ℓ > 2, ℓ ≥ z} (ℓ-1)/(ℓ-2)`. -/
noncomputable def hiFactor (B N : ℕ) (z : ℝ) : ℝ :=
  ∏ ℓ ∈ ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)).filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z),
    (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2))

theorem one_le_hiFactor (B N : ℕ) (z : ℝ) : 1 ≤ hiFactor B N z := by
  unfold hiFactor
  refine Finset.one_le_prod₀ fun ℓ hℓ => ?_
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (mem_filter.mp (mem_filter.mp hℓ).1).2
  rw [le_div_iff₀ (by linarith)]; linarith

theorem sieveV_nonneg (B N : ℕ) (z : ℝ) : 0 ≤ sieveV gT (siftP B N z) := by
  unfold sieveV
  exact Finset.prod_nonneg fun p hp => by
    have := gT_unit (mem_siftP.mp hp).1; linarith

theorem twinFactor_pos {p : ℕ} (hp : 2 < p) : 0 < twinFactor p := by
  unfold twinFactor
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
    rw [div_lt_one (by nlinarith)]; nlinarith
  linarith

theorem oddProd_nonneg (z : ℝ) : 0 ≤ ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ)) :=
  Finset.prod_nonneg fun p hp => by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.2
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

theorem C2partial_eq (z : ℝ) :
    C2partial ⌈z⌉₊ = ∏ p ∈ oddPrimesBelow z, twinFactor p := rfl

theorem C2partial_pos (K : ℕ) : 0 < C2partial K :=
  Finset.prod_pos fun _ hp => twinFactor_pos (mem_filter.mp hp).2.2

theorem sieveV_mul_le {B N : ℕ} (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0) {z : ℝ} (hK : 3 ≤ ⌈z⌉₊) :
    sieveV gT (siftP B N z) * (1 - 1 / ((⌈z⌉₊ : ℝ) - 2)) ≤
      CN (B * N) * ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ)) := by
  have hid := sieveV_product_identity h2 h0 z
  rw [← C2partial_eq] at hid
  have hT := C2partial_pos ⌈z⌉₊
  have hC := partial_mul_le_C2 ⌈z⌉₊ hK
  have hHi := one_le_hiFactor B N z
  unfold hiFactor at hHi
  have hV := sieveV_nonneg B N z
  have hK' : (3 : ℝ) ≤ (⌈z⌉₊ : ℝ) := by exact_mod_cast hK
  have hq : 0 ≤ 1 - 1 / ((⌈z⌉₊ : ℝ) - 2) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  set Hi := ∏ ℓ ∈ ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)).filter
    (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2))
  set V := sieveV gT (siftP B N z)
  set T := C2partial ⌈z⌉₊
  set q := 1 - 1 / ((⌈z⌉₊ : ℝ) - 2)
  -- V T q ≤ V C2 ≤ V C2 Hi = CN Odd T
  have h1 : V * (T * q) ≤ V * C2 := mul_le_mul_of_nonneg_left hC hV
  have h2' : V * C2 ≤ V * C2 * Hi := by
    have := C2_pos
    have hVC : 0 ≤ V * C2 := mul_nonneg hV this.le
    nlinarith [mul_le_mul_of_nonneg_left hHi hVC]
  have h3 : T * (V * q) ≤ T * (CN (B * N) * ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ))) := by
    nlinarith
  exact le_of_mul_le_mul_left h3 hT

theorem le_sieveV_mul {B N : ℕ} (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0) (z : ℝ) :
    CN (B * N) * ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ)) ≤
      sieveV gT (siftP B N z) * hiFactor B N z := by
  have hid := sieveV_product_identity h2 h0 z
  rw [← C2partial_eq] at hid
  have hC := C2_le_partial ⌈z⌉₊
  have hCpos := C2_pos
  have hA : 0 ≤ CN (B * N) * ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ)) :=
    mul_nonneg (CN_pos _).le (oddProd_nonneg z)
  unfold hiFactor
  set Hi := ∏ ℓ ∈ ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)).filter
    (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2))
  set A := CN (B * N) * ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ))
  have h3 : C2 * A ≤ C2 * (sieveV gT (siftP B N z) * Hi) := by
    have : A * C2 ≤ A * C2partial ⌈z⌉₊ := mul_le_mul_of_nonneg_left hC hA
    nlinarith
  exact le_of_mul_le_mul_left h3 hCpos

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
