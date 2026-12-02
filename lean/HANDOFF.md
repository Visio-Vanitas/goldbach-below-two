# Lean 4 Formalization Handoff & Gap Ledger

**Branch**: `feat/lean-formalization` (rebased on merged `main` @ `5bc6eac`)  
**Toolchain**: Lean `4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Verified snapshot**: **All Class-C analytic steps closed** (`lake build` passes cleanly; `lake env lean AxiomsCheck.lean` reports **only** `[propext, Classical.choice, Quot.sound]` across all 72 checked theorems). Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `Float`, zero `unsafe`.

This document records the complete verified architecture, the upstream bugs fixed, the minimal Class-A literature premises, and the remaining Class-B numerical certificate gaps (plus the Class-A Dusart constant audit).

---

## 1. Completed & Verified in This PR (Zero Remaining Class-C Gaps)

### 1.1 Main Theorem Assemblies
* **Theorem 3.12 (`1 + 1.70`)**: **`signed_pointwise_complete`** (`Main/SignedThresholdComplete.lean`) proves `(3439258 / 10^12) · H N < D b170 N` for all even $N \ge E_7(14000)$ from only Class-A literature premises (`DirichletLNonvanishingRightOfHalf`, `DusartBounds`, `MertensRSPremise`) and Class-B finite numerical certificates (`RowIntegralCert` + `Rows170PPRealization`, `MicroSubintervalCert`, `Pos170ReplayCert`, `ChanOrderedSieveCert`). Coarser entry points `signed_pointwise`, `signed_pointwise_fine`, `signed_pointwise_pos` are preserved.
* **Theorem 4.1 (`all even, 1.9996`)**: `all_even`, `all_even_ourProof` (`External/OurProof/Bridges.lean`), GRH bridge (`grh_of_nonvanishing`), 6 Our-Proof object bridges, `e^γ` bounds, 1,904 cell comparisons, 1,686 of 1,904 `v(z)` lower bounds kernel-checked, and **100% of all-even exclusions proved** (`AllEvenExcl/{LengthSums,Bridge,HalfLine,FiniteCells,SpecialCells}.lean`).
* **Corollary 5.2 variant (`shift_two`)**: `Main/ShiftTwo.lean` (Wu 2004's `1.104` and Wei's `3.27`).

### 1.2 All Analytic (Class-C) Components Discharged
* **Theorem 4.1 All-Even Exclusions**:
  * `AllEvenExcl/LengthSums.lean`: discharges `HalfLine.lean` (`halfline_exclusion`) and `Bridge.lean` (`bridge_exclusion`).
  * `AllEvenExcl/FiniteCells.lean` + `FiniteCells/*`: discharges `exclusion` for all 1,902 ordinary cells.
  * `AllEvenExcl/SpecialCells.lean` + `SpecialCells/*`: discharges `selberg_square` for both special cells (`[228, 230]`, `[315, 320]`).
* **§3.1 Small-Modulus Rough Siegel–Walfisz (`RoughSWLemma`)**:
  * `Distribution/RoughSWProof/Perron/{PerronProof,ShiftProof,Complete}.lean`: proved unconditionally from `DirichletLNonvanishingRightOfHalf` (GRH).
* **§3.1 Smooth-Moduli Local Distribution (`DistLocalPremise` — R1b + R2)**:
  * Fixed 3 upstream `External/Spectral/` bugs (`Kloosterman.lean:68`, `Kuznetsov.lean:140,150`, and `SpectralData.ρE_localL2`), proving `klInfOne_eq_poissonKl`, `kuznetsovParens_proved`, `eisLocalL2_proved`.
  * **R1b** (`External/Spectral/R1b/{DerivBound,PoissonTailProof,ZeroFreq,MidFreq/*,MidFreq,Complete}.lean`): proves `spectralToKernel_of_besselPlus : DeshouillersIwaniecBesselPlusPremise → SpectralToKernelPremise` (only the 2 `plusTransform` $J$-Bessel bounds are taken as Class-A; all `holo`, `minus`, regular/exceptional spectral, derivative, and Poisson-tail bounds are proved in Lean).
  * **R2** (`Distribution/R2/{Cauchy..Assembly,SmoothingMain,CrossMain,VarianceMain,KernelReduction/{ShortAPDivisor,SmoothRough},Complete}.lean`): fixed two pre-Cauchy bugs in `Cauchy.lean`; proved 3/4 `R2Residual` fields (`SmoothingMain`, `CrossMain`, `VarianceMain`); proves `dispersionMajorant_of_kernelReduction : DispersionKernelReductionPremise → DispersionMajorantPremise` and `distLocal_of_lit : SpectralPremises → DeshouillersIwaniecBesselPlusPremise → DispersionKernelReductionPremise → DistLocalPremise`.
* **§3.2 Prime-Product Transfer (`TransferPPDeepPremise`, proved unconditionally from GRH alone!)**:
  * `Distribution/TransferPP/{AtomBounds,BilinearLS,BrunRough,CaseOneBox,FineGrid,HBTuple,HBTypeI,PrimeSeqHB,CaseOne,MultiBoxBdry,MultiBox,Complete}.lean`: proves **`transferPP_deep_of_dirichletZeroTheorem : DirichletZeroTheorem → TransferPPStatement deepColumn`** and **`transferPPDeepPremise : TransferPPDeepPremise`** directly from GRH alone (via `RoughSWLemma`, Heath–Brown order-3 tuple decomposition, `BilinearLS`, `BrunRough`, and fine-grid boundary bounds — needing neither `BSLemma3Premise` nor `DistLocalPremise`).
* **§3.2 Euler-Product / Sieve Transfer (`TransferEulerDeepPremise`)**:
  * `Distribution/TransferEuler/Close/DeepTower.lean`: `scalarSlackPremise_deep` and `transferEulerDeepInputsPremise_of_mertens`.
* **WP-7 Truncation & Prime-Reciprocal Bounds (T5, T6, T10)**:
  * `Distribution/WP57/{T10,T56}.lean` (with `0 < M` fixed in `TruncationStatements.lean`).
* **§3.4 Full 190-Row + `roughCount` Lower-Bound Transfer Wiring**:
  * `Lower170/Wire/AllRows.lean` + `AllRows/*`: exhaustive `decide +kernel` classification of all 190 rows (`102 + 76 + 8 + 3 + 1 = 190`) + `roughCount`.
  * `Lower170/Wire/Transfer/{PPBridge,EulerBridge}.lean` + `Lower170/Wire/Complete.lean`: fixes the deep-tower presieve cut (`w₀Deep := E 2 5000`, `εDeep := 4 / 10^10000`, resolving `25000·(1/1000) > 1` in `AllRows.lean`), wires all 6 row classes to `TransferPPStatement deepColumn` and `MertensRSPremise`/`TransferEulerDeepPremise`, proves `rows170_amp_sum_le` (`≤ 740` via `decide +kernel`), `transfer_error_budget`, **`rows170Premises_of_transfer`**, and **`rows170Premises_of_transfer_eRow_le`**.
* **§3.5 Positive-Part, Micro-Subinterval, Nonpositive-Pattern, and Excluded-Pair Upper Bounds**:
  * `Upper170/AngleSum/Final.lean`: `angle_field_170` proved from `DusartBounds`.
  * `Upper170/RestUpperKernel.lean` + `RestUpperKernel/*` + `Upper170/RestUpper/{Bridge,ValidA,ValidB}.lean` + `Upper170/RestUpper.lean`: **unconditionally proves** `patternUnits_le_zero_of_not_mem_posPats` (all 32,044 angular patterns) and **`Pos170Premises.rest_upper` (`restSum_le`, zero external premises!)**.
  * `Upper170/MicroComplete.lean`: proves `micro_upper_of_cert` for all 20 band-15 subintervals from `MertensRSPremise` + `TransferPPStatement deepColumn` + `MicroSubintervalCert`.
  * `Upper170/ExcludedComplete.lean`: links `Bad170.badPrice_eq` (`chanIdealAdjusted_le_badPrice`) to `excluded_upper_of_ordered_sieve`, proving `excluded_upper_angle_of_cert` from `DusartBounds` + `TransferPPStatement deepColumn` + `ChanOrderedSieveCert`.
  * `Upper170/PatternComplete.lean`: proves `pattern_upper_of_cert` across all 15,629 positive patterns from `TransferPPStatement deepColumn` + `Pos170ReplayCert`.
  * `Upper170/Pos170Complete.lean`: proves `pos170_err_budget_proved`, `pos170Premises_of_certs`, `ePos_add_eBad_le_budget`, and `signed_pointwise_of_upper170_certs`.

---

## 2. Minimal Class-A Literature Premises

All external literature hypotheses enter explicitly as typed `structure`/`Prop` parameters (zero `axiom`):

| Premise | Literature Source | Used In |
|---|---|---|
| `DirichletLNonvanishingRightOfHalf` (GRH) | `lsernau/grh-lean` (Sutherland check) | `signed_pointwise_complete`, `all_even_ourProof`, `TransferPPDeepPremise`, `RoughSWLemma` |
| `DusartBounds`, `DusartMertensPremise`, `DusartThetaPremise`, `RosserSchoenfeld`, `LeeNosal` | Dusart 2018, Rosser–Schoenfeld 1962, Lee–Nosal | `signed_pointwise_complete` (`angle_field_170`), WP-7, `AllEvenExcl` (**Audit needed**: verify Dusart 2018 numerical constants in Lean against the published paper) |
| `MertensRSPremise` | Rosser–Schoenfeld 1962 | `signed_pointwise_complete`, `TransferEulerDeepPremise`, `Lower170`, `Upper170` |
| `SpectralPremises`, `DeshouillersIwaniecBesselPlusPremise`, `DispersionKernelReductionPremise` | Drappeau 2015, Deshouillers–Iwaniec 1982 §2 / Pascadi, Fouvry–Iwaniec / BFI / Chan Appendix A | `distLocal_of_lit` (standalone `DistLocalPremise` discharge; not required by `signed_pointwise_complete` because `TransferPPDeepPremise` closes under GRH alone) |
| `BSLemma3Premise` | Bordignon–Starichkova Lemma 3 / Schoenfeld 1976 | Standalone statement in `Distribution/Statements.lean` (not required by `signed_pointwise_complete`) |
| `goldbach_verified` | Oliveira e Silva–Herzog–Pardi 2014 ($4\cdot 10^{18}$) | Theorem 4.1 `all_even_ourProof` |
| `wu_lower` (`1.104`), `wei_upper` (`3.27`) | Wu, *Acta Arith.* 114 (2004) Thm 4; Wei | Corollary 5.2 variant `shift_two` |
| Li–Shen lower bounds & `OurProofPremises` | Li–Shen preprint; Our-Proof Lean 4.35 (`upstream/ourproof-sharp/`) | Theorem 4.1 `all_even_ourProof` lower estimates |

---

## 3. Remaining Gaps (Class-B Numerical Certificates & Class-A Audit Only)

**Zero Class-C analytic gaps remain.** The only remaining items before a completely parameter-free numerical instantiation are:

### 3.1 Class-B Numerical Certificates (Script-Checked / Outside Kernel)
1. **Theorem 3.12 (`signed_pointwise_complete`)**:
   * `RowIntegralCert` (`Lower170/Wire/Transfer/EulerBridge.lean`): 190-row + `roughCount` multiple-integral enclosures (`encRough`, `encRow`) and Buchstab–Euler ideal integral evaluations.
   * `Rows170PPRealization` (`Lower170/Wire/Transfer/PPBridge.lean`): concrete `PPChart` tensor-atom realization for the 6 row-class presieved Rosser–Iwaniec weight remainders (note: any single `ModAtom.Admissible` chart vanishes for $d \ge N^{0.32}$, whereas single-stage rows have level $\theta \ge 0.5608$, so high-modulus well-factorable decomposition enters here or via `DistLocalPremise`).
   * `MicroSubintervalCert` (`Upper170/MicroComplete.lean`): 20 band-15 subinterval density/mass evaluations and `PPChart` remainder realizations.
   * `Pos170ReplayCert` (`Upper170/PatternComplete.lean`): 15,629 per-pattern `(Kc, mass)` replay certificates and covering/sieve realizations (`advance-replay.py`).
   * `ChanOrderedSieveCert` (`Upper170/ExcludedComplete.lean`): concrete Chan 8-layer `OrderedExcludedSieve` construction matching the already kernel-checked arithmetic in `Certificates/Bad170.lean`.
   *(Note: all 32,044 angular patterns completeness & `Pos170Premises.rest_upper` are already 100% kernel-proved in `Upper170/RestUpperKernel` + `Upper170/RestUpper.lean`!)*
2. **Theorem 4.1 (`all_even_ourProof`)**:
   * `v_band`: 218 of 1,904 cells with $\log z \in [12.875, 18]$ (the other 1,686 cells are kernel-checked).
   * `den_table`: 16 finite table entries of $G_*(n)$ for $n \le 1.5\cdot 10^6$.

### 3.2 Class-A Constant Audit
* Line-by-line verification of the transcribed Dusart (2018) constants in `DusartBounds` / `DusartMertensPremise` / `DusartThetaPremise` against the published paper.

---

## 4. Verification Commands

```sh
cd lean
lake build
lake env lean AxiomsCheck.lean
```
