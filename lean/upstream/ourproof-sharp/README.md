# Our-Proof §3, sharpened: coefficient 0.0127 on log N ≥ 4600 (Option A / WP1)

This adds one Lean file to Our-Proof's `section-2-3-lean` (Lean 4.35.0, Mathlib 56a00585,
repo HEAD d5de7d8279fa276736c7413eae9557bd59670378). The Our-Proof authors gave permission for this reuse.
**No existing file is changed.** Nothing has been committed.

## Result

```lean
theorem ChenSections.section_three_sharp_under_grh [GeneralizedRiemannHypothesis] :
    ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
      0.0127 * Manuscript.singularSeries N * N / (Real.log N)^2 <
        (Manuscript.countedPrimes N).card
```

There is also `ChenSections.UpperSharp.upper_proposition_sharp : IntegratedPsiBound → UpperPropositionSharp`.
`UpperSharp.UpperPropositionSharp` uses the same text as
`GoldbachBelowTwo.OurProof.UpperPropositionSharp` (goldbach-below-two `External/OurProof/Manuscript.lean`).
Our-Proof's `Manuscript.countedPrimes` and `singularSeries` are the objects that goldbach-below-two transcribes verbatim.

`#print axioms` (see `axioms.log`):
```
'ChenSections.section_three_sharp_under_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChenSections.UpperSharp.upper_proposition_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
GRH enters only as the instance argument `[ChenSections.GeneralizedRiemannHypothesis]`, which is a class and not an axiom.
The file contains no sorry, axiom or native_decide.

## Constant chain (new `*_large` lemmas, valid for log x ≥ 4600)

| layer | original (log x ≥ 400) | new lemma | new constant |
|---|---|---|---|
| zero sum | `UpperErrorCharacterZeros.finite_low_conductor_sum` 4.02 | `finite_low_conductor_sum_large` | 3.818 (true value at L=4600: 3.8175) |
| ψ(x,χ) endpoint | `DirichletWindowFormula.mangoldt_low_conductor_bound/_actual` 4.05 | `mangoldt_low_conductor_bound_large`, `mangoldt_low_conductor_actual_large` | 3.848 (+0.03, unchanged) |
| primitive π column | `PrimitivePrimeBounds.1` 4.1 | `UpperBranchMangoldt.primitive_prime_bound_large` | 3.853 (needs 22 ≤ 0.005·L) |
| lift to non-primitive | `UpperBranchCharacterLift.lifted_at` +0.1 | `lifted_at_large` | +0.001 → 3.854 |
| AP error κ | `UpperErrorCharacterAP.ordinary_AP_of_closed_nonprincipal` 4.4 | `ordinary_AP_of_closed_nonprincipal_large` | 3.855 |
| ordinary AP cost E | 0.0402 | (`ordinary_with_error` with κ=3.855) | 0.03516 (1.5·0.305·3.855 = 1.76366 ≤ 0.74·67.8·0.03516 = 1.76405) |

Net margin: 11.2273 − 9.0704 − 0.03516 − 2.109 − 0.000007 − 0.0000003 = **0.0127327 > 0.0127**.
The switched branch, the Chen tail and the residual are reused unchanged from `UpperBranchSmallConductor.upper_proposition`.

Two private helpers from `UpperErrorCharacterNumeric.lean`, `sqrt_large` and `normalized_zero_sum`, are copied verbatim
into the new file as `sqrt_large'` and `normalized_zero_sum'`. Lean does not let another file use private declarations,
and editing the original file would have forced every downstream module to rebuild.
The private `prime_prefix` (UpperBranchMangoldt) and `primitive_modulus_ge_three` (DirichletWindowFormulaMangoldt)
are not needed: `primitive_prime_bound_large` inlines `prime_prefix`'s three-line argument.

## Files

- `ChenSections/UpperSharp.lean`: the new module (326 lines). It imports `ChenSections.UpperBranchComplete` and `ChenSections.IntegratedZetaPerronFormula`.
- `verification/AxiomsSharp.lean`: `#print axioms` and `#check`.
- `upper-sharp.patch`: adds the two files above. Apply it from the directory that contains `section-2-3-lean/` with `patch -p1 < upper-sharp.patch`.
- `axioms.log`: the output of the axioms check.

## Build

```sh
# toolchain, repo, `lake exe cache get`, and the prebuilt chen-lake-build.tar.gz: follow
#   /mnt/project-files/ourproof-repro/lean/SETUP.md (steps 1, 2, 4, 5a)
cd section-2-3-lean          # a copy on local disk (here /home/user/op-sharp/section-2-3-lean)
patch -p1 -d .. < /mnt/project-files/goldbach-below-two/ourproof-sharp/upper-sharp.patch
lake build ChenSections.UpperSharp          # only this module compiles; the rest is replayed
lake env lean verification/AxiomsSharp.lean
```

Timings (4 cores, shared machine):
- Extract the tarball and `lake exe cache get`: about 2 min.
- `lake build --no-build ChenSections.Final` confirms the prebuilt outputs are up to date.
- `lake build ChenSections.UpperSharp`: 42 s wall clock, of which elaborating UpperSharp.lean took 33 s on the first build (10 s on a rebuild).
- The axioms check: 8 s.
