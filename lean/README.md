# GoldbachBelowTwo — Lean 4 Formalization

Lean 4 formalization of *An explicit threshold for $1+1.70$ in Goldbach's problem and a bound for all even integers*. Built with Lean `4.36.0` and Mathlib `fc4f59e5` (matching the `1+1` and `k2` formalizations).

## Build and Verification

```sh
cd lean
lake exe cache get          # or reuse a local Mathlib cache
lake build
lake env lean AxiomsCheck.lean   # only propext, Classical.choice, Quot.sound
```

## Main Theorems

| Lean | Statement | Paper |
|---|---|---|
| `signed_pointwise_complete` (`Main/SignedThresholdComplete.lean`) | Even $N \ge E_7(14000) \implies D_{0.699998}(N) > (3439258/10^{12})\,H_N$ | Theorem 3.12 ($1+1.70$) |
| `all_even_ourProof` (`External/OurProof/Bridges.lean`) | Even $N \ge 4 \implies D_{2499/2500}(N) > 0$ | Theorem 4.1 (all even, $1.9996$) |
| `shift_two` (`Main/ShiftTwo.lean`) | Infinitely many primes $p$ with $p+2 = rq$, $r \le q^{0.72}$ | Corollary 5.2 variant (Wu $1.104$ / Wei $3.27$) |

The coarser entry points `signed_pointwise`, `signed_pointwise_fine`, `signed_pointwise_pos`, and `all_even` are also provided.

## Design Principles

* **Zero custom axioms**: every external input is passed explicitly as a premise `structure`; `lake env lean AxiomsCheck.lean` checks that all exported theorems depend only on `[propext, Classical.choice, Quot.sound]`.
* **Kernel-checked certificates**: heavy finite certificates use `decide +kernel` (never `native_decide`), paired with reproducible export scripts in `scripts/export_*.py`.
* **GRH interface**: GRH enters via `DirichletLNonvanishingRightOfHalf` (matching `lsernau/grh-lean`), from which the Our-Proof GRH class is derived (`OurProof.grh_of_nonvanishing`).
* **Our-Proof upstream integration**: Our-Proof's §2/§3 Lean development (Lean 4.35) interfaces through `External/OurProof/Bridges.lean`, with the sharpened §3 patch (`0.0127`) located in `upstream/ourproof-sharp/`.

## Directory Layout

* `Core/` — definitions, singular series, signed weights, main inequalities.
* `Arithmetic/` — explicit arithmetic and elementary bounds.
* `Certificates/` — kernel-checked data for the 190 rows, 15,629 positive patterns, and 1,904 all-even cells.
* `Sieve/` — additive, multiplicative, and arithmetic large sieves; Selberg $\Lambda^2$; Rosser–Iwaniec/BJS linear sieve; Buchstab functions.
* `Distribution/` — §3.1–§3.2 distribution theory (`RoughSWProof/`, `TransferEuler/`, `TransferPP/`, `R2/`, `WP57/`).
* `Lower170/`, `Upper170/` — 190-row presieved lower-bound wiring, micro-subinterval upper bounds, ordered excluded-semiprime sieve, angle counting, and positive-pattern enumeration kernel.
* `AllEvenExcl/`, `Analytic/` — §4 all-even exclusion proofs (finite cells, special cells, bridge, half-line) and auxiliary analytic estimates.
* `External/` — explicit premise structures, spectral Kuznetsov/R1b framework (`External/Spectral/`), smooth explicit formula, and Our-Proof bridges.
* `Main/` — top-level theorem assemblies.

See `PREMISES.md` for the premise index and `HANDOFF.md` for technical handoff notes.

## Credits

Sieve and explicit-formula infrastructure ported from `Visio-Vanitas/buchstab-switching` (`k2`); `EulerGamma` and Our-Proof definitions adapted from the Our-Proof project with permission.
