# WP-8: spectral inputs of Prop. `dist-local` and the theorem-level split

Files (all new; no existing file edited except an import line in `Distribution/All.lean`):

| file | content | status |
|---|---|---|
| `External/Spectral/Kloosterman.lean` | `kloosterman m n c`, `kloosterman_comm`, `kloosterman_neg`, `norm_kloosterman_le_totient` (proved); `WeilKloostermanBound` (premise); `kloostermanInfOne` (Drappeau L4.3, `r=z, s=1`) | builds |
| `External/Spectral/Kuznetsov.lean` | `besselK` (DLMF 10.32.9), `holoTransform`/`plusTransform`/`minusTransform` (Drappeau (4.9)–(4.11), κ=0, Mathlib `Complex.besselJ`); `SpectralData z` (Kuznetsov (4.13)/(4.14) at cusps ∞,1; Hecke at cusp 1 incl. Eisenstein operator norm; Kim–Sarnak 7/64 for exceptional parameters and Hecke eigenvalues; Deligne; regular large sieve `4·10^8 T²(1+M/z)`; exceptional Bessel inequality); `SpectralPremises`; **proved** `distExceptional_of_bessel`, `SpectralData.distExceptional` (Lemma `dist-exceptional`, 60000 bound) given the K-Bessel lower bound as hypothesis; `exp_neg_pi_e_half`, `forty_thousand_div_log_two` | builds |
| `External/Spectral/KernelPremise.lean` | `Bump ψ` (spectral.md majorant class), `kernelSum`, `kernelCell`, `kernelMajorant` = kernel.md (1)–(2) verbatim; `KernelBound ψ` (consumed-level premise); `ConsumedSpectral`; residual `SpectralToKernelPremise` | builds |
| `Distribution/DistLocalSplit.lean` | `MonoTerm`, `MonoTerm.eval_le` (four threshold classes), `DistRanges.one_lt_x`, `ChanMajorant` + `toStatement` (medium.md (11)), `MajorantShape`/`Tunif`/`toStatement_uniform` (explicit t₀ from medium-review class data), `DispersionMajorantPremise`, `distLocal_of_consumed`, `distLocal_of_spectral` | see report |
| `Distribution/Elementary.lean` | WP-3: T3, T4 (incl. `li_ge`), T1c, T12b, T11 deep | builds |

## Split

```
SpectralPremises ──R1 (SpectralToKernelPremise)──▶ ConsumedSpectral
ConsumedSpectral ──R2 (DispersionMajorantPremise)──▶ ChanMajorant (all params)
ChanMajorant ──proved (medium.md (11))──▶ DistLocalStatement t₀ ──▶ DistLocalPremise
```

Residual R1 (class A given the E-data): Poisson in `b`, Ramanujan zero frequency,
`ψ̂` tail, Bessel-transform bounds (lit-dist.md), Cauchy–Schwarz, Hecke extraction sum over
`ν | A^∞`, dyadic bookkeeping. Residual R2 (class A + N): Chan App. A dispersion, medium.md
(1)–(10), divisor.md, coprime.md, phase.md; it consumes `dist-aux` through `DistSequences`.

## Not done / next
* Narrow Weil to prime moduli (twisted multiplicativity + prime powers are elementary).
* Prove the K-Bessel lower bound (needs integrability of `e^{-x cosh u} cosh(νu)`).
* D3b exponent identity (`UQ^{5/2}(SR)^3 = …`) — not done here (WP-4).
* R1, R2 as above; the monomial list itself is only produced by medium.md's expansion
  algorithm; only its class data (medium-review.md) is transcribed (`MajorantShape`).

## Beyond GRH
Everything in `SpectralPremises` is unconditional mathematics but *not* a consequence of
Dirichlet GRH: Kuznetsov/spectral theory of Γ₀(z), Kim–Sarnak (functoriality of Sym⁴), Deligne,
Weil (RH for curves). GRH enters only through `dist-aux`. Kim–Sarnak is essential (θ=7/32 in the
range conditions); with Selberg's 1/4 the ranges change.
