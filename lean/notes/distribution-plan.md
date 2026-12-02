# §3.1–3.2 (distribution, transfer): dependency map and Lean plan

Scope: `paper/distribution.tex` (§3.1), `paper/transfer.tex` (§3.2), their use in
`paper/threshold.tex` (Theorem `main`), and the supplements `01-distribution/*`,
`02-physical-sieve/*`, `03-threshold-upper/deep-pp.md`.

Classification:
- **(E)**: external citation. It stays a premise or is ported from another Lean project.
- **(A)**: analytic but formalizable with Mathlib, the ported `Sieve/` library, or k2.
- **(N)**: a numerical or arithmetic certificate.
- **✔**: already proved in Lean in this round (file named).

## 0. The external input is Dirichlet GRH

`[zero]` (Sutherland, https://math.mit.edu/~drew/grh/, item 3) is the Lean theorem
`LFunction_ne_zero_of_half_lt_re`: for every modulus and every Dirichlet character (primitive
or not), `L(s,χ) ≠ 0` on `Re s > 1/2`, except at the trivial character's pole. This is
Dirichlet GRH, proved in Lean (lsernau/grh-lean).

`External/ZeroTheorem.lean` defines `DirichletLNonvanishingRightOfHalf`, copied verbatim from
the lsernau/grh-lean predicate (commit 72fead10…) and from k2's predicate. It sets
`DirichletZeroTheorem := DirichletLNonvanishingRightOfHalf`. No zero-density estimate is used
anywhere in §3.1–3.2.

Consequence: k2's GRH machinery can be reused directly. k2 is on the same Lean (4.36.0) and
the same Mathlib pin (fc4f59e5), so it can be ported verbatim. The relevant pieces are:

| k2 / Our-Proof source | what it gives | use here |
|---|---|---|
| `k2/BuchstabSwitchingK2/External/SmoothExplicitFormula/PrimitiveExplicitFormulaProof.lean` `polySplineKernel_smoothExplicitFormula` (13.4k lines with deps, proved from `UpstreamGRHPremise`) | smoothed `θ_Φ(x;d,a)` with error `≤ (688 log d + 84741000)√x` for `1 ≤ d ≤ √x`, `(a,d)=1` | replaces Bordignon–Starichkova Lemma 3 after unsmoothing (§3.1, "short sequence of actual primes"). It also serves the low-rank single-class estimates in Lemma `transfer-pp` |
| `k2/.../External/CitedPremisesK2.lean` | `upstreamGRH_iff_dirichletLZerosOnLine`, primitive reduction `LFunction_eq_zero_iff_primitiveCharacter`, `smoothedThetaAP_eq_sum_characters`, imprimitive→primitive error bound | the character-orthogonality and imprimitive-character steps of `dist-rough-sw` and of `coprime.md` |
| `k2/.../External/SmoothExplicitFormula/{KernelMellinDecay,MellinDirichletIdentity,RectangleResidueMultiplicity,RightHalfPlaneLandau}.lean` | Mellin transform, contour shift and decay infrastructure for Dirichlet series | the 24-fold smoothed Perron integral in `dist-rough-sw` |
| `k2/BuchstabSwitching/External/MertensSums/ReciprocalPrimeSums.lean` | explicit Mertens errors | Lemma `transfer-euler` (Mertens with tail), the reciprocal prime sums `∑1/(p−2)` |
| `k2/BuchstabSwitchingK2/TailPureGRH/*` (Bonferroni pre-sieve, dispersion, Buchstab quadrature) | GRH-level sieve assembly | templates for the ordinary leaves of Lemma `transfer-euler` |
| `/tmp/op/section-2-3-lean/ChenSections/DirichletWindowFormula*.lean`, `DirichletPoissonZeroMass.lean`, `…JensenBounds.lean` (Lean 4.35) | GRH window explicit formulas; Jensen-type bounds for `log L` | alternative route for the Borel–Carathéodory/Jensen step of `dist-rough-sw` |

## 1. Summary table

| # | paper label | statement (in words) | inputs | class | Lean status |
|---|---|---|---|---|---|
| D0 | `[zero]` item 3 | `L(s,χ) ≠ 0` for `Re s > 1/2`, all `χ` | — | E (a Lean theorem upstream) | `DirichletZeroTheorem` (premise). The part `Re s ≥ 1` is ✔ via Mathlib. Item 4 ⇒ item 3 is ✔ (`zeroTheorem_of_criticalLine`) |
| D1 | Lemma `dist-rough-sw` | `g·1_I·1_{P^-(n)>w}` (`g=1` or `μ`) satisfies `dist-aux` at exponent `b` once `t = log log x ≥ max{8, √(4(37b+19)/δ), ∛(4(100log10+25log2)/δ)}` | D0; Borel–Carathéodory; Euler-factor deletion `(1+log w)^19`; Perron with kernel `(1−e^{−hs})^24/(hs)^24`; orthogonality | A (small `j`) and ✔ (large `j`) | `RoughSWLemma`. The large-`j` half is ✔ `roughSW_largeModuli`. The small-`j` half is the premise `RoughSWSmallModuliPremise`. Assembly is ✔ `roughSW_of_zeroTheorem` |
| D1a | (inside D1) | `φ(j) ≥ √(j/2)`; class count `≤ (B−A−1)/j+1`; bound `4U/√j+1` | — | A | ✔ `le_two_mul_totient_sq`, `card_filter_modEq_Ico_le`, `abs_apDisc_le_count` |
| D1b | (inside D1) | `t`-threshold ⇒ `U ≥ x^δ ≥ 2(log x)^b` | `e^t ≥ t³/4` | A | ✔ `two_logpow_le_of_threshold` |
| D2 | §3.1, Bordignon–Starichkova Lemma 3 | for primes, `|π(x;d,a) − li/φ| ≤ 0.640√x log x` (`3≤d≤√X₂`, `X₂≥4·10^18`). Its use: interval discrepancy `≤ 8√(2U)log(2U) + 2τ(k)` | D0 | E (GRH-conditional); replaceable by k2 | `BSLemma3Premise`. The reduced-class average identity is ✔ `sum_reduced_apDisc` |
| D3 | Prop. `dist-local` (Chan Prop. 3.2, effective) | three-modulus convolution `≤ x(log x)^{−A}` under `dist-ranges-a/b`, given `dist-aux` at `b = auxPrecision A B` and `log log x ≥ t₀` | Kuznetsov at cusps `∞,1` of `Γ₀(z)` (Drappeau L4.5), Kim–Sarnak `7/64`, Weil/Deligne, regular spectral large sieve `4·10^8 T²(1+M/z)`, `medium.md` (8)–(11) | E (spectral) + A (finite) + N | `DistLocalStatement`, `DistLocalPremise` (∃ `t₀`) |
| D3a | Lemma `dist-exceptional` | exceptional spectrum `≤ 60000(1+48MX/z)∑|b_m|²` | spectral decomposition of `L²(Γ₀(z)\H)`, Bessel `K_ν` integral | E (spectral theory) + A (`e^{−πe/2}`, `40000/log2 < 60000`) | not stated |
| D3b | proof of D3 | factorization `UQ^{5/2}(SR)^3 = (Q/U)^{35/16}(U²SR²)^{23/16}(UQS⁵R²)^{5/16}R^{−1/2}`, saving `3/512` | — | N/A | not yet (quick win) |
| D3c | proof of D3 / `medium.md` (11) | monomial threshold: each `C exp{b₁t+b₃t³+de^t/t−a₁e^t−ge^t/t³−j₂t²} ≤ 1/m₀` past its threshold (4 cases) | `e^t ≥ t⁴/24`, `e^t ≥ t⁷/5040` | A | ✔ `monomial_le_case_{length,rough,smooth,log}`, `sum_le_one_of_each` |
| D4 | §3.1 "Passage to the integer threshold" | at most 20900 original primes; Heath–Brown (order 3, cut `(2N)^{1/3}`); `B ≤ 125398`; `A = 501634`; `b = 17p+8840` | D1, D3, HB identity, divisor bound `τ(n)^c ≤ D(c,ε)n^ε` | A + N | `auxPrecision` defined. Table consistency ✔ (`table_deep`, `second_exponent`, `e0_deep`, `factorial_cube_le`) |
| D4a | ditto | `P_k < E_2(13003)` from the component logs (`log₁₀V<10^14`, `log₁₀F<10^13007`, divisor `<2^{9·10^13000}`, `(k!)^3 ≤ 20900^62700`) | — | N | partly: `factorial_cube_le` ✔ |
| D4b | ditto / `threshold.tex` | `log N > E_6(13999) > 10^50`; `E_4(P_k) < E_6(13003) < log N` | — | N | ✔ `log_gt_E6`, `E6_gt`, `deep_threshold`, `shallow_threshold` |
| D4c | ditto | `N/(2^125414(1+L)^12) ≤ x ≤ 2^125414 N ⇒ c₀x ≤ N ≤ x^{1+κ}` | `L ≥ E_6(13999)` | A | not yet |
| T1 | Lemma `transfer-pp` (both columns) | each admissible chart has signed progression error `≤ N/L^10` | D1, D2, D3, D4, HB, smoothing density `(2m+1)!t^m(1−t)^m/(m!)²`, multiplicative large sieve (ported ✔), Kloosterman bound (E) | A + E + N | `TransferPPStatement deepColumn` / `shallowColumn`, `TransferPPDeepPremise`. Table ✔ (`deepColumn_table`, `shallowColumn_table`) |
| T1a | after `transfer-pp` | tensor norm `4(J+901){3(5·10^30000+1)}^{J+900}((J+900)!)^3(1+10^13000)^900 < 10^{10^13007}` | — | N | ✔ `tensor_norm_bound` |
| T1b | ditto | shallow geometric weight `< 10^1800000` | — | N | ✔ `shallow_geometric_weight` |
| T1c | ditto | exact-mean change: `∑_{d≤N,(d,n)>1}1/φ(d) ≤ ek(1+L)/(N^α−1)`; `φ(pj) ≥ (p−1)φ(j)` | Mertens-type `∑1/φ(d)` | A | not yet |
| T2 | Lemma `transfer-euler` | ordinary upper/lower divisor sums: coefficients in `[−1,1]`, support squarefree `d<N^ℓ`, `(d,BN)=1`; densities within `(2e^{−γ}/v)F,f(ℓ/v) ± ε` in units `C_{BN}/L` | first-exit randomization of Euler labels; linear-sieve delay equations (ported `BuchstabFunctions` ✔); Mertens with explicit error (E / k2 MertensSums) | A + E | `TransferEulerStatement`, `TransferEulerDeepPremise` |
| T2a | ditto, cutoff clause | requested cutoff `1 ≤ ℓ/v₀ < 2`: upper sieve at `v=ℓ/2` majorizes and costs `4/ℓ+ε`; the lower bound is the zero sum | T2 | A | ✔ `transferEuler_requestedCutoff_upper`, `transferEuler_requestedCutoff_lower`, `upperCost_eq`, `Flin_two` |
| T2b | after `transfer-euler` | switched upper density `(6.76171214107017/c)(1+10^{−99})+10^{−99} < 6.761713` | certified integrals | N | not yet (trivial) |
| T3 | eq. `transfer-parent` | `Θ_Q(Bq₁…q_j)/Θ_Q(B) = (1−∑u_i)^{−1}∏(q_i−2)^{−1}`; `C_{BN}/(C_Nφ(B)) = ∏_{p∣B}(p−2)^{−1}` | `Core/SingularSeries` | A | not yet (quick win) |
| T4 | eq. `transfer-switch` | switched coefficient `≤ K_up/4` using `li(N) ≥ N/L`, `φ(B)C_N/(BC_{BN}) = ∏(p−2)/p` | T3 | A | not yet |
| T5 | rough-quotient kernel | Buchstab `ω` recursion error `10/(αL)²+2N^{−α}` per interval; partial-summation cost `10^4T₀^j{…}` | `|θ(x)−x| ≤ .2x/log²x` (E: Dusart) | A + E | not yet |
| T6 | prime reciprocal sums | `|∑_{N^u<p≤N^v,p∤M}1/(p−2) − log(v/u)| ≤ …` | Dusart (E) / k2 MertensSums | A | not yet |
| T7 | mesh quadrature | `2D'h(T+ε')^j + 4Gsjhα^{−1}T^{j−1} + 3G(2/h)^j jε'(T+ε')^{j−1}` | — | A | not yet |
| T8 | terminal cutoff checks | effective cutoffs `>10^{−310}`, `>9·10^{−21}`; depth-`d` exponent `≥ 10^{−320}`; marks `<900` | — | N | ✔ `deep_cutoff`, `shallow_cutoff`, `deep_prime_exponent`, `deep_marks` |
| T9 | depth/mark summations | `100·10^169·32·5^440(1600^441−1)/1599 < 10^1900`; `2·10^1900·750^900·10^{−9000} < 10^{−4500}`; parents `< 10^4820`; shallow `2·10^279·52^60·10^{−400} < 2·10^{−18}` | — | N | ✔ `external_coeff_total`, `ordinary_density_total`, `deep_parents_total`, `shallow_density_total` |
| T10 | truncation (≥20000 factors) | Selberg two-form sieve `≤ 2001C_NN/(D₁(αL)²)`; `4000α^{−2}750^900(750e/19999)^19999 < 10^{−16000}`; total `< 10^{−14000}` | ported Selberg (`SelbergLambdaSq`, `SelbergDiagonalization`) | A + N | numerics ✔ `truncation_term`, `truncation_total`; sieve step not yet |
| T11 | squares and `p∣N` | `10^1900(2/τ)^900(L/log2 + N/(N^τ−1)) < 10^{−9000}H_N` | `C_N ≥ 1/2` (✔ in Core) | A | not yet |
| T12 | Prop. `transfer-count` | counting: `w ≤ 1` on squarefree 1–2-factor complements, `≤ 0` on other squarefree ones ⇒ `D_b ≥ (D − ε − U_b)H_N` | `Core/Split` | A | ✔ `transfer_count`, `primeSum_le_D12_add` |
| T12a | ditto | the common errors (progression, marked integration, ordinary density, truncation, squares) total `< 10^{−4499}H_N` | T1–T11 | N | ✔ `common_errors_total`, `CommonErrors.total_lt` |
| T12b | ditto | unit and non-squarefree exceptions `1 + 59N/(4(N^a−1)) < 10^{−300}H_N` (`L ≥ 10000`); `(10+3·C(11,2))/10 < 18`; `12a > 1` | — | A + N | partly ✔ (`eight_band_pointwise`, `twelve_a`) |
| B | bridge | finer premises (root-charged and common errors separated) ⇒ `SignedSievePremises` | T12a | — | ✔ `SplitSignedPremises.toSignedSievePremises`, `budgets_have_room` |

## 2. Lean files and statement shapes

- `GoldbachBelowTwo/External/ZeroTheorem.lean`: `DirichletLNonvanishingRightOfHalf`
  (verbatim), `DirichletZeroTheorem`, `DirichletCriticalLineTheorem`, `ZeroFreeHalfPlane`.
- `Distribution/Defs.lean`: `apSum`, `copSum`, `apDisc`. The last is exactly the left side of
  `dist-aux`: `∑_{n≡a(d),(n,k)=1}α − φ(d)^{−1}∑_{(n,kd)=1}α`.
- `Distribution/RoughSW.lean`: `RoughSWHyp` lists the lemma's hypotheses verbatim, with
  `I=[A,B) ⊂ [U,2U]`. The file also defines `AuxBound`, `RoughSW J`, `RoughSWLemma` and
  `RoughSWSmallModuliPremise`.
- `Distribution/Threshold.lean`: lemmas about the tower `E`, and the monomial lemma.
- `Distribution/Numerics.lean`: every displayed numerical inequality listed above. They are
  proved by `norm_num` (with a raised `exponentiation.threshold`) or `decide +kernel`. Huge
  numbers stay abstract in `tensor_norm_of`.
- `Distribution/Statements.lean`: `DistRanges`, `localConvolution`, `DistSequences`,
  `DistLocalStatement`/`Premise`, `BSLemma3Premise`, `LogRegion`, `ModAtom` (with
  `Admissible`, which states the four range inequalities for every local scale and every
  medium length), `PPChart.error`, `PPColumn`, `deepColumn`/`shallowColumn`,
  `TransferPPStatement`, `EulerWeights`, `TransferEulerStatement`, and the proved
  requested-cutoff clauses.
- `Distribution/Bridge.lean`: `transfer_count`, `CommonErrors` (with the paper's bounds as
  parameters), `SplitSignedPremises`, and the bridge to `SignedSievePremises`.
- `Distribution/All.lean`: the umbrella module.

Known modelling gaps, to be fixed in the next rounds:
- `TransferPPStatement` models a region as one list of affine log-walls, and the modulus
  coefficient as a list of three-factor atoms. The paper's "ancestor/subset" support
  conditions are subsumed by the requirement that each atom be `Admissible`. The paper also
  allows the factorization to depend on the medium variable. If that is needed, `atoms` must
  become a function of the HB chart.
- `DistLocalPremise` is existential in `t₀`. The explicit `t₀` (`medium.md` (11)) needs the
  monomial list transcribed (WP-8).
- In `BSLemma3Premise` the offset of `li` is existential, because only differences are used.
  The premise uses the evaluation `q_G ≤ 0.640` rather than the full `q_G` formula.

## 3. Recommended next work packages (each sized for one agent)

1. **WP-1 Port the k2 GRH prime progression theorem.** Port
   `SmoothExplicitFormula/*`, `CitedPremisesK2` and `TranscendentSmoothBridgeK2` (same pin).
   Then prove the §3.1 interval estimate for primes: for `3 ≤ j ≤ √U`, the `apDisc` over primes
   in `(Y₁,Y₂] ⊂ [U,2U]` is `≲ U^{3/4}polylog`, via smooth majorant and minorant kernels. This
   discharges `BSLemma3Premise`'s role. Use `sum_reduced_apSum` for the average over reduced
   classes. Also check that the weaker bound suffices where the paper uses `8√(2U)log(2U)`
   (only below the dividing point `(log x)^{2b+8} ≤ √U`).
2. **WP-2 `RoughSWSmallModuliPremise` from GRH.** Steps: the partial-summation bound
   `|L(s,χ)| ≤ j|s|/Re s`; Borel–Carathéodory on `|s−(3/2+iv)|<1` (alternatively Our-Proof's
   Jensen bounds); deletion of Euler factors; Perron with the 24-fold box kernel (using k2's
   Mellin infrastructure); orthogonality.
3. **WP-3 Elementary arithmetic lemmas.**
   - (T3) `C_{BN}/(C_Nφ(B)) = ∏_{p∣B}(p−2)^{−1}` for odd squarefree `B` coprime to `N`, and
     `transfer-parent`.
   - (T4) `φ(B)C_N/(BC_{BN}) = ∏(p−2)/p`, and `li(N) ≥ N/log N`.
   - (T1c) `φ(pj) ≥ (p−1)φ(j)`, and `∑_{d≤N,(d,n)>1}1/φ(d) ≤ ek(1+L)/(N^α−1)`.
   - (T12b) `1 + 59N/(4(N^a−1)) < 10^{−300}H_N` for `L ≥ 10000`.
   - (T11) the square/`p∣N` bound.
4. **WP-4 Threshold numerics.**
   - (D4a) `log D(c,e) ≤ c⌊2^{c/e}⌋·(−log(1−2^{−e/c}))`, and the bound
     `log D(2,10^{−13000}/4) < 2^{9·10^13000}`. Keep everything symbolic, as `tensor_norm_of`
     does.
   - `P_k < E_2(13003)`, and the shallow `P < E_2(483)`.
   - (D4c) the `x`-range implications.
   - (D3b) the exponent identity and the `3/512` saving.
   - (T2b) the `6.761713` bound.
5. **WP-5 Divisor bound and Heath–Brown identity.** Prove `τ(n)^c ≤ D(c,ε)n^ε`. Prove the
   order-3 Heath–Brown identity `Λ = ∑_{j≤3}(−1)^{j−1}C(3,j)μ_{≤Z}^{*j}*1^{*(j−1)}*log` with
   `Z=(2N)^{1/3}`. Prove the box count `(3L)^m` and the coefficient sum `7^k`.
6. **WP-6 Linear sieve leaf (`TransferEulerStatement`).** Build the first-exit/Buchstab-
   iterated upper and lower divisor sums, prove the pointwise sieve inequalities and the
   support, and bound the densities by `F,f` using the ported delay equations and k2's
   `MertensSums`. The requested-cutoff clause already exists. This WP alone removes one
   premise up to Mertens.
7. **WP-7 Truncation and rough-quotient pieces (T5, T6, T10).** Prove the two-form Selberg
   upper bound `≤ 2001C_NN/(D₁(αL)²)` from the ported Selberg diagonalization. Prove the
   reciprocal prime sum `∑1/(p−2)` with a Dusart-type premise, and the `ω` recursion error.
8. **WP-8 Spectral premises for Prop. `dist-local`.** State the external inputs precisely:
   Kuznetsov for `Γ₀(z)` at two cusps (Drappeau L4.5), Kim–Sarnak `θ=7/64`, the Weil bound
   for Kloosterman sums, and the regular-spectrum large sieve with `4·10^8`. Prove the finite
   parts: Lemma `dist-exceptional` from a spectral premise, the multiplicity counts, and
   transcription of `medium.md` (9)–(11), using the monomial lemma.
9. **WP-9 Transfer-pp assembly.** Derive `TransferPPStatement deepColumn` from
   `RoughSWLemma`, WP-1, `DistLocalPremise`, WP-5 and the ported multiplicative large sieve.
   The remaining premise should be the no-medium Fourier completion with the Kloosterman bound
   only.
10. **WP-10 Bridge with the actual weight.** With the agents working on `SignedWeight`,
    express `rows_main`, `positive_main` and `excluded_main` of `SplitSignedPremises` in
    terms of `TransferPPStatement`, `TransferEulerStatement` and the root prices. Then the
    common errors are charged by the proved `CommonErrors.total_lt`.
