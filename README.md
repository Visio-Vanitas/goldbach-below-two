# Goldbach below two

This repository contains the computational supplements to *An explicit threshold for $1+1.70$ in Goldbach’s problem and a bound for all even integers*, by Zihao Guo, Nero Ziyu Li, Zhengwang Luo, Zihao Shen, and Ziang Yan. [Read the paper on Zenodo](https://doi.org/10.5281/zenodo.24739367).

## Certificates and proofs

| File | What it contains |
| --- | --- |
| [sieve-170.zip](supplements/sieve-170.zip) | Signed sieve weights, integration data, and an integer verifier for the explicit $1+1.699998$ bound. |
| [Q148-R015-all-even-19996.zip](supplements/Q148-R015-all-even-19996.zip) | The certificate and interval checks for $1+1.9996$ for every even $N\ge 4$. Start with `all-even-19996/README.md` in the archive. |
| [threshold-supplement.zip](supplements/threshold-supplement.zip) | Numerical inputs and checks for the eight-band estimates. Start with `INDEX.md`. |
| [zhu-proof-package.zip](supplements/zhu-proof-package.zip) | Source data and reproduction scripts for the twelve-band estimates. Start with `README.md`. |
| [analytic-proofs.zip](supplements/analytic-proofs.zip) | Expanded analytic proofs for the distribution and transfer estimates. Start with `INDEX.md`. |

## Run the checks

From the repository root, run the following commands with Python 3.10 or later. The three checks use the Python standard library.

```sh
python -m zipfile -e supplements/sieve-170.zip sieve-170
python sieve-170/verify.py
python check-comparison.py
python endpoint-check.py
```

The main verifier checks the signed-weight comparison and its endpoint. [check-comparison.py](check-comparison.py) checks the twelve-band comparison, and [endpoint-check.py](endpoint-check.py) checks the eight-band endpoint. [factor-region.py](factor-region.py) regenerates the paper’s factor-region figure using Matplotlib and NumPy.

## Lean 4 formalization

[The Lean development](lean/README.md) includes the sieve estimates, numerical certificates, and theorems that combine them. The entries for Theorems 3.12 and 4.1 take explicit analytic estimates as hypotheses. The shifted-prime result uses the factor exponent $0.72$, while Corollary 5.2 of the paper uses $0.699998$. See the [premise index](lean/PREMISES.md) and [handoff notes](lean/HANDOFF.md) for the individual hypotheses and remaining work.

```sh
cd lean
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
```

Lean formalizations are welcome as pull requests against `main`. Please identify the manuscript statement or certificate inequality that the Lean code verifies.
