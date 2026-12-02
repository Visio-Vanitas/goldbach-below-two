"""Export the 1,904-cell finite comparison of the all-even theorem (paper §4.1) to Lean.

Usage:  python3 -B scripts/export_cells.py /tmp/ae/all-even-19996

Reproduces the per-cell choices of `certificate/arithmetic.py` (theta, the lower bound `g`
for the large-sieve denominator `G_*(e^{theta a})`, the margin `m`, the volume `v`) and
replaces each 45-digit decimal exponential by an upper bound obtained with *exactly* the
integer algorithm that Lean re-runs (`expLow`, `taylorUpQ` in
`GoldbachBelowTwo/Certificates/AllEvenCells/Defs.lean`).  It then recomputes every ratio and
lower coefficient with exact fractions, in the same way as the Lean checker, and asserts the
thresholds `ratio < 0.998870632`, `coefficient > 0.00000775972` before writing

  GoldbachBelowTwo/Certificates/AllEvenCells/DataNN.lean   (16 chunks of cells)
  GoldbachBelowTwo/Certificates/AllEvenCells/GTable.lean   (table values of G_*(n) used)
"""
import math
import sys
from fractions import Fraction as F
from pathlib import Path

CERT = Path(sys.argv[1] if len(sys.argv) > 1 else '/tmp/ae/all-even-19996')
sys.path.insert(0, str(CERT / 'certificate'))
import arithmetic  # noqa: E402
from cell_inputs import cells, columns  # noqa: E402

OUT = Path(__file__).resolve().parents[1] / 'GoldbachBelowTwo' / 'Certificates' / 'AllEvenCells'

DELTA = F(1, 2500)
BETA = 1 - DELTA
S = 10 ** 50          # Lean: `SC`
TAYLOR = 40           # Lean: `taySum` fuel
FUEL = 64             # Lean: `powDown` fuel
NUP = 12              # Lean: `taylorUpQ` uses `exp_bound'` with n = 12
RATIO = F('.998870632')
COEF = F('.00000775972')


# ---------------------------------------------------------------- Lean mirror
def tay_sum(p, d, k, j, t, acc):
    while k:
        t = t * p // (d * (j + 1))
        acc += t
        j += 1
        k -= 1
    return acc


def pow_down(A, f, n):
    if f == 0:
        return 0
    if n == 0:
        return S
    h = pow_down(A, f - 1, n // 2)
    h2 = h * h // S
    return h2 if n % 2 == 0 else h2 * A // S


def exp_low(s):
    """Lean `expLow s.num s.den`: S * (lower bound of exp s), s >= 0."""
    p, q = s.numerator, s.denominator
    n = p // q + 1
    return pow_down(tay_sum(p, q * n, TAYLOR, 0, S, S), FUEL, n)


def qtay(x, n):
    tot, term = F(0), F(1)
    for i in range(n):
        tot += x ** i / math.factorial(i)
    return tot


def taylor_up(x):
    """Lean `taylorUpQ`: Mathlib `Real.exp_bound'` with n = 12, valid for 0 <= x <= 1."""
    return qtay(x, NUP) + x ** NUP * (NUP + 1) / (math.factorial(NUP) * NUP)


def round_up(x, digits=32):
    """Smallest decimal with `digits` significant digits that is >= x (x > 0)."""
    e = digits - 1 - math.floor(math.log10(x)) if x >= 1 else digits + len(str(int(1 / x)))
    k = 10 ** max(e, 0)
    n = -(-x.numerator * k // x.denominator)
    return F(n, k)


def exp_neg_up(s):
    """Upper bound U for exp(-s) with Lean check `1 <= U * (expLow s / S)`."""
    assert s >= 0
    R = exp_low(s)
    U = round_up(F(S, R))
    assert U * F(R, S) >= 1
    return U


def exp_pos_up(x):
    assert 0 <= x <= 1
    U = round_up(taylor_up(x))
    assert taylor_up(x) <= U
    return U


def lossq(t, c):
    elow = qtay(t, 13)
    assert elow > 2
    x = c / ((elow - 2) * t)
    assert 0 <= x < 1
    return 1 / (1 - x)


# ---------------------------------------------------------------- the certificate
def main():
    table = arithmetic.denominators(1_500_000)
    out = []
    gtable = {}
    worst = (F(0), None)
    least = (F(1), None)
    for cell in cells():
        a, c, v, m, loss, quad = cell
        if a >= 980:
            continue
        if a == 310:
            m = max(m, F('0.001581522'))
        out.append(dict(a=a, c=c, v=v, m=m, quad=quad, loss=loss))
    # log z is not returned by cells(): re-read it from the same rows.
    import csv
    from cell_inputs import ROOT
    with (ROOT / 'inputs/square_refund.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    rows.insert(0, dict(a='42.83', b='43', logz='4.0625'))
    logz = {F(r['a']): F(r['logz']) for r in rows}
    cellsout = []
    for d in out:
        a, c, v, m, quad, loss = d['a'], d['c'], d['v'], d['m'], d['quad'], d['loss']
        t = logz[a]
        assert lossq(t, c) == loss
        special = a in (228, 315)
        # ---- arithmetic.py's choices, verbatim
        k = arithmetic.exp_up(DELTA * c / (2 * BETA))
        if quad:
            prime_cost = 4 * (k / 3 - F(1, 5)) + F('.0065')
        else:
            prime_cost = k / 3 + F('.011')
        prime_cost = min(F('2.51012'), 2 * (prime_cost + F('.012551')) / (1 - F('9.211') / a))
        length = F('.338') if quad else F('.256')
        if a >= 65:
            length = F('.3334') if quad else F('.2501')

        def rank(j):
            y = float(a) * j / 1000
            g = max(table[min(1_500_000, int(math.exp(min(15, y))))] / 10 ** 15,
                    3 * ((y - .845) ** 2 / 8 + .45 * (y - .845)))
            return (float(length * DELTA / BETA) + float(prime_cost) * math.exp((2 * j / 1000 - .5) * float(a)) / float(a)) / g
        th = F(min((j for j in range(150, 246) if a * j / 1000 > 7), key=rank), 1000)
        y = a * th
        floor_lower = int(1 / arithmetic.exp_up(-min(y, F(15))))
        u = y - F('.845')
        gform = 3 * (u * u / 8 + F('.45') * u)
        gN = min(1_500_000, floor_lower)
        gtab = F(table[gN], 10 ** 15)
        g, gNused = gform, 0
        if gtab > gform:
            # keep the closed form (ae:den) when it already passes, to keep the table small
            trial = dict(a=a, c=c, t=t, v=v, m=m, quad=quad, th=th, g=gform, special=special)
            trial.update(exp_bounds(a, c, th, quad, special))
            rho, coef = lean_ratio(trial)
            if not (rho < RATIO and coef > COEF):
                g, gNused = gtab, gN
                assert F(exp_low(y), S) >= gN
                gtable[gN] = gtab
        gN = gNused
        rec = dict(a=a, c=c, t=t, v=v, m=m, quad=quad, th=th, g=g, gN=gN, special=special)
        rec.update(exp_bounds(a, c, th, quad, special))
        rho, coef = lean_ratio(rec)
        if special:
            assert rho <= columns((a, c, v, m, loss, quad)) * (1 + F(1, 10 ** 20))
        assert rho < RATIO and coef > COEF, (a, c, float(rho), float(coef))
        worst = max(worst, (rho, (a, c)))
        least = min(least, (coef, (a, c)))
        cellsout.append(rec)
    assert len(cellsout) == 1904
    assert cellsout[0]['a'] == F('42.83') and cellsout[-1]['c'] >= 980
    for x, y in zip(cellsout, cellsout[1:]):
        assert x['c'] == y['a']
    print('cells', len(cellsout), 'worst ratio', float(worst[0]), worst[1],
          'least coefficient', float(least[0]), least[1], 'table entries', len(gtable))
    write(cellsout, gtable)


def exp_bounds(a, c, th, quad, special):
    """Lean-checkable exponential bounds (see `checkCell`)."""
    if not special:
        return dict(kU=exp_pos_up(c / 4998), k2U=F(1),
                    n1U=exp_neg_up((F(1, 2) - 2 * th) * a),
                    n2U=exp_neg_up((1 - th) * a),
                    n3U=exp_neg_up((1 - th * (1 + 1 / BETA)) * a))
    assert not quad
    h, cut, th2 = F('.0001'), F('.47'), F('.14')
    return dict(kU=exp_pos_up(3 * h), k2U=exp_pos_up(3 * h / 2),
                n1U=exp_neg_up((F(1, 2) - 2 * th2) * a),
                n2U=exp_neg_up(2 * (1 - cut * (1 + 1 / BETA)) * a),
                n3U=exp_neg_up((1 - th2) * a))


def lean_ratio(r):
    """Exactly the rational computation of Lean `cellRatio`/`cellCoef`."""
    a, c, t, v, m, quad, th, g = (r[k] for k in ('a', 'c', 't', 'v', 'm', 'quad', 'th', 'g'))
    loss = lossq(t, c)
    if r['special']:
        h = F('.0001')
        main = loss * (1 + F(1, 10 ** 7)) ** 2 * r['kU'] * (1 + 1 / (F('1.88') * a))
        main *= (F(1, 2499) + 6 * h / (F('.94') * a)) / (F('1.5') * ((F('.14') * a - F('.5')) / 2 + F('.45')))
        char = 98 * r['k2U'] * (1 + F('.03') * c / h) * c ** 3 * r['n1U']
        omitted = 15 / a * r['n2U'] + 2 * c * r['n3U']
        rho = (main + char + omitted) / (m * v)
        norm = m / 2
    else:
        K = r['kU']
        pc = 4 * (K / 3 - F(1, 5)) + F('.0065') if quad else K / 3 + F('.011')
        J = min(F('2.51012'), 2 * (pc + F('.012551')) / (1 - F('9.211') / a))
        D = (F('.3334') if quad else F('.2501')) if a >= 65 else (F('.338') if quad else F('.256'))
        norm = m * (F(2, 3) if quad else F(1, 2))
        upper = (loss * (D / 2499 + F('1.000001') * J * r['n1U'] / a) / g + r['n2U'] + r['n3U']) / v
        rho = upper * c / norm
    return rho, (1 - rho) * norm * a * v / loss


def q(x):
    x = F(x)
    return f'({x.numerator}/{x.denominator})' if x.denominator != 1 else f'({x.numerator})'


def write(cs, gtable):
    OUT.mkdir(parents=True, exist_ok=True)
    nchunks = 16
    size = -(-len(cs) // nchunks)
    for i in range(nchunks):
        part = cs[i * size:(i + 1) * size]
        name = f'Data{i + 1:02}'
        lines = [
            'import GoldbachBelowTwo.Certificates.AllEvenCells.Defs',
            'import GoldbachBelowTwo.Certificates.AllEvenCells.GTable', '',
            f'/-! Cells {i * size + 1}–{i * size + len(part)} of the all-even finite comparison',
            '(generated by `scripts/export_cells.py`; do not edit). -/', '',
            'namespace GoldbachBelowTwo.AllEvenCells', '',
            f'/-- Cells {i * size + 1}–{i * size + len(part)}. -/',
            f'def cells{i + 1:02} : List Cell := [']
        for j, r in enumerate(part):
            sep = ',' if j + 1 < len(part) else ']'
            lines.append(
                f"  ⟨{q(r['a'])}, {q(r['c'])}, {q(r['t'])}, {q(r['v'])}, {q(r['m'])}, "
                f"{'true' if r['quad'] else 'false'}, {q(r['th'])}, {q(r['g'])}, {r['gN']}, "
                f"{'true' if r['special'] else 'false'}, {q(r['kU'])}, {q(r['k2U'])}, "
                f"{q(r['n1U'])}, {q(r['n2U'])}, {q(r['n3U'])}⟩{sep}")
        lines += ['',
                  f'theorem cells{i + 1:02}_ok : checkCells gTable cells{i + 1:02} = true := by',
                  '  decide +kernel', '',
                  'end GoldbachBelowTwo.AllEvenCells', '']
        (OUT / f'{name}.lean').write_text('\n'.join(lines))
    lines = ['import Mathlib', '',
             '/-! Table values `G_*(n) ≥ g` used by the all-even cells (paper §4.1, "The finite sum for',
             '`G_*(Q)` is evaluated through the smaller of ⌊Q⌋ and 1,500,000", coefficients rounded down',
             'on the grid `10^{-15}`). Generated by `scripts/export_cells.py`; do not edit. -/', '',
             'namespace GoldbachBelowTwo.AllEvenCells', '',
             '/-- Pairs `(n, g)` with the claim `g ≤ G_*(n)` (rounded-down table of the generic',
             'large-sieve denominator). -/',
             'def gTable : List (ℕ × ℚ) := [']
    items = sorted(gtable.items())
    for j, (n, g) in enumerate(items):
        lines.append(f'  ({n}, {q(g)})' + (',' if j + 1 < len(items) else ']'))
    lines += ['', 'end GoldbachBelowTwo.AllEvenCells', '']
    (OUT / 'GTable.lean').write_text('\n'.join(lines))


if __name__ == '__main__':
    main()
