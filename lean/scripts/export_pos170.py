"""Export the positive-part data of the 1+1.70 certificate to Lean.

Usage (from lean/):
    python3 scripts/export_pos170.py [../supplements/sieve-170.zip | extracted-dir]
Writes GoldbachBelowTwo/Certificates/Pos170/Coeff.lean, Pos170/DataNN.lean and
GoldbachBelowTwo/Certificates/Pos170.lean.

Source: work/below170/weights/advance-replay.py run on advance-actual-seed.json, exactly as
advance-official-manifest.py runs it.  The replay loops over the 32044 angular patterns
(`extended/problem.json` masses, `extended/mass.txt` labels); on the 15629 patterns with
positive weight `w = raw_weight(b)` it adds to `cost`

* `r = #15 in b = 0`:  `w * (K*m - max(d, local))`;
* `r > 0`:             `w*K*m - max(opts)`, with `a = min(w, r*pen0)`,
  `z = sum_i min(w, r*pen_i) * x_i`, `Y = a*v + z` and the options
  `w*d + sl*a*v + floor*z`, `(w-a)*d + K*Y`, and, if `local > d`, `(w-a)*local + K*Y` and
  (if a ceiling `c` is recorded) `w*local + (K-c)*Y`.

The script exports per positive pattern `(b, units, mNum, d, local, vNum, xNums, sl, ceil)`
(`m = mNum/10^15`, `v = vNum/10^20`, `x_i = xNum_i/10^20`, `w = units/10^7`), re-runs this
formula itself and checks that it reproduces the replay's `cost` (= `actual_positive_cost`)
and that `units` is the replay's `raw_weight * 10^7`.  It also exports the twenty band-15
subintervals `(lo, hi, pen, fee)` with `charge = sum pen*fee` (= `total_marker_fee`).
Patterns are sorted by the injective base-4096 code `enc` and split into chunks of 1000.
"""
import io, json, runpy, sys, tempfile, zipfile
from contextlib import redirect_stdout
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

src = sys.argv[1] if len(sys.argv) > 1 else "../supplements/sieve-170.zip"
if Path(src).is_dir():
    root = Path(src)
else:
    tmp = tempfile.mkdtemp()
    zipfile.ZipFile(src).extractall(tmp)
    root = Path(tmp)
folder = root / "work/below170/weights"
study = folder.parent

sys.argv = ["advance-replay.py", "advance-actual-seed.json"]
with redirect_stdout(io.StringIO()):
    v = runpy.run_path(str(folder / "advance-replay.py"))
data = v["data"]
K, floor, oldK, den, pden = v["K"], v["floor"], v["oldK"], v["den"], v["pden"]
assert K == F(414614669931, 62500000000) and floor == F(1536, 233) and den == 10**7 and pden == 10**20
assert v["cost"] == F(data["actual_positive_cost"]) and v["positive"] == 15629
pen = v["pen"]
coef = v["coef"]
par = (0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)


def units(b):
    tagged = [x for x in b if x < 16]
    u = 18 * den - coef[(2001,)] * int(0 in b)
    u += sum(coef[c] for t in range(1, 5) for c in combinations(tagged, t))
    u += sum(coef[c] for c in combinations([100 + par[t] for t in tagged], 2))
    u += sum(coef[(j,)] for j in b if 16 <= j < 24)
    return u


def enc(l):
    n = 0
    for x in reversed(l):
        n = x + 1 + 4096 * n
    return n


direct, nw, five, single, tri = v["direct"], v["nw"], v["five"], v["single"], v["tri"]
direct_hist, ext, ceilings = v["direct_hist"], v["ext"], v["ceilings"]
left, J, right, caps = v["left"], v["J"], v["right"], v["caps"]

pats = []
nonpos = []
for (num, _), line in zip(v["cells"], v["lines"], strict=True):
    n, *b, _, _ = map(int, line.split())
    assert b == sorted(b) and n >= 3 and all(x < 25 for x in b)
    u = units(b)
    assert F(max(u, 0), den) == v["raw_weight"](b)
    if u <= 0:
        nonpos.append(b)
        continue
    key = ",".join(map(str, b))
    m = F(num, 10**15)
    ordinary = max(direct.get(key, 0), nw.get(key, 0)); f = five.get(key, 0)
    saved = max(ordinary + f if n == 3 else max(ordinary, f), single.get(key, 0), tri.get(key, 0))
    d = max(0, saved - (oldK - K) * m, direct_hist.get(key, 0)); local = ext.get(key, 0)
    r = b.count(15)
    e = dict(b=b, u=u, num=num, d=F(d), loc=F(local), vnum=0, xs=[], sl=F(0), ceil=None)
    if r:
        e["vnum"] = max(int(J.get(key, 0)), sum(left.get(key, [])))
        e["xs"] = [int(x) for x in right["sums"].get(key, [])]
        sl = floor
        if key in caps:
            t = F(caps[key][0]); sl = max(sl, min(K, 4 / t) if t else K)
        e["sl"] = sl
        if key in ceilings:
            e["ceil"] = F(int(ceilings[key]), 10**9)
    pats.append(e)
assert len(pats) == 15629 and len(nonpos) == 32044 - 15629


def cost(e):
    w = F(e["u"], den); m = F(e["num"], 10**15); d, loc = e["d"], e["loc"]; r = e["b"].count(15)
    if r == 0:
        return w * (K * m - max(d, loc))
    a = min(w, r * pen[0]); vv = F(e["vnum"], pden)
    z = sum((min(w, r * s) * F(x, pden) for s, x in zip(pen[1:], e["xs"])), F(0))
    Y = a * vv + z
    opts = [w * d + e["sl"] * a * vv + floor * z, (w - a) * d + K * Y]
    if loc > d:
        opts.append((w - a) * loc + K * Y)
        if e["ceil"] is not None:
            opts.append(w * loc + (K - e["ceil"]) * Y)
    return w * K * m - max(opts)


total = sum(cost(e) for e in pats)
assert total == v["cost"], "cost formula mismatch"

# twenty band-15 subintervals
Jd = json.loads((study / "advance-micro-all-J.json").read_text())
assert Jd["J"] == ["1051/4000", "83090653/306400000"]
fee0 = F(int(Jd["prices"]["HB4_upper_14"]), 10**14)
assert fee0 == F(45558926865371, 10**14)
grid = int(right["grid"]); ends = [int(x) for x in right["endpoints"]]
assert F(ends[0], grid) == F(83090653, 306400000) and len(ends) == 20 and grid == 1838400000
segs = [(F(1051, 4000), F(ends[0], grid), pen[0], fee0)]
for i in range(19):
    segs.append((F(ends[i], grid), F(ends[i + 1], grid), pen[i + 1], F(right["fees"][i])))
charge = sum(p * f for _, _, p, f in segs)
assert charge == v["charge"] == F(data["total_marker_fee"])
assert all(a < b for a, b, _, _ in segs) and all(segs[i][1] == segs[i + 1][0] for i in range(19))

pats.sort(key=lambda e: enc(e["b"]))
assert len({enc(e["b"]) for e in pats}) == len(pats)

CH = 800
chunks = [pats[i:i + CH] for i in range(0, len(pats), CH)]


def q(x):
    x = F(x)
    return f"({x.numerator}/{x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"


def nn(x):
    x = F(x); assert x >= 0
    return [x.numerator, x.denominator]


def entry(e):
    """Raw row `[nb, *b, W, mNum, dN, dD, locN, locD, vNum, nx, *xs, slN, slD, cflag, cN, cD]`
    (decoded by `Pos170.decode`; all entries natural numbers)."""
    assert e["u"] > 0
    c = [0, 0, 1] if e["ceil"] is None else [1] + nn(e["ceil"])
    row = ([len(e["b"])] + e["b"] + [e["u"], e["num"]] + nn(e["d"]) + nn(e["loc"]) + [e["vnum"], len(e["xs"])]
           + e["xs"] + nn(e["sl"]) + c)
    assert all(isinstance(x, int) and x >= 0 for x in row)
    return "  [" + ", ".join(map(str, row)) + "]"


out = Path("GoldbachBelowTwo/Certificates/Pos170")
out.mkdir(parents=True, exist_ok=True)
names = []
for i, ch in enumerate(chunks, 1):
    nm = f"Data{i:02d}"; names.append(nm)
    s = sum(cost(e) for e in ch)
    SUB = 100
    parts = [ch[j:j + SUB] for j in range(0, len(ch), SUB)]
    body = ""
    for k, pt in enumerate(parts, 1):
        nmk = f"part{i:02d}_{k}"
        body += f"""/-- Positive patterns, chunk {i}, part {k} (raw rows, see `decode`). -/
def raw{i:02d}_{k} : List (List ℕ) := [
""" + ",\n".join(entry(e) for e in pt) + f"""]

def {nmk} : List PosPat := raw{i:02d}_{k}.map decode

theorem {nmk}_units : {nmk}.all PosPat.unitsOK = true := by decide +kernel

theorem {nmk}_cost : ({nmk}.map PosPat.cost).sum = {q(sum(cost(e) for e in pt))} := by decide +kernel

"""
    pn = [f"part{i:02d}_{k}" for k in range(1, len(parts) + 1)]
    txt = f"""/-
Generated by `scripts/export_pos170.py` from `supplements/sieve-170.zip`; do not edit.
Chunk {i} of {len(chunks)} of the 15629 positive angular patterns (sorted by `enc`), in parts
of {SUB} (one kernel check per part keeps memory small).
-/
import GoldbachBelowTwo.Certificates.Pos170.Coeff

namespace GoldbachBelowTwo.Pos170

set_option maxRecDepth 100000

""" + body + f"""/-- Positive patterns, chunk {i}. -/
def chunk{i:02d} : List PosPat := {" ++ ".join(pn)}

/-- Each exported weight is `SignedWeight.patternUnits` of its pattern (fast evaluator). -/
theorem chunk{i:02d}_units : chunk{i:02d}.all PosPat.unitsOK = true := by
  simp only [chunk{i:02d}, List.all_append, {", ".join(x + "_units" for x in pn)}, Bool.and_self]

/-- Partial sum of the pattern costs. -/
theorem chunk{i:02d}_cost : (chunk{i:02d}.map PosPat.cost).sum = {q(s)} := by
  simp only [chunk{i:02d}, List.map_append, List.sum_append, {", ".join(x + "_cost" for x in pn)}]
  norm_num
end GoldbachBelowTwo.Pos170
"""
    (out / f"{nm}.lean").write_text(txt)

seedrows = [(k[1:], k[0] * u) for k, u, _ in data["weights"]]
assert len(seedrows) == 190
B = 16
buckets = [[(enc(k), c) for k, c in seedrows if enc(k) % B == i] for i in range(B)]
tab = """/-
Generated by `scripts/export_pos170.py` from `supplements/sieve-170.zip`; do not edit.

* `segs` : the twenty band-15 subintervals `(lo, hi, pen, fee)` (in `log q / log N`): the
  deduction `pen` per prime factor in `[lo, hi)` (`segment_penalty_numerators / 10^7`) and the
  upper price `fee` of the number of such factors (first: `HB4_upper_14` on
  `J = [1051/4000, 83090653/306400000]`, then `advance-extra-mass-all-17-35.json` `fees`).
  `charge = sum pen * fee = total_marker_fee`.
* `buckets` : the 190 signed rows `(enc key, sign * units)` (file order), split by `enc key % 16`.
-/
import Mathlib

namespace GoldbachBelowTwo.Pos170

def segs : List (ℚ × ℚ × ℚ × ℚ) := [
""" + ",\n".join(f"  ({q(a)}, {q(b)}, {q(p)}, {q(f)})" for a, b, p, f in segs) + """]

def buckets : List (List (ℕ × ℤ)) := [
""" + ",\n".join("  [" + ", ".join(f"({n}, {c})" for n, c in bk) + "]" for bk in buckets) + """]

end GoldbachBelowTwo.Pos170
"""
(out / "Tables.lean").write_text(tab)
print("patterns", len(pats), "chunks", len(chunks), "15-patterns", sum(1 for e in pats if 15 in e["b"]))
print("cost", total, float(total)); print("charge", charge, float(charge))
print("nonpositive", len(nonpos))
