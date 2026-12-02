import GoldbachBelowTwo.Main.SignedThresholdFine
import GoldbachBelowTwo.External.Pos170Premises

/-!
# Theorem 3.12 with the positive part split into per-pattern premises

Same conclusion as `signed_pointwise_fine`, but `positive_upper` is no longer a premise:
it is derived from `Pos170Premises` (15,629 per-pattern bounds, 20 subinterval counts and
the leftover term), whose aggregation to `Cert.positiveCost + Cert.microCharge` is
kernel-checked in `Certificates/Pos170`.
-/

open Real

namespace GoldbachBelowTwo

theorem signed_pointwise_pos (R : Rows170Premises) (P : Pos170Premises) (eBad : ℝ)
    (eRow_le : R.eRow ≤ eRowBudget) (ePosBad_le : P.ePos + eBad ≤ ePosBadBudget)
    (excluded_upper_angle : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (B b170 N : ℝ) ≤
        (Cert.badPrice * (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))) + eBad)
          * H N)
    (N : ℕ) (hN : Even N) (hN0 : E 7 14000 ≤ N) : (3439258 / 10 ^ 12 : ℝ) * H N < D b170 N :=
  signed_pointwise_fine
    { toRows170Premises := R, ePos := P.ePos, eBad := eBad, eRow_le := eRow_le,
      ePosBad_le := ePosBad_le, positive_upper := P.positive_upper,
      excluded_upper_angle := excluded_upper_angle } N hN hN0

end GoldbachBelowTwo
