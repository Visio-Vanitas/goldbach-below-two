import GoldbachBelowTwo.Main.SignedThreshold
import GoldbachBelowTwo.External.Rows170Premises
import GoldbachBelowTwo.Analytic.AngleIntegral
import GoldbachBelowTwo.Certificates.Bad170

/-!
# Theorem 3.12 from the finer premises

The coarse premise `rows_lower` is replaced by the 190 per-row lower bounds plus the
roughness count (`Rows170Premises`, aggregation proved in Lean), and the excluded-pair
premise is stated in the paper's form `B_b(N) ≤ (K ∫_{θ}^{1/2} du/(u(1-u)) + ε) H_N`
with the angle integral evaluated in Lean (`AngleIntegral.angle_integral_170`) and
`K = Cert.badPrice` reconstructed from the integer receipts (`Bad170.badPrice_eq`).
-/

open Real

namespace GoldbachBelowTwo

/-- Finer premises for Theorem 3.12. -/
structure SignedFinePremises extends Rows170Premises where
  ePos : ℝ
  eBad : ℝ
  eRow_le : eRow ≤ eRowBudget
  ePosBad_le : ePos + eBad ≤ ePosBadBudget
  /-- §3.5: positive part on remainders with at least three prime factors. -/
  positive_upper : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    positivePartSum N (SignedWeight.signedWeight N) ≤
      (Cert.positiveCost + Cert.microCharge + 18 * ePos) * H N
  /-- §3.5: upper sieve for the excluded semiprimes, as an angular integral over
  `θ_min = b/(1+b) = 349999/849999 ≤ log r / log(rq) ≤ 1/2`. -/
  excluded_upper_angle : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    (B b170 N : ℝ) ≤
      (Cert.badPrice * (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))) + eBad) * H N

theorem signed_pointwise_fine (P : SignedFinePremises) (N : ℕ) (hN : Even N)
    (hN0 : E 7 14000 ≤ N) : (3439258 / 10 ^ 12 : ℝ) * H N < D b170 N := by
  refine signed_pointwise
    (P.toRows170Premises.toSignedSievePremises P.ePos P.eBad P.eRow_le P.ePosBad_le
      P.positive_upper ?_) N hN hN0
  intro M hM hM0
  have h := P.excluded_upper_angle M hM hM0
  rwa [AngleIntegral.angle_integral_170] at h

end GoldbachBelowTwo
