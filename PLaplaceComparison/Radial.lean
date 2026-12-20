module

public import PLaplaceComparison.Flux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-! An entire nonincreasing classical radial branch on the positive half-line.
Only the initial data, continuity, sign, and divergence equation are fields.
Here m = n - 1 and Y denotes the speed -U'. -/

namespace PLaplace
open Set

structure Radial (m : ℕ) (p : ℝ) (S f U Y : ℝ → ℝ) : Prop where
  hm : 0 < m
  hp : 1 < p
  pos : ∀ r ≥ 0, 0 < U r
  nonneg : ∀ r ≥ 0, 0 ≤ Y r
  pole : Y 0 = 0
  cu : ContinuousOn U (Ici 0)
  cy : ContinuousOn Y (Ici 0)
  du : ∀ r > 0, HasDerivAt U (-Y r) r
  flux : ∀ r > 0, HasDerivAt (fun t => S t ^ m * Y t ^ (p - 1)) (S r ^ m * f (U r)) r
  fpos : ∀ s > 0, 0 < f s
  fmono : MonotoneOn f (Ioi 0)
  fc : ContinuousOn f (Ioi 0)

end PLaplace
