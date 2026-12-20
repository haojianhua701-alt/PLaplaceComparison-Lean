module

public import PLaplaceApplications

@[expose] public section

namespace PLaplace.Phase.Slide
open Filter Topology Flux

/-- The speed of every positive entire hyperbolic branch tends to zero.
The logarithmic slope is bounded at infinity by the shape comparison,
and the height tends to zero. -/
theorem entire_decay {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}
    (h : Radial m p (S K) f U Y) (hK : 0 < K) : Tendsto Y atTop (𝓝 0) := by
  have hlim : Tendsto (fun r => (m : ℝ) * (C K r / S K r) / (p-1) * U r)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (((Hyperbolic.shape_limit hK).const_mul (m:ℝ)).div_const (p-1)).mul
        (Hyperbolic.tendsto_zero h hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact h.nonneg r hr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact ((div_lt_iff₀ (h.pos r hr.le)).mp (Hyperbolic.log_gradient_bound h hK hr)).le

end PLaplace.Phase.Slide
