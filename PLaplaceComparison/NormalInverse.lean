module

public import PLaplaceComparison.NormalRicci
public import PLaplaceComparison.NormalDifferential

@[expose] public section


/-!
# Mixed derivatives of the inverse metric in coordinates

Restrict the matrix identity to the affine two-plane through x
parametrized by x + s • a + t • b. Its mixed derivative gives the
sign of the inverse metric term in the normal coordinate calculation.
-/

namespace PLaplace.Normal

open Filter Topology
open scoped Classical

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {G g : ι → ι → E → ℝ}

private theorem plane_line_tendsto (x a : E) :
    Tendsto (fun s : ℝ => x + s • a) (𝓝 0) (𝓝 x) := by
  have hc : Continuous (fun s : ℝ => x + s • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [zero_smul,add_zero] using hc.tendsto 0

private theorem mixed_curve {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    HasDerivAt (fun s : ℝ => part b f (x + s • a)) (part a (part b f) x) 0 := by
  have hf' : ContDiffAt ℝ 1 (part b f) x := part_regularAt (n := 1) hf b
  exact part_curveAt hf' a

private theorem plane_curves (hG : ∀ i j, ContDiffAt ℝ 2 (G i j) x) (a b : E) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j, HasDerivAt
      (fun t : ℝ => G i j (x + s • a + t • b)) (part b (G i j) (x + s • a)) 0 := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have hf : ContDiffAt ℝ 1 (G i j) x := (hG i j).of_le (by norm_num)
  filter_upwards [(plane_line_tendsto x a).eventually (hf.eventually (by simp))] with s hs
  exact part_curveAt hs b

variable [DecidableEq ι]

omit [NormedSpace ℝ E] in
/-- The inverse has the identity as its value at the center of the chart. -/
theorem inverse_value
    (hi : ∀ᶠ y in 𝓝 x, ∀ i j, (∑ k, G i k y * g k j y) = if i = j then 1 else 0)
    (hG0 : ∀ i j, G i j x = if i = j then 1 else 0) (i j : ι) :
    g i j x = if i = j then 1 else 0 := by
  simpa [hG0] using hi.self_of_nhds i j

/-- The first derivatives of the inverse vanish in any direction
in which the first derivatives of the metric vanish. -/
theorem inverse_part_zero
    (hG : ∀ i j, ContDiffAt ℝ 2 (G i j) x)
    (hg : ∀ i j, ContDiffAt ℝ 2 (g i j) x)
    (hi : ∀ᶠ y in 𝓝 x, ∀ i j, (∑ k, G i k y * g k j y) = if i = j then 1 else 0)
    (hG0 : ∀ i j, G i j x = if i = j then 1 else 0)
    (a : E) (hGa : ∀ i j, part a (G i j) x = 0)
    (i j : ι) : part a (g i j) x = 0 := by
  have he : (fun _ : ℝ => if i = j then (1:ℝ) else 0) =ᶠ[𝓝 0]
      (fun t => ∑ k, G i k (x+t • a) * g k j (x+t • a)) :=
    ((plane_line_tendsto x a).eventually hi).mono (fun _ hy => (hy i j).symm)
  have hd : HasDerivAt (fun t : ℝ => ∑ k, G i k (x+t • a) * g k j (x+t • a))
      (∑ k, (part a (G i k) x * g k j x + G i k x * part a (g k j) x)) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [zero_smul,add_zero] using!
      (part_curveAt ((hG i k).of_le (by norm_num)) a).mul
        (part_curveAt ((hg k j).of_le (by norm_num)) a)
  have h := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
  simpa [hGa,hG0] using h

theorem inverse_part
    (hG : ∀ i j, ContDiffAt ℝ 2 (G i j) x)
    (hg : ∀ i j, ContDiffAt ℝ 2 (g i j) x)
    (hi : ∀ᶠ y in 𝓝 x, ∀ i j, (∑ k, G i k y * g k j y) = if i = j then 1 else 0)
    (hG0 : ∀ i j, G i j x = if i = j then 1 else 0)
    (hg0 : ∀ i j, g i j x = if i = j then 1 else 0)
    (a b : E) (hGa : ∀ i j, part a (G i j) x = 0) (hGb : ∀ i j, part b (G i j) x = 0)
    (i j : ι) : part a (part b (G i j)) x = -part a (part b (g i j)) x := by
  refine inverse_second
    (fun s t i j => G i j (x + s • a + t • b))
    (fun s t i j => g i j (x + s • a + t • b))
    (fun s i j => part b (G i j) (x + s • a))
    (fun s i j => part b (g i j) (x + s • a))
    (fun i j => part a (part b (G i j)) x)
    (fun i j => part a (part b (g i j)) x)
    ?_ ?_ ?_ ?_ ?_ (plane_curves hG a b) (plane_curves hg a b) ?_
    (fun u v => mixed_curve (hG u v) a b)
    (fun u v => mixed_curve (hg u v) a b) i j
  · filter_upwards [(plane_line_tendsto x a).eventually hi.eventually_nhds] with s hs
    exact (plane_line_tendsto (x + s • a) b).eventually hs
  · simpa only [zero_smul,add_zero] using hG0
  · simpa only [zero_smul,add_zero] using hg0
  · intro u v
    have hd := part_curveAt ((hG u v).of_le (by norm_num)) a
    simpa only [zero_smul,add_zero,hGa] using hd
  · intro u v
    have hd := part_curveAt ((hg u v).of_le (by norm_num)) a
    simpa only [zero_smul,add_zero] using hd.differentiableAt
  · simpa only [zero_smul,add_zero] using hGb

end PLaplace.Normal
