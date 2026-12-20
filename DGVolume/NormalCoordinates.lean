module

public import AdaptedBasis
public import InverseMetric
public import MetricJet
public import MetricPullback
public import NormalMap

@[expose] public section

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology
open scoped ContDiff Classical
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A normal chart for the given metric with first axis in the gradient
direction. Both the original function and the metric in this chart are
specified as pullbacks. -/
theorem normal_coordinates (b₀ : Module.Basis (Option ι) ℝ E)
    (x : E) (V : E → ℝ) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hv : ContDiffAt ℝ 3 V x) (hreg : fderiv ℝ V x ≠ 0)
    (hb : ContDiffAt ℝ 2 B x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ v w : E, B y v w = B y w v)
    (hp : ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ (e : OpenPartialHomeomorph E E) (b : Module.Basis (Option ι) ℝ E)
        (d : LocalData ι E),
      x ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      e x = x ∧ fderiv ℝ e x = ContinuousLinearMap.id ℝ E ∧
      d.x = x ∧ d.e = b ∧ d.V = V ∘ e ∧
      (∀ i j, d.G i j = pull_metric B e (b i) (b j)) ∧
      ∀ᶠ y in 𝓝 x, ∀ i j, d.G i j y = d.G j i y := by
  obtain ⟨b,c,hc,h0,hL⟩ :=
    exists_adapted_basis b₀ (B x) hs.self_of_nhds hp (fderiv ℝ V x) hreg
  let D := fun i j k => fderiv ℝ B x (b i) (b j) (b k)
  obtain ⟨A,hA,ha⟩ := metric_jet b (B x) hs.self_of_nhds h0 D
    (fun i j k => metric_deriv_symm hb hs (b i) (b j) (b k))
  obtain ⟨e,hx,he,hei,hex,h1,h2⟩ := exists_normal_chart x A hA
  let G := fun i j => pull_metric B e (b i) (b j)
  have h0' (i j) : G i j x = if i = j then 1 else 0 := by
    simp [G,pull_metric,h1,hex,h0]
  have hr (i j) : ContDiffAt ℝ 2 (G i j) x := pull_metric_reg hb he hex _ _
  have hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G i j y = G j i y := by
    have ht : Tendsto e (𝓝 x) (𝓝 x) := by
      simpa [hex] using (he.continuous.continuousAt (x := x)).tendsto
    filter_upwards [ht.eventually hs] with y hy
    exact fun _ _ => hy _ _
  obtain ⟨g,hg,hgs,hinv⟩ := inverse_metric x G h0' hr hsym
  have hd (i j k) : part (b i) (G j k) x = 0 := by
    unfold G
    rw [pull_metric_deriv hb he hex h1 h2]
    exact ha i j k
  have hv' : ContDiffAt ℝ 3 V (e x) := by rwa [hex]
  have hdv (i : Option ι) : part (b i) (V ∘ e) x = if i = none then c else 0 := by
    unfold part
    rw [fderiv_comp x (hv'.differentiableAt (by norm_num)) (he.differentiable (by simp) x),
      h1,hex]
    exact hL i
  let d : LocalData ι E := ⟨x,b,V ∘ e,G,g,c,hc,
    hv'.comp x (he.contDiffAt.of_le (by simp)),hr,hg,hgs,hinv,h0',hd,hdv⟩
  exact ⟨e,b,d,hx,he,hei,hex,h1,rfl,rfl,rfl,fun _ _ => rfl,hsym⟩

end PLaplace.Normal
end
