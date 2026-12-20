module

public import RiemannianFrame
public import CoordinateRicci

@[expose] public section

/-! # The three pointwise Bochner identities on a Riemannian manifold -/

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open scoped Manifold InnerProductSpace ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The operators are evaluated as derivatives of the coordinate fluxes.
The second term in each curvature sum is computed from the metric and
its Christoffel symbols. The scalar s is the Riemannian gradient length. -/
def LocalData.BochnerAt {ι : Type*} [Fintype ι] (d : LocalData ι E) (p s : ℝ) : Prop :=
    d.Lp p 1 / 2 =
      (s^2)^(p/2-1)*(Bochner.energy d.chart.H+s^2*d.coordinateRicci none none d.x) +
      (p-2)/4*(s^2)^(p/2-2)*(∑ i, (part (d.e i) d.W d.x)^2) +
        s*deriv (d.pLaplacian p) 0 ∧
    d.Lp p (p/2) / p =
      (s^2)^(p-2)*(weightedEnergy p d.chart.H+s^2*d.coordinateRicci none none d.x) +
      (s^2)^(p/2-1)*(s*deriv (d.pLaplacian p) 0) ∧
    ∀ l : ℝ, 0 < l → d.Lp p l / (2*l*(s^2)^(l+p/2-2)) =
      (p-1)*(2*l-1)*d.chart.H none none^2 +
      (2*l+p-2)*(∑ i : ι, d.chart.H none (some i)^2) +
      Bochner.energy (fun i j : ι => d.chart.H (some i) (some j)) + s^2*d.coordinateRicci none none d.x +
      (s^2)^(1-p/2)*(s*deriv (d.pLaplacian p) 0)

/-- Lemma 2.1 for a C³ scalar at a regular point. No prescribed normal
frame, inverse metric, connection or curvature identities are inputs. -/
theorem lemma_2_1_manifold (x : M) (V : M → ℝ) (hn : 2 ≤ Module.finrank ℝ E)
    (hv : ContMDiffAt I 𝓘(ℝ) 3 V x) (hreg : mgradient I V x ≠ 0)
    (p : ℝ) (hp : 1 < p) :
    ∃ d : LocalData (Fin (Module.finrank ℝ E - 1)) E, Represents I x V d ∧
      d.W d.x = ‖mgradient I V x‖^2 ∧ d.BochnerAt p ‖mgradient I V x‖ := by
  obtain ⟨d,hd⟩ := regular_frame x V hn hv hreg
  refine ⟨d,hd,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,_,_⟩ := hd
  rw [← hc,d.W_value]
  refine ⟨rfl,?_⟩
  unfold LocalData.BochnerAt
  simpa only [d.coordinateRicci_eq_ric00,d.W_value] using d.lemma_2_1 p hp

end PLaplace.Normal
end
