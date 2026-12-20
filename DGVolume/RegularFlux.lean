module

public import RegularSecant
public import RegularMetric

/-! # Two-point elliptic bounds at regular points of a C¹ function -/

@[expose] public section

noncomputable section
namespace PLaplace.Regular
open Set Filter Topology Metric Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Local bounds for the coordinate p-flux of a C¹ function.  The same constants work
for *all* pairs of points in an open neighborhood of the chart centre.  The last
inequality accounts for both the spatial inhomogeneity and the changing covector. -/
theorem regular_flux_patch {x : M} {u : M → ℝ} {p : ℝ}
    (hu : ContMDiffAt I 𝓘(ℝ) 1 u x) (hreg : mgradient I u x ≠ 0) (hp : 1 < p) :
    let z := extChartAt I x x
    let d := fderiv ℝ (u ∘ (extChartAt I x).symm)
    let F := flux p (mass I x) (cometric I x)
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∃ W : Set E, IsOpen W ∧ z ∈ W ∧
      ∀ y ∈ W, ∀ t ∈ W,
      c * ‖d y - d t‖ ^ 2 ≤ (d y - d t) (F (y,d y) - F (y,d t)) ∧
      ‖F (y,d y) - F (t,d t)‖ ≤ L * max ‖y - t‖ ‖d y - d t‖ ∧
      c * ‖d y - d t‖ ^ 2 ≤ (d y - d t) (F (y,d y) - F (t,d t)) +
        L * ‖d y - d t‖ * ‖y - t‖ := by
  let z := extChartAt I x x
  let d := fderiv ℝ (u ∘ (extChartAt I x).symm)
  let F := flux p (mass I x) (cometric I x)
  have hξ : d z ≠ 0 := Normal.chart_scalar_regular x u hreg
  have hc : ContinuousAt d z :=
    hu.contDiffAt_comp_extChartAt_symm.continuousAt_fderiv one_ne_zero
  obtain ⟨hA,hs,hpos,hcs⟩ := cometric_chart I x
  obtain ⟨hρ,hρpos⟩ := mass_chart I x
  have hd := (flux_smooth hρ hA (hpos _ hξ) p).hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨c,L,hc',hL,S,hS,hco,hlip⟩ := elliptic_patch hξ hd
    (flux_deriv_positive hp hρpos (hpos _ hξ) hs hpos (hcs _) hd.hasFDerivAt)
  have ht : ContinuousAt (fun a : E × E => (a.1,d a.2)) (z,z) :=
    continuousAt_fst.prodMk (hc.comp (f := Prod.snd) (x := (z,z)) continuousAt_snd)
  obtain ⟨W,hW,hz,h⟩ := exists_nhds_square (ht.preimage_mem_nhds hS)
  have he (y t : E) (hy : y ∈ W) (ht : t ∈ W) : (y,d t) ∈ S :=
    h (mk_mem_prod hy ht)
  refine ⟨c,L,hc',hL,W,hW,hz,?_⟩
  intro y hy t ht
  have h1 := hco y _ _ (he y y hy hy) (he y t hy ht)
  refine ⟨h1,?_,h1.trans ?_⟩
  · simpa only [Prod.mk_sub_mk,Prod.norm_def] using hlip _ (he y y hy hy) _ (he t t ht ht)
  have h2 : ‖F (t,d t) - F (y,d t)‖ ≤ L * ‖y - t‖ := by
    rw [norm_sub_rev]
    simpa [Prod.mk_sub_mk,Prod.norm_def] using hlip _ (he y t hy ht) _ (he t t ht ht)
  have h3 := ((d y - d t).le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [Real.norm_eq_abs] at h3
  have hm := (le_abs_self _).trans h3
  change (d y - d t) (F (y,d y) - F (y,d t)) ≤
    (d y - d t) (F (y,d y) - F (t,d t)) + L * ‖d y - d t‖ * ‖y - t‖
  rw [map_sub] at hm
  rw [map_sub,map_sub]
  linarith only [hm]

end PLaplace.Regular
end
