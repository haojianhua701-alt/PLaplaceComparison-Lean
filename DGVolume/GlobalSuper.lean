module

public import SuperBall

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral
open scoped Manifold ContDiff ENNReal NNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u G : M → ℝ} {Ω : Set M} {K p R : ℝ} {f h : ℝ → ℝ}

local instance superGlobalBorel : MeasurableSpace M := borel M
local instance superGlobalIsBorel : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace M] [ConnectedSpace M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- A smooth compactly supported test on a subdomain is already a
global test. The off-support argument also applies to the gradient. -/
theorem smooth_weak_restrict {ν : Measure M} (hw : SmoothWeakOn I ν univ p u f)
    (Ω : Set M) : SmoothWeakOn I ν Ω p u f := by
  intro φ hs hc ht
  obtain ⟨hi,hj,he⟩ := hw φ hs hc (subset_univ _)
  refine ⟨hi.mono_set (subset_univ _),hj.mono_set (subset_univ _),?_⟩
  have hz (x : M) (hx : x ∉ Ω) : pairFlux I p u φ x = 0 := by
    have hn : x ∉ tsupport φ := fun h => hx (ht h)
    have hg : mgradient I φ x = 0 :=
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hn).mvfderiv_eq.trans
        mvfderiv_zero)
    simp only [pairFlux,hg,inner_zero_right,mul_zero]
  have hz' (x : M) (hx : x ∉ Ω) : f (u x) * φ x = 0 := by
    have hn : x ∉ tsupport φ := fun h => hx (ht h)
    rw [(notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds,Pi.zero_apply,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  simpa only [Measure.restrict_univ] using he

/-- The first stage of Proposition 4.3 above the dimension, for all
manifold solutions. It also proves a uniform upper bound for H on the
whole range. No a priori supremum of the solution is required. -/
theorem global_super_height {l : ℝ} (hn : 2 ≤ Module.finrank ℝ E)
    (hp : (Module.finrank ℝ E : ℝ) < p) (hk : 0 < K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hf : ∀ s > 0, 0 < f s) (hmono : MonotoneOn f (Ioi 0))
    (hH : Tendsto (Scale.H f p) atTop atTop)
    (hl : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f)
    (hpos : ∀ x, 0 < u x) :
    (∀ x, u x ≤ superConstant (Module.finrank ℝ E - 1) p K⁻¹ f) ∧
    BddAbove (Set.range u) ∧ BddAbove (Set.range (fun x => Scale.H f p (u x))) := by
  let C := superConstant (Module.finrank ℝ E - 1) p K⁻¹ f
  have h (x : M) : u x ≤ C :=
    proposition_3_11_super x hn hp hk.le (inv_pos.mpr hk) (mul_inv_cancel₀ hk.ne').le
      (fun y _ => hRic y) hf hmono hH hu.contMDiffOn (smooth_weak_restrict hw _)
      (fun y _ => hpos y)
  refine ⟨h,⟨C,by rintro _ ⟨x,rfl⟩; exact h x⟩,?_⟩
  obtain ⟨ε,hε,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually
    (gt_mem_nhds (lt_add_one l)))
  have hp' : 1 ≤ p := le_trans (by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)) hp.le
  refine ⟨max (l+1) (f C / ε^(p-1)),?_⟩
  rintro _ ⟨x,rfl⟩
  rcases lt_or_ge (u x) ε with hx|hx
  · have hs : Scale.H f p (u x) < l+1 := hsmall ⟨hpos x,hx⟩
    exact hs.le.trans (le_max_left _ _)
  exact (div_le_div₀ (hf _ ((hpos x).trans_le (h x))).le
      (hmono (hpos x) ((hpos x).trans_le (h x)) (h x)) (Real.rpow_pos_of_pos hε _)
      (Real.rpow_le_rpow hε.le hx (sub_nonneg.mpr hp'))).trans (le_max_right _ _)

end PLaplace.VolumeTransfer
end
