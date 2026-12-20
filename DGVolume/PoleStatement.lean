module

public import HyperbolicEquality

/-! # Proposition 4.7 with the inverse evaluated only on its natural range -/

@[expose] public section
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide PLaplace.Hyperbolic PLaplace.Continuation
open PLaplace.Rigidity PLaplace.Flux
open DifferentialGeometry.Geometry.Curvature
open scoped InnerProductSpace Manifold ContDiff ENNReal NNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p l : ℝ} {m : ℕ} {f : ℝ → ℝ}


open PLaplace.Normal

/-- Extend the inverse by zero for heights at or above the central one.
The system forces every point on the chosen component to lie strictly
inside the height range, so the extension cannot affect the conclusion. -/
def inverseHeight (U : ℝ → ℝ) (u : M → ℝ) (x : M) :=
  radius U (min (u x) (U 0))

/-- No global height bound, global regularity of the inverse, distance
identity or choice of pole is required. The asserted system is exactly
the unit-gradient and Hessian hypothesis of Proposition 4.7. -/
theorem proposition_4_7 {U Y : ℝ → ℝ} {a : M}
    (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 < K) (hr : Radial m p (S K) f U Y)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hpos : ∀ x, 0 < u x)
    (ha : mgradient I u a ≠ 0)
    (hess : ∀ x ∈ connectedComponentIn {y | mgradient I u y ≠ 0} a,
      ContMDiffAt I 𝓘(ℝ) 2 (inverseHeight U u) x ∧ System I K (inverseHeight U u) x) :
    HyperbolicMetric I u U K := by
  let v := inverseHeight U u
  have hmin (x : M) : min (u x) (U 0) ∈ Ioc 0 (U 0) :=
    ⟨lt_min (hpos x) (hr.pos 0 le_rfl),min_le_right _ _⟩
  have hv : Continuous v :=
    (radius_cont hr.cu (Hyperbolic.decreasing hr hk) (tendsto_zero hr hk)).comp_continuous
      (hu.continuous.min continuous_const) hmin
  have hspec (x : M) : 0 ≤ v x ∧ U (v x) = min (u x) (U 0) :=
    radius_right (hmin x) hr.cu (tendsto_zero hr hk)
  have hnn (x : M) : 0 ≤ v x := (hspec x).1
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have : ProperSpace M := properSpace_of_completeSpace I
  have hdim : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E by omega)
  let R := {y | mgradient I u y ≠ 0}
  let O := connectedComponentIn R a
  have hN := continuous_norm_mgradient hu
  have hR : IsOpen R := by
    simpa only [R,norm_pos_iff] using isOpen_lt (continuous_const (y := (0:ℝ))) hN
  have hO : IsOpen O := hR.connectedComponentIn
  have haO : a ∈ O := mem_connectedComponentIn (F := R) ha
  have hC : IsConnected O := ⟨⟨a,haO⟩,isPreconnected_connectedComponentIn⟩
  have hs (x : M) (hx : x ∈ O) : ContMDiffAt I 𝓘(ℝ) 2 v x ∧ 0 < v x ∧ System I K v x := by
    obtain ⟨hd,hy⟩ := hess x hx
    refine ⟨hd,(hnn x).lt_of_ne ?_,hy⟩
    intro he
    have hmin' : IsLocalMin (v ∘ (extChartAt I x).symm) (extChartAt I x x) := by
      filter_upwards with y
      rw [Function.comp_apply,Function.comp_apply,
        (extChartAt I x).left_inv (mem_extChartAt_source x),← he]
      exact hnn _
    have hh : mgradient I v x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hy.1.symm)
    exact chart_scalar_regular x v hh hmin'.fderiv_eq_zero
  have hprof : EqOn u (U ∘ v) O := by
    intro x hx
    have hlt : U (v x) < U 0 :=
      Hyperbolic.decreasing hr hk le_rfl (hnn x) (hs x hx).2.1
    have hux : u x < U 0 := by
      by_contra! hh
      exact hlt.ne ((hspec x).2.trans (min_eq_right hh))
    exact ((hspec x).2.trans (min_eq_left hux.le)).symm
  have hspeed : EqOn (fun x => ‖mgradient I u x‖) (fun x => Y (v x)) O := by
    intro x hx
    obtain ⟨hd,hp,hs'⟩ := hs _ hx
    change ‖mgradient I u x‖ = Y (v x)
    have hu' : u =ᶠ[𝓝 x] U ∘ v := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact hprof hy
    rw [norm_mgradient_eq_norm_mvfderiv,hu'.mvfderiv_eq,← norm_mgradient_eq_norm_mvfderiv,
      mgradient_comp_hasDerivAt (hr.du _ hp) (hd.mdifferentiableAt (by norm_num)),
      norm_smul,hs'.1,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos (Hyperbolic.speed_pos hr hk hp)]
  have hY : Continuous (fun x => Y (v x)) := hr.cy.comp_continuous hv hnn
  have hz : ∀ x ∈ closure O, x ∉ O → v x = 0 := by
    intro x hx hxo
    by_contra hxv
    have hpos : 0 < ‖mgradient I u x‖ :=
      (Hyperbolic.speed_pos hr hk ((hnn x).lt_of_ne (Ne.symm hxv))).trans_eq
        (hspeed.closure hN hY hx).symm
    have hxR : x ∈ R := norm_pos_iff.mp hpos
    have hp : IsPreconnected (insert x O) := isPreconnected_connectedComponentIn.subset_closure
      (subset_insert _ _) (insert_subset hx subset_closure)
    exact hxo (hp.subset_connectedComponentIn (mem_insert_of_mem _ haO)
      (insert_subset hxR (connectedComponentIn_subset _ _)) (mem_insert _ _))
  obtain ⟨o,he,hdist⟩ := whole_component hdim hk hO hC hv hs hz
  have hclosure : closure O = univ := by
    by_contra hn'
    have hclosed : IsClosed O := by
      apply isClosed_of_closure_subset
      intro y hy
      by_contra hyo
      have hyo' : y = o := by
        by_contra hne
        apply hyo
        rw [show O = {o}ᶜ from he]
        exact hne
      apply hn'
      apply eq_univ_of_forall
      intro x
      by_cases hx : x = o
      · exact (show x = y from hx.trans hyo'.symm).symm ▸ hy
      apply subset_closure
      rw [show O = {o}ᶜ from he]
      exact hx
    exact hn' ((closure_eq_iff_isClosed.mpr hclosed).trans
      (IsClopen.eq_univ ⟨hclosed,hO⟩ hC.nonempty))
  have hup : u = U ∘ v := by
    funext x
    apply hprof.closure hu.continuous (hr.cu.comp_continuous hv hnn)
    rw [hclosure]
    exact mem_univ _
  have hrange (x : M) : u x ≤ U 0 :=
    (congrFun hup x).trans_le ((hspec x).2.trans_le (min_le_right _ _))
  have hve : radius U ∘ u = v := by
    funext x
    simp only [Function.comp_apply,v,inverseHeight,min_eq_left (hrange x)]
  have hs' (x : M) (hx : x ≠ o) : ContMDiffAt I 𝓘(ℝ) 2 v x ∧ System I K v x := by
    exact hess x (by change x ∈ O; rw [he]; exact hx)
  obtain ⟨⟨e,he'⟩,hlen⟩ := global_polar hk hdist hs'
  have hno : mgradient I u o = 0 := by
    by_contra hreg
    have hmax : IsLocalMax (u ∘ (extChartAt I o).symm) (extChartAt I o o) := by
      filter_upwards with y
      rw [Function.comp_apply,Function.comp_apply,
        (extChartAt I o).left_inv (mem_extChartAt_source o)]
      conv_rhs => rw [hup,Function.comp_apply,hdist,dist_self]
      exact hrange _
    exact chart_scalar_regular o u hreg hmax.fderiv_eq_zero
  have hset : R = {o}ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx ho
      have hx' : x = o := ho
      subst x
      exact (show mgradient I u o ≠ 0 from hx) hno
    rw [← he]
    exact connectedComponentIn_subset _ _
  unfold HyperbolicMetric
  rw [hve]
  refine ⟨o,e,?_,hset,hdist,?_,?_,?_,?_⟩
  · rw [he',polar_zero]
  · intro x
    exact (congrFun hup x).trans (congrArg U (hdist x))
  · rw [he']
    exact hlen
  · rw [he']
    exact polar_at_origin
  · rw [he']
    exact fun _ hθ hunit _ ht => angular_metric hk hdist hs' hθ hunit ht

end PLaplace.VolumeTransfer
end
