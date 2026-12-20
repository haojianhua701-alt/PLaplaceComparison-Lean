module

public import RigidityFlow
public import PolarRatio
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.RadialSurjectivity
public import Mathlib.Topology.Order.IntermediateValue

/-! # First exits of minimizing rays and uniqueness of the pole -/

@[expose] public section

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory
open DifferentialGeometry.Geometry.Connection PLaplace.VolumeTransfer PLaplace.Normal
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace ENNReal

/-- A continuous curve starting in an open region and ending outside
has a first exit, even without any regularity of the boundary. -/
theorem exit_time {M : Type*} [MetricSpace M] {O : Set M} (ho : IsOpen O)
    {γ : ℝ → M} (hc : Continuous γ) (hi : γ 0 ∈ O)
    {R : ℝ} (hr : 0 < R) (he : γ R ∉ O) :
    ∃ b ∈ Ioc 0 R, γ b ∈ closure O ∧ γ b ∉ O ∧ ∀ t ∈ Ico 0 b, γ t ∈ O := by
  have hk : IsCompact (Icc 0 R ∩ γ ⁻¹' Oᶜ) :=
    isCompact_Icc.inter_right (ho.isClosed_compl.preimage hc)
  obtain ⟨b,hb,hmin⟩ := hk.exists_isLeast ⟨R,⟨hr.le,le_rfl⟩,he⟩
  have hpos : 0 < b := lt_of_le_of_ne hb.1.1 (fun e => hb.2 (show γ b ∈ O from e ▸ hi))
  have hmem : ∀ t ∈ Ico 0 b, γ t ∈ O := by
    intro t ht
    by_contra hn
    exact ht.2.not_ge (hmin ⟨⟨ht.1,ht.2.le.trans hb.1.2⟩,hn⟩)
  refine ⟨b,⟨hpos,hb.1.2⟩,?_,hb.2,hmem⟩
  have ht : ∀ᶠ t in 𝓝[<] b, t ∈ Ico (0:ℝ) b := Ico_mem_nhdsLT hpos
  exact mem_closure_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (ht.mono hmem)

/-- A connected region cannot see two distinct boundary points on the same
ray from each of its points. Compare the two distances at an intermediate value. -/
theorem boundary_unique {M : Type*} [MetricSpace M] {O : Set M}
    (hc : IsPreconnected O) {z w : M} (hz : z ∈ closure O) (hw : w ∈ closure O)
    (h : ∀ x ∈ O, dist x z = dist x w → z = w) : z = w := by
  by_contra hn
  have f : Continuous (fun x : M => dist x z) := continuous_id.dist continuous_const
  have g : Continuous (fun x : M => dist x w) := continuous_id.dist continuous_const
  obtain ⟨x,hx,hxO⟩ := mem_closure_iff.mp hz _ (isOpen_lt f g)
    (show dist z z < dist z w by rw [dist_self]; exact dist_pos.mpr hn)
  obtain ⟨y,hy,hyO⟩ := mem_closure_iff.mp hw _ (isOpen_lt g f)
    (show dist w w < dist w z by rw [dist_self]; exact dist_pos.mpr (Ne.symm hn))
  obtain ⟨a,ha,he⟩ := hc.intermediate_value₂ hxO hyO f.continuousOn g.continuousOn
    (le_of_lt hx) (le_of_lt hy)
  exact hn (h a ha he)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {v : M → ℝ} {K : ℝ} {x : M} {O : Set M}

theorem radial_exit (hk : 0 < K) (ho : IsOpen O)
    (hv : Continuous v) (hs : ∀ y ∈ O, ContMDiffAt I 𝓘(ℝ) 2 v y ∧
      0 < v y ∧ System I K v y)
    (hz : ∀ y ∈ closure O, y ∉ O → v y = 0)
    {γ : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hgeo : IsGeodesic (bundleMetric I M) γ)
    (hu : ∀ t, ‖curveVelocity I γ t‖ = 1)
    (hi : γ 0 ∈ O) {R : ℝ} (hr : 0 < R) (he : γ R ∉ O) :
    deriv (v ∘ γ) 0 = -1 ∧ v (γ 0) ≤ R ∧ γ (v (γ 0)) ∉ O := by
  obtain ⟨b,hb,hcl,hout,hin⟩ := exit_time ho hc.continuous hi hr he
  have h (s : ℝ) (ht : s ∈ Ico 0 b) :=
    (hs _ (hin s ht)).2.2.along_geodesic (hs _ (hin s ht)).1
      ((hc s).of_le (by simp)) (hgeo.hasGeodesicEquationAt s) (hu s)
  have hlim : Tendsto (v ∘ γ) (𝓝[<] b) (𝓝 0) := by
    rw [← hz _ hcl hout]
    exact (hv.comp hc.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 := first_exit hk hb.1 (w := v ∘ γ) (fun t ht => (hs _ (hin t ht)).2.1)
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).2.2)
    hlim 0 ⟨le_rfl,hb.1⟩
  have hval : v (γ 0) = b := h0.2.trans (sub_zero b)
  exact ⟨h0.1,hval.trans_le hb.2,by rw [hval]; exact hout⟩

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

variable (I) in
def ray (x : M) (ξ : TangentSpace I x) : ℝ → M :=
  intrinsicGeodesic (bundleMetric I M) bundleMetric_isMetricNorm x ξ

theorem ray_data {ξ : TangentSpace I x} (hξ : ‖ξ‖ = 1) :
    ray I x ξ 0 = x ∧ ContMDiff 𝓘(ℝ) I ∞ (ray I x ξ) ∧
    IsGeodesic (bundleMetric I M) (ray I x ξ) ∧
    ∀ t, ‖curveVelocity I (ray I x ξ) t‖ = 1 := by
  let g := bundleMetric I M
  have h := bundleMetric_isMetricNorm (I := I) (M := M)
  refine ⟨intrinsicGeodesic_zero g h x ξ,intrinsicGeodesic_contMDiff g h x ξ,
    intrinsicGeodesic_isGeodesic g h x ξ,?_⟩
  intro t
  rw [curveVelocity_apply,norm_eq_sqrt_real_inner,h.inner_eq]
  exact (congrArg Real.sqrt (Exponential.intrinsicGeodesic_speedSq_eq g h x ξ t)).trans
    (by rw [bundleMetric_inner,real_inner_self_eq_norm_sq,hξ,one_pow,Real.sqrt_one])

theorem ray_derivative (ξ : TangentSpace I x) (hξ : ‖ξ‖ = 1)
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) :
    deriv (v ∘ ray I x ξ) 0 = ⟪mgradient I v x,ξ⟫_ℝ := by
  obtain ⟨h0,hc,_,_⟩ := ray_data hξ
  have hd : ContMDiffAt I 𝓘(ℝ) 2 v (ray I x ξ 0) := by rwa [h0]
  have h := hasDerivAt_comp_curve (hd.mdifferentiableAt (by norm_num))
    (hasMFDerivAt_curveVelocity ((hc 0).mdifferentiableAt (by simp)))
  rw [h.deriv,curveVelocity_apply,inner_mgradient]
  let D : M → E → ℝ := fun y z => mvfderiv I v y z
  have he : (mfderiv 𝓘(ℝ) I (ray I x ξ) 0 (1:ℝ) : E) = (ξ : E) :=
    intrinsicGeodesic_mfderiv_zero (bundleMetric I M) bundleMetric_isMetricNorm x ξ
  exact congrArg₂ D h0 he

private theorem positive_impossible {w : ℝ → ℝ} (hk : 0 < K)
    (hp : ∀ t, 0 < w t) (hd : Differentiable ℝ w)
    (he : ∀ t, HasDerivAt (deriv w) (C K (w t) / S K (w t) * (1 - deriv w t ^ 2)) t)
    (hi : deriv w 0 = -1) : False := by
  let E := fun t => S K (w t)^2 * (1 - deriv w t ^ 2)
  have hE (t : ℝ) : HasDerivAt E 0 t := by
    have hs := (s_deriv hk (w t)).comp t (hd t).hasDerivAt
    have h := (hs.fun_pow 2).fun_mul (((he t).fun_pow 2).const_sub 1)
    have hpos := s_pos hk (hp t)
    refine h.congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  have h1 (t : ℝ) : HasDerivAt (deriv w) 0 t := by
    have hh : E t = E 0 := is_const_of_deriv_eq_zero
      (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
    have hzero : E 0 = 0 := by simp [E,hi]
    have hs := (mul_eq_zero.mp (hh.trans hzero)).resolve_left
      (pow_ne_zero 2 (s_pos hk (hp t)).ne')
    have hh' := he t
    rw [hs,mul_zero] at hh'
    exact hh'
  have h2 (t : ℝ) : HasDerivAt (fun s => w s + s) 0 t := by
    have h0 : deriv w t = -1 := (is_const_of_deriv_eq_zero
      (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0).trans hi
    have hh := (hd t).hasDerivAt.fun_add (hasDerivAt_id' t)
    rw [h0,neg_add_cancel] at hh
    exact hh
  have h3 : w (w 0) + w 0 = w 0 + 0 :=
    is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
      (fun s => (h2 s).deriv) (w 0) 0
  linarith only [h3,hp (w 0)]

theorem system_not_global (hk : 0 < K) (x : M)
    (hs : ∀ y : M, ContMDiffAt I 𝓘(ℝ) 2 v y ∧ 0 < v y ∧ System I K v y) :
    False := by
  let ξ := -mgradient I v x
  have hξ : ‖ξ‖ = 1 := (norm_neg _).trans (hs x).2.2.1
  obtain ⟨_,hc,hg,hu⟩ := ray_data hξ
  have hd (s : ℝ) := (hs _).2.2.along_geodesic (hs _).1 ((hc s).of_le (by simp))
    (hg.hasGeodesicEquationAt s) (hu s)
  apply positive_impossible hk (w := v ∘ ray I x ξ)
    (fun _ => (hs _).2.1) (fun t => (hd t).1) (fun t => (hd t).2.2)
  rw [ray_derivative ξ hξ (hs x).1]
  simp only [ξ,inner_neg_right,real_inner_self_eq_norm_sq,(hs x).2.2.1,one_pow]

variable [ProperSpace M]

variable (I) in
/-- Normalize the initial vector supplied by Hopf--Rinow, retaining the
actual exponential parametrization used for all target points. -/
theorem minimizing_ray {z : M} (hx : x ≠ z) :
    ∃ ξ : TangentSpace I x, ‖ξ‖ = 1 ∧ ray I x ξ (dist x z) = z := by
  let g := bundleMetric I M
  have hg := bundleMetric_isMetricNorm (I := I) (M := M)
  have hpos := dist_pos.mpr hx
  have hlt : riemannianEDist I x z < ENNReal.ofReal (dist x z + 1) := by
    rw [← IsRiemannianManifold.out,edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_one _)
  have hcpt : IsCompact (Metric.closedEBall x (ENNReal.ofReal (dist x z + 1))) := by
    rw [Metric.closedEBall_ofReal (by positivity)]
    exact isCompact_closedBall _ _
  obtain ⟨u,_,he,hℓ⟩ := Comparison.HopfRinow.minExp_of_cptBall g hg x z hlt hcpt
  have hu : ‖u‖ = dist x z := by
    rw [← hg.inner_eq,← norm_eq_sqrt_real_inner,← IsRiemannianManifold.out,edist_dist] at hℓ
    have h := congrArg ENNReal.toReal hℓ
    rwa [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal dist_nonneg] at h
  let ξ := (dist x z)⁻¹ • u
  have hξ : ‖ξ‖ = 1 := by
    unfold ξ
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hu,inv_mul_cancel₀ hpos.ne']
  refine ⟨ξ,hξ,?_⟩
  rw [Exponential.Intrinsic.expMap_eq_expMapIntrinsic g hg x,expMapIntrinsic] at he
  have h := Comparison.Volume.Segment.Polar.intrinsicGeodesic_smul_apply g hg x ξ (dist x z) 1
  rw [mul_one,show dist x z • ξ = u from smul_inv_smul₀ hpos.ne' u] at h
  exact h.symm.trans he

theorem points_outside (hk : 0 < K) (ho : IsOpen O)
    (hv : Continuous v) (hs : ∀ y ∈ O, ContMDiffAt I 𝓘(ℝ) 2 v y ∧
      0 < v y ∧ System I K v y)
    (hz : ∀ y ∈ closure O, y ∉ O → v y = 0)
    (hx : x ∈ O) {z : M} (hout : z ∉ O) :
    ray I x (-mgradient I v x) (dist x z) = z ∧
      v x ≤ dist x z ∧ ray I x (-mgradient I v x) (v x) ∉ O := by
  have hxz : x ≠ z := fun e => hout (e ▸ hx)
  obtain ⟨ξ,hξ,he⟩ := minimizing_ray I hxz
  obtain ⟨h0,hc,hg,hu⟩ := ray_data hξ
  obtain ⟨hd,hb,hout'⟩ := radial_exit hk ho hv hs hz hc hg hu
    (by rwa [h0]) (dist_pos.mpr hxz) (by rwa [he])
  rw [ray_derivative ξ hξ (hs x hx).1] at hd
  have heq : ξ = -mgradient I v x := by
    apply eq_neg_of_add_eq_zero_right
    apply norm_eq_zero.mp
    have hm : ‖mgradient I v x + ξ‖^2 = 0 := by
      rw [norm_add_sq_real,(hs x hx).2.2.1,hξ,hd]
      ring
    exact sq_eq_zero_iff.mp hm
  rw [h0] at hb hout'
  rw [← heq]
  exact ⟨he,hb,hout'⟩

omit [ProperSpace M] in
theorem ray_distance {ξ : TangentSpace I x} (hξ : ‖ξ‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    dist x (ray I x ξ t) ≤ t := by
  have hg := bundleMetric_isMetricNorm (I := I) (M := M)
  have h := Exponential.intrinsicGeodesic_riemannianEDist_le (bundleMetric I M) hg x ξ ht
  rw [intrinsicGeodesic_zero,bundleMetric_inner,real_inner_self_eq_norm_sq,hξ,one_pow,
    Real.sqrt_one,one_mul,sub_zero,← IsRiemannianManifold.out,edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff ht).mp h

variable [ConnectedSpace M]

/-- Global radiality from the Hessian system on a regular component.
No pole, special coordinate system, or distinguished geodesic is supplied. -/
theorem whole_component (hn : 1 < Module.rank ℝ E) (hk : 0 < K)
    (ho : IsOpen O) (hc : IsConnected O) (hv : Continuous v)
    (hs : ∀ y ∈ O, ContMDiffAt I 𝓘(ℝ) 2 v y ∧ 0 < v y ∧ System I K v y)
    (hz : ∀ y ∈ closure O, y ∉ O → v y = 0) :
    ∃ o : M, O = {o}ᶜ ∧ ∀ x, v x = dist o x := by
  obtain ⟨a,ha⟩ := hc.1
  have hex : ∃ o ∈ closure O, o ∉ O := by
    by_contra! h
    have heq : (univ : Set M) ⊆ O :=
      isPreconnected_univ.subset_of_closure_inter_subset ho ⟨a,mem_univ _,ha⟩
        (fun y hy => h y hy.1)
    exact system_not_global hk a (fun y => hs _ (heq (mem_univ y)))
  obtain ⟨o,hcl,hout⟩ := hex
  have hb : ∀ y ∈ closure O, y ≠ o → y ∈ O := by
    intro y hy hyo
    by_contra hy'
    apply hyo
    apply boundary_unique hc.2 hy hcl
    intro z hzo he
    have h₁ := (points_outside hk ho hv hs hz hzo hy').1
    have h₂ := (points_outside hk ho hv hs hz hzo hout).1
    rw [he] at h₁
    exact h₁.symm.trans h₂
  have he := punctured_coverage (I := I) hn ho hc.1 hout hb
  refine ⟨o,he,?_⟩
  intro x
  by_cases hx : x = o
  · rw [hx,hz o hcl hout,dist_self]
  have hxO : x ∈ O := by rw [he]; exact hx
  obtain ⟨_,hle,hexit⟩ := points_outside hk ho hv hs hz hxO hout
  have ho' : ray I x (-mgradient I v x) (v x) = o := by
    by_contra h
    apply hexit
    rw [he]
    exact h
  have hξ : ‖-mgradient I v x‖ = 1 := (norm_neg _).trans (hs x hxO).2.2.1
  have hge := ray_distance hξ (v x) (hs x hxO).2.1.le
  rw [ho'] at hge
  rw [dist_comm]
  exact le_antisymm hle hge

end PLaplace.Rigidity
end

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]

/-- The pole and profile parts of Proposition 4.7.  The sole geometric
input on the nonempty regular component is the Hessian system.  In
particular no boundary value of the height or radiality of the solution
is required. -/
theorem single_pole {u v : M → ℝ} {m : ℕ} {K p : ℝ} {f U Y : ℝ → ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 < K) (hr : Radial m p (S K) f U Y)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hv : Continuous v) (hnn : ∀ x, 0 ≤ v x)
    (hprof : u = U ∘ v) {a : M} (ha : mgradient I u a ≠ 0)
    (hs : ∀ x ∈ connectedComponentIn {y | mgradient I u y ≠ 0} a,
      ContMDiffAt I 𝓘(ℝ) 2 v x ∧ 0 < v x ∧ System I K v x) :
    ∃ o, connectedComponentIn {y | mgradient I u y ≠ 0} a = {o}ᶜ ∧
      (∀ x, v x = dist o x) ∧ ∀ x, u x = U (dist o x) := by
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
  have hspeed : EqOn (fun x => ‖mgradient I u x‖) (fun x => Y (v x)) O := by
    intro x hx
    obtain ⟨hd,hp,hs'⟩ := hs _ hx
    change ‖mgradient I u x‖ = Y (v x)
    rw [hprof,mgradient_comp_hasDerivAt (hr.du _ hp) (hd.mdifferentiableAt (by norm_num)),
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
  exact ⟨o,he,hdist,fun x => by rw [hprof,Function.comp_apply,hdist]⟩

end PLaplace.Rigidity
end
noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory
open DifferentialGeometry.Geometry.Connection PLaplace.VolumeTransfer PLaplace.Normal
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace ENNReal

/-- Reverse the parameter at a positive point and apply the first integral
on the maximal interval before the first zero. -/
private theorem reversed_exit {K : ℝ} {w : ℝ → ℝ} (hk : 0 < K)
    (hc : Continuous w) (hz : w 0 = 0) (hnn : ∀ t, 0 ≤ w t)
    (h : ∀ t, 0 < w t → DifferentiableAt ℝ w t ∧ |deriv w t| ≤ 1 ∧
      HasDerivAt (deriv w) (C K (w t) / S K (w t) * (1 - deriv w t ^ 2)) t)
    {t : ℝ} (ht : 0 < t) (hp : 0 < w t) :
    deriv w t = 1 ∧ 0 < w t ∧ w t ≤ t ∧ w (t - w t) = 0 := by
  let f := fun s : ℝ => t - s
  have hf (s : ℝ) : HasDerivAt f (-1) s := (hasDerivAt_id' s).const_sub t
  have hfc : Continuous f := continuous_const.sub continuous_id
  have hc' : Continuous (w ∘ f) := hc.comp hfc
  have ho : IsOpen {z : ℝ | 0 < w z} := isOpen_lt continuous_const hc
  obtain ⟨b,hb,_,hout,hin⟩ := exit_time ho (γ := f) hfc
    (by change 0 < w (f 0); simpa only [f,sub_zero] using hp) ht
    (by simp [f,hz])
  have hpos (s : ℝ) (hs : s ∈ Ico 0 b) : 0 < w (f s) := hin s hs
  have hder (s : ℝ) (hs : 0 < w (f s)) :
      HasDerivAt (w ∘ f) (-deriv w (f s)) s := by
    simpa only [mul_neg_one] using (h _ hs).1.hasDerivAt.comp s (hf s)
  have hsec (s : ℝ) (hs : s ∈ Ico 0 b) : HasDerivAt (deriv (w ∘ f))
      (C K (w (f s)) / S K (w (f s)) * (1 - deriv (w ∘ f) s ^ 2)) s := by
    have hp' := hpos s hs
    have hd := ((h _ hp').2.2.comp s (hf s)).neg
    rw [(hder s hp').deriv,neg_sq]
    simp only [mul_neg_one,neg_neg] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hc').mem_nhds hp'] with z hz'
    exact (hder z hz').deriv
  have hlim : Tendsto (w ∘ f) (𝓝[<] b) (𝓝 0) := by
    have heq : (w ∘ f) b = 0 := le_antisymm (not_lt.mp hout) (hnn _)
    rw [← heq]
    exact hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 := first_exit hk hb.1 (w := w ∘ f) hpos
    (fun s hs => (hder _ (hpos _ hs)).differentiableAt)
    (fun s hs => by
      rw [(hder _ (hpos _ hs)).deriv,abs_neg]
      exact (h _ (hpos s hs)).2.1) hsec hlim 0 ⟨le_rfl,hb.1⟩
  rw [(hder 0 (hpos 0 ⟨le_rfl,hb.1⟩)).deriv] at h0
  simp only [Function.comp_apply,f,sub_zero,neg_inj] at h0
  have heq : (w ∘ f) b = 0 :=
    tendsto_nhds_unique (hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  exact ⟨h0.1,hp,h0.2.trans_le hb.2,by rw [h0.2]; exact heq⟩

/-- A ray cannot return to the pole. Otherwise its height has a strictly
positive interior maximum, contradicting the derivative at any positive point. -/
theorem affine_from_pole {K : ℝ} {w : ℝ → ℝ} (hk : 0 < K)
    (hc : Continuous w) (hz : w 0 = 0) (hnn : ∀ t, 0 ≤ w t)
    (hne : ∀ b > 0, ∃ t ∈ Ioo 0 b, 0 < w t)
    (h : ∀ t, 0 < w t → DifferentiableAt ℝ w t ∧ |deriv w t| ≤ 1 ∧
      HasDerivAt (deriv w) (C K (w t) / S K (w t) * (1 - deriv w t ^ 2)) t)
    {t : ℝ} (ht : 0 < t) : deriv w t = 1 ∧ w t = t := by
  have hp (b : ℝ) (hb : 0 < b) : 0 < w b := by
    by_contra! he
    obtain ⟨z,hz',hpos⟩ := hne b hb
    obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hb.le) hc.continuousOn
    have hsp : 0 < w s := hpos.trans_le (hmax (Ioo_subset_Icc_self hz'))
    have hs0 : 0 < s := hs.1.lt_of_ne (by intro e; rw [← e,hz] at hsp; exact lt_irrefl _ hsp)
    have hsb : s < b := hs.2.lt_of_ne (by intro e; rw [e] at hsp; exact he.not_gt hsp)
    have hm : IsLocalMax w s := hmax.isLocalMax (Icc_mem_nhds hs0 hsb)
    exact one_ne_zero ((reversed_exit hk hc hz hnn h hs0 hsp).1.symm.trans hm.deriv_eq_zero)
  obtain ⟨hd,_,hle,he⟩ := reversed_exit hk hc hz hnn h ht (hp t ht)
  refine ⟨hd,hle.eq_or_lt.resolve_right ?_⟩
  intro hlt
  exact (hp _ (sub_pos.mpr hlt)).ne' he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {v : M → ℝ} {K : ℝ} {o : M}
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- The distance identity and the Hessian system imply that *every*
direction at the pole produces a minimizing ray, parametrized by height.
Its velocity is the actual gradient, not just a unit vector. -/
theorem radial_velocity (hk : 0 < K)
    (hv : ∀ x, v x = dist o x)
    (hs : ∀ y, y ≠ o → ContMDiffAt I 𝓘(ℝ) 2 v y ∧ System I K v y)
    {ξ : TangentSpace I o} (hξ : ‖ξ‖ = 1) {t : ℝ} (ht : 0 < t) :
    v (ray I o ξ t) = t ∧ dist o (ray I o ξ t) = t ∧
      curveVelocity I (ray I o ξ) t = mgradient I v (ray I o ξ t) := by
  let γ := ray I o ξ
  obtain ⟨h0,hc,hgeo,hu⟩ := ray_data hξ
  have hpos (b : ℝ) (hb : 0 < b) : ∃ s ∈ Ioo 0 b, 0 < (v ∘ γ) s := by
    by_contra! hn
    obtain ⟨s,hs'⟩ := exists_between hb
    have he : γ =ᶠ[𝓝 s] fun _ => o := by
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      have hr' := hn r hr
      rw [Function.comp_apply,hv] at hr'
      exact (dist_eq_zero.mp (le_antisymm hr' dist_nonneg)).symm
    have hne := hu s
    change ‖curveVelocity I γ s‖ = 1 at hne
    rw [curveVelocity_apply,he.mfderiv_eq (I := 𝓘(ℝ)) (I' := I),
      mfderiv_const] at hne
    change ‖(0 : TangentSpace I (γ s))‖ = 1 at hne
    rw [norm_zero] at hne
    exact zero_ne_one hne
  have hw : Continuous v := by
    rw [show v = fun x => dist o x from funext hv]
    exact continuous_const.dist continuous_id
  have hne (s : ℝ) (hp : 0 < (v ∘ γ) s) : γ s ≠ o := by
    rw [Function.comp_apply,hv] at hp
    exact (dist_pos.mp hp).symm
  obtain ⟨hd,he⟩ := affine_from_pole hk (hw.comp hc.continuous)
    (by rw [Function.comp_apply,h0,hv,dist_self])
    (fun s => by rw [Function.comp_apply,hv]; exact dist_nonneg) hpos
    (fun s hp => (hs _ (hne s hp)).2.along_geodesic (hs _ (hne s hp)).1
      ((hc s).of_le (by simp)) (hgeo.hasGeodesicEquationAt s) (hu s)) ht
  refine ⟨he,(hv _).symm.trans he,?_⟩
  obtain ⟨hf,hsys⟩ := hs _ (hne t (ht.trans_eq he.symm))
  have hd' := hasDerivAt_comp_curve (hf.mdifferentiableAt (by norm_num))
    (hasMFDerivAt_curveVelocity ((hc t).mdifferentiableAt (by simp)))
  rw [hd'.deriv,← inner_mgradient] at hd
  have hnorm : ‖mgradient I v (γ t) - curveVelocity I γ t‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real,hsys.1,hd,hu]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm

end PLaplace.Rigidity
end
