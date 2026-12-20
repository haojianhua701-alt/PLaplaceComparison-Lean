module

public import NormalExtension
public import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
public import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-! # Rigidity from the unit gradient Hessian system

The covariant derivative is that of the actual Riemannian bundle.  A field
transported by the gradient flow is expressed by its vanishing Lie bracket.
-/

@[expose] public section

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory
open DifferentialGeometry.Geometry.Connection PLaplace.VolumeTransfer PLaplace.Normal
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {v : M → ℝ} {K : ℝ} {x : M}
  {X Y : (a : M) → TangentSpace I a}

variable (I) in
/-- The two equations of the Hessian system at one regular point.
The coefficient C/S equals K coth(Kv) for K > 0 and v > 0. -/
def System (K : ℝ) (v : M → ℝ) (x : M) : Prop :=
  ‖mgradient I v x‖ = 1 ∧
  ∀ (Z : (a : M) → TangentSpace I a) (w : TangentSpace I x),
    ⟪conn I Z (mgradient I v) x,w⟫_ℝ =
      (C K (v x) / S K (v x)) *
        (⟪Z x,w⟫_ℝ - mvfderiv I v x (Z x) * mvfderiv I v x w)

omit [I.Boundaryless] in
theorem System.unit (h : System I K v x) : mvfderiv I v x (mgradient I v x) = 1 := by
  rw [← inner_mgradient,real_inner_self_eq_norm_sq,h.1,one_pow]

omit [I.Boundaryless] in
theorem System.geodesic (h : System I K v x) :
    conn I (mgradient I v) (mgradient I v) x = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [h.2,inner_mgradient,h.unit,one_mul,sub_self,mul_zero,inner_zero_left]

omit [I.Boundaryless] in
theorem System.tangential (h : System I K v x) (hx : mvfderiv I v x (X x) = 0) :
    conn I X (mgradient I v) x = (C K (v x) / S K (v x)) • X x := by
  apply ext_inner_right ℝ
  intro w
  rw [h.2,hx,zero_mul,sub_zero,real_inner_smul_left]

omit [I.Boundaryless] in
theorem System.transported (h : System I K v x)
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x)
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hx : mvfderiv I v x (X x) = 0)
    (hc : VectorField.mlieBracket I (mgradient I v) X x = 0) :
    conn I (mgradient I v) X x = (C K (v x) / S K (v x)) • X x := by
  have : IsManifold I (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  have hv' : ContMDiffAt I 𝓘(ℝ) (1+1) v x := by rwa [one_add_one_eq_two]
  have hg := (contMDiffAt_mgradient (n := 1) hv').mdifferentiableAt one_ne_zero
  have he : conn I (mgradient I v) X x = conn I X (mgradient I v) x :=
    sub_eq_zero.mp ((torsion_free_apply (leviCivitaConnection_isTorsionFree (bundleMetric I M))
      hg hX).trans hc)
  exact he.trans (h.tangential hx)

omit [I.Boundaryless] in
theorem System.metric_derivative (h : System I K v x)
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x)
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x)
    (hx : mvfderiv I v x (X x) = 0) (hy : mvfderiv I v x (Y x) = 0)
    (hc : VectorField.mlieBracket I (mgradient I v) X x = 0)
    (hd : VectorField.mlieBracket I (mgradient I v) Y x = 0) :
    mvfderiv I (fun y => ⟪X y,Y y⟫_ℝ) x (mgradient I v x) =
      2 * (C K (v x) / S K (v x)) * ⟪X x,Y x⟫_ℝ := by
  have ht := (leviCivitaConnection_isMetricCompatible (bundleMetric I M)).apply hX hY
    (mgradient I v x)
  simp only [bundleMetric_inner] at ht
  have he : mvfderiv I (fun y => ⟪X y,Y y⟫_ℝ) x (mgradient I v x) =
      ⟪conn I (mgradient I v) X x,Y x⟫_ℝ + ⟪X x,conn I (mgradient I v) Y x⟫_ℝ := by
    rw [show (fun y => ⟪X y,Y y⟫_ℝ) = (fun y => (bundleMetric I M).inner y (X y) (Y y))
      from funext fun y => (bundleMetric_inner (I := I) y _ _).symm]
    exact ht
  rw [he,h.transported hv hX hx hc,h.transported hv hY hy hd,
      real_inner_smul_left,real_inner_smul_right]
  ring

variable {γ : ℝ → M} {J : Set ℝ} {a t : ℝ}

private theorem scalar_const {G : ℝ → ℝ} (ho : IsOpen J) (hj : IsPreconnected J)
    (hG : ∀ s ∈ J, HasDerivAt G 0 s) (ht : t ∈ J) (ha : a ∈ J) : G t = G a :=
  ho.is_const_of_deriv_eq_zero hj (fun s hs => (hG s hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (hG _ hs).deriv) ht ha

omit [I.Boundaryless] in
theorem time_coord (ho : IsOpen J) (hj : IsPreconnected J)
    (hc : IsMIntegralCurveOn γ (mgradient I v) J)
    (hv : ∀ s ∈ J, ContMDiffAt I 𝓘(ℝ) 2 v (γ s))
    (he : ∀ s ∈ J, System I K v (γ s))
    (ha : a ∈ J) (hi : v (γ a) = a) (ht : t ∈ J) : v (γ t) = t := by
  have h (s : ℝ) (hs : s ∈ J) : HasDerivAt (fun r => v (γ r) - r) 0 s := by
    have hd := hasDerivAt_comp_curve ((hv s hs).mdifferentiableAt (by norm_num))
      (hc.isMIntegralCurveAt (ho.mem_nhds hs)).hasMFDerivAt
    rw [(he s hs).unit] at hd
    have hh := hd.fun_sub (hasDerivAt_id' s)
    rw [sub_self] at hh
    exact hh
  exact sub_eq_zero.mp ((scalar_const ho hj h ht ha).trans (sub_eq_zero.mpr hi))

omit [I.Boundaryless] in
/-- Constancy of the rescaled tangential metric on each gradient trajectory. -/
theorem normalized_metric (hk : 0 < K) (ho : IsOpen J) (hj : IsPreconnected J)
    (hp : J ⊆ Ioi 0) (hc : IsMIntegralCurveOn γ (mgradient I v) J)
    (hv : ∀ s ∈ J, ContMDiffAt I 𝓘(ℝ) 2 v (γ s))
    (he : ∀ s ∈ J, System I K v (γ s))
    (hX : ∀ s ∈ J, MDifferentiableAt I I.tangent (T% X) (γ s))
    (hY : ∀ s ∈ J, MDifferentiableAt I I.tangent (T% Y) (γ s))
    (hx : ∀ s ∈ J, mvfderiv I v (γ s) (X (γ s)) = 0)
    (hy : ∀ s ∈ J, mvfderiv I v (γ s) (Y (γ s)) = 0)
    (hcx : ∀ s ∈ J, VectorField.mlieBracket I (mgradient I v) X (γ s) = 0)
    (hcy : ∀ s ∈ J, VectorField.mlieBracket I (mgradient I v) Y (γ s) = 0)
    (ha : a ∈ J) (hi : v (γ a) = a) (ht : t ∈ J) :
    ⟪X (γ t),Y (γ t)⟫_ℝ / S K t ^ 2 = ⟪X (γ a),Y (γ a)⟫_ℝ / S K a ^ 2 := by
  apply scalar_const (G := fun s => ⟪X (γ s),Y (γ s)⟫_ℝ / S K s ^ 2) ho hj _ ht ha
  intro s hs
  have hm : MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪X y,Y y⟫_ℝ) (γ s) :=
    MDifferentiableAt.inner_bundle (b := id) (v := X) (w := Y) (hX s hs) (hY s hs)
  have hd := hasDerivAt_comp_curve hm (hc.isMIntegralCurveAt (ho.mem_nhds hs)).hasMFDerivAt
  rw [(he s hs).metric_derivative (hv s hs) (hX s hs) (hY s hs) (hx s hs) (hy s hs)
    (hcx s hs) (hcy s hs),time_coord ho hj hc hv he ha hi hs] at hd
  have hpos : 0 < S K s := s_pos hk (hp hs)
  refine (hd.div ((s_deriv hk s).pow 2) (by rw [Pi.pow_apply]; positivity)).congr_deriv ?_
  simp only [Function.comp_apply,Pi.pow_apply]
  field_simp
  ring

variable [IsRiemannianManifold I M]

/-- A unit gradient trajectory is nonexpanding in its real parameter. -/
theorem curve_lipschitz (ho : IsOpen J) (hj : Convex ℝ J)
    (hc : IsMIntegralCurveOn γ (mgradient I v) J)
    (hv : ∀ s ∈ J, ContMDiffAt I 𝓘(ℝ) 2 v (γ s))
    (he : ∀ s ∈ J, System I K v (γ s)) : LipschitzOnWith 1 γ J := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hsub := hj.segment_subset hs ht
  have h1 (r : ℝ) (hr : r ∈ segment ℝ s t) : ContMDiffAt 𝓘(ℝ,ℝ) I 1 γ r := by
    have hγ := hc.isMIntegralCurveAt (ho.mem_nhds (hsub hr))
    have : IsManifold I (1+1) M := by rw [one_add_one_eq_two]; infer_instance
    have hv' : ContMDiffAt I 𝓘(ℝ) (1+1) v (γ r) := by
      rw [one_add_one_eq_two]
      exact hv _ (hsub hr)
    exact (contMDiffAt_two_of_isMIntegralCurveAt hγ
      (contMDiffAt_mgradient (n := 1) hv')).of_le (by norm_num)
  have h2 (r : ℝ) (hr : r ∈ segment ℝ s t) :
      ‖mfderiv 𝓘(ℝ,ℝ) I γ r (t - s)‖ ≤ dist s t := by
    have hγ := hc.isMIntegralCurveAt (ho.mem_nhds (hsub hr))
    rw [hγ.hasMFDerivAt.mfderiv]
    change ‖(t-s) • mgradient I v (γ r)‖ ≤ dist s t
    rw [norm_smul,(he _ (hsub hr)).1,mul_one,← dist_eq_norm,dist_comm]
  have hb := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le h1 h2
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal dist_nonneg,← dist_edist] at hh
  rwa [NNReal.coe_one,one_mul]

/-- The Lipschitz bound on the radial coordinate makes every segment minimizing. -/
theorem curve_distance (hl : LipschitzWith 1 v)
    (ho : IsOpen J) (hj : Convex ℝ J)
    (hc : IsMIntegralCurveOn γ (mgradient I v) J)
    (hv : ∀ s ∈ J, ContMDiffAt I 𝓘(ℝ) 2 v (γ s))
    (he : ∀ s ∈ J, System I K v (γ s))
    (ha : a ∈ J) (hi : v (γ a) = a) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    dist (γ s) (γ t) = dist s t := by
  have htime := fun r hr => time_coord ho hj.isPreconnected hc hv he ha hi (t := r) hr
  have h1 := (curve_lipschitz ho hj hc hv he).dist_le_mul s hs t ht
  have h2 := hl.dist_le_mul (γ s) (γ t)
  rw [htime s hs,htime t ht] at h2
  simp only [NNReal.coe_one,one_mul] at h1 h2
  exact le_antisymm h1 h2

/-- Completeness gives an endpoint at time zero, and the distance equality
passes to that endpoint. No polar coordinates or pole are stipulated. -/
theorem curve_endpoint [CompleteSpace M] (hl : LipschitzWith 1 v)
    (hc : IsMIntegralCurveOn γ (mgradient I v) (Ioi 0))
    (hv : ∀ s ∈ Ioi (0:ℝ), ContMDiffAt I 𝓘(ℝ) 2 v (γ s))
    (he : ∀ s ∈ Ioi (0:ℝ), System I K v (γ s))
    (ha : 0 < a) (hi : v (γ a) = a) :
    ∃ o : M, Tendsto γ (𝓝[>] 0) (𝓝 o) ∧ v o = 0 ∧
      ∀ t : ℝ, 0 < t → dist o (γ t) = t := by
  have hu := (curve_lipschitz isOpen_Ioi (convex_Ioi _) hc hv he).uniformContinuousOn
  have hf : Cauchy (𝓝[>] (0 : ℝ)) := cauchy_nhds.mono nhdsWithin_le_nhds
  obtain ⟨o,h⟩ := cauchy_map_iff_exists_tendsto.mp
    (hf.map_of_le hu inf_le_right)
  have htime (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : v (γ s) = s :=
    time_coord isOpen_Ioi isPreconnected_Ioi hc hv he ha hi hs
  have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨o,h,?_,?_⟩
  · exact tendsto_nhds_unique ((hl.continuous.continuousAt.tendsto.comp h).congr'
      (eventually_mem_nhdsWithin.mono htime)) hz
  intro t ht
  have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), dist (γ s) (γ t) = dist s t :=
    eventually_mem_nhdsWithin.mono fun _ hs =>
      curve_distance hl isOpen_Ioi (convex_Ioi _) hc hv he ha hi hs ht
  have hh := tendsto_nhds_unique
    ((h.dist (tendsto_const_nhds (x := γ t))).congr' hd)
    (hz.dist (tendsto_const_nhds (x := t)))
  simpa only [dist_zero_left,Real.norm_eq_abs,abs_of_pos ht] using hh

private theorem norm_ratio {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 < a) (hb : 0 < b) (h : u^2 / a^2 = v^2 / b^2) :
    u = a / b * v := by
  have hh : u^2 = (a/b*v)^2 := by
    rw [mul_pow,div_pow]
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    field_simp
    linarith only [h]
  exact (sq_eq_sq₀ hu (by positivity)).mp hh

/-- Transport a single horizontal arc by the gradient. The hypotheses describe
only the two commuting parameter fields and the initial height; in particular
no shrinking, tangency or identification of endpoints is assumed. -/
theorem strip_endpoint [CompleteSpace M] (hk : 0 < K) (hl : LipschitzWith 1 v)
    (ha : 0 < a) {L : Set ℝ} (ho : IsOpen L) (hi : Icc (0:ℝ) 1 ⊆ L)
    (F : ℝ → ℝ → M)
    (hc : ∀ s ∈ L, IsMIntegralCurveOn (F s) (mgradient I v) (Ioi 0))
    (ht : ∀ s ∈ L, v (F s a) = a)
    (hv : ∀ s ∈ L, ∀ t > 0, ContMDiffAt I 𝓘(ℝ) 2 v (F s t))
    (he : ∀ s ∈ L, ∀ t > 0, System I K v (F s t))
    (hX : ∀ s ∈ L, ∀ t > 0, ContMDiffAt I I.tangent 1 (T% X) (F s t))
    (hhor : ∀ s ∈ L, ∀ t > 0, IsMIntegralCurveAt (fun r => F r t) X s)
    (hcom : ∀ s ∈ L, ∀ t > 0, VectorField.mlieBracket I (mgradient I v) X (F s t) = 0) :
    ∃ o : M, v o = 0 ∧ ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (F s) (𝓝[>] 0) (𝓝 o) ∧ ∀ t > 0, dist o (F s t) = t := by
  have htime (s : ℝ) (hs : s ∈ L) (t : ℝ) (ht' : 0 < t) : v (F s t) = t :=
    time_coord isOpen_Ioi isPreconnected_Ioi (hc s hs) (hv s hs) (he s hs) ha (ht s hs) ht'
  have hx (s : ℝ) (hs : s ∈ L) (t : ℝ) (ht' : 0 < t) :
      mvfderiv I v (F s t) (X (F s t)) = 0 := by
    have hd := hasDerivAt_comp_curve (γ := fun r => F r t) (t := s) ((hv _ hs t ht').mdifferentiableAt (by norm_num))
      (hhor _ hs t ht').hasMFDerivAt
    have heq : v ∘ (fun r => F r t) =ᶠ[𝓝 s] (fun _ => t) := by
      filter_upwards [ho.mem_nhds hs] with r hr
      exact htime r hr t ht'
    exact hd.unique ((hasDerivAt_const s t).congr_of_eventuallyEq heq)
  have hmd (s : ℝ) (hs : s ∈ L) (t : ℝ) (ht' : 0 < t) :=
    (hX s hs t ht').mdifferentiableAt one_ne_zero
  have hratio (s : ℝ) (hs : s ∈ L) (t : ℝ) (ht' : 0 < t) :
      ‖X (F s t)‖ = S K t / S K a * ‖X (F s a)‖ := by
    have h := normalized_metric hk isOpen_Ioi isPreconnected_Ioi (Subset.refl _)
      (hc s hs) (hv s hs) (he s hs) (hmd _ hs) (hmd _ hs) (hx _ hs) (hx _ hs)
      (hcom _ hs) (hcom _ hs) ha (ht s hs) ht'
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact norm_ratio (norm_nonneg _) (norm_nonneg _) (s_pos hk ht') (s_pos hk ha) h
  have hinit : ContinuousOn (fun s => ‖X (F s a)‖) (Icc (0:ℝ) 1) := by
    intro s hs
    have hm : MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪X y,X y⟫_ℝ) (F s a) :=
      MDifferentiableAt.inner_bundle (b := id) (v := X) (w := X)
        (hmd _ (hi hs) a ha) (hmd _ (hi hs) a ha)
    have hg := hm.continuousAt.comp (f := fun r => F r a) (x := s)
      (hhor _ (hi hs) a ha).continuousAt
    simpa only [Function.comp_def,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using
      hg.sqrt.continuousWithinAt (s := Icc (0:ℝ) 1)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hinit
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨o,h0,hzv,_⟩ := curve_endpoint hl (hc _ (hi hz)) (hv _ (hi hz))
    (he _ (hi hz)) ha (ht _ (hi hz))
  refine ⟨o,hzv,?_⟩
  intro s hs
  obtain ⟨b,hb,_,hbd⟩ := curve_endpoint hl (hc _ (hi hs)) (hv _ (hi hs))
    (he _ (hi hs)) ha (ht _ (hi hs))
  have hdist (t : ℝ) (ht' : 0 < t) :
      dist (F 0 t) (F s t) ≤ S K t / S K a * B * ‖s‖ := by
    have hsub : segment ℝ (0:ℝ) s ⊆ Icc 0 1 :=
      (show Convex ℝ (Icc (0:ℝ) 1) from convex_Icc _ _).segment_subset hz hs
    have h1 (r : ℝ) (hr : r ∈ segment ℝ (0:ℝ) s) :
        ContMDiffAt 𝓘(ℝ,ℝ) I 1 (fun w => F w t) r :=
      (contMDiffAt_two_of_isMIntegralCurveAt (hhor r (hi (hsub hr)) t ht')
        (hX r (hi (hsub hr)) t ht')).of_le (by norm_num)
    have h2 (r : ℝ) (hr : r ∈ segment ℝ (0:ℝ) s) :
        ‖mfderiv 𝓘(ℝ,ℝ) I (fun w => F w t) r (s-(0:ℝ))‖ ≤ S K t / S K a * B * ‖s‖ := by
      rw [(hhor r (hi (hsub hr)) t ht').hasMFDerivAt.mfderiv]
      change ‖(s-(0:ℝ)) • X (F r t)‖ ≤ _
      rw [sub_zero,norm_smul,mul_comm,hratio r (hi (hsub hr)) t ht']
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (div_pos (s_pos hk ht') (s_pos hk ha)).le
      simpa using hB _ (hsub hr)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le h1 h2)
    have hBp : 0 ≤ B := (norm_nonneg _).trans (hB _ hz)
    have hkp := s_pos hk ht'
    have hap := s_pos hk ha
    rw [← dist_edist,ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  have hlim : Tendsto (fun t => S K t / S K a * B * ‖s‖) (𝓝[>] 0) (𝓝 0) := by
    have hS := (s_deriv hk 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa only [show S K 0 = 0 by simp [S],zero_div,zero_mul] using
      ((hS.div_const (S K a)).mul_const B).mul_const ‖s‖
  have hh : dist o b ≤ 0 := le_of_tendsto_of_tendsto (h0.dist hb) hlim
    (eventually_mem_nhdsWithin.mono hdist)
  have hob : o = b := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  rw [hob]
  exact ⟨hb,hbd⟩

end PLaplace.Rigidity
end

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace

private theorem fill_hole {M : Type*} [MetricSpace M] [ConnectedSpace M]
    {o : M} {O P : Set M} (ho : IsOpen O) (hne : O.Nonempty) (hn : o ∉ O)
    (hc : ∀ x ∈ closure O, x ≠ o → x ∈ O)
    (hp : IsPreconnected P) (hP : ∀ x ∈ P, x ≠ o) (hnb : insert o P ∈ 𝓝 o) :
    O = {o}ᶜ := by
  have hz : o ∈ closure O := by
    by_contra h
    have he := isPreconnected_univ.subset_of_closure_inter_subset ho
      (show (univ ∩ O).Nonempty from by simpa using hne)
      (fun x hx => hc _ hx.1 (fun e => h (e ▸ hx.1)))
    exact hn (he (mem_univ _))
  obtain ⟨U,hU,hop,hUo⟩ := _root_.mem_nhds_iff.mp hnb
  obtain ⟨x,hx,hxo⟩ := mem_closure_iff.mp hz U hop hUo
  have hxP : x ∈ P := (hU hx).resolve_left (fun e => hn (e ▸ hxo))
  have hPO : P ⊆ O := hp.subset_of_closure_inter_subset ho ⟨x,hxP,hxo⟩
    (fun y hy => hc y hy.1 (hP y hy.2))
  have hi : IsOpen (insert o O) := by
    rw [isOpen_iff_mem_nhds]
    rintro y (rfl|hy)
    · exact mem_of_superset hnb (insert_subset_insert hPO)
    · exact mem_of_superset (ho.mem_nhds hy) (subset_insert _ _)
  have hcl : closure O ⊆ insert o O := by
    intro y hy
    exact or_iff_not_imp_left.mpr (hc y hy)
  have hfull := isPreconnected_univ.subset_of_closure_inter_subset hi
    (show (univ ∩ insert o O).Nonempty from ⟨o,mem_univ _,mem_insert _ _⟩)
    (fun y hy => hcl (closure_minimal (insert_subset hz subset_closure) isClosed_closure hy.1))
  ext y
  exact ⟨fun hy e => hn ((show y = o from e) ▸ hy),
    fun hy => (hfull (mem_univ y)).resolve_left hy⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M]

include I in
/-- A nonempty open region whose boundary is contained in one point fills the
punctured manifold.  A punctured chart ball is the continuous image of a
punctured vector space; no global connectedness of the complement is assumed. -/
theorem punctured_coverage (hn : 1 < Module.rank ℝ E) {o : M} {O : Set M}
    (ho : IsOpen O) (hne : O.Nonempty) (hno : o ∉ O)
    (hc : ∀ x ∈ closure O, x ≠ o → x ∈ O) : O = {o}ᶜ := by
  let e := extChartAt I o
  let z := e o
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := I) o).mem_nhds (mem_extChartAt_target o))
  let q : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall z r
  have hq : q.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hqt : q.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target _ hr
  have hq0 : q 0 = z := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hqu (u : E) : u ∈ q.source := by rw [hq]; exact mem_univ _
  have he (u : E) : q u ∈ e.target := hs (hqt ▸ q.map_source (hqu u))
  let P := (e.symm ∘ q) '' (({0} : Set E)ᶜ)
  have hp : IsPreconnected P := (isConnected_compl_singleton_of_one_lt_rank hn (0:E)).2.image
    _ ((continuousOn_extChartAt_symm o).comp (q.continuousOn.mono (fun u _ => hqu u))
      (fun u _ => he u))
  have hP : ∀ x ∈ P, x ≠ o := by
    rintro _ ⟨u,hu,rfl⟩ h
    have hh : q u = q 0 := (e.right_inv (he u)).symm.trans ((congrArg e h).trans hq0.symm)
    exact hu (q.injOn (hqu u) (hqu 0) hh)
  apply fill_hole ho hne hno hc hp hP
  have hz : e ⁻¹' Metric.ball z r ∈ 𝓝 o :=
    (continuousAt_extChartAt o).preimage_mem_nhds (Metric.ball_mem_nhds z hr)
  filter_upwards [hz,(isOpen_extChartAt_source (I := I) o).mem_nhds
    (mem_extChartAt_source o)] with x hx hxe
  by_cases h : x = o
  · exact Or.inl h
  have ht : e x ∈ q.target := by rw [hqt]; exact hx
  have hv : q.symm (e x) ≠ 0 := by
    intro h0
    have hh := q.right_inv ht
    rw [h0,hq0] at hh
    exact h (e.injOn hxe (mem_extChartAt_source o) hh.symm)
  exact Or.inr ⟨_,hv,(congrArg e.symm (q.right_inv ht)).trans (e.left_inv hxe)⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Once the trajectories have a common endpoint and hence the distance
identity on the component, its boundary has no point of positive radius.
This uses the global continuity of the original C¹ gradient, not of the
gradient of the inverse height at its pole. -/
theorem global_profile {u v : M → ℝ} {m : ℕ} {K p : ℝ} {f U Y : ℝ → ℝ}
    (hn : 1 < Module.rank ℝ E) (hk : 0 < K) (hr : Radial m p (S K) f U Y)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hprof : u = U ∘ v)
    {o a : M} (hzero : v o = 0) (ha : mgradient I u a ≠ 0)
    (hv : ∀ x ∈ connectedComponentIn {y | mgradient I u y ≠ 0} a,
      ContMDiffAt I 𝓘(ℝ) 2 v x ∧ 0 < v x ∧ System I K v x ∧ v x = dist o x) :
    connectedComponentIn {y | mgradient I u y ≠ 0} a = {o}ᶜ ∧
      (∀ x, v x = dist o x) ∧ ∀ x, u x = U (dist o x) := by
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let R := {y | mgradient I u y ≠ 0}
  let O := connectedComponentIn R a
  have hN := continuous_norm_mgradient hu
  have hR : IsOpen R := by
    simpa only [R,norm_pos_iff] using isOpen_lt (continuous_const (y := (0:ℝ))) hN
  have hO : IsOpen O := hR.connectedComponentIn
  have haO : a ∈ O := mem_connectedComponentIn (F := R) ha
  have hno : o ∉ O := fun h => (hv o h).2.1.ne' hzero
  have hspeed : EqOn (fun x => ‖mgradient I u x‖) (fun x => Y (dist o x)) O := by
    intro x hx
    obtain ⟨hd,hp,hs,he⟩ := hv _ hx
    change ‖mgradient I u x‖ = Y (dist o x)
    rw [hprof,mgradient_comp_hasDerivAt (hr.du _ hp) (hd.mdifferentiableAt (by norm_num)),
      norm_smul,hs.1,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos (Hyperbolic.speed_pos hr hk hp),he]
  have hY : Continuous (fun x => Y (dist o x)) :=
    hr.cy.comp_continuous (continuous_const.dist continuous_id) (fun _ => dist_nonneg)
  have hclosed : ∀ x ∈ closure O, x ≠ o → x ∈ O := by
    intro x hx hxo
    have hpos : 0 < ‖mgradient I u x‖ :=
      (Hyperbolic.speed_pos hr hk (dist_pos.mpr hxo.symm)).trans_eq (hspeed.closure hN hY hx).symm
    have hxR : x ∈ R := norm_pos_iff.mp hpos
    have hp : IsPreconnected (insert x O) := isPreconnected_connectedComponentIn.subset_closure
      (subset_insert _ _) (insert_subset hx subset_closure)
    exact hp.subset_connectedComponentIn (mem_insert_of_mem _ haO)
      (insert_subset hxR (connectedComponentIn_subset _ _)) (mem_insert _ _)
  have hfull : O = {o}ᶜ := punctured_coverage (I := I) hn hO ⟨a,haO⟩ hno hclosed
  have hdist (x : M) : v x = dist o x := by
    by_cases hx : x = o
    · rw [hx,hzero,dist_self]
    exact (hv x (show x ∈ O by rw [hfull]; exact hx)).2.2.2
  exact ⟨hfull,hdist,fun x => by rw [hprof,Function.comp_apply,hdist]⟩

end PLaplace.Rigidity
end

noncomputable section
namespace PLaplace.Rigidity
open Filter Topology Set PLaplace.Flux

private theorem flat_Ico {b : ℝ} {f : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 b, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ Ico 0 b) (ht : t ∈ Ico 0 b) : f s = f t := by
  have hc : ContinuousOn f (Ico 0 b) :=
    fun _ hy => (hd _ hy).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ f (interior (Ico 0 b)) :=
    fun _ hy => (hd _ (interior_subset hy)).differentiableAt.differentiableWithinAt
  have hi := monotoneOn_of_deriv_nonneg (convex_Ico 0 b) hc hf
    (fun _ hy => (hd _ (interior_subset hy)).deriv.ge)
  have ha := antitoneOn_of_deriv_nonpos (convex_Ico 0 b) hc hf
    (fun _ hy => (hd _ (interior_subset hy)).deriv.le)
  rcases le_total s t with h | h
  · exact le_antisymm (hi hs ht h) (ha hs ht h)
  · exact le_antisymm (ha ht hs h) (hi ht hs h)

/-- The first integral forces every geodesic reaching the zero level to
run directly downhill, even though the derivative at the endpoint is unknown. -/
theorem first_exit {K b : ℝ} {w : ℝ → ℝ} (hk : 0 < K) (hb : 0 < b)
    (hp : ∀ t ∈ Ico 0 b, 0 < w t)
    (hd : ∀ t ∈ Ico 0 b, DifferentiableAt ℝ w t)
    (hn : ∀ t ∈ Ico 0 b, |deriv w t| ≤ 1)
    (he : ∀ t ∈ Ico 0 b, HasDerivAt (deriv w)
      (C K (w t) / S K (w t) * (1 - deriv w t ^ 2)) t)
    (hz : Tendsto w (𝓝[<] b) (𝓝 0)) :
    ∀ t ∈ Ico 0 b, deriv w t = -1 ∧ w t = b-t := by
  let E := fun t => S K (w t)^2 * (1 - deriv w t ^ 2)
  have hE (t : ℝ) (ht : t ∈ Ico 0 b) : HasDerivAt E 0 t := by
    have hs := (s_deriv hk (w t)).comp t (hd _ ht).hasDerivAt
    have h := (hs.fun_pow 2).fun_mul (((he _ ht).fun_pow 2).const_sub 1)
    have hpos := s_pos hk (hp t ht)
    refine h.congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  have hmem : ∀ᶠ t in 𝓝[<] b, t ∈ Ico 0 b := Ico_mem_nhdsLT hb
  have hS : Tendsto (fun t => S K (w t)^2) (𝓝[<] b) (𝓝 0) := by
    have h := ((s_deriv hk 0).continuousAt.tendsto.comp hz).pow 2
    rw [show S K 0 = 0 by simp [S],zero_pow (by decide : 2 ≠ 0)] at h
    exact h
  have hone (t : ℝ) (ht : t ∈ Ico 0 b) : deriv w t ^ 2 = 1 := by
    have hle : E t ≤ 0 := by
      apply ge_of_tendsto hS
      filter_upwards [hmem] with s hs
      rw [flat_Ico hE ht hs]
      exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
    have hpos := pow_pos (s_pos hk (hp t ht)) 2
    have hlow : 1 - deriv w t ^ 2 ≤ 0 := by
      by_contra! h
      exact hle.not_gt (mul_pos hpos h)
    have hh := sq_le_sq.mpr ((hn t ht).trans (le_abs_self _))
    linarith only [hh,hlow]
  have hflat (t : ℝ) (ht : t ∈ Ico 0 b) : HasDerivAt (deriv w) 0 t := by
    simpa only [hone t ht,sub_self,mul_zero] using he t ht
  intro t ht
  have hlin (s : ℝ) (hs : s ∈ Ico 0 b) :
      HasDerivAt (fun z => w z - z * deriv w t) 0 s := by
    have h := (hd s hs).hasDerivAt.fun_sub ((hasDerivAt_id' s).mul_const (deriv w t))
    rw [flat_Ico hflat hs ht,one_mul,sub_self] at h
    exact h
  have hlim := hz.sub ((tendsto_id.mono_left
    (nhdsWithin_le_nhds (s := Iio b))).mul_const (deriv w t))
  have hval : w t - t * deriv w t = 0 - b * deriv w t :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hmem.mono fun _ hs =>
      flat_Ico hlin ht hs)) hlim
  have hdneg : deriv w t = -1 := by
    have hnz : deriv w t ≠ 1 := by
      intro h
      rw [h] at hval
      linarith only [ht.2,hp t ht,hval]
    exact (sq_eq_one_iff.mp (hone t ht)).resolve_left hnz
  rw [hdneg] at hval
  exact ⟨hdneg,by linarith only [hval]⟩

end PLaplace.Rigidity
end

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory
open DifferentialGeometry.Geometry.Connection PLaplace.VolumeTransfer PLaplace.Normal
open DifferentialGeometry.Geometry.Geodesic.Equation
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {v : M → ℝ} {K : ℝ} {x : M}

omit [I.Boundaryless] in
/-- Identify the cotangent Hessian with the gradient formula using only C²
regularity at the point, even when the scalar is singular elsewhere. -/
theorem System.cotangent (h : System I K v x)
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) (ξ : TangentSpace I x) :
    abstractHessian (bundleMetric I M) v x ξ ξ =
      C K (v x) / S K (v x) * (‖ξ‖^2 - (mvfderiv I v x ξ)^2) := by
  let W := FiberBundle.extend E ξ
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend ..
  have hw : W x = ξ := by simp [W]
  have : IsManifold I (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  have hv' : ContMDiffAt I 𝓘(ℝ) (1+1) v x := by rwa [one_add_one_eq_two]
  have hg := (contMDiffAt_mgradient (n := 1) hv').mdifferentiableAt one_ne_zero
  let g := bundleMetric I M
  let L := leviCivitaConnection g
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% v) x :=
    (contMDiffAt_section_iff (F := ℝ) (E := Bundle.Trivial M ℝ) x).mpr hv
  have htr : CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.trivial I M ℝ) ∞ := inferInstance
  have hD := (htr.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt (by simp)
  have hp := cotangentCov_dualPairing L hD hW ξ
  simp only [CovariantDerivative.trivial_apply,hw] at hp
  have hm := (leviCivitaConnection_isMetricCompatible g).apply hg hW ξ
  have ht : mvfderiv I (fun b => mvfderiv I v b (W b)) x ξ =
      ⟪L (mgradient I v) x ξ,ξ⟫_ℝ + mvfderiv I v x (L W x ξ) := by
    rw [show (fun b => mvfderiv I v b (W b)) =
        (fun b => g.inner b (mgradient I v b) (W b)) from funext fun b =>
          (inner_mgradient _).symm.trans (bundleMetric_inner (I := I) b _ _).symm]
    rw [← inner_mgradient (I := I) (f := v) (x := x) (L W x ξ)]
    simp only [g,bundleMetric_inner,hw] at hm
    exact hm
  have hs := h.2 W ξ
  change ⟪L (mgradient I v) x (W x),ξ⟫_ℝ = _ at hs
  rw [hw,real_inner_self_eq_norm_sq,← sq] at hs
  exact (add_right_cancel (hp.symm.trans ht)).trans hs

theorem System.along_geodesic {γ : ℝ → M} {t : ℝ} (h : System I K v (γ t))
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v (γ t)) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) I 2 γ t)
    (hgeo : HasGeodesicEquationAt (bundleMetric I M) γ t)
    (hu : ‖curveVelocity I γ t‖ = 1) :
    DifferentiableAt ℝ (v ∘ γ) t ∧ |deriv (v ∘ γ) t| ≤ 1 ∧
    HasDerivAt (deriv (v ∘ γ))
      (C K (v (γ t)) / S K (v (γ t)) * (1 - deriv (v ∘ γ) t ^ 2)) t := by
  have hd := hasDerivAt_comp_curve (hv.mdifferentiableAt (by norm_num))
    (hasMFDerivAt_curveVelocity (hγ.mdifferentiableAt (by norm_num)))
  have hp : ContDiffAt ℝ 2 (v ∘ γ) t := contMDiffAt_iff_contDiffAt.mp (hv.comp t hγ)
  refine ⟨hd.differentiableAt,?_,?_⟩
  · rw [hd.deriv,← inner_mgradient]
    exact (abs_real_inner_le_norm _ _).trans (by rw [h.1,hu,one_mul])
  have hh := abstractHessian_apply_velocity_of_hasGeodesicEquationAt
    (bundleMetric I M) hv hγ BoundarylessManifold.isInteriorPoint hgeo
  dsimp only at hh
  rw [iteratedDeriv_succ,iteratedDeriv_one] at hh
  have hq : abstractHessian (bundleMetric I M) v (γ t) (curveVelocity I γ t)
      (curveVelocity I γ t) = deriv (deriv (v ∘ γ)) t := by
    rw [curveVelocity_apply]
    exact hh
  rw [h.cotangent hv,hu,one_pow,← hd.deriv] at hq
  exact ((hp.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.congr_deriv hq.symm

end PLaplace.Rigidity
end
