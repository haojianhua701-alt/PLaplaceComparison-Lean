module

public import RigidityFlow
public import ConformalProfile

/-!
# From unit contact to the intrinsic Hessian system

Identify the entries obtained from the weak equation with the
Levi-Civita derivative on the actual manifold. The mixed entries
follow from the maximum test. No Hessian identity is prescribed.
-/

@[expose] public section
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open PLaplace.VolumeTransfer PLaplace.Normal PLaplace.Flux PLaplace.Existence
open PLaplace.Normal.LocalData
open scoped ContDiff Manifold InnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {v : M → ℝ} {K p : ℝ} {x : M}
  {ι : Type*} [Fintype ι] {d : LocalData ι E}

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pull back the gradient components to the normal coordinate domain. -/
theorem component_near (A : AdaptedFrame I x d) (hV : d.V = v ∘ A.P)
    (hv : ContMDiffAt I 𝓘(ℝ) 3 v x) (j : Option ι) :
    part (d.e j) d.V =ᶠ[𝓝 d.x] (fun y => ⟪mgradient I v y,A.X j y⟫_ℝ) ∘ A.P := by
  have ht : Tendsto A.P (𝓝 d.x) (𝓝 x) := by
    simpa only [A.center] using A.chartSmooth.self_of_nhds.continuousAt.tendsto
  have hv₁ : ContMDiffAt I 𝓘(ℝ) 1 v x := hv.of_le (by norm_num)
  have hs := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hv₁
  filter_upwards [A.chartSmooth,A.tangent,ht.eventually hs] with y hp ht' hy
  rw [hV,Function.comp_apply,inner_mgradient,ht']
  have he := TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (v ∘ A.P) y (d.e j)
  rw [mvfderiv_comp y (hy.mdifferentiableAt one_ne_zero) (hp.mdifferentiableAt (by simp))] at he
  exact he.symm

omit [I.Boundaryless] in
theorem hessian_entry (A : AdaptedFrame I x d) (hV : d.V = v ∘ A.P)
    (hv : ContMDiffAt I 𝓘(ℝ) 3 v x) (i j : Option ι) :
    d.chart.H i j = ⟪conn I (A.X i) (mgradient I v) x,A.X j x⟫_ℝ := by
  have : IsManifold I (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  have hv' : ContMDiffAt I 𝓘(ℝ) (1+1) v x := hv.of_le (by norm_num)
  have hg := (contMDiffAt_mgradient (n := 1) hv').mdifferentiableAt one_ne_zero
  have hj := (A.smooth j x).mdifferentiableAt (by simp)
  let f : M → ℝ := fun y => ⟪mgradient I v y,A.X j y⟫_ℝ
  have hf : MDifferentiableAt I 𝓘(ℝ) f x :=
    MDifferentiableAt.inner_bundle (b := id) (v := mgradient I v) (w := A.X j) hg hj
  have hf' : MDifferentiableAt I 𝓘(ℝ) f (A.P d.x) := by rwa [A.center]
  have h := mvfderiv_comp_apply d.x hf'
    (A.chartSmooth.self_of_nhds.mdifferentiableAt (by simp))
    (show TangentSpace 𝓘(ℝ,E) d.x from d.e i)
  rw [mvfderiv_eq_fderiv,← A.tangent.self_of_nhds i,A.center] at h
  have he : d.chart.H i j = mvfderiv I f x (A.X i x) := by
    change fderiv ℝ (part (d.e j) d.V) d.x (d.e i) = _
    rw [(component_near A hV hv j).fderiv_eq]
    exact h
  have ht := (leviCivitaConnection_isMetricCompatible (bundleMetric I M)).apply hg hj (A.X i x)
  simp only [bundleMetric_inner] at ht
  have hm : mvfderiv I f x (A.X i x) =
      ⟪conn I (A.X i) (mgradient I v) x,A.X j x⟫_ℝ +
      ⟪mgradient I v x,conn I (A.X i) (A.X j) x⟫_ℝ := by
    rw [show f = (fun y => (bundleMetric I M).inner y (mgradient I v y) (A.X j y))
      from funext fun y => (bundleMetric_inner (I := I) y _ _).symm]
    exact ht
  rw [he,hm,A.conn_zero,inner_zero_right,add_zero]

/-- Extend a bilinear identity on an adapted basis to all tangent vectors. -/
private theorem tensor_extension {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : Module.Basis (Option ι) ℝ F) (L : F →L[ℝ] F) (α : F →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ i j, ⟪L (b i),b j⟫_ℝ = c * (⟪b i,b j⟫_ℝ - α (b i) * α (b j))) (z w : F) :
    ⟪L z,w⟫_ℝ = c * (⟪z,w⟫_ℝ - α z * α w) := by
  have hf (i : Option ι) : ⟪L (b i),w⟫_ℝ = c * (⟪b i,w⟫_ℝ - α (b i) * α w) := by
    rw [← b.sum_repr w,inner_sum,inner_sum,_root_.map_sum]
    simp only [real_inner_smul_right,map_smul,smul_eq_mul,h]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← b.sum_repr z,_root_.map_sum,_root_.map_sum,sum_inner,sum_inner]
  simp only [map_smul,real_inner_smul_left,smul_eq_mul,hf]
  rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem contact_system [Nonempty ι] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U Y f : ℝ → ℝ} {O : Set E}
    (hr : Represents I x v d) (hv : ContMDiffAt I 𝓘(ℝ) 3 v x)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K) (ht : 0 < v x)
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (ho : O ∈ 𝓝 d.x) (he : d.WeakOn μ p (U ∘ d.V) f O)
    (hl : ∀ z, -(Fintype.card ι:ℝ)*K^2 * (bundleMetric I M).inner x z z ≤
      ricciTensor (bundleMetric I M) x z z)
    (hmax : IsLocalMax (fun y => ‖mgradient I v y‖^2) x) (hval : ‖mgradient I v x‖ = 1) :
    System I K v x ∧ ricciTensor (bundleMetric I M) x (mgradient I v x) (mgradient I v x) =
      -(Fintype.card ι:ℝ)*K^2 := by
  obtain ⟨A,hV,hw,hm⟩ := regular_gradient_patch hr hv
  have hcenter : d.V d.x = v x := by rw [hV,Function.comp_apply,A.center]
  have ht' : 0 < d.V d.x := hcenter.symm ▸ ht
  obtain ⟨hneg,hcoef,_⟩ := profile_coefficients h hk ht' hf
  have hflux : ∀ᶠ t in 𝓝 (d.V d.x), HasDerivAt
      (fun s => weight K s ^ Fintype.card ι * |deriv U s| ^ (p-1))
      (weight K t ^ Fintype.card ι * f (U t)) t := by
    rw [weight_hyperbolic hk]
    filter_upwards [lt_mem_nhds ht'] with t ht₁
    apply (h.flux t ht₁).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht₁] with r hr'
    rw [Hyperbolic.abs_deriv_eq h hr']
  obtain ⟨hRic,htan⟩ := contact_ricci hr hv h.hp hk.le ht' (profile_smooth h hk ht' hf)
    hneg (hf.contDiffAt (Ioi_mem_nhds (h.pos _ ht'.le))) ho he hflux hl hmax hval
  refine ⟨⟨hval,?_⟩,hRic⟩
  intro Z w
  let L := (leviCivitaConnection (bundleMetric I M)).toFun (mgradient I v) x
  refine tensor_extension A.basis L (mvfderiv I v x) _ ?_ (Z x) w
  intro i j
  have hc : d.c = 1 := by
    have hh := hw.self_of_nhds
    rw [A.center,hval,one_pow,d.W_value] at hh
    nlinarith [d.hc]
  have hd (i : Option ι) : mvfderiv I v x (A.X i x) = if i = none then 1 else 0 := by
    have hh := (component_near A hV hv i).self_of_nhds
    rw [Function.comp_apply,A.center,d.dv,hc,inner_mgradient] at hh
    exact hh.symm
  have hij := A.metric.self_of_nhds i j
  rw [A.center,d.hG0] at hij
  rw [← A.value,← A.value,← hij,hd,hd]
  change ⟪conn I (A.X i) (mgradient I v) x,A.X j x⟫_ℝ = _
  rw [← hessian_entry A hV hv]
  have hzero := (d.maximum_jet h.hp (hm hmax)).1
  have hc' : (Fintype.card ι:ℝ) ≠ 0 := (Nat.cast_pos.mpr h.hm).ne'
  rw [hcenter] at hcoef
  cases i with
  | none => cases j <;> simp [hzero]
  | some i =>
    cases j with
    | none => rw [d.chart.hH]; simp [hzero]
    | some j =>
      rw [htan,hcenter,hcoef,mul_div_cancel_left₀ _ hc']
      by_cases hij' : i=j <;> simp [hij']

end PLaplace.Rigidity
end
