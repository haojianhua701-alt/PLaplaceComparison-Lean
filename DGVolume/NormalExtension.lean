module

public import RiemannianBochner
public import SmoothWeak
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import DifferentialGeometry.Geometry.Bundle.Frame
public import MetricVolume
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

/-! # Adapted frames, Ricci curvature and the p-Bochner formula -/

@[expose] public section

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open scoped Manifold InnerProductSpace ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def coordVector (I : ModelWithCorners ℝ E H) (q : M → E) (v : E) (x : M) :
    TangentSpace I x :=
  VectorField.mpullback I 𝓘(ℝ,E) q (fun _ => v) x

omit [FiniteDimensional ℝ E] in
private theorem smooth_const_vector (v : E) :
    ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,E)) ∞
      (T% (fun y : E => (show TangentSpace 𝓘(ℝ,E) y from v))) := by
  intro x
  rw [contMDiffAt_section_iff]
  simp only [trivializationAt_model_space_apply]
  exact contMDiffAt_const

omit [FiniteDimensional ℝ E] in
private theorem const_bracket (u v : E) :
    VectorField.mlieBracket 𝓘(ℝ,E) (fun y : E => (show TangentSpace 𝓘(ℝ,E) y from u))
      (fun y : E => (show TangentSpace 𝓘(ℝ,E) y from v)) = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  funext y
  change VectorField.lieBracketWithin ℝ (fun _ : E => u) (fun _ : E => v) Set.univ y = (0 : E)
  simp [VectorField.lieBracketWithin]

theorem coord_vector_smooth {x : M} {q : M → E} (v : E)
    (hq : ContMDiffAt I 𝓘(ℝ,E) ∞ q x) (hi : (mfderiv I 𝓘(ℝ,E) q x).IsInvertible) :
    ContMDiffAt I (I.prod 𝓘(ℝ,E)) ∞ (T% (coordVector I q v)) x := by
  exact ContMDiffAt.mpullback_vectorField_preimage (smooth_const_vector v (q x))
    hq hi (by simp)

theorem coord_vector_commute {x : M} {q : M → E} (u v : E)
    (hq : ContMDiffAt I 𝓘(ℝ,E) ∞ q x) :
    VectorField.mlieBracket I (coordVector I q u) (coordVector I q v) x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  have h := VectorField.mpullback_mlieBracket
    ((smooth_const_vector u (q x)).mdifferentiableAt (by simp))
    ((smooth_const_vector v (q x)).mdifferentiableAt (by simp)) hq (by simp)
  rw [← show _ = VectorField.mlieBracket I (coordVector I q u) (coordVector I q v) x from h,
    const_bracket]
  simp [VectorField.mpullback]

omit [IsManifold I ∞ M] in
private theorem invertible_of_right {x : M}
    {A : TangentSpace I x →L[ℝ] E} {B : E →L[ℝ] TangentSpace I x}
    (h : A.comp B = ContinuousLinearMap.id ℝ E) : A.IsInvertible := by
  have hright (v : E) : A (B v) = v := DFunLike.congr_fun h v
  have hs : Function.Surjective A := fun v => ⟨B v,hright v⟩
  have hi : Function.Injective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) rfl).mpr hs
  exact ContinuousLinearMap.IsInvertible.of_inverse h (by ext v; exact hi (hright (A v)))

omit [IsManifold I ∞ M] in
theorem coord_vector_value {F : E → M} {q : M → E} {y : E}
    (hf : ContMDiffAt 𝓘(ℝ,E) I ∞ F y) (hq : ContMDiffAt I 𝓘(ℝ,E) ∞ q (F y))
    (hinv : q ∘ F =ᶠ[𝓝 y] id) :
    (mfderiv I 𝓘(ℝ,E) q (F y)).IsInvertible ∧
    ∀ v : E, coordVector I q v (F y) = mfderiv 𝓘(ℝ,E) I F y v := by
  have hd := mfderiv_comp y (hq.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [hinv.mfderiv_eq, mfderiv_id] at hd
  have hi : (mfderiv I 𝓘(ℝ,E) q (F y)).IsInvertible :=
    invertible_of_right (I := I) (x := F y) (E := E) (A := mfderiv I 𝓘(ℝ,E) q (F y))
      (B := mfderiv 𝓘(ℝ,E) I F y) hd.symm
  refine ⟨hi,fun v => hi.inverse_apply_eq.mpr ?_⟩
  exact (DFunLike.congr_fun hd v)

end PLaplace.Normal
end

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open scoped Manifold InnerProductSpace ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem smooth_commuting_fields [T2Space M] {ι : Type*} (b : ι → E) {x : M} {z : E}
    {P : E → M} {q : M → E} (hx : P z = x) (hz : q x = z)
    (hp : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) I ∞ P y)
    (hq : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ,E) ∞ q y)
    (h₁ : q ∘ P =ᶠ[𝓝 z] id) (h₂ : P ∘ q =ᶠ[𝓝 x] id) :
    ∃ X : ι → (y : M) → TangentSpace I y,
      (∀ i, ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% (X i))) ∧
      (∀ᶠ y in 𝓝 x, ∀ i j, VectorField.mlieBracket I (X i) (X j) y = 0) ∧
      (∀ᶠ y in 𝓝 z, ∀ i, X i (P y) = mfderiv 𝓘(ℝ,E) I P y (b i)) := by
  have tp : Tendsto P (𝓝 z) (𝓝 x) := by simpa only [hx] using hp.self_of_nhds.continuousAt.tendsto
  have tq : Tendsto q (𝓝 x) (𝓝 z) := by simpa only [hz] using hq.self_of_nhds.continuousAt.tendsto
  have hh : ∀ᶠ y in 𝓝 z, (mfderiv I 𝓘(ℝ,E) q (P y)).IsInvertible ∧
      ∀ v : E, coordVector I q v (P y) = mfderiv 𝓘(ℝ,E) I P y v := by
    filter_upwards [hp,tp.eventually hq,h₁.eventuallyEq_nhds] with y hy hyq hyi
    exact coord_vector_value hy hyq hyi
  have hs : ∀ᶠ y in 𝓝 x, ∀ i,
      ContMDiffAt I (I.prod 𝓘(ℝ,E)) ∞ (T% (coordVector I q (b i))) y := by
    filter_upwards [hq,h₂,tq.eventually hh] with y hy hy' h i
    have hi := h.1
    rw [show P (q y) = y from hy'] at hi
    exact coord_vector_smooth _ hy hi
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp hs
  obtain ⟨s,he⟩ := exists_contMDiffSection_eqOn_nhd
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) (ι := ι)
    (s := fun i => coordVector I q (b i))
    (fun i y hy => (hU hy i).contMDiffWithinAt) ho hxU
  refine ⟨fun i y => s i y,fun i => (s i).contMDiff,?_,?_⟩
  · filter_upwards [he.eventually_nhds,hq] with y hy hyq i j
    have hi (k : ι) : (fun t => s k t) =ᶠ[𝓝 y] coordVector I q (b k) :=
      hy.mono fun _ h => h k
    rw [(hi i).mlieBracket_vectorField_eq (hi j)]
    exact coord_vector_commute _ _ hyq
  · filter_upwards [tp.eventually he,hh] with y hy hy' i
    exact (hy i).trans (hy'.2 _)

variable [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

variable (I) in
structure AdaptedFrame (x : M) (d : LocalData ι E) where
  P : E → M
  X : Option ι → (y : M) → TangentSpace I y
  basis : Module.Basis (Option ι) ℝ (TangentSpace I x)
  center : P d.x = x
  smooth : ∀ i, ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% (X i))
  value : ∀ i, X i x = basis i
  model : ∀ i, X i x = (show TangentSpace I x from d.e i)
  commute : ∀ᶠ y in 𝓝 x, ∀ i j, VectorField.mlieBracket I (X i) (X j) y = 0
  chartSmooth : ∀ᶠ y in 𝓝 d.x, ContMDiffAt 𝓘(ℝ,E) I ∞ P y
  tangent : ∀ᶠ y in 𝓝 d.x, ∀ i, X i (P y) = mfderiv 𝓘(ℝ,E) I P y (d.e i)
  metric : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = ⟪X i (P y),X j (P y)⟫_ℝ

theorem frame_of_represents [T2Space M] {x : M} {V : M → ℝ} {d : LocalData ι E}
    (hr : Represents I x V d) : ∃ A : AdaptedFrame I x d, d.V = V ∘ A.P := by
  obtain ⟨e,b,hs,he,hi,hfix,hd,hz,hb,hV,_,_,hg⟩ := hr
  let c := extChartAt I x
  let z := c x
  let P := c.symm ∘ e
  let q := e.symm ∘ c
  have h₀ : x ∈ c.source := mem_extChartAt_source x
  have h₁ : z ∈ c.target := mem_extChartAt_target x
  have h₂ : z ∈ e.target := by simpa only [hfix] using e.map_source hs
  have et : Tendsto e (𝓝 z) (𝓝 z) := by
    simpa only [show e z = z from hfix] using (he.continuous.continuousAt (x := z)).tendsto
  have ct : Tendsto c (𝓝 x) (𝓝 z) := continuousAt_extChartAt (I := I) x
  have hx : P z = x := by
    change c.symm (e z) = x
    rw [show e z = z from hfix]
    exact c.left_inv h₀
  have hq : q x = z := by
    change e.symm z = z
    exact (congrArg e.symm hfix.symm).trans (e.left_inv hs)
  have hf : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) I ∞ c.symm (e y) := by
    have ho : IsOpen c.target := isOpen_extChartAt_target x
    filter_upwards [et.eventually (ho.mem_nhds h₁)] with y hy
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt (ho.mem_nhds hy)
  have hp : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) I ∞ P y := by
    filter_upwards [hf] with y hy
    exact hy.comp y (he.contDiffAt.contMDiffAt)
  have hq' : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ,E) ∞ q y := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
      ct.eventually (e.open_target.mem_nhds h₂)] with y hy hcy
    exact (hi.contDiffAt (e.open_target.mem_nhds hcy)).contMDiffAt.comp y
      (contMDiffAt_extChartAt' hy)
  have hi₁ : q ∘ P =ᶠ[𝓝 z] id := by
    have ho : IsOpen c.target := isOpen_extChartAt_target x
    filter_upwards [e.open_source.mem_nhds hs,et.eventually (ho.mem_nhds h₁)] with y hy hcy
    change e.symm (c (c.symm (e y))) = y
    rw [c.right_inv hcy,e.left_inv hy]
  have hi₂ : P ∘ q =ᶠ[𝓝 x] id := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
      ct.eventually (e.open_target.mem_nhds h₂)] with y hy hcy
    change c.symm (e (e.symm (c y))) = y
    rw [e.right_inv hcy,c.left_inv (show y ∈ c.source by
      rw [show c.source = _ from extChartAt_source (I := I) x]; exact hy)]
  obtain ⟨X,hX,hcom,hval⟩ := smooth_commuting_fields (I := I) d.e hx hq hp hq' hi₁ hi₂
  have hn : ∀ᶠ y in 𝓝 z, ∀ i,
      X i (P y) = mfderiv 𝓘(ℝ,E) I c.symm (e y) (fderiv ℝ e y (b i)) := by
    filter_upwards [hval,hf] with y hy hyf i
    rw [hy,hb]
    unfold P
    rw [mfderiv_comp y (hyf.mdifferentiableAt (by simp))
      (he.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  have hX₀ (i) : X i x = (show TangentSpace I x from b i) := by
    have hh : (show E from X i (P z)) =
        mfderiv 𝓘(ℝ,E) I c.symm (e z) (fderiv ℝ e z (b i)) := hn.self_of_nhds i
    rw [hx,show e z = z from hfix,show fderiv ℝ e z = _ from hd] at hh
    exact hh.trans (chart_tangent_vector I x (b i))
  refine ⟨⟨P,X,b,by rw [hz]; exact hx,hX,hX₀,by rw [hb]; exact hX₀,hcom,
    by rw [hz]; exact hp,by rw [hz]; exact hval,?_⟩,hV⟩
  rw [hz]
  filter_upwards [hn,hg] with y hy hyg i j
  rw [hy,hy]
  exact hyg i j

end PLaplace.Normal
end

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open scoped Manifold InnerProductSpace ContDiff Classical

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open PLaplace.VolumeTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]


/-- Lower the connection index before taking a derivative. -/
def LocalData.lowered (d : LocalData ι E) (i j k : Option ι) (y : E) : ℝ :=
  (part (d.e i) (d.G j k) y + part (d.e j) (d.G i k) y - part (d.e k) (d.G i j) y) / 2

omit [FiniteDimensional ℝ E] in
theorem LocalData.part_lowered (d : LocalData ι E) (a i j k : Option ι) :
    part (d.e a) (d.lowered i j k) d.x = part (d.e a) (d.christoffel i j k) d.x := by
  have h (b u v : Option ι) :
      HasDerivAt (fun t : ℝ => part (d.e b) (d.G u v) (d.x + t • d.e a))
        (-d.chart.B a b u v) 0 := by
    have hd := part_curveAt (part_regularAt (n := 1) (d.hG u v) (d.e b)) (d.e a)
    rw [inverse_part d.hG d.hg d.inv d.hG0 d.hg0 (d.e a) (d.e b)
      (d.dG a) (d.dG b) u v] at hd
    exact hd
  have hc (b u v : Option ι) : ContDiffAt ℝ 1 (part (d.e b) (d.G u v)) d.x :=
    part_regularAt (n := 1) (d.hG u v) (d.e b)
  have hr : ContDiffAt ℝ 1 (d.lowered i j k) d.x :=
    (((hc i j k).add (hc j i k)).sub (hc k i j)).div_const 2
  rw [d.part_christoffel]
  have hl := (((h i j k).add (h j i k)).sub (h k i j)).div_const 2
  rw [sub_neg_eq_add] at hl
  rw [gammaD,sub_eq_add_neg]
  exact (part_curveAt hr (d.e a)).unique hl

variable (I) in
def conn (X Y : (y : M) → TangentSpace I y) (y : M) : TangentSpace I y :=
  covApply (leviCivitaConnection (bundleMetric I M)) X Y y

variable {X Y Z : (y : M) → TangentSpace I y} {x : M}

omit [I.Boundaryless] in
theorem conn_smooth (hX : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% (conn I X Y)) := by
  let g := bundleMetric I M
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative g
  have hy' : ContMDiff I (I.prod 𝓘(ℝ,E)) ((∞ : WithTop ℕ∞) + 1) (T% Y) := by simpa using hY
  intro y
  exact (covApply_contMDiffOn (cov := leviCivitaConnection g) hX hy').contMDiffAt univ_mem

omit [I.Boundaryless] in
theorem conn_symmetric (hX : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% Y))
    (hz : VectorField.mlieBracket I X Y x = 0) : conn I X Y x = conn I Y X x := by
  exact sub_eq_zero.mp ((torsion_free_apply (leviCivitaConnection_isTorsionFree (bundleMetric I M))
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))).trans hz)

omit [I.Boundaryless] in
theorem conn_inner (X : (y : M) → TangentSpace I y)
    (hY : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% Z)) :
    mvfderiv (I := I) (fun y => ⟪Y y,Z y⟫_ℝ) x (X x) =
      ⟪conn I X Y x,Z x⟫_ℝ + ⟪Y x,conn I X Z x⟫_ℝ := by
  have ht := (leviCivitaConnection_isMetricCompatible (bundleMetric I M)).apply
    ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp)) (X x)
  simp only [bundleMetric_inner] at ht
  rw [show (fun y => ⟪Y y,Z y⟫_ℝ) = (fun y => (bundleMetric I M).inner y (Y y) (Z y))
    from funext fun y => (bundleMetric_inner (I := I) y _ _).symm]
  exact ht

/-- A right inverse for the Gram matrix of a full family identifies
the cometric pairing without choosing an orthonormal basis. -/
theorem gram_pairing {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (X : ι → F) (g : ι → ι → ℝ)
    (hdim : Module.finrank ℝ F = Fintype.card ι)
    (hi : ∀ i j, (∑ k, ⟪X i,X k⟫_ℝ * g k j) = if i=j then 1 else 0)
    (u v : F) :
    (∑ i, ∑ j, g i j * ⟪v,X i⟫_ℝ * ⟪u,X j⟫_ℝ) = ⟪u,v⟫_ℝ := by
  let L : F →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (innerSL ℝ (X i)).toLinearMap
  have he (w : F) (i : ι) : L w i = ⟪X i,w⟫_ℝ := rfl
  let P (c : ι → ℝ) := ∑ i, (∑ j, g i j * c j) • X i
  have hl (c : ι → ℝ) : L (P c) = c := by
    ext i
    rw [he]
    unfold P
    simp only [inner_sum,real_inner_smul_right,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ k, ⟪X i,X k⟫_ℝ * g k j) * c j := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp [hi,ite_mul]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
      (by simpa using hdim)).mpr fun c => ⟨_,hl c⟩
  have hu := hinj (hl (L u))
  calc
    _ = ⟪P (L u),v⟫_ℝ := by
      simp only [P,sum_inner,real_inner_smul_left,Finset.sum_mul,he]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm v,real_inner_comm u]
      ring
    _ = _ := by rw [hu]

end PLaplace.Normal
end

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open scoped Manifold InnerProductSpace ContDiff Classical

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open PLaplace.VolumeTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]


namespace AdaptedFrame

variable {d : LocalData ι E} {x : M} (A : AdaptedFrame I x d)

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem repr_inner (v : TangentSpace I x) (i : Option ι) :
    A.basis.repr v i = ⟪v,A.X i x⟫_ℝ := by
  have ho (j : Option ι) : ⟪A.basis j,A.X i x⟫_ℝ = if j=i then 1 else 0 := by
    have h := A.metric.self_of_nhds j i
    rw [A.center,d.hG0] at h
    rw [← A.value]
    exact h.symm
  calc
    _ = ⟪∑ j, A.basis.repr v j • A.basis j,A.X i x⟫_ℝ := by
      rw [sum_inner]
      simp [real_inner_smul_left,ho]
    _ = _ := by rw [A.basis.sum_repr]

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem part_pull (i : Option ι) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∀ᶠ z in 𝓝 d.x, part (d.e i) (f ∘ A.P) z = mvfderiv I f (A.P z) (A.X i (A.P z)) := by
  filter_upwards [A.chartSmooth,A.tangent] with z hz ht
  have h := mvfderiv_comp_apply z ((hf (A.P z)).mdifferentiableAt (by simp))
    (hz.mdifferentiableAt (by simp)) (show TangentSpace 𝓘(ℝ,E) z from d.e i)
  rw [mvfderiv_eq_fderiv] at h
  rw [ht]
  exact h

omit [I.Boundaryless] in
/-- Christoffel symbols with the last index lowered, obtained from
metric compatibility and commutation throughout the chart. -/
theorem first_derivative (i j k : Option ι) :
    ∀ᶠ z in 𝓝 d.x, part (d.e i) (d.G j k) z =
      ⟪conn I (A.X i) (A.X j) (A.P z),A.X k (A.P z)⟫_ℝ +
      ⟪conn I (A.X i) (A.X k) (A.P z),A.X j (A.P z)⟫_ℝ := by
  let f : M → ℝ := fun y => ⟪A.X j y,A.X k y⟫_ℝ
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    ContMDiff.inner_bundle (IB := I) (IM := I) (F := E) (E := TangentSpace I)
      (b := fun y : M => y) (v := A.X j) (w := A.X k) (A.smooth j) (A.smooth k)
  have he : d.G j k =ᶠ[𝓝 d.x] f ∘ A.P := A.metric.mono fun _ h => h j k
  filter_upwards [A.part_pull i f hf,he.eventuallyEq_nhds] with z hz he'
  unfold part at hz ⊢
  rw [he'.fderiv_eq,hz]
  exact (conn_inner (x := A.P z) (A.X i) (A.smooth j) (A.smooth k)).trans
    (congrArg (_ + ·) (real_inner_comm _ _))

omit [I.Boundaryless] in
theorem conn_coeff (i j k : Option ι) :
    d.lowered i j k =ᶠ[𝓝 d.x] (fun y => ⟪conn I (A.X i) (A.X j) y,A.X k y⟫_ℝ) ∘ A.P := by
  have ht : Tendsto A.P (𝓝 d.x) (𝓝 x) := by
    simpa only [A.center] using A.chartSmooth.self_of_nhds.continuousAt.tendsto
  filter_upwards [A.first_derivative i j k,A.first_derivative j i k,
    A.first_derivative k i j,ht.eventually A.commute] with z h₁ h₂ h₃ hc
  have h (a b) := conn_symmetric (A.smooth a) (A.smooth b) (hc a b)
  simp only [LocalData.lowered,Function.comp_apply,h₁,h₂,h₃]
  rw [h j i,h k i,h k j]
  ring

omit [I.Boundaryless] in
theorem conn_zero (i j : Option ι) : conn I (A.X i) (A.X j) x = 0 := by
  apply A.basis.repr.injective
  ext k
  have h := (A.conn_coeff i j k).eq_of_nhds
  simp only [LocalData.lowered,d.dG,Function.comp_apply] at h
  rw [A.center] at h
  rw [map_zero,Finsupp.zero_apply,A.repr_inner]
  simpa only [add_zero,sub_zero,zero_div] using h.symm

omit [I.Boundaryless] in
theorem part_conn (a i j k : Option ι) :
    part (d.e a) (d.christoffel i j k) d.x =
      ⟪conn I (A.X a) (conn I (A.X i) (A.X j)) x,A.X k x⟫_ℝ := by
  let Y := conn I (A.X i) (A.X j)
  let f : M → ℝ := fun y => ⟪Y y,A.X k y⟫_ℝ
  have hY := conn_smooth (A.smooth i) (A.smooth j)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    ContMDiff.inner_bundle (IB := I) (IM := I) (F := E) (E := TangentSpace I)
      (b := fun y : M => y) (v := Y) (w := A.X k) hY (A.smooth k)
  have hp := (A.part_pull a f hf).self_of_nhds
  rw [A.center] at hp
  rw [← d.part_lowered]
  refine Eq.trans (congrArg (fun L : E →L[ℝ] ℝ => L (d.e a)) (A.conn_coeff i j k).fderiv_eq) ?_
  refine hp.trans ((conn_inner (x := x) (A.X a) hY (A.smooth k)).trans ?_)
  rw [A.conn_zero i j,inner_zero_left,add_zero]

/-- Contract the curvature of the Levi-Civita connection in the adapted
orthonormal basis. The order of the two covariant derivatives fixes the sign. -/
theorem coordinate_ricci (i j : Option ι) :
    d.coordinateRicci i j d.x = ricciTensor (bundleMetric I M) x (A.X i x) (A.X j x) := by
  let g := bundleMetric I M
  let L := leviCivitaConnection g
  let : CovariantDerivative.ContMDiffCovariantDerivative L ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative g
  rw [ricciTensor_apply,LinearMap.trace_eq_matrix_trace ℝ A.basis]
  unfold Matrix.trace LocalData.coordinateRicci
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,ricciEndo_apply,
    d.christoffel_zero,mul_zero,sub_zero,Finset.sum_const_zero,add_zero]
  rw [A.repr_inner,← A.value k,riemannOp_apply_smooth (cov := L)
    (A.smooth k) (A.smooth i) (A.smooth j),riemannSec_def,
    A.commute.self_of_nhds k i,map_zero,sub_zero,inner_sub_left,
    A.part_conn k i j k,A.part_conn i k j k]
  rfl

end AdaptedFrame


namespace AdaptedFrame
variable {x : M} {d : LocalData ι E} (A : AdaptedFrame I x d)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem gradient_pairing :
    ∀ᶠ y in 𝓝 d.x, ∀ u v : M → ℝ, MDifferentiableAt I 𝓘(ℝ) u (A.P y) →
      MDifferentiableAt I 𝓘(ℝ) v (A.P y) →
      (∑ i, ∑ j, d.g i j y * part (d.e i) (v ∘ A.P) y * part (d.e j) (u ∘ A.P) y) =
        ⟪mgradient I u (A.P y),mgradient I v (A.P y)⟫_ℝ := by
  filter_upwards [A.chartSmooth,A.tangent,A.metric,d.inv] with y hp ht hm hi u v hu hv
  have h (U : M → ℝ) (hU : MDifferentiableAt I 𝓘(ℝ) U (A.P y)) (i) :
      part (d.e i) (U ∘ A.P) y = ⟪mgradient I U (A.P y),A.X i (A.P y)⟫_ℝ := by
    have hh := TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (U ∘ A.P) y (d.e i)
    rw [mvfderiv_comp y hU (hp.mdifferentiableAt (by simp))] at hh
    rw [inner_mgradient,ht]
    exact hh.symm
  simp only [h u hu,h v hv]
  apply gram_pairing (fun i => A.X i (A.P y)) (fun i j => d.g i j y)
  · exact Module.finrank_eq_card_basis A.basis
  · intro i j
    simp only [← hm]
    have hh := hi i j
    by_cases h : i = j
    all_goals simpa only [h,↓reduceIte] using hh

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem compare_flux (p : ℝ) (ρ : E → ℝ) :
    ∀ᶠ y in 𝓝 d.x, ∀ u φ : M → ℝ, MDifferentiableAt I 𝓘(ℝ) u (A.P y) →
      MDifferentiableAt I 𝓘(ℝ) φ (A.P y) →
      (∑ i, d.weightedFlux p ρ (u ∘ A.P) i y * part (d.e i) (φ ∘ A.P) y) =
        ρ y * pairFlux I p u φ (A.P y) := by
  filter_upwards [A.gradient_pairing] with y hy u φ hu hφ
  have hq : d.Q (u ∘ A.P) y = ‖mgradient I u (A.P y)‖^2 :=
    (hy u u hu hu).trans (real_inner_self_eq_norm_sq _)
  have hw : d.Q (u ∘ A.P) y ^ (p/2-1) = ‖mgradient I u (A.P y)‖ ^ (p-2) := by
    rw [hq,← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp only [LocalData.weightedFlux,LocalData.raisedFlux,hw,pairFlux,← hy u φ hu hφ,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end AdaptedFrame

theorem ricci_gradient {d : LocalData ι E} {x : M} {V : M → ℝ}
    (hr : Represents I x V d) :
    ‖mgradient I V x‖^2*d.coordinateRicci none none d.x =
      ricciTensor (bundleMetric I M) x (mgradient I V x) (mgradient I V x) := by
  obtain ⟨A,_⟩ := frame_of_represents hr
  obtain ⟨_,b,_,_,_,_,_,_,hb,_,hc,hgrad,_⟩ := hr
  have he : mgradient I V x = d.c • A.X none x := by
    rw [A.model,hb]
    exact hgrad
  rw [← hc,A.coordinate_ricci,he,map_smul,map_smul]
  let t := ricciTensor (bundleMetric I M) x (A.X none x) (A.X none x)
  change d.c ^ 2 * t = d.c * (d.c * t)
  rw [sq,mul_assoc]


theorem ricci_lower_of_represents {x : M} {V : M → ℝ} {d : LocalData ι E} {κ : ℝ}
    (hr : Represents I x V d)
    (hl : ∀ v, κ * (bundleMetric I M).inner x v v ≤ ricciTensor (bundleMetric I M) x v v) :
    κ ≤ ric00 d.chart.B := by
  obtain ⟨A,_⟩ := frame_of_represents hr
  have ho := A.metric.self_of_nhds none none
  rw [A.center,d.hG0] at ho
  simp only [↓reduceIte] at ho
  have hh := hl (A.X none x)
  rw [bundleMetric_inner,← ho,mul_one,← A.coordinate_ricci,d.coordinateRicci_eq_ric00] at hh
  exact hh

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem regular_gradient_patch {x : M} {V : M → ℝ} {d : LocalData ι E}
    (hr : Represents I x V d) (hv : ContMDiffAt I 𝓘(ℝ) 3 V x) :
    ∃ A : AdaptedFrame I x d, d.V = V ∘ A.P ∧
      (∀ᶠ y in 𝓝 d.x, d.W y = ‖mgradient I V (A.P y)‖^2) ∧
      (IsLocalMax (fun z => ‖mgradient I V z‖^2) x → IsLocalMax d.W d.x) := by
  obtain ⟨A,hv'⟩ := frame_of_represents hr
  have ht : Tendsto A.P (𝓝 d.x) (𝓝 x) := by
    simpa only [A.center] using A.chartSmooth.self_of_nhds.continuousAt.tendsto
  have hv₁ : ContMDiffAt I 𝓘(ℝ) 1 V x := hv.of_le (by norm_num)
  have hs := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hv₁
  have h : ∀ᶠ y in 𝓝 d.x, d.W y = ‖mgradient I V (A.P y)‖^2 := by
    filter_upwards [A.gradient_pairing,ht.eventually hs] with y hy hyy
    have hy' := hyy.mdifferentiableAt one_ne_zero
    unfold LocalData.W
    rw [hv']
    exact (hy V V hy' hy').trans (real_inner_self_eq_norm_sq _)
  refine ⟨A,hv',h,fun hm => ?_⟩
  have he := h.self_of_nhds
  rw [A.center] at he
  filter_upwards [h,ht.eventually hm] with y hy hy'
  rw [hy,he]
  exact hy'


open MeasureTheory Measure Existence LocalData in
/-- At a unit local maximum, Ricci saturation and all transverse
Hessian equalities follow together from the weak equation in the
chart, the radial equation and the original tensor bound. -/
theorem contact_ricci [Nonempty ι] [DecidableEq ι] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x : M} {V : M → ℝ} {d : LocalData ι E}
    {p K : ℝ} {U f : ℝ → ℝ} {O : Set E}
    (hr : Represents I x V d) (hv : ContMDiffAt I 𝓘(ℝ) 3 V x)
    (hp : 1 < p) (hk : 0 ≤ K) (ht : 0 < d.V d.x)
    (hu : ContDiffAt ℝ 3 U (d.V d.x)) (ha : deriv U (d.V d.x) < 0)
    (hf : ContDiffAt ℝ 1 f (U (d.V d.x)))
    (ho : O ∈ 𝓝 d.x) (he : d.WeakOn μ p (U ∘ d.V) f O)
    (hode : ∀ᶠ t in 𝓝 (d.V d.x), HasDerivAt
        (fun s => weight K s ^ Fintype.card ι * |deriv U s| ^ (p-1))
        (weight K t ^ Fintype.card ι * f (U t)) t)
    (hl : ∀ v, -(Fintype.card ι:ℝ)*K^2 * (bundleMetric I M).inner x v v ≤
      ricciTensor (bundleMetric I M) x v v)
    (hmax : IsLocalMax (fun y => ‖mgradient I V y‖^2) x) (hval : ‖mgradient I V x‖ = 1) :
    ricciTensor (bundleMetric I M) x (mgradient I V x) (mgradient I V x) =
      -(Fintype.card ι:ℝ)*K^2 ∧
    ∀ i j : ι, d.chart.H (some i) (some j) =
      if i = j then rate p U f (d.V d.x) / Fintype.card ι else 0 := by
  obtain ⟨A,_,hw,hm⟩ := regular_gradient_patch hr hv
  have hc : d.W d.x = 1 := by
    have h := hw.self_of_nhds
    rw [A.center,hval,one_pow] at h
    exact h
  have hc' : d.c ^ 2 = 1 := d.W_value.symm.trans hc
  have hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y := by
    filter_upwards [A.metric] with y hy i j
    rw [hy,hy,real_inner_comm]
  obtain ⟨hle,hs⟩ := (d.weak_lemma_3_1 hu ha hf ho hsy he hp).2 (hm hmax) hc K
  have hk' := radial_rate (m := Fintype.card ι) Fintype.card_pos hk ht hu ha hode
  rw [hk',sub_self,add_zero,hc',one_mul] at hs
  have hr' := ricci_lower_of_represents hr hl
  let B := Bochner.shift (fun i j : ι => d.chart.H (some i) (some j))
    (rate p U f (d.V d.x) / Fintype.card ι)
  have hb := Bochner.energy_nonneg B
  have hz : Bochner.energy B = 0 := by linarith only [hs,hle,hr',hb]
  refine ⟨?_,?_⟩
  · rw [← ricci_gradient hr,hval,one_pow,one_mul,d.coordinateRicci_eq_ric00]
    linarith only [hs,hle,hr',hb]
  · simpa only [B,Bochner.shift,sub_eq_zero] using (Bochner.energy_eq_zero B).mp hz

/-- Intrinsic Bochner identities at a regular point of a C³ scalar.
The chart, curvature identification and regular frame are all conclusions. -/
theorem lemma_2_1_intrinsic (x : M) (V : M → ℝ) (hn : 2 ≤ Module.finrank ℝ E)
    (hv : ContMDiffAt I 𝓘(ℝ) 3 V x) (hreg : mgradient I V x ≠ 0)
    (p : ℝ) (hp : 1 < p) :
    ∃ d : LocalData (Fin (Module.finrank ℝ E - 1)) E, Represents I x V d ∧
      d.W d.x = ‖mgradient I V x‖^2 ∧
      ‖mgradient I V x‖^2*d.coordinateRicci none none d.x =
        ricciTensor (bundleMetric I M) x (mgradient I V x) (mgradient I V x) ∧
      d.BochnerAt p ‖mgradient I V x‖ := by
  obtain ⟨d,hr,hw,hb⟩ := lemma_2_1_manifold x V hn hv hreg p hp
  exact ⟨d,hr,hw,ricci_gradient hr,hb⟩

end PLaplace.Normal
end
