module

public import ChartMetric
public import ChartScalar
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic

/-! # The inverse Riemannian metric in ordinary coordinates -/

@[expose] public section
noncomputable section
namespace PLaplace.Regular
open Set Filter Topology Metric Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem pullback_inverse (L : E →L[ℝ] F) (hL : L.IsInvertible)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ v w, B v w = ⟪L v,L w⟫_ℝ) :
    B.IsInvertible := by
  obtain ⟨D,rfl⟩ := hL
  let e : F ≃L[ℝ] (F →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ F).toContinuousLinearEquiv
  let T := D.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨D.trans (e.trans T),?_⟩
  ext v w
  exact (hb _ _).symm

theorem cometric_inner (L : E →L[ℝ] F) (hL : L.IsInvertible)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ v w, B v w = ⟪L v,L w⟫_ℝ)
    (ξ : E →L[ℝ] ℝ) (v : E) : ξ v = ⟪L (B.inverse ξ),L v⟫_ℝ := by
  have h := pullback_inverse L hL hb
  exact (DFunLike.congr_fun (h.inverse_apply_eq.mp (rfl : B.inverse ξ = B.inverse ξ)) v).trans
    (hb _ _)

theorem cometric_data (L : E →L[ℝ] F) (hL : L.IsInvertible)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ v w, B v w = ⟪L v,L w⟫_ℝ) :
    (∀ ξ ζ : E →L[ℝ] ℝ, ξ (B.inverse ζ) = ζ (B.inverse ξ)) ∧
    (∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 → 0 < ξ (B.inverse ξ)) ∧
    ∀ ξ ζ : E →L[ℝ] ℝ, (ζ (B.inverse ξ))^2 ≤ ξ (B.inverse ξ) * ζ (B.inverse ζ) := by
  have hi := cometric_inner L hL hb
  refine ⟨?_,?_,?_⟩
  · intro ξ ζ
    rw [hi ξ,hi ζ,real_inner_comm]
  · intro ξ hξ
    rw [hi ξ,real_inner_self_pos]
    intro he
    apply hξ
    ext v
    rw [hi ξ,he,inner_zero_left]
    rfl
  intro ξ ζ
  rw [hi ζ,hi ξ,hi ζ,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,mul_comm,← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
def cometric (x : M) (y : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  let D : E →L[ℝ] TangentSpace I ((extChartAt I x).symm y) := mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm y
  ((innerSL ℝ).bilinearComp D D).inverse

variable (I) in
def mass (x : M) (y : E) := TauCeti.chartVolumeDensity (I := I) x ((extChartAt I x).symm y)

variable (I) in
theorem cometric_chart (x : M) :
    let c := extChartAt I x x
    ContDiffAt ℝ 1 (cometric I x) c ∧
    (∀ ξ ζ : E →L[ℝ] ℝ, ξ (cometric I x c ζ) = ζ (cometric I x c ξ)) ∧
    (∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 → 0 < ξ (cometric I x c ξ)) ∧
    ∀ ξ ζ : E →L[ℝ] ℝ, (ζ (cometric I x c ξ))^2 ≤
      ξ (cometric I x c ξ) * ζ (cometric I x c ζ) := by
  obtain ⟨B,hB,he⟩ := Normal.chart_metric (I := I) x
  have hi := Normal.chart_tangent_invertible I x
  have h := pullback_inverse (E := E) _ hi he.self_of_nhds
  have heq : cometric I x =ᶠ[𝓝 (extChartAt I x x)] fun y => (B y).inverse := by
    filter_upwards [he] with y hy
    have hh : B y = (innerSL ℝ).bilinearComp
        (mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm y)
        (mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm y) := by
      ext v w
      exact hy v w
    rw [hh]
    rfl
  refine ⟨?_,?_⟩
  · exact (h.contDiffAt_map_inverse.comp _ (hB.of_le (by norm_num :
      (1 : WithTop ℕ∞) ≤ 2))).congr_of_eventuallyEq heq
  rw [heq.self_of_nhds]
  exact cometric_data (E := E) _ hi he.self_of_nhds

variable (I) in
theorem mass_chart (x : M) :
    let c := extChartAt I x x
    ContDiffAt ℝ 1 (mass I x) c ∧ 0 < mass I x c := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt _ _ _
  have : IsManifold I (∞ + 1) M := by simp; infer_instance
  have hc := (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := ∞) x).contMDiffAt
    ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx)
  refine ⟨(hc.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt_comp_extChartAt_symm,?_⟩
  unfold mass
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  exact TauCeti.chartVolumeDensity_pos x hx


end PLaplace.Regular
end
