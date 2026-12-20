module

public import FlatExclusion

/-! # Passing from individual balls to an entire solution -/
@[expose] public section
noncomputable section
namespace PLaplace.Selection
open Set Filter Topology Metric PLaplace.Existence PLaplace.Continuation PLaplace.Phase.Slide
open PLaplace.VolumeTransfer PLaplace.Intrinsic
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open Bundle Manifold MeasureTheory TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

universe v

variable {m : ℕ} {p χ C l b a : ℝ}
  {X : Type v} [MetricSpace X] {u G : X → ℝ} {f g : ℝ → ℝ}

local instance cBorel : MeasurableSpace X := borel X
local instance cIsBorel : BorelSpace X := ⟨rfl⟩

theorem ManifoldData.unchanged {K : ℝ} (h : ManifoldData m p χ C l b K u G f univ)
    (hp : 1 < p) (he : ∀ x, g (u x) = f (u x)) (x : X) (r : ℝ) :
    Nonempty (ScaledSolution (fun y => (u y,G y)) x m p K 1 r g) := by
  obtain ⟨ho,_,_,E,H,e₁,e₂,e₃,h₁,I,hI,hX,hi,hg,hg',hm,hc,hd,hdim,hRic,hu,hw,rfl⟩ := h
  have hw' : WeakOn I (dV I X) (ball x (2*r/1)) p u g := by
    intro φ hφ
    have hh := (extend_dV hw ho hp hu).mono (subset_univ (ball x (2*r/1))) φ hφ
    simpa only [he] using hh
  refine ⟨{
    E := E
    H := H
    I := I
    dim := by omega
    U := u
    value := fun y => by simp
    ric := fun z _ => hRic z (mem_univ _)
    smoothU := hu.mono (subset_univ _)
    weak := ?_
    scaled := ?_ }⟩
  · simpa only [Real.one_rpow,one_mul] using hw'
  intro φ hφ
  simpa only [inv_one,one_smul,IntegrableOn] using hw' φ hφ

theorem ManifoldData.whole_balls (h : ManifoldData m p χ C l b a u G f univ)
    (ha : 0 < a) (hp : 1 < p) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hbd : BddAbove (range u)) (hforms : BallForms.{v} m p)
    {q : Problem m p} (hq : q.f = f) (hk : a < q.k) {t : ℝ}
    (ht : sSup (range u) < t) (htc : t ∈ crossingHeights q) :
    ∃ L > 0, ∃ D > 0, ∃ ξ > 1, ∃ H > 0, ∃ r > 0,
      ∀ x, Nonempty (ModelBall (fun y => (u y,G y)) x q t a ξ H L D r) := by
  obtain ⟨L,hL,D,hD,ξ,hξ,H,hH,r,hr,hlocal⟩ := hforms a ha
  refine ⟨L,hL,D,hD,ξ,hξ,H,hH,r,hr,?_⟩
  intro x
  have he : ∀ y, q.f (u y) = f (u y) := fun _ => by rw [hq]
  have hreal := h.unchanged hp he x ((0+10:ℕ):ℝ)
  have hv (y : X) : u y ∈ Ioo 0 t :=
    ⟨h.2.1 y (mem_univ _),(le_csSup hbd (mem_range_self y)).trans_lt ht⟩
  obtain ⟨B⟩ := @hlocal X inferInstance a 1 0 x (fun y => (u y,G y)) q t
    one_pos ha.le (by rw [div_one]) (ha.trans hk)
    (by rw [hq]; exact hf) htc.1 (hits_of_crossing q htc) hreal (fun y _ => hv y)
    ⟨x,by simp⟩ (by simp)
  rw [div_one] at B
  let _ := B.metric
  let _ := B.meas
  let _ := B.borel
  let _ := B.prob
  let _ := B.addE
  let _ := B.innerE
  let _ := B.addF
  let _ := B.innerF
  let _ := B.completeF
  refine ⟨{
    Y := B.Y
    μ := B.μ
    E := B.E
    F := B.F
    A := B.A
    S := B.S
    o := B.o
    φ := fun y => (B.φ y).val
    center := congrArg Subtype.val B.center
    ball := B.ball
    L := B.L
    D := B.D
    g := B.g
    calculus := B.calculus
    charts := B.charts }⟩

end PLaplace.Selection
end
