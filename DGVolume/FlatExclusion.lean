module

public import TranslatedScale
public import LocalDropSelection
public import ExpandingGap

/-! # Rescaled comparison and the exclusion of a flat limit -/

@[expose] public section
noncomputable section
namespace PLaplace.Selection
open Set Filter Topology Metric PLaplace.VolumeTransfer PLaplace.Existence
open PLaplace.Continuation PLaplace.Phase.Slide
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

/-- Realization of the Sobolev and integration-by-parts data on individual
balls in the rescaled metric. This is required for every solution on a
single ball. There is no sequence, upper gradient bound or rate hypothesis. -/
def BallForms (m : ℕ) (p : ℝ) : Prop :=
  ∀ T > 0, ∃ l > 0, ∃ u > 0, ∃ χ > 1, ∃ H > 0, ∃ r > 0,
  ∀ {X : Type*} [MetricSpace X] {K μ : ℝ} {N : ℕ} {o : X}
    {V : X → ℝ × ℝ} {d : Problem m p} {t : ℝ},
    0 < μ → 0 ≤ K → K/μ ≤ T → 0 < d.k → ContDiffOn ℝ 1 d.f (Ioi 0) →
    0 < t → hits (changeHeight d t) (firstZero d t) →
    Nonempty (ScaledSolution V o m p K μ ((N+10:ℕ):ℝ) d.f) →
    (∀ y, μ * dist y o ≤ ((N+10:ℕ):ℝ) → (V y).1 ∈ Ioo 0 t) →
    ∀ x : {z | μ * dist z o ≤ ((N+10:ℕ):ℝ)}, μ * dist x.val o ≤ (N:ℝ) →
      Nonempty (ModelBall (fun y : {z | μ * dist z o ≤ ((N+10:ℕ):ℝ)} => V y.val)
        x d t (K/μ) χ H l u r)

universe v
variable {m : ℕ} {p C c : ℝ} {d : Problem m p} {D : ℕ → Problem m p}
    {X : ℕ → Type v} [∀ i, MetricSpace (X i)]
    {V : (j : ℕ) → X j → ℝ × ℝ} {κ μ : ℕ → ℝ} {o : ∀ j, X j}

set_option maxHeartbeats 1300000 in
theorem exclude_flat (h : Bounds (scaledBalls o μ) V d.b p C)
    (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hf : ∀ n, ContDiffOn ℝ 1 (D n).f (Ioi 0)) (hslope : slopes D)
    (hk : 0 < d.k) (he : ∀ n, (D n).k = d.k)
    (hμ : ∀ j, 0 < μ j) (hκ : ∀ n, 0 ≤ κ n)
    (htop : Tendsto (fun j => κ j/μ j) atTop (𝓝 0))
    (hbc : d.b < c) (hi : Icc d.b c ⊆ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 d.b, C * d.b ^ (1/p) < atLevel d c s)
    (hz : Tendsto (fun j => (V j (o j)).1) atTop (𝓝 d.b))
    (hball : ∀ r > 0, ∃ N, ∀ᶠ j in atTop,
      ball (o j) (2*r/μ j) ⊆ scaledBalls o μ j N ∧
        Nonempty (ScaledSolution (V j) (o j) m p (κ j) (μ j) r (D j).f))
    (hforms : BallForms.{v} m p) : False := by
  have hsub (j n : ℕ) : scaledBalls o μ j n ⊆ scaledBalls o μ j (n+10) :=
    by
      intro x hx
      change μ j * dist x (o j) ≤ (n : ℝ) at hx
      change μ j * dist x (o j) ≤ ((n+10 : ℕ) : ℝ)
      exact hx.trans (Nat.cast_le.mpr (Nat.le_add_right n 10))
  let k (j : ℕ) := κ j/μ j
  have hj (b : ℝ) (hb : b ∈ Ioc d.b c) : ExpandingCharts (scaledBalls o μ) V D k b c := by
    intro t ht
    have htc := hi (show t ∈ Icc d.b c from ⟨hb.1.le.trans ht.1,ht.2⟩)
    have htp : 0 < t := htc.1
    obtain ⟨l,hl',u,hu,χ,hχ,H,hH,r,hr,hlocal⟩ := hforms 1 one_pos
    refine ⟨l,hl',u,hu,χ,hχ,H,hH,r,hr,?_⟩
    intro N
    have hconv : Problem.Converges (fun j => changeHeight (D j) t) (changeHeight d t) := by
      refine ⟨hd.k,?_,hd.f⟩
      rw [value_at htp]
      exact (tendsto_const_nhds (x := t)).congr'
        (Eventually.of_forall fun j => (value_at (d := D j) htp).symm)
    obtain ⟨h₁,h₂,h₃⟩ := hits_of_crossing d htc
    obtain ⟨ρ,_,hρ⟩ := hconv.crossing hl h₁ h₂ h₃
    obtain ⟨_,hb'⟩ := hball ((N+10:ℕ):ℝ) (by positivity)
    obtain ⟨e,h₀,he'⟩ := exists_between (hb.1.trans_le ht.1)
    have hv := h.local_bound (N+10) (e-d.b) (sub_pos.mpr h₀)
    rw [show d.b+(e-d.b) = e by ring] at hv
    filter_upwards [hρ,hb',hv,htop.eventually (gt_mem_nhds one_pos)] with j hρ' hsol hv' hk'
    have hh : hits (changeHeight (D j) t) (ρ j) := hρ'
    have ht' : hits (changeHeight (D j) t) (firstZero (D j) t) := by
      rw [show firstZero (D j) t = ρ j from hh.eq]
      exact hh
    have hvB : ∀ y, μ j * dist y (o j) ≤ ((N+10:ℕ):ℝ) → (V j y).1 ∈ Ioo 0 t := by
      intro y hy
      have hy' := (hv' y hy).1
      exact ⟨hy'.1,hy'.2.trans_lt he'⟩
    intro x hx
    exact @hlocal (X j) inferInstance (κ j) (μ j) N (o j) (V j) (D j) t
      (hμ j) (hκ j) hk'.le (hk.trans_eq (he j).symm) (hf j) htp ht' hsol.2 hvB x hx
  have hzero : ∃ R, hits d R := by
    rcases d.alternative with hp | ⟨R,h₁,h₂,h₃,_⟩
    · exact ((hi (left_mem_Icc.mpr hbc.le)).2 ⟨d.U,d.Y,d.branch.entire hp.1,d.initial⟩).elim
    exact ⟨R,h₁,h₂,h₃⟩
  obtain ⟨R,hR⟩ := hzero
  let r := R/2
  have hr : r ∈ Ioo 0 R := ⟨half_pos hR.1,half_lt_self hR.1⟩
  obtain ⟨N,hN⟩ := hball r hr.1
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hN
  have ho (j : ℕ) (_ : J ≤ j) : o j ∈ scaledBalls o μ j N := by
    simp [scaledBalls]
  obtain ⟨j,hj₀,t,_,hh,hvs,ht,hgap⟩ := diagonal_gap h hsub hd hl hf hslope le_rfl hk he
    (fun i => div_nonneg (hκ i) (hμ i).le) htop hbc (fun _ hy => hi (Ioc_subset_Icc_self hy))
    hs hj hz hR hr N J ho
  obtain ⟨hsmall,⟨A⟩⟩ := hJ j hj₀
  let _ := A.normed
  let _ := A.inner
  let _ := A.finite
  let _ := A.top
  let _ := A.bnd
  let _ := A.chart
  let _ := A.manifold
  let _ := A.bundle
  let _ := A.smooth
  let _ := A.riemannian
  let _ := A.complete
  let _ := A.connected
  have hm := d.data.dim
  have hn : 2 ≤ Module.finrank ℝ A.E := by have := A.dim; omega
  rw [A.value] at ht hgap
  apply hgap.not_ge
  refine local_scaled (I := A.I) (M := X j) (o := o j) (u := A.U) (d := changeHeight (D j) t)
    hn A.dim (hκ j) hr.1 (hμ j) A.ric A.smoothU A.weak hh ?_ ht
  intro x hx
  have hpt := hvs x (hsmall hx)
  rw [A.value] at hpt
  exact hpt

end PLaplace.Selection
end
