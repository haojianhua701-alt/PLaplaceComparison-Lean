module

public import ContinuationBand
public import StrictBarrier

@[expose] public section

noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Phase PLaplace.Existence PLaplace.Phase.Slide

variable {m : ℕ} {p b s a R : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

/-- The first zero escapes to infinity when the limiting branch is entire. -/
theorem escape (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (h : ∀ t ≥ 0, 0 < d.U t) {ρ : ℕ → ℝ} (hz : ∀ i, hits (D i) (ρ i)) :
    Tendsto ρ atTop atTop := by
  apply tendsto_atTop.mpr
  intro T
  let L := max T 1
  have hr : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨z,hs,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.mpr hr.le⟩
    (d.cont.mono (show Icc 0 L ⊆ Ici 0 from Icc_subset_Ici_self))
  have hu := hd.heights hl hr (fun _ ht => h _ ht.1)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (h z hs.1)] with n hn
  by_contra! he
  have ht : ρ n ∈ Icc 0 L := ⟨(hz n).1.le,he.le.trans (le_max_left _ _)⟩
  have hle : d.U z ≤ d.U (ρ n) := hm ht
  have hdist := hn _ ht
  rw [(hz n).2.1,Real.dist_eq,abs_lt] at hdist
  linarith only [hdist.1,hdist.2,hle]

/-- The fixed height s may equal the limiting central height. The limit
of the speeds then vanishes, without differentiating the final inverse. -/
theorem to_entire (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (h : ∀ t ≥ 0, 0 < d.U t) {ρ : ℕ → ℝ} (hz : ∀ i, hits (D i) (ρ i))
    (hs : s ∈ Ioc 0 d.b) (hi : ∀ i, s ∈ Ioo 0 (D i).b) :
    Tendsto (fun i => invFunOn (D i).U (Icc 0 (ρ i)) s) atTop (𝓝 (radius d.U s)) ∧
    Tendsto (fun i => (D i).speedAt (ρ i) s) atTop (𝓝 (d.Y (radius d.U s))) := by
  obtain ⟨_,hdec,hm⟩ := d.alternative.resolve_right (by
    rintro ⟨r,hr,he,_⟩
    exact (h _ hr.le).ne' he)
  rw [← d.initial] at hs
  obtain ⟨hr,he⟩ := radius_right hs d.cont hdec
  have hesc := escape hd hl h hz
  let x := fun i => invFunOn (D i).U (Icc 0 (ρ i)) s
  have hx (i : ℕ) : x i ∈ Icc 0 (ρ i) := Ioo_subset_Icc_self (inverse_regular (hz i) (hi i)).1
  have heq (i : ℕ) : (D i).U (x i) = s := (inverse_regular (hz i) (hi i)).2.1
  have hm' (i : ℕ) : AntitoneOn (D i).U (Icc 0 (ρ i)) :=
    (strict_decrease (D i).branch (D i).data.hc (D i).data.hs (hz i).2.2).antitoneOn
  have ht (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun i => (D i).U t) atTop (𝓝 (d.U t)) :=
    (hd.heights hl (show 0 < t+1 by linarith) (fun _ ht => h _ ht.1)).tendsto_at
      (show t ∈ Icc 0 (t+1) from ⟨ht,(lt_add_one _).le⟩)
  have hi' : Tendsto x atTop (𝓝 (radius d.U s)) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy
      by_cases hn : y < 0
      · exact Eventually.of_forall fun i => hn.trans_le (hx i).1
      have hy0 := le_of_not_gt hn
      have hlt := he.symm.trans_lt (hm hy0 hr hy)
      filter_upwards [hesc.eventually (eventually_ge_atTop y),
        (ht y hy0).eventually (lt_mem_nhds hlt)] with i hi₁ hi₂
      by_contra! hle
      exact hi₂.not_ge ((hm' i (hx i) ⟨hy0,hi₁⟩ hle).trans_eq (heq i))
    intro y hy
    have hy0 := hr.trans hy.le
    have hlt := (hm hr hy0 hy).trans_eq he
    filter_upwards [hesc.eventually (eventually_ge_atTop y),
      (ht y hy0).eventually (gt_mem_nhds hlt)] with i hi₁ hi₂
    by_contra! hle
    exact hi₂.not_ge ((heq i).symm.trans_le (hm' i ⟨hy0,hi₁⟩ (hx i) hle))
  exact ⟨hi',hd.moving hl (show 0 < radius d.U s+1 by linarith) (fun _ hw => h _ hw.1)
    ⟨hr,(lt_add_one _).le⟩ (Eventually.of_forall fun i => (hx i).1) hi'⟩

open Bundle Manifold TauCeti.Manifold Metric PLaplace.WeakRay
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {u : M → ℝ} {K : ℝ}


include I in
/-- Integrate the inverse comparison against a translated radial minorant. -/
theorem translated_drop (h : hits d b) (hK : 0 < K)
    (hball : Segment.BallComparison m p K d.f u) (hu : Continuous u)
    (hrange : ∀ x, u x ∈ Ioo 0 d.b)
    (hv : ∀ x y, |invFunOn d.U (Icc 0 b) (u x) - invFunOn d.U (Icc 0 b) (u y)| ≤ dist x y)
    (o : M) {r : ℝ} (hr : 0 < r) (hs : (sphere o r).Nonempty)
    (ht : invFunOn d.U (Icc 0 b) (u o) + r < b) :
    let τ := invFunOn d.U (Icc 0 b) (u o)
    barrier m p K (fun y => d.f (d.U (τ+y))) r ≤ u o - d.U (τ+r) := by
  let : ProperSpace M := properSpace_of_completeSpace I
  let τ := invFunOn d.U (Icc 0 b) (u o)
  have h0 : 0 ≤ τ := (inverse_regular h (hrange o)).1.1.le
  have hinc (y : ℝ) (hy : y ∈ Icc 0 r) : τ+y ∈ Ico 0 b :=
    ⟨add_nonneg h0 hy.1,(add_le_add le_rfl hy.2).trans_lt ht⟩
  have hlow (x : M) (hx : x ∈ closedBall o r) : d.U (τ + dist x o) ≤ u x := by
    obtain ⟨hi,he,_⟩ := inverse_regular h (hrange x)
    have hh := (le_abs_self _).trans (hv x o)
    have hle := (sub_le_iff_le_add'.mp hh)
    exact ((strict_decrease d.branch d.data.hc d.data.hs h.2.2).antitoneOn
      (Ioo_subset_Icc_self hi)
      (Ico_subset_Icc_self (hinc _ ⟨dist_nonneg,mem_closedBall.mp hx⟩)) hle).trans_eq he
  obtain ⟨q,hq,hm⟩ := (isCompact_sphere o r).exists_isMinOn hs hu.continuousOn
  have hq' := hlow q (sphere_subset_closedBall hq)
  rw [mem_sphere.mp hq] at hq'
  rw [Segment.sphere_frontier (I := I) o hr] at hq hm
  have hc : ContinuousOn (fun y => d.f (d.U (τ+y))) (Icc 0 r) :=
    d.data.hf.comp (d.cont.comp (continuousOn_const.add continuousOn_id)
      (fun _ hy => (hinc _ hy).1)) (fun _ hy => (h.2.2 _ (hinc _ hy)).le)
  dsimp only
  rw [barrier_eq_ballIntegral _ _ hK]
  apply le_trans (hball o r hr q hq hm _ hc (fun y hy => (d.data.hfpos _ (h.2.2 _ (hinc y hy))).le) ?_)
  · exact sub_le_sub_left hq' _
  intro y hy
  exact d.data.hfm (h.2.2 _ (hinc _ ⟨dist_nonneg,mem_closedBall.mp hy⟩)).le
    (hrange y).1.le (hlow y hy)

end PLaplace.Continuation
end
