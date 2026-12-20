module

public import ContactSystem
public import ContactMinimum

/-!
# From the local equations to the Hessian identity on the contact component

A fixed coordinate domain is used in the strong minimum principle.
The adapted frame may vary from point to point. The transition data record
a principal frame and a bounded change of first derivatives. The sign
and the constants of the differential inequality are derived below.
-/

@[expose] public section
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory Measure Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open PLaplace.VolumeTransfer PLaplace.Normal PLaplace.Flux PLaplace.Existence
open PLaplace.Normal.LocalData PLaplace.Contact
open scoped ContDiff Manifold InnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {v : M → ℝ} {K p : ℝ} {x : M} {U Y f : ℝ → ℝ}
  {ι : Type*} [Fintype ι] {d : LocalData ι E}

variable (I) in
def lengthSq (v : M → ℝ) (x : M) := ‖mgradient I v x‖^2

/-- Transition from the varying adapted chart to the fixed chart.
The first line is the ellipticity condition. The last line is the
nondivergence expansion of the linearized operator in that chart. -/
def Transition (d : LocalData ι E) (F : E → ℝ) (X : E → Option ι → E)
    (p κ Λ : ℝ) (z : E) : Prop :=
  (∀ ξ : E, κ*‖ξ‖^2 ≤ ∑ i, ⟪ξ,X z i⟫_ℝ^2) ∧
  (∑ i, ‖X z i‖^2) ≤ Λ ∧
  (∀ i, ContDiffAt ℝ 2 (along F z (X z i)) 0) ∧
  (let D := fun i => deriv (along F z (X z i)) 0
   ∃ (b : Option ι → ℝ) (P : Option ι → Option ι → ℝ),
    (∀ i, |b i| ≤ Λ) ∧ (∀ j i, |P j i| ≤ Λ) ∧
    (∀ j, part (d.e j) d.W d.x = ∑ i, P j i * D i) ∧
    (∑ i, deriv (deriv (along F z (X z i))) 0) =
      -(1/2:ℝ)*(d.W d.x)^(1-p/2)*d.Lp p 1 + ∑ i, b i * D i)

private theorem sum_bound {A : Type*} [Fintype A] (b D : A → ℝ) {L : ℝ}
    (hb : ∀ i, |b i| ≤ L) : |∑ i, b i * D i| ≤ L * ∑ i, |D i| := by
  rw [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem Transition.estimate {F : E → ℝ} {X : E → Option ι → E}
    {κ Λ B : ℝ} {z : E} (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hF : 0 ≤ F z) (hW : d.W d.x = 1 - F z)
    (h : Transition d F X p κ Λ z)
    (hL : - B * (|d.W d.x - 1| + Real.sqrt (∑ i, (part (d.e i) d.W d.x)^2))
      ≤ (1/2:ℝ)*(d.W d.x)^(1-p/2)*d.Lp p 1) :
    UpperInequality F X κ Λ (B + B*(Real.sqrt (Fintype.card (Option ι)) * Λ) + Λ) z := by
  obtain ⟨hl,hu,hc,b,P,hb,hP,hpart,hd⟩ := h
  refine ⟨hl,hu,hc,?_⟩
  let D := fun i => deriv (along F z (X z i)) 0
  let L := ∑ i, |D i|
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnorm : Real.sqrt (∑ i, (part (d.e i) d.W d.x)^2) ≤
      Real.sqrt (Fintype.card (Option ι)) * (Λ*L) := by
    rw [← Real.sqrt_sq (mul_nonneg hΛ hL0),← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _i : Option ι, (Λ*L)^2 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [hpart]
        exact sq_le_sq.mpr ((sum_bound (P j) D (hP j)).trans (le_abs_self _))
      _ = _ := by simp
  have hbb := (le_abs_self _).trans (sum_bound b D hb)
  have he : |d.W d.x - 1| = F z := by rw [hW,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hF]
  rw [he] at hL
  rw [hd]
  change -(1/2:ℝ)*_ * _ + (∑ i, b i * D i) ≤ _ * (F z + L)
  have hside : 0 ≤ (B*(Real.sqrt (Fintype.card (Option ι)) * Λ) + Λ)*F z :=
    mul_nonneg (by positivity) hF
  linarith only [hL,mul_le_mul_of_nonneg_left hnorm hB,hbb,hside,mul_nonneg hB hL0]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

variable (I) in
def Patches (μ : Measure E) (ι : Type*) [Fintype ι] (O : Set M) (v : M → ℝ) (U f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ x ∈ O, lengthSq I v x = 1 →
    ∃ (P : E → M) (q : M → E) (z : E) (X : E → Option ι → E) (R κ Λ : ℝ),
      0 < R ∧ 0 < κ ∧ 0 ≤ Λ ∧ P z = x ∧ q x = z ∧
      ContinuousAt q x ∧ ContinuousOn P (ball z R) ∧ P ∘ q =ᶠ[𝓝 x] id ∧
      MapsTo P (ball z R) O ∧
      ∀ y ∈ ball z R, ∃ (d : LocalData ι E) (W : Set E), Represents I (P y) v d ∧
        W ∈ 𝓝 d.x ∧ d.WeakOn μ p (U ∘ d.V) f W ∧
        Transition d (fun t => 1 - lengthSq I v (P t)) X p κ Λ y

private theorem radial_data (h : Radial (Fintype.card ι) p (S K) f U Y)
    (hk : 0 < K) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ a in 𝓝 t, HasDerivAt
      (fun s => weight K s ^ Fintype.card ι * |deriv U s| ^ (p-1))
      (weight K a ^ Fintype.card ι * f (U a)) a := by
  rw [weight_hyperbolic hk]
  filter_upwards [lt_mem_nhds ht] with x hx
  apply (h.flux x hx).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with r hr
  rw [Hyperbolic.abs_deriv_eq h hr]

/-- Propagation is proved in one fixed chart at a time. The input is the
weak equation and the coordinate coefficients. -/
theorem unit_near [Nonempty ι] {O : Set M} (ho : IsOpen O)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K)
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hv : ∀ y ∈ O, ContMDiffAt I 𝓘(ℝ) 3 v y ∧ 0 < v y)
    (hw : ContinuousOn (lengthSq I v) O) (hle : ∀ y ∈ O, lengthSq I v y ≤ 1)
    (hRic : ∀ y ∈ O, ∀ ξ, -(Fintype.card ι:ℝ)*K^2 * (bundleMetric I M).inner y ξ ξ ≤
      ricciTensor (bundleMetric I M) y ξ ξ)
    (hp : Patches I μ ι O v U f p) (hx : x ∈ O) (he : lengthSq I v x = 1) :
    ∀ᶠ y in 𝓝 x, lengthSq I v y = 1 := by
  obtain ⟨P,q,z,X,R,κ,Λ,hR,hκ,hΛ,hP,hq,hq',hP',hpi,hmap,hframe⟩ := hp x hx he
  have htx := (hv x hx).2
  have hneg := (profile_coefficients h hk htx hf).1
  obtain ⟨hB,hA⟩ := smooth_rate p (profile_smooth h hk htx hf) hneg
    (hf.contDiffAt (Ioi_mem_nhds (h.pos _ htx.le)))
  have hder (G : ℝ → ℝ) (hc : ContDiffAt ℝ 1 G (v x)) :
      ContinuousAt (deriv G) (v x) :=
    (show ContDiffAt ℝ 0 (deriv G) (v x) from part_regularAt (n := 0) hc 1).continuousAt
  let size := fun s => |rate p U f s| + |deriv (rate p U f) s| +
    |source p U f s| + |deriv (source p U f) s|
  have hsize : ContinuousAt size (v x) :=
    ((hA.continuousAt.abs.add (hder _ hA).abs).add hB.continuousAt.abs).add (hder _ hB).abs
  let L := max K (size (v x) + 1)
  have hL : K ≤ L := le_max_left _ _
  obtain ⟨B,hB',hcalc⟩ := weak_lemma_3_2 (ι := ι) (E := E) (μ := μ) p L h.hp
    (hk.le.trans hL)
  have hPz : Tendsto P (𝓝 z) (𝓝 x) := by
    simpa only [hP] using (hP'.continuousAt (ball_mem_nhds z hR)).tendsto
  have ht := ((hsize.tendsto.comp (hv x hx).1.continuousAt.tendsto).comp hPz)
  have hc := (hw.continuousAt (ho.mem_nhds hx)).tendsto.comp hPz
  have hsmall : ∀ᶠ y in 𝓝 z, y ∈ ball z R ∧ size (v (P y)) ≤ L ∧
      1/2 < lengthSq I v (P y) := by
    filter_upwards [ball_mem_nhds z hR,ht.eventually (gt_mem_nhds (lt_add_one _)),
      hc.eventually (lt_mem_nhds (show 1/2 < lengthSq I v x by linarith))] with y hy hy' hy''
    exact ⟨hy,hy'.le.trans (le_max_right _ _),hy''⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hsmall
  let F (a : E) := 1 - lengthSq I v (P a)
  have hF : ContinuousOn F (ball z r) :=
    continuousOn_const.sub (hw.comp (hP'.mono (fun _ hy => (hs hy).1))
      (fun _ hy => hmap (hs hy).1))
  have hF' (a : E) (ha : a ∈ ball z r) : 0 ≤ F a :=
    sub_nonneg.mpr (hle _ (hmap (hs ha).1))
  let J := B + B*(Real.sqrt (Fintype.card (Option ι)) * Λ) + Λ
  have hJ : 0 ≤ J := by unfold J; positivity
  have hineq (a : E) (ha : a ∈ ball z r) : UpperInequality F X κ Λ J a := by
    obtain ⟨ha₀,ha₁,ha₂⟩ := hs ha
    have hmem := hmap ha₀
    obtain ⟨e,W,hrp,hW,hweak,htr⟩ := hframe _ ha₀
    obtain ⟨hreg,hpos⟩ := hv _ hmem
    obtain ⟨A,hV,hval,_⟩ := regular_gradient_patch hrp hreg
    have hve : e.V e.x = v (P a) := by rw [hV,Function.comp_apply,A.center]
    have hw' : e.W e.x = lengthSq I v (P a) := by
      have hw₁ := hval.self_of_nhds
      rw [A.center] at hw₁
      exact hw₁
    apply htr.estimate hΛ hB' (hF' a ha) (by rw [hw']; unfold F; ring)
    have hp' : 0 < e.V e.x := hve.symm ▸ hpos
    have hsy : ∀ᶠ y in 𝓝 e.x, ∀ i j, e.G i j y = e.G j i y := by
      filter_upwards [A.metric] with y hy i j
      rw [hy,hy,real_inner_comm]
    have hi : e.W e.x ∈ Icc (1/2:ℝ) (3/2) := by
      rw [hw']
      exact ⟨ha₂.le,(hle _ hmem).trans (by norm_num)⟩
    have hbound : size (e.V e.x) ≤ L := by rw [hve]; exact ha₁
    let t := e.V e.x
    have h1 := abs_nonneg (rate p U f t)
    have h2 := abs_nonneg (deriv (rate p U f) t)
    have h3 := abs_nonneg (source p U f t)
    have h4 := abs_nonneg (deriv (source p U f) t)
    unfold size at hbound
    have hlower := hcalc e K K U f W hk.le le_rfl hL hp'
      (profile_smooth h hk hp' hf) (profile_coefficients h hk hp' hf).1
      (hf.contDiffAt (Ioi_mem_nhds (h.pos _ hp'.le))) hW hsy hweak
      (radial_data h hk hp') hi
      (by linarith only [hbound,h2,h3,h4]) (by linarith only [hbound,h1,h3,h4])
      (by linarith only [hbound,h1,h2,h4]) (by linarith only [hbound,h1,h2,h3])
      (ricci_lower_of_represents hrp (hRic _ hmem))
    simpa only [sub_self,mul_zero,zero_sub,neg_mul] using hlower
  have hz := zero_near hr hκ hJ hF hF' hineq (by simp only [F,hP,he,sub_self])
  have hqz : Tendsto q (𝓝 x) (𝓝 z) := by rw [← hq]; exact hq'.tendsto
  filter_upwards [hqz.eventually hz,hpi] with y hy hy'
  change P (q y) = y at hy'
  change 1-lengthSq I v (P (q y)) = 0 at hy
  rw [hy'] at hy
  exact (sub_eq_zero.mp hy).symm

/-- The length and the full intrinsic Hessian on the connected component
are consequences. The local hypothesis contains neither of them. -/
theorem component_system [Nonempty ι] {O : Set M} (ho : IsOpen O) (hc : IsPreconnected O)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K)
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hv : ∀ y ∈ O, ContMDiffAt I 𝓘(ℝ) 3 v y ∧ 0 < v y)
    (hw : ContinuousOn (lengthSq I v) O) (hle : ∀ y ∈ O, lengthSq I v y ≤ 1)
    (hRic : ∀ y ∈ O, ∀ ξ, -(Fintype.card ι:ℝ)*K^2 * (bundleMetric I M).inner y ξ ξ ≤
      ricciTensor (bundleMetric I M) y ξ ξ)
    (hp : Patches I μ ι O v U f p) (hx : x ∈ O) (he : ‖mgradient I v x‖ = 1) :
    ∀ y ∈ O, System I K v y ∧
      ricciTensor (bundleMetric I M) y (mgradient I v y) (mgradient I v y) =
        -(Fintype.card ι:ℝ)*K^2 := by
  let : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hc
  have hunit (y : O) : lengthSq I v y.val = 1 := by
    refine propagate hw.domRestrict ?_ ⟨⟨x,hx⟩,?_⟩ y
    · intro a ha
      exact continuous_subtype_val.continuousAt.eventually
        (unit_near ho h hk hf hv hw hle hRic hp a.property ha)
    change ‖mgradient I v x‖^2 = 1
    rw [he,one_pow]
  intro y hy
  have heq := hunit ⟨y,hy⟩
  obtain ⟨P,q,z,X,R,κ,Λ,hR,_,_,hP,_,_,_,_,_,hframe⟩ := hp y hy heq
  obtain ⟨e,W,hr,hW,hweak,_⟩ := hframe z (mem_ball_self hR)
  rw [hP] at hr
  have hmax : IsLocalMax (fun z => ‖mgradient I v z‖^2) y := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact (hle z hz).trans_eq heq.symm
  refine contact_system hr (hv y hy).1 h hk (hv y hy).2 hf hW hweak (hRic y hy) hmax ?_
  change ‖mgradient I v y‖^2 = 1 at heq
  nlinarith [norm_nonneg (mgradient I v y)]

end PLaplace.Rigidity
end
