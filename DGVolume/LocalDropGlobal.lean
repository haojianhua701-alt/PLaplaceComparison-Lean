module

public import GlobalSuper
public import LocalDropEstimate

/-!
# Logarithmic comparison on a complete Riemannian manifold

We derive the metric hypotheses from the Riemannian structure. The
local analytic input is the scaled Dirichlet and frame realization on
selected balls. The global estimate follows by bounding the logarithmic
source on the actual range of the solution.
-/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology Function
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral
open PLaplace.Dirichlet.Drop.Superlevel PLaplace.Normal.LocalData
open scoped Manifold ContDiff ENNReal NNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {u : M → ℝ} {K p R : ℝ} {f : ℝ → ℝ}

include I in
/-- A minimizing segment from the centre stays inside the open ball. -/
theorem geodesic_ball_preconnected (o : M) (r : ℝ) : IsPreconnected (ball o r) := by
  apply isPreconnected_of_forall o
  intro y hy
  by_cases h : o = y
  · subst y
    exact ⟨{o},singleton_subset_iff.mpr hy,mem_singleton _,mem_singleton _,
      isPreconnected_singleton⟩
  have hr := dist_pos.mpr h
  obtain ⟨γ,h0,hend,hγ,_,hdist⟩ := Segment.unit_segment (I := I) hr rfl
  refine ⟨γ '' Icc 0 (dist o y),?_,⟨0,left_mem_Icc.mpr hr.le,h0⟩,
    ⟨_,right_mem_Icc.mpr hr.le,hend⟩,isPreconnected_Icc.image γ hγ.continuous.continuousOn⟩
  rintro _ ⟨t,ht,rfl⟩
  apply mem_ball.mpr
  rw [← h0,hdist t ht 0 (left_mem_Icc.mpr hr.le),sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt ((dist_comm o y).trans_lt (mem_ball.mp hy))

/-- Only differentiability on the closed ball is needed along the segment. -/
theorem gradient_distance_ball {v : M → ℝ} {x : M} {s L : ℝ} (hs : 0 < s)
    (hd : ∀ z ∈ closedBall x s, MDifferentiableAt I 𝓘(ℝ) v z)
    (hg : ∀ z ∈ closedBall x s, ‖mgradient I v z‖ ≤ L) :
    ∀ y ∈ closedBall x s, |v y - v x| ≤ s*L := by
  have hL := (norm_nonneg _).trans (hg _ (mem_closedBall_self hs.le))
  intro y hy
  by_cases h : x = y
  · subst y
    rw [sub_self,abs_zero]
    exact mul_nonneg hs.le hL
  have hr := dist_pos.mpr h
  have hxy := (dist_comm x y).trans_le (mem_closedBall.mp hy)
  obtain ⟨γ,h0,hend,hγ,hunit,hdist⟩ := Segment.unit_segment (I := I) hr rfl
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (dist x y)) : γ t ∈ closedBall x s := by
    apply mem_closedBall.mpr
    rw [← h0,hdist t ht 0 (left_mem_Icc.mpr hr.le),sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans hxy
  have dv (t : ℝ) (ht : t ∈ Icc 0 (dist x y)) : DifferentiableAt ℝ (v ∘ γ) t :=
    (hasDerivAt_comp_curve (hd _ (hmem t ht))
      (hasMFDerivAt_curveVelocity (hγ t))).differentiableAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (v ∘ γ) (deriv (v ∘ γ)) hr
    (fun r hr => (dv r hr).continuousAt.continuousWithinAt)
    (fun r hr => (dv r (Ioo_subset_Icc_self hr)).hasDerivAt)
  have ht' := hmem t (Ioo_subset_Icc_self ht)
  have hb := (Segment.along_unit_curve (hγ t) (hunit t) (hd _ ht')).trans (hg _ ht')
  rw [he,comp_apply,comp_apply,h0,hend,sub_zero,abs_div,abs_of_pos hr,div_le_iff₀ hr,
    mul_comm L] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hxy hL)

variable (I) in
/-- Uniform analytic data on selected regular-scale balls. The parameter
K is in the original length units. The scaled gradient lies between
1/12 and 2 on the active region, so the ellipticity constants can be
chosen in terms of the exponent alone. -/
def LogCharts (p K : ℝ) (u : M → ℝ) (f : ℝ → ℝ) : Prop :=
  let F := fun x => ‖mgradient I u x‖ / u x
  let v := fun x => -Real.log (u x)
  ∃ χ C a b : ℝ, 1 < χ ∧ 0 < C ∧ 0 < a ∧ 0 < b ∧
    ∀ x : M, 0 < F x → K ≤ F x →
      (∀ z ∈ closedBall x (F x)⁻¹, F z ≤ 2*F x) →
      (∀ z ∈ closedBall x (F x)⁻¹,
        1/(3*p) < correction p F v (source p expNeg f) x z → F x / 12 < F z) →
      AtScale (Fin (Module.finrank ℝ E - 1)) p χ C a b K F v f x

/-- The local estimate, without abstract metric or differentiability
hypotheses on the gradient length. The jet and weak-form input is used
only on a selected ball contained in the larger ball. -/
theorem logarithmic_manifold {χ C a b : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    ∃ B > 0, ∀ (o : M) {R K D : ℝ}, 0 < R → 0 ≤ K → 0 ≤ D →
      ∀ (u : M → ℝ) (f : ℝ → ℝ),
      ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)) →
      (∀ y ∈ ball o (2*R), 0 < u y) →
      (∀ y ∈ ball o (2*R), |Scale.H f p (u y)| ≤ D^p) →
      let F := fun x => ‖mgradient I u x‖ / u x
      let v := fun x => -Real.log (u x)
      (∀ x : M, 0 < F x → K ≤ F x → closedBall x (F x)⁻¹ ⊆ ball o (2*R) →
        (∀ z ∈ closedBall x (F x)⁻¹, F z ≤ 2*F x) →
        (∀ z ∈ closedBall x (F x)⁻¹,
          1/(3*p) < correction p F v (source p expNeg f) x z → F x / 12 < F z) →
        AtScale (Fin (Module.finrank ℝ E - 1)) p χ C a b K F v f x) →
      ∀ y ∈ ball o R, F y ≤ B*(R⁻¹+K+D) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨B,hB,he⟩ := logarithmic (Fin (Module.finrank ℝ E - 1)) hp ha hb hχ hC
  refine ⟨B,hB,?_⟩
  intro o R K D hR hK hD u f hu hpos hH F v hchart
  have hcv : ContinuousOn v (ball o (2*R)) :=
    (hu.continuousOn.log (fun y hy => (hpos y hy).ne')).neg
  have hcf : ContinuousOn F (ball o (2*R)) :=
    (continuousOn_norm_mgradient isOpen_ball hu).div hu.continuousOn
      (fun y hy => (hpos y hy).ne')
  have hv (z : M) (hz : z ∈ ball o (2*R)) :
      MDifferentiableAt I 𝓘(ℝ) v z ∧ ‖mgradient I v z‖ = F z := by
    have hu' := (hu.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by norm_num)
    have hd : HasDerivAt (fun t => -Real.log t) (-(u z)⁻¹) (u z) :=
      (Real.hasDerivAt_log (hpos z hz).ne').neg
    refine ⟨hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp z hu',?_⟩
    change ‖mgradient I ((fun t => -Real.log t) ∘ u) z‖ = ‖mgradient I u z‖ / u z
    rw [mgradient_comp_hasDerivAt hd hu',norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,
      abs_of_pos (hpos z hz),inv_mul_eq_div]
  refine he hR hK hD (geodesic_ball_preconnected (I := I) o _) F v f hcf hcv
    (fun y hy => div_nonneg (norm_nonneg _) (hpos y hy).le) ?_ ?_ hchart
  · intro y hy
    rw [exp_source]
    simp only [v,neg_neg,Real.exp_log (hpos y hy)]
    exact hH _ hy
  intro x s L hs hsub hbound
  exact gradient_distance_ball hs (fun z hz => (hv z (hsub hz)).1)
    (fun z hz => (hv z (hsub hz)).2.trans_le (hbound z hz))

/-- Local source form. The same metric argument applies to all positive
shifts. The hypotheses on the normalized charts need only hold where the
corresponding shift is used. -/
theorem shifted_manifold {χ C a b : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    ∃ A > 0, ∀ (o : M) {R K B : ℝ}, 0 < R → 0 ≤ K → 0 ≤ B →
      ∀ (u : M → ℝ) (f : ℝ → ℝ),
      ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)) →
      (∀ y ∈ ball o (2*R), 0 < u y) →
      (∀ y ∈ ball o (2*R), |f (u y)| ≤ B) →
      (∀ s > 0,
        let F := fun x => ‖mgradient I u x‖ / (u x+s)
        let v := fun x => -Real.log (u x+s)
        let g := fun t => f (t-s)
        ∀ x : M, 0 < F x → K ≤ F x → closedBall x (F x)⁻¹ ⊆ ball o (2*R) →
          (∀ z ∈ closedBall x (F x)⁻¹, F z ≤ 2*F x) →
          (∀ z ∈ closedBall x (F x)⁻¹,
            1/(3*p) < correction p F v (source p expNeg g) x z → F x / 12 < F z) →
          AtScale (Fin (Module.finrank ℝ E - 1)) p χ C a b K F v g x) →
      ∀ y ∈ ball o R, ‖mgradient I u y‖ ≤ A*((R⁻¹+K)*u y+B^(1/p)*(u y)^(1/p)) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨A,hA,he⟩ := shifted (Fin (Module.finrank ℝ E - 1)) hp ha hb hχ hC
  refine ⟨A,hA,?_⟩
  intro o R K B hR hK hB u f hu hpos hf hchart
  refine he hR hK hB (geodesic_ball_preconnected (I := I) o _) (fun z => ‖mgradient I u z‖) u f
    (continuousOn_norm_mgradient isOpen_ball hu) hu.continuousOn
    (fun _ _ => norm_nonneg _) hpos hf ?_
  intro s hs
  refine ⟨?_,hchart s hs⟩
  intro x r L hr hsub hbound
  let v := fun z => -Real.log (u z+s)
  have hv (z : M) (hz : z ∈ closedBall x r) :
      MDifferentiableAt I 𝓘(ℝ) v z ∧ ‖mgradient I v z‖ ≤ L := by
    have hsum := add_pos (hpos z (hsub hz)) hs
    have hu' := (hu.contMDiffAt (isOpen_ball.mem_nhds (hsub hz))).mdifferentiableAt (by norm_num)
    have hd : HasDerivAt (fun t => -Real.log (t+s)) (-(u z+s)⁻¹) (u z) := by
      rw [← one_div]
      exact (((hasDerivAt_id' (u z)).add_const s).log hsum.ne').neg
    refine ⟨hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp z hu',?_⟩
    change ‖mgradient I ((fun t => -Real.log (t+s)) ∘ u) z‖ ≤ L
    rw [mgradient_comp_hasDerivAt hd hu',norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,
      abs_of_pos hsum,inv_mul_eq_div]
    exact hbound z hz
  exact gradient_distance_ball hr (fun z hz => (hv z hz).1) (fun z hz => (hv z hz).2)

/-- A logarithmic source bound gives a uniform global logarithmic
gradient bound. -/
theorem bounded_source_gradient (hp : 1 < p) (hk : 0 ≤ K)
    (hf : ∀ s > 0, 0 < f s) (hu : ContMDiff I 𝓘(ℝ) 1 u) (hpos : ∀ x, 0 < u x)
    (hH : BddAbove (range (fun x => Scale.H f p (u x)))) (hchart : LogCharts I p K u f) :
    ∃ C ≥ 0, ∀ x, ‖mgradient I u x‖ ≤ C * u x := by
  obtain ⟨χ,C,a,b,hχ,hC,ha,hb,hch⟩ := hchart
  obtain ⟨A,hA,he⟩ := logarithmic_manifold (I := I) (M := M) hp ha hb hχ hC
  obtain ⟨T,hT⟩ := hH
  let D := (max T 0)^(1/p)
  have hD : 0 ≤ D := Real.rpow_nonneg (le_max_right _ _) _
  have hsrc (x : M) : |Scale.H f p (u x)| ≤ D^p := by
    have h : 0 ≤ Scale.H f p (u x) :=
      div_nonneg (hf _ (hpos x)).le (Real.rpow_nonneg (hpos x).le _)
    rw [abs_of_nonneg h,show D = (max T 0)^(1/p) from rfl,one_div,
      Real.rpow_inv_rpow (le_max_right _ _) (zero_lt_one.trans hp).ne']
    exact (hT (mem_range_self x)).trans (le_max_left _ _)
  refine ⟨A*((1:ℝ)⁻¹+K+D),by positivity,?_⟩
  intro x
  apply (div_le_iff₀ (hpos x)).mp
  exact he x zero_lt_one hk hD u f hu.contMDiffOn (fun y _ => hpos y)
    (fun y _ => hsrc y) (fun y hy hy' _ => hch y hy hy') x (mem_ball_self zero_lt_one)

/-- Conversion to the weight used by continuation. -/
theorem weighted_gradient_of_bounds (hp : 1 < p) (hk : 0 ≤ K)
    (hf : ∀ s > 0, 0 < f s) (hu : ContMDiff I 𝓘(ℝ) 1 u) (hpos : ∀ x, 0 < u x)
    (hbd : BddAbove (range u))
    (hH : BddAbove (range (fun x => Scale.H f p (u x)))) (hchart : LogCharts I p K u f) :
    ∃ C ≥ 0, ∀ x, ‖mgradient I u x‖ ≤ C * u x ^ (1/p) := by
  obtain ⟨A,hA,he⟩ := bounded_source_gradient hp hk hf hu hpos hH hchart
  obtain ⟨B,hB⟩ := hbd
  have hp' := zero_lt_one.trans hp
  have he' : 0 ≤ 1 - 1/p := sub_nonneg.mpr ((div_le_iff₀ hp').mpr (by simpa using hp.le))
  refine ⟨A * (max B 0)^(1-1/p),mul_nonneg hA (Real.rpow_nonneg (le_max_right _ _) _),?_⟩
  intro x
  have hb : u x ≤ max B 0 := (hB (mem_range_self x)).trans (le_max_left _ _)
  calc
    _ ≤ A * u x := he x
    _ = A * (u x)^(1-1/p) * (u x)^(1/p) := by
      rw [mul_assoc,← Real.rpow_add (hpos x),sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos x).le hb he') hA)
      (Real.rpow_nonneg (hpos x).le _)

/-- No growth restriction at infinity is needed for a bounded solution. -/
theorem bounded_gradient {l : ℝ} (hp : 1 < p) (hk : 0 ≤ K)
    (hf : ∀ s > 0, 0 < f s) (hmono : MonotoneOn f (Ioi 0))
    (hl : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hpos : ∀ x, 0 < u x)
    (hbd : BddAbove (range u)) (hchart : LogCharts I p K u f) :
    ∃ C ≥ 0, ∀ x, ‖mgradient I u x‖ ≤ C * u x ^ (1/p) := by
  refine weighted_gradient_of_bounds hp hk hf hu hpos hbd ?_ hchart
  obtain ⟨C,hC⟩ := hbd
  have h (x : M) : u x ≤ C := hC (mem_range_self x)
  obtain ⟨ε,hε,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually
    (gt_mem_nhds (lt_add_one l)))
  refine ⟨max (l+1) (f C / ε^(p-1)),?_⟩
  rintro _ ⟨x,rfl⟩
  rcases lt_or_ge (u x) ε with hx|hx
  · have hs : Scale.H f p (u x) < l+1 := hsmall ⟨hpos x,hx⟩
    exact hs.le.trans (le_max_left _ _)
  exact (div_le_div₀ (hf _ ((hpos x).trans_le (h x))).le
      (hmono (hpos x) ((hpos x).trans_le (h x)) (h x)) (Real.rpow_pos_of_pos hε _)
      (Real.rpow_le_rpow hε.le hx (sub_nonneg.mpr hp.le))).trans (le_max_right _ _)

variable [ConnectedSpace M]

local instance logGlobalBorel : MeasurableSpace M := borel M
local instance logGlobalIsBorel : BorelSpace M := ⟨rfl⟩

/-- When p exceeds the dimension, the weak equation and the Ricci
lower bound supply the height and source bounds. -/
theorem global_super_gradient {l : ℝ} (hn : 2 ≤ Module.finrank ℝ E)
    (hp : (Module.finrank ℝ E : ℝ) < p) (hk : 0 < K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hf : ∀ s > 0, 0 < f s) (hmono : MonotoneOn f (Ioi 0))
    (hH : Tendsto (Scale.H f p) atTop atTop)
    (hl : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f)
    (hpos : ∀ x, 0 < u x) (hchart : LogCharts I p K u f) :
    BddAbove (range u) ∧ ∃ C ≥ 0, ∀ x, ‖mgradient I u x‖ ≤ C * u x ^ (1/p) := by
  obtain ⟨_,hbd,hsrc⟩ := global_super_height hn hp hk hRic hf hmono hH hl hu hw hpos
  have hp' : 1 < p := lt_of_le_of_lt
    (by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)) hp
  exact ⟨hbd,weighted_gradient_of_bounds hp' hk.le hf hu hpos hbd hsrc hchart⟩

end PLaplace.VolumeTransfer
end
