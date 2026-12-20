module

public import PLaplaceComparison.Contact
public import PLaplaceComparison.GreenFlux
public import PLaplaceComparison.GradientBound
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

@[expose] public section

/-! # A minimizing segment through the contact point

We isolate the geometric implication in Lemma 4.5. The two-point estimate
of Proposition 4.4 and the PDE comparison on balls of Section 2 are separate
inputs. Completeness supplies the minimizing segment and compact spheres.
The proof obtains the gradient identities from derivatives along geodesics.
-/

namespace PLaplace.Segment

open Set Filter Bundle Manifold Metric Function
open TauCeti.Manifold PLaplace.Flux PLaplace.Phase
open scoped ContDiff Manifold Topology

noncomputable section

variable {m : ℕ} {p K R : ℝ} {f U Y : ℝ → ℝ}

/-- The double integral of the ball comparison, with m = n - 1. -/
def ballIntegral (m : ℕ) (p K : ℝ) (g : ℝ → ℝ) (R : ℝ) :=
  ∫ t in (0:ℝ)..R, (∫ s in (0:ℝ)..t, (S K s / S K t)^m * g s) ^ (1/(p-1))

theorem radial_drop (h : Radial m p (S K) f U Y) (hk : 0 < K) (hR : 0 < R) :
    ballIntegral m p K (f ∘ U) R = U 0 - U R := by
  have he (t : ℝ) (ht : 0 < t) :
      (∫ s in (0:ℝ)..t, (S K s / S K t)^m * (f ∘ U) s) = Y t ^ (p-1) := by
    calc
      _ = ∫ s in (0:ℝ)..t, (S K s ^ m * f (U (max s 0))) / S K t ^ m := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.le] at hs
        simp only [max_eq_left hs.1,comp_apply,div_pow,div_mul_eq_mul_div]
      _ = _ := by
        rw [intervalIntegral.integral_div,Hyperbolic.flux_identity h hk ht,
          mul_div_cancel_left₀ _ (pow_pos (s_pos hk ht) m).ne']
  have hY : ContinuousOn (fun t => -Y t) (uIcc (0:ℝ) R) := by
    rw [uIcc_of_le hR.le]
    exact (h.cy.mono Icc_subset_Ici_self).neg
  have hi : (∫ t in (0:ℝ)..R, -Y t) = U R - U 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
      (h.cu.mono Icc_subset_Ici_self) (fun x hx => h.du x hx.1) hY.intervalIntegrable
  calc
    ballIntegral m p K (f ∘ U) R = ∫ t in (0:ℝ)..R, Y t := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [uIoo_of_lt hR] at ht
      dsimp only
      rw [he _ ht.1,one_div,Real.rpow_rpow_inv (h.nonneg t ht.1.le) (sub_pos.mpr h.hp).ne']
    _ = _ := by rw [intervalIntegral.integral_neg] at hi; linarith

private theorem radius_closed (h : Radial m p (S K) f U Y) (hk : 0 < K)
    {s : ℝ} (hs : s ∈ Ioc 0 (U 0)) : 0 ≤ radius U s ∧ U (radius U s) = s := by
  rcases hs.2.eq_or_lt with he | hl
  · subst s
    exact Function.invFunOn_pos (show ∃ t ∈ Ici (0:ℝ), U t = U 0 from ⟨0,le_rfl,rfl⟩)
  obtain ⟨hr,he⟩ := Green.radius_spec h hk ⟨hs.1,hl⟩
  exact ⟨hr.le,he⟩

section Geometry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable {u v : M → ℝ} {o q x : M}

/-- Apply the comparison to geodesics with arbitrary initial velocity.
No smoothness of the distance function at the base point is used. -/
theorem gradient_le_one (hv : MDifferentiableAt I 𝓘(ℝ) v x)
    (hcomp : ∀ y z, |v y - v z| ≤ dist y z) : ‖mgradient I v x‖ ≤ 1 := by
  have hl : LipschitzOnWith 1 v univ := LipschitzOnWith.mk_one fun y _ z _ => by
    rw [Real.dist_eq]
    exact hcomp y z
  simpa using Intrinsic.norm_mgradient_le_of_lipschitzOn univ_mem hl hv

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- The ordinary derivative along a unit-speed curve is controlled by the
Riemannian gradient. -/
theorem along_unit_curve {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ t)
    (hs : ‖curveVelocity I γ t‖ = 1) (hu : MDifferentiableAt I 𝓘(ℝ) u (γ t)) :
    |deriv (u ∘ γ) t| ≤ ‖mgradient I u (γ t)‖ := by
  rw [(hasDerivAt_comp_curve hu (hasMFDerivAt_curveVelocity hγ)).deriv,
    ← Real.norm_eq_abs,norm_mgradient_eq_norm_mvfderiv]
  exact ((mvfderiv I u (γ t)).le_opNorm (curveVelocity I γ t)).trans_eq (by rw [hs,mul_one])

variable [CompleteSpace M]

/-- A minimizing segment parametrized by arclength, cut from a complete
unit geodesic. -/
theorem unit_segment (hR : 0 < R) (hq : dist o q = R) :
    ∃ γ : ℝ → M, γ 0 = o ∧ γ R = q ∧ MDifferentiable 𝓘(ℝ) I γ ∧
      (∀ t, ‖curveVelocity I γ t‖ = 1) ∧
      ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R, dist (γ s) (γ t) = |s - t| := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hex := expDomain_eq_univ_of_completeSpace (I := I) o
  obtain ⟨v,hv,hv'⟩ := exists_riemannianExp_eq_and_norm_eq_dist hex q
  let w : TangentSpace I o := R⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = R⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      hv',hq,inv_mul_cancel₀ hR.ne']
  have hwR : R • w = v := smul_inv_smul₀ hR.ne' v
  have hmin : dist o (riemannianExp I M o (R • w)) = ‖R • w‖ := by
    rw [hwR,hv,hv']
  have hJ : geodesicInterval I M o w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain,hex,preimage_univ]
  refine ⟨maximalGeodesic I M o w,maximalGeodesic_zero o w,?_,?_,?_,?_⟩
  · rw [← riemannianExp_smul,hwR,hv]
  · have hd := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) o w).isGeodesicCurveOn.mdifferentiableOn
    rw [hJ,mdifferentiableOn_univ] at hd
    exact hd
  · intro t
    exact (norm_curveVelocity_maximalGeodesic (show t ∈ geodesicInterval I M o w by
      rw [hJ]; exact mem_univ _)).trans hw
  intro s hs t ht
  rw [← riemannianExp_smul,← riemannianExp_smul,
    dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin hs ht,hw,mul_one]

include I in
theorem sphere_frontier (o : M) (hR : 0 < R) :
    sphere o R = frontier (ball o R) := by
  refine Subset.antisymm ?_ frontier_ball_subset_sphere
  intro q hq
  have hd := mem_sphere.mp hq
  obtain ⟨γ,h0,hend,_,_,hdist⟩ := unit_segment (I := I) hR ((dist_comm o q).trans hd)
  rw [frontier,isOpen_ball.interior_eq]
  refine ⟨Metric.mem_closure_iff.mpr ?_,fun hx => (mem_ball.mp hx).ne hd⟩
  intro ε hε
  let δ := min (ε/2) (R/2)
  have ha : 0 < δ := lt_min (half_pos hε) (half_pos hR)
  have hb : δ ≤ R/2 := min_le_right _ _
  have hc : δ ≤ ε/2 := min_le_left _ _
  have ht : R - δ ∈ Icc (0:ℝ) R := ⟨by linarith, by linarith⟩
  refine ⟨γ (R-δ),mem_ball.mpr ?_,?_⟩
  · rw [← h0,hdist _ ht 0 (left_mem_Icc.mpr hR.le),sub_zero,abs_of_nonneg ht.1]
    linarith
  rw [← hend,hdist R (right_mem_Icc.mpr hR.le) _ ht,sub_sub_cancel,abs_of_pos ha]
  linarith

/-- The metric integration step of Proposition 4.4, before sending profile
parameters to their limiting values. -/
theorem distance_of_gradient (hv : MDifferentiable I 𝓘(ℝ) v)
    (hg : ∀ x, ‖mgradient I v x‖ ≤ 1) (o q : M) : |v o - v q| ≤ dist o q := by
  by_cases ho : o = q
  · simp [ho]
  have hR := dist_pos.mpr ho
  obtain ⟨γ,h0,hend,hγ,hunit,_⟩ := unit_segment (I := I) hR rfl
  have hd (t : ℝ) : DifferentiableAt ℝ (v ∘ γ) t :=
    (hasDerivAt_comp_curve (hv (γ t)) (hasMFDerivAt_curveVelocity (hγ t))).differentiableAt
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope (v ∘ γ) (deriv (v ∘ γ)) hR
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivAt)
  have hb := (along_unit_curve (hγ t) (hunit t) (hv (γ t))).trans (hg _)
  rw [ht,comp_apply,comp_apply,h0,hend,sub_zero,abs_div,abs_of_pos hR,div_le_iff₀ hR,
    one_mul,abs_sub_comm] at hb
  exact hb

/-- Distance comparison passes through both pointwise inverse-profile
limits, including an endpoint at which the final inverse is singular. -/
theorem distance_of_limits {V : ℕ → ℕ → M → ℝ} {W : ℕ → M → ℝ}
    (hd : ∀ i j, MDifferentiable I 𝓘(ℝ) (V i j))
    (hg : ∀ i j x, ‖mgradient I (V i j) x‖ ≤ 1)
    (h₁ : ∀ i x, Tendsto (fun j => V i j x) atTop (𝓝 (W i x)))
    (h₂ : ∀ x, Tendsto (fun i => W i x) atTop (𝓝 (v x))) (o q : M) :
    |v o - v q| ≤ dist o q := by
  apply le_of_tendsto ((h₂ o).sub (h₂ q)).abs
  filter_upwards with i
  apply le_of_tendsto ((h₁ i o).sub (h₁ i q)).abs
  filter_upwards with j
  exact distance_of_gradient (hd i j) (hg i j) o q

/-- This states the auxiliary PDE inequality on a ball, independently
of the profile, its initial value, or any equality case. -/
def BallComparison (m : ℕ) (p K : ℝ) (f : ℝ → ℝ) (u : M → ℝ) : Prop :=
  ∀ o : M, ∀ R > 0, ∀ q ∈ frontier (ball o R), IsMinOn u (frontier (ball o R)) q →
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 R) → (∀ r ∈ Icc 0 R, 0 ≤ g r) →
      (∀ y ∈ closedBall o R, g (dist y o) ≤ f (u y)) →
      ballIntegral m p K g R ≤ u o - u q

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem gradient_ratio (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hs : u x ∈ Ioo 0 (U 0)) :
    MDifferentiableAt I 𝓘(ℝ) (radius U ∘ u) x ∧
      ‖mgradient I (radius U ∘ u) x‖ = ‖mgradient I u x‖ / Y (radius U (u x)) := by
  have hd := Green.radius_derivative h hk hs
  have hy := Hyperbolic.speed_pos h hk (Green.radius_spec h hk hs).1
  refine ⟨hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp x hu,?_⟩
  rw [mgradient_comp_hasDerivAt hd hu,norm_smul,Real.norm_eq_abs,abs_inv,abs_neg,
    abs_of_pos hy,inv_mul_eq_div]

/-- The height equality forces saturation at every interior time on a
minimizing segment ending at a minimum on the prescribed sphere. -/
theorem pole_segment (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hu : MDifferentiable I 𝓘(ℝ) u) (hrange : ∀ x, u x ∈ Ioc 0 (U 0))
    (hcomp : ∀ x y, |radius U (u x) - radius U (u y)| ≤ dist x y)
    (hball : BallComparison m p K f u) (ho : u o = U 0)
    (hR : 0 < R) (hne : (sphere o R).Nonempty) :
    ∃ γ : ℝ → M, γ 0 = o ∧ dist (γ R) o = R ∧ IsMinOn u (sphere o R) (γ R) ∧
      (∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R, dist (γ s) (γ t) = |s - t|) ∧
      (∀ t ∈ Icc (0:ℝ) R, radius U (u (γ t)) = t ∧ u (γ t) = U t) ∧
      (∀ t ∈ Ioo (0:ℝ) R, 0 < ‖mgradient I u (γ t)‖ ∧ ‖mgradient I u (γ t)‖ = Y t ∧
        ‖mgradient I (radius U ∘ u) (γ t)‖ = 1) := by
  let : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨q,hq,hmin⟩ := (isCompact_sphere o R).exists_isMinOn hne hu.continuous.continuousOn
  have hdist : dist q o = R := mem_sphere.mp hq
  let v := radius U ∘ u
  have hv (x : M) : 0 ≤ v x ∧ U (v x) = u x := radius_closed h hk (hrange x)
  have hanti := Hyperbolic.decreasing h hk
  have hv0 : v o = 0 :=
    hanti.injOn (hv o).1 le_rfl ((hv o).2.trans ho)
  have hle (y : M) : v y ≤ dist y o := by
    have hl : v y - v o ≤ dist y o := (le_abs_self _).trans (hcomp y o)
    rwa [hv0,sub_zero] at hl
  have hsource (y : M) : f (U (dist y o)) ≤ f (u y) := by
    have hy := hanti.antitoneOn (hv y).1 dist_nonneg (hle y)
    rw [(hv y).2] at hy
    exact h.fmono (h.pos _ dist_nonneg) (hrange y).1 hy
  have hgc : ContinuousOn (f ∘ U) (Icc 0 R) :=
    h.fc.comp (h.cu.mono Icc_subset_Ici_self) (fun _ hx => h.pos _ hx.1)
  have hdrop : ballIntegral m p K (f ∘ U) R ≤ u o - u q := by
    have he := sphere_frontier (I := I) o hR
    apply hball o R hR q (he ▸ hq) (he ▸ hmin) _ hgc
    · exact fun _ hr => (h.fpos _ (h.pos _ hr.1)).le
    exact fun y _ => hsource y
  rw [radial_drop h hk hR,ho] at hdrop
  have hvR : v q = R := by
    have hl := (hle q).trans_eq hdist
    apply le_antisymm hl
    by_contra! hlt
    have hl' := hanti (hv q).1 hR.le hlt
    rw [(hv q).2] at hl'
    linarith
  obtain ⟨γ,h0,hend,hγ,hunit,hd⟩ := unit_segment (I := I) hR ((dist_comm o q).trans hdist)
  have hseg (s : ℝ) (hs : s ∈ Icc (0:ℝ) R) :
      dist (γ s) (γ 0) ≤ s ∧ dist (γ R) (γ s) ≤ R - s := by
    rw [hd _ hs 0 (left_mem_Icc.mpr hR.le),hd R (right_mem_Icc.mpr hR.le) _ hs,
      sub_zero,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact ⟨le_rfl,le_rfl⟩
  have hsat (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) : v (γ t) = t :=
    Contact.segment_saturation (v := v) hcomp (by rwa [h0]) (by rwa [hend]) hseg ht
  refine ⟨γ,h0,by rwa [hend],by rwa [hend],hd,?_,?_⟩
  · intro t ht
    exact ⟨hsat t ht,(hv _).2.symm.trans (congrArg U (hsat t ht))⟩
  intro t ht
  have ht' := hsat _ (Ioo_subset_Icc_self ht)
  have hr : u (γ t) ∈ Ioo 0 (U 0) := by
    refine ⟨(hrange _).1,?_⟩
    rw [← (hv _).2,ht']
    exact hanti le_rfl ht.1.le ht.1
  obtain ⟨hvd,hg⟩ := gradient_ratio h hk (hu (γ t)) hr
  have heq : (v ∘ γ) =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hsat s (Ioo_subset_Icc_self hs)
  have hv1 : ‖mgradient I v (γ t)‖ = 1 := by
    apply le_antisymm (gradient_le_one hvd hcomp)
    have hl := along_unit_curve (u := v) (hγ t) (hunit t) hvd
    simpa only [heq.deriv_eq,deriv_id,abs_one] using hl
  have hy := Hyperbolic.speed_pos h hk ht.1
  change ‖mgradient I v (γ t)‖ = ‖mgradient I u (γ t)‖ / Y (v (γ t)) at hg
  rw [hv1,ht'] at hg
  have hu' : ‖mgradient I u (γ t)‖ = Y t := (div_eq_iff hy.ne').mp hg.symm |>.trans (one_mul _)
  exact ⟨hy.trans_eq hu'.symm,hu',hv1⟩

/-- The two equality cases of Lemma 4.5. Only a single positive radius
is required, so nontriviality suffices in place of noncompactness. -/
theorem regular_contact [Nontrivial M] (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hu : MDifferentiable I 𝓘(ℝ) u) (hrange : ∀ x, u x ∈ Ioc 0 (U 0))
    (hcomp : ∀ x y, |radius U (u x) - radius U (u y)| ≤ dist x y)
    (hball : BallComparison m p K f u)
    (he : u o = U 0 ∨ ‖mgradient I u o‖ = Y (radius U (u o))) :
    ∃ x : M, 0 < ‖mgradient I u x‖ ∧ ‖mgradient I (radius U ∘ u) x‖ = 1 := by
  rcases (hrange o).2.eq_or_lt with ho | hlt
  · obtain ⟨z,hz⟩ := exists_ne o
    have hR := dist_pos.mpr hz
    obtain ⟨γ,_,_,_,_,_,hreg⟩ := pole_segment h hk hu hrange hcomp hball ho hR
      ⟨z,mem_sphere.mpr rfl⟩
    have ht := hreg _ (show dist z o / 2 ∈ Ioo 0 (dist z o) from ⟨half_pos hR,half_lt_self hR⟩)
    exact ⟨γ _,ht.1,ht.2.2⟩
  have hs : u o ∈ Ioo 0 (U 0) := ⟨(hrange o).1,hlt⟩
  have hy := Hyperbolic.speed_pos h hk (Green.radius_spec h hk hs).1
  have heq := he.resolve_left hlt.ne
  refine ⟨o,hy.trans_eq heq.symm,?_⟩
  rw [(gradient_ratio h hk (hu o) hs).2,heq,div_self hy.ne']

end Geometry
end
end PLaplace.Segment
