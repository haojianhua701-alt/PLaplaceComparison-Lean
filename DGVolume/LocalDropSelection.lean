module

public import SelectionLimit
public import SuperAnnulus
public import LocalDropGlobal
public import SelectionWeak
public import ContinuationPairs

/-! # Comparison at a weighted maximum for arbitrary p > 1 -/

@[expose] public section

noncomputable section
namespace PLaplace.Selection
open Set MeasureTheory Existence WeakRay VolumeTransfer

variable {γ K p l r c d A b L z σ N G : ℝ} {f : ℝ → ℝ}

/-- A lower bound uniform in the ratio l/r. It works on both sides of
the dimension exponent since the lower limit of integration is c·l. -/
theorem selected_annulus (m : ℕ) (hγ : γ = (m:ℝ)/(p-1)) (hγ' : 0 < γ)
    (hr : 0 < r) (hk : 0 ≤ K) (hkr : r*K ≤ 1)
    (hc : 0 < c) (hl : 0 < l) (hd : c*l < d) (hdr : d < r) :
    (c/(2*Real.exp 2))^γ / 2 * (l/r)^γ ≤
      annulusProfile m p K (2*r) d / annulusProfile m p K (2*r) (c*l) := by
  have ha := mul_pos hc hl
  have hd0 := ha.trans hd
  have hdR : d < 2*r := by linarith
  have haR := hd.trans hdR
  have hneg : -(m:ℝ)/(p-1) = -γ := by rw [hγ,neg_div]
  have hupper : annulusProfile m p K (2*r) (c*l) ≤ 2*r*(c*l)^(-γ) := by
    calc
      _ ≤ ∫ _x in c*l..2*r, (c*l)^(-γ) := by
        refine intervalIntegral.integral_mono_on haR.le ?_ intervalIntegrable_const ?_
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le haR.le]
          exact annulus_speed_continuous m p hk ha _
        · intro x hx
          have hx0 := ha.trans_le hx.1
          have hw : x ≤ weight K x := by
            rcases hk.eq_or_lt with h|h
            · simp [← h]
            rw [weight_hyperbolic h]
            exact Hyperbolic.area_ge h hx0.le
          rw [annulusSpeed,hneg]
          exact Real.rpow_le_rpow_of_nonpos ha (hx.1.trans hw) (neg_nonpos.mpr hγ'.le)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ ha.le) (Real.rpow_nonneg ha.le _)
  have hlo : r * (2*r*Real.exp 2)^(-γ) ≤ annulusProfile m p K (2*r) d := by
    have hw : weight K (2*r) ≤ 2*r*Real.exp 2 :=
      (Spectral.weight_le_exp hk _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [mul_comm r K])) (by positivity))
    calc
      _ ≤ (2*r-d) * (2*r*Real.exp 2)^(-γ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ∫ _x in d..2*r, (2*r*Real.exp 2)^(-γ) := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hdR.le intervalIntegrable_const
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hdR.le]
          exact annulus_speed_continuous m p hk hd0 _
        intro x hx
        rw [annulusSpeed,hneg]
        exact Real.rpow_le_rpow_of_nonpos (weight_pos K hk _ (hd0.trans_le hx.1))
          (((weight_strictMono K hk).monotone hx.2).trans hw) (neg_nonpos.mpr hγ'.le)
  rw [le_div_iff₀ (annulus_profile_pos m p hk ha haR)]
  refine (mul_le_mul_of_nonneg_left hupper (by positivity)).trans (le_of_eq_of_le ?_ hlo)
  rw [div_mul_eq_mul_div,← Real.mul_rpow (by positivity) (by positivity),
    show c/(2*Real.exp 2)*(l/r) = (c*l)/(2*r*Real.exp 2) by field_simp,
    Real.div_rpow ha.le (by positivity),Real.rpow_neg ha.le,Real.rpow_neg (by positivity)]
  have hn := Real.rpow_pos_of_pos ha γ
  field_simp

theorem selected_source (h : TailControl f σ L) (hb : σ < b)
    (hN : 1 ≤ N) (hz : 0 < z) (hzb : z ≤ N*b) : |f z| ≤ N^L*f b := by
  have hb' := h.hz.trans_lt hb
  rw [abs_of_pos (h.hp _ hz)]
  refine (h.hm hz.le ((hb'.le.trans (le_mul_of_one_le_left hb'.le hN))) hzb).trans ?_
  have he := h.scale b hb (N*b) (le_mul_of_one_le_left hb'.le hN)
  rw [mul_div_cancel_right₀ _ hb'.ne'] at he
  exact (div_le_iff₀ (h.hp _ hb')).mp he

private theorem selected_height (hp : 1 < p) (hN : 1 ≤ N) (hb : 0 < b)
    (hz : 0 < z) (hzb : z ≤ N*b) : z ≤ N*b*(z/b)^(1/p) := by
  have hp' := zero_lt_one.trans hp
  have hN' := zero_lt_one.trans_le hN
  rcases le_total z b with h|h
  · have he := Real.self_le_rpow_of_le_one (div_nonneg hz.le hb.le)
      ((div_le_one hb).mpr h) ((div_le_iff₀ hp').mpr (by simpa using hp.le) : 1/p ≤ 1)
    exact ((div_le_iff₀ hb).mp he).trans
      (by
        rw [mul_comm _ b]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb.le hN) (by positivity))
  exact hzb.trans (le_mul_of_one_le_right (mul_pos hN' hb).le
    (Real.one_le_rpow ((one_le_div hb).mpr h) (by positivity)))

/-- The source and the inverse radius have been separated. This form can
be used both for bounded l·μ and on expanding rescaled balls. -/
theorem selected_gradient (hp : 1 < p) (hN : 1 ≤ N) (hA : 0 < A)
    (hb : 0 < b) (hz : 0 < z) (hzb : z ≤ N*b)
    (hl : 0 < l) (hK' : l*K ≤ 1)
    (hf : ∀ x > 0, 0 < f x)
    (hG : G ≤ A * (((l/4)⁻¹+K)*z + (N^L*f b)^(1/p)*z^(1/p))) :
    l*G ≤ A*(5*N+(N^L)^(1/p)) * (1+l*factor f p b) * b * (z/b)^(1/p) := by
  have hN' := zero_lt_one.trans_le hN
  have hf' := hf b hb
  have hμ : 0 < factor f p b := factor_pos hb hf
  have h1 : l*((l/4)⁻¹+K) ≤ 5 := by
    rw [mul_add,show l*(l/4)⁻¹ = 4 by field_simp]
    linarith
  have h2 : (N^L*f b)^(1/p)*z^(1/p) =
      (N^L)^(1/p) * (b*factor f p b) * (z/b)^(1/p) := by
    rw [factor_mul hp hb hf,Real.div_rpow hz.le hb.le,
      Real.mul_rpow (by positivity : 0 ≤ N^L) hf'.le,Real.mul_rpow hb.le hf'.le,one_div]
    have hn := Real.rpow_pos_of_pos hb p⁻¹
    field_simp
  have h3 : l*(((l/4)⁻¹+K)*z) ≤ 5*(N*b*(z/b)^(1/p)) := by
    rw [← mul_assoc]
    exact mul_le_mul h1 (selected_height hp hN hb hz hzb) hz.le (by norm_num)
  calc
    _ ≤ l*(A * (((l/4)⁻¹+K)*z + (N^L*f b)^(1/p)*z^(1/p))) :=
      mul_le_mul_of_nonneg_left hG hl.le
    _ = A * (l*(((l/4)⁻¹+K)*z) + l*((N^L)^(1/p)*(b*factor f p b)*(z/b)^(1/p))) := by
      rw [h2]
      ring
    _ ≤ A * (5*(N*b*(z/b)^(1/p)) + l*((N^L)^(1/p)*(b*factor f p b)*(z/b)^(1/p))) :=
      mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) hA.le
    _ = A*(5*N+(N^L)^(1/p)*(l*factor f p b))*b*(z/b)^(1/p) := by ring
    _ ≤ _ := by
      have ht : 5*N+(N^L)^(1/p)*(l*factor f p b) ≤
          (5*N+(N^L)^(1/p))*(1+l*factor f p b) := by
        linarith only [show 0 ≤ 5*N*(l*factor f p b) by positivity,
          show 0 ≤ (N^L)^(1/p) by positivity]
      rw [mul_assoc A _ (1+l*factor f p b)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hA.le) hb.le) (by positivity)

/-- Rescale the gradient and restrict to l·μ ≥ 1. -/
theorem expanded_gradient {C μ : ℝ} (hC : 0 < C)
    (hb : 0 < b) (hz : 0 < z) (hl : 0 < l) (hμ : 0 < μ) (hex : 1 ≤ l*μ)
    (he : l*G ≤ C*(1+l*μ)*b*(z/b)^(1/p)) :
    G / (b*μ) ≤ 2*C*(z/b)^(1/p) := by
  apply (div_le_iff₀ (mul_pos hb hμ)).mpr
  apply le_of_mul_le_mul_left _ hl
  refine he.trans ?_
  calc
    _ ≤ C*(2*(l*μ))*b*(z/b)^(1/p) := by
      gcongr
      linarith only [hex]
    _ = _ := by ring

end PLaplace.Selection
end

noncomputable section
namespace PLaplace.Selection
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.VolumeTransfer
open PLaplace.Dirichlet.Drop.Superlevel PLaplace.Normal.LocalData
open scoped Manifold ContDiff ENNReal NNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {X : Type*} [MetricSpace X] {u G : X → ℝ} {Ω : Set X} {x y : X}
  {m : ℕ} {K p r l γ σ L χ C a b Q B : ℝ} {f : ℝ → ℝ}

local instance selectedBorel : MeasurableSpace X := borel X
local instance selectedIsBorel : BorelSpace X := ⟨rfl⟩

/-- Charts for all nonnegative shifts, including the original equation. -/
def ShiftCharts (m : ℕ) (p χ C a b K : ℝ) (u G : X → ℝ) (f : ℝ → ℝ) (Ω : Set X) : Prop :=
  ∀ s ≥ 0,
    let F := fun z => G z / (u z+s)
    let v := fun z => -Real.log (u z+s)
    let g := fun t => f (t-s)
    ∀ x : X, 0 < F x → K ≤ F x → closedBall x (F x)⁻¹ ⊆ Ω →
      (∀ z ∈ closedBall x (F x)⁻¹, F z ≤ 2*F x) →
      (∀ z ∈ closedBall x (F x)⁻¹,
        1/(3*p) < correction p F v (source p expNeg g) x z → F x / 12 < F z) →
      AtScale (Fin m) p χ C a b K F v g x

/-- Local Riemannian and weak-equation data, with the model, atlas and
metric allowed to vary from term to term in a sequence. -/
def ManifoldData (m : ℕ) (p χ C a b K : ℝ) (u G : X → ℝ) (f : ℝ → ℝ) (Ω : Set X) : Prop :=
  IsOpen Ω ∧ (∀ z ∈ Ω, 0 < u z) ∧ ShiftCharts m p χ C a b K u G f Ω ∧
  ∃ (E H : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : TopologicalSpace H)
    (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless) (_ : ChartedSpace H X)
    (_ : IsManifold I ∞ X) (_ : RiemannianBundle (fun z : X ↦ TangentSpace I z))
    (_ : IsContMDiffRiemannianBundle I ∞ E (fun z : X ↦ TangentSpace I z))
    (_ : IsRiemannianManifold I X) (_ : CompleteSpace X) (_ : ConnectedSpace X),
    Module.finrank ℝ E = m+1 ∧
    BonnetMyers.ricciBoundedBelowOn (bundleMetric I X) Ω ((m:ℝ)*(-(K^2))) ∧
    ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ SmoothWeakOn I (dV I X) Ω p u f ∧
    G = fun z => ‖mgradient I u z‖

theorem ManifoldData.proper (h : ManifoldData m p χ C a b K u G f Ω) :
    ProperSpace X ∧ ContinuousOn u Ω ∧ ∀ z, 0 ≤ G z := by
  obtain ⟨_,_,_,E,H,e₁,e₂,e₃,h₁,I,hI,hX,hi,hg,hg',hm,hc,hd,_,_,hu,_,rfl⟩ := h
  exact ⟨properSpace_of_completeSpace I,hu.continuousOn,fun z => norm_nonneg _⟩

/-- Uniform shifted gradient estimate on varying manifolds. -/
theorem shifted_family (m : ℕ) (hp : 1 < p) (hχ : 1 < χ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) :
    ∃ A > 0, ∀ {X : Type*} [MetricSpace X] {K R B : ℝ} {u G : X → ℝ}
      {f : ℝ → ℝ} {Ω : Set X} {x : X}, ManifoldData m p χ C a b K u G f Ω →
      0 ≤ K → 0 < R → 0 ≤ B → ball x (2*R) ⊆ Ω →
      (∀ z ∈ ball x (2*R), |f (u z)| ≤ B) →
      ∀ z ∈ ball x R, G z ≤ A*((R⁻¹+K)*u z+B^(1/p)*(u z)^(1/p)) := by
  obtain ⟨A,hA,he⟩ := shifted (Fin m) hp ha hb hχ hC
  refine ⟨A,hA,?_⟩
  intro X _ K R B u G f Ω x h hK hR hB hsub hf
  obtain ⟨_,hpos,hch,E,H,e₁,e₂,e₃,h₁,I,hI,hX,hi,hg,hg',hm,hc,hd,_,_,hu,_,rfl⟩ := h
  have : ProperSpace X := properSpace_of_completeSpace I
  have : IsContinuousRiemannianBundle E (fun z : X ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun z : X ↦ TangentSpace I z)
  have huc := hu.mono hsub
  refine he hR hK hB (geodesic_ball_preconnected (I := I) x _) (fun z => ‖mgradient I u z‖) u f
    (continuousOn_norm_mgradient isOpen_ball huc) huc.continuousOn
    (fun _ _ => norm_nonneg _) (fun z hz => hpos z (hsub hz)) hf ?_
  intro s hs
  refine ⟨?_,fun z hz hk hball => hch s hs.le z hz hk (hball.trans hsub)⟩
  intro y r L hr hy hbound
  let v := fun z => -Real.log (u z+s)
  have hv (z : X) (hz : z ∈ closedBall y r) :
      MDifferentiableAt I 𝓘(ℝ) v z ∧ ‖mgradient I v z‖ ≤ L := by
    have hsum := add_pos (hpos z (hsub (hy hz))) hs
    have hu' := (huc.contMDiffAt (isOpen_ball.mem_nhds (hy hz))).mdifferentiableAt (by norm_num)
    have hder : HasDerivAt (fun t => -Real.log (t+s)) (-(u z+s)⁻¹) (u z) := by
      rw [← one_div]
      exact (((hasDerivAt_id' (u z)).add_const s).log hsum.ne').neg
    refine ⟨hder.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp z hu',?_⟩
    change ‖mgradient I ((fun t => -Real.log (t+s)) ∘ u) z‖ ≤ L
    rw [mgradient_comp_hasDerivAt hder hu',norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,
      abs_of_pos hsum,inv_mul_eq_div]
    exact hbound z hz
  exact gradient_distance_ball hr (fun z hz => (hv z hz).1) (fun z hz => (hv z hz).2)

/-- The inner sphere has radius reach·ℓ. -/
def reach (γ p Q B : ℝ) : ℝ :=
  min (1/8) (2*Q*(1+B)*((2:ℝ)^(2*γ))^(1/p))⁻¹

def gain (γ p Q B : ℝ) : ℝ :=
  min (1/2) ((reach γ p Q B/(2*Real.exp 2))^γ / 4)

theorem gain_pos (γ p : ℝ) (hQ : 0 < Q) (hB : 0 < B) : 0 < gain γ p Q B := by
  unfold gain reach
  positivity

/-- On a bounded-scale subsequence the small ball around the selected
maximum has a uniform positive floor, by integration of the first-order
bound. This is an intermediate estimate before annular comparison. -/
theorem bounded_scale_inner (h : ManifoldData m p χ C a b K u G f Ω)
    (hp : 1 < p) (hγ : 0 < γ) (hQ : 0 < Q) (hB : 0 < B)
    (hdom : closedBall y r ⊆ Ω) (hk : Pick u γ r y x l)
    (hf : ∀ s > 0, 0 < f s) (hlμ : l*factor f p (u x) ≤ B)
    (hG : ∀ z ∈ ball x (l/4), l*G z ≤
      Q*(1+l*factor f p (u x))*u x*(u z/u x)^(1/p)) :
    ∀ z ∈ closedBall x (reach γ p Q B*l), u x/2 ≤ u z := by
  obtain ⟨ho,hpos,_,E,H,e₁,e₂,e₃,h₁,I,hI,hX,hi,hg,hg',hm,hc,hd,_,_,hu,_,rfl⟩ := h
  let N := (2:ℝ)^(2*γ)
  let c := reach γ p Q B
  let T := Q*(1+B)*N^(1/p)
  have hc' : 0 < c := by unfold c reach; positivity
  have hcl : c*l < l/4 := by
    have he : c ≤ 1/8 := min_le_left _ _
    linarith only [hk.pos,mul_le_mul_of_nonneg_right he hk.pos.le]
  have hsub : closedBall x (c*l) ⊆ ball x (l/4) := closedBall_subset_ball hcl
  have hnear (z : X) (hz : z ∈ closedBall x (c*l)) :=
    hk.doubling hγ z (closedBall_subset_closedBall
      (by linarith only [hcl,hk.pos] : c*l ≤ l/2) hz)
  have hh (z : X) (hz : z ∈ closedBall x (c*l)) : z ∈ Ω :=
    hdom (ball_subset_closedBall (hnear z hz).1)
  have hμ : 0 < factor f p (u x) := factor_pos hk.val hf
  have hT : 0 < T := by unfold T N; positivity
  have hcT : c*T ≤ 1/2 := by
    have he : c ≤ (2*T)⁻¹ := by
      unfold c reach T N
      rw [← mul_assoc,← mul_assoc]
      exact min_le_right _ _
    rw [← one_div,le_div_iff₀ (by positivity)] at he
    linarith only [he]
  have hg0 (z : X) (hz : z ∈ closedBall x (c*l)) : ‖mgradient I u z‖ ≤ T*u x/l := by
    apply (le_div_iff₀ hk.pos).mpr
    rw [mul_comm]
    refine (hG z (hsub hz)).trans ?_
    have hr := (div_le_iff₀ hk.val).mpr (hnear z hz).2
    have hpow := Real.rpow_le_rpow (div_nonneg (hpos z (hh z hz)).le hk.val.le) hr
      (one_div_pos.mpr (zero_lt_one.trans hp)).le
    calc
      _ ≤ Q*(1+B)*u x*N^(1/p) := by
        have hb' := hk.val
        have hl' := hk.pos
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlμ) hQ.le) hb'.le) hpow
          (Real.rpow_nonneg (div_nonneg (hpos z (hh z hz)).le hb'.le) _) (by positivity)
      _ = _ := by unfold T; ring
  intro z hz
  have hmv := gradient_distance_ball (mul_pos hc' hk.pos)
    (fun w hw => (hu.contMDiffAt (ho.mem_nhds (hh w hw))).mdifferentiableAt (by norm_num))
    hg0 z hz
  rw [show c*l*(T*u x/l) = c*T*u x by have hl := hk.pos; field_simp] at hmv
  linarith only [(abs_le.mp hmv).1,mul_le_mul_of_nonneg_right hcT hk.val.le]

/-- Propagate the floor back to y, including the case where y itself
lies inside the small sphere. -/
theorem bounded_scale_floor (h : ManifoldData m p χ C a b K u G f Ω)
    (hm : 0 < m) (hp : 1 < p) (hγ : γ = (m:ℝ)/(p-1)) (hγ' : 0 < γ)
    (hK : 0 ≤ K) (hkr : r*K ≤ 1) (hr : 0 < r)
    (hQ : 0 < Q) (hB : 0 < B)
    (hdom : closedBall y (3*r) ⊆ Ω) (hk : Pick u γ r y x l)
    (hf : ∀ s > 0, 0 < f s) (hlμ : l*factor f p (u x) ≤ B)
    (hG : ∀ z ∈ ball x (l/4), l*G z ≤
      Q*(1+l*factor f p (u x))*u x*(u z/u x)^(1/p)) :
    gain γ p Q B * u x * (l/r)^γ ≤ u y := by
  have hsub : closedBall y r ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith only [hr])).trans hdom
  have hnear := bounded_scale_inner h hp hγ' hQ hB hsub hk hf hlμ hG
  let c := reach γ p Q B
  have hc : 0 < c := by unfold c reach; positivity
  have ha := mul_pos hc hk.pos
  rcases le_or_gt (dist y x) (c*l) with he|he
  · have hv := hnear y (mem_closedBall.mpr he)
    have hw : (l/r)^γ ≤ 1 := Real.rpow_le_one
      (div_nonneg hk.pos.le hr.le) ((div_le_one hr).mpr hk.le_radius) hγ'.le
    refine (mul_le_of_le_one_right (mul_nonneg (gain_pos γ p hQ hB).le hk.val.le) hw).trans ?_
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hk.val.le).trans
      (by linarith only [hv])
  obtain ⟨ho,hpos,_,E,H,e₁,e₂,e₃,h₁,I,hI,hX,hi,hg,hg',_,hc',hd,hdim,hRic,hu,hw,_⟩ := h
  have hn : 2 ≤ Module.finrank ℝ E := by omega
  have hm' : Module.finrank ℝ E - 1 = m := by omega
  have hxy := mem_ball.mp hk.interior
  have hyx := (dist_comm y x).trans_lt hxy
  have hyR : dist y x < 2*r := by linarith
  have hsub' : closedBall x (2*r) ⊆ Ω := by
    intro z hz
    exact hdom (mem_closedBall.mpr (by
      linarith only [mem_closedBall.mp hz,hxy,dist_triangle z x y]))
  have hs : (sphere x (c*l)).Nonempty := by
    obtain ⟨z,hz⟩ := intermediate_value_univ x y (f := fun w => dist w x)
      (continuous_id.dist continuous_const)
      (show c*l ∈ Icc (dist x x) (dist y x) by rw [dist_self]; exact ⟨ha.le,he.le⟩)
    exact ⟨z,mem_sphere.mpr hz⟩
  have hmin : u x/2 ≤ sInf (u '' sphere x (c*l)) := by
    apply le_csInf (hs.image u)
    rintro _ ⟨z,hz,rfl⟩
    exact hnear z (mem_closedBall.mpr (mem_sphere.mp hz).le)
  have hcmp := annulus_comparison_smooth x hn hp hK ha (he.trans hyR)
    (I := I) (by
      rw [hm']
      exact fun z hz => hRic z (hsub' (ball_subset_closedBall hz))) ho hsub' hu hw
    (fun z hz => hpos z (hsub' hz)) (fun z hz => hf _ (hpos z (hsub' (ball_subset_closedBall hz))))
    hs he hyR
  rw [hm'] at hcmp
  have hfrac := selected_annulus m hγ hγ' hr hK hkr hc hk.pos he hyx
  have hl := hk.pos
  refine le_trans ?_ ((mul_le_mul hmin hfrac (by positivity) ((half_pos hk.val).le.trans hmin)).trans hcmp)
  have hle : gain γ p Q B ≤ (c/(2*Real.exp 2))^γ / 4 := min_le_right _ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hk.val.le)
    (Real.rpow_nonneg (div_nonneg hk.pos.le hr.le) _)).trans_eq ?_
  ring

/-- Uniform estimates before any subsequence is taken. In particular the
constant Q is chosen before the manifold, source, height and radius. -/
theorem selected_controls (hm : 0 < m) (hp : 1 < p) (L : ℝ)
    (hχ : 1 < χ) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) :
    ∃ Q > 0, ∀ {X : Type*} [MetricSpace X] {u G : X → ℝ} {Ω : Set X} {x y : X}
      {K r l σ : ℝ} {f : ℝ → ℝ},
      ManifoldData m p χ C a b K u G f Ω → TailControl f σ L →
      0 < r → 0 ≤ K → r*K ≤ 1 → closedBall y (3*r) ⊆ Ω →
      let γ := (m:ℝ)/(p-1)
      Pick u γ r y x l → σ < u x →
      let μ := factor f p (u x)
      (∀ B > 0, l*μ ≤ B → gain γ p Q B * u x * (l/r)^γ ≤ u y) ∧
      (1 ≤ l*μ → ∀ z ∈ ball x (l/4), G z/(u x*μ) ≤ 2*Q*(u z/u x)^(1/p)) := by
  obtain ⟨A,hA,he⟩ := shifted_family m hp hχ hC ha hb
  let γ := (m:ℝ)/(p-1)
  have hγ : 0 < γ := div_pos (by exact_mod_cast hm) (sub_pos.mpr hp)
  let N := (2:ℝ)^(2*γ)
  have hN : 1 ≤ N := Real.one_le_rpow (by norm_num) (by positivity)
  have hN' := zero_lt_one.trans_le hN
  let Q := A*(5*N+(N^L)^(1/p))
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨Q,hQ,?_⟩
  intro X _ u G Ω x y K r l σ f h ht hr hK hkr hdom
  dsimp only
  intro hk hσ
  let μ := factor f p (u x)
  have hμ : 0 < μ := factor_pos hk.val ht.hp
  have hsub : closedBall y r ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith only [hr])).trans hdom
  have hbig (z : X) (hz : z ∈ ball x (2*(l/4))) : z ∈ Ω ∧ u z ≤ N*u x := by
    have hd := hk.doubling hγ z (mem_closedBall.mpr (by linarith only [mem_ball.mp hz]))
    exact ⟨hsub (ball_subset_closedBall hd.1),hd.2⟩
  have hf (z : X) (hz : z ∈ ball x (2*(l/4))) :=
    selected_source ht hσ hN (h.2.1 z (hbig z hz).1) (hbig z hz).2
  have hfb := ht.hp _ hk.val
  have hl := hk.pos
  have hg := he (B := N^L*f (u x)) h hK (by positivity : 0 < l/4)
    (by positivity) (fun z hz => (hbig z hz).1) hf
  have hkl := (mul_le_mul_of_nonneg_right hk.le_radius hK).trans hkr
  have hsmall (z : X) (hz : z ∈ ball x (l/4)) :=
    hbig z (ball_subset_ball (by linarith only [hl] : l/4 ≤ 2*(l/4)) hz)
  have hgrad (z : X) (hz : z ∈ ball x (l/4)) :
      l*G z ≤ Q*(1+l*μ)*u x*(u z/u x)^(1/p) :=
    selected_gradient hp hN hA hk.val (h.2.1 z (hsmall z hz).1) (hsmall z hz).2
      hl hkl ht.hp (hg z hz)
  exact ⟨fun B hB hlμ => bounded_scale_floor h hm hp rfl hγ hK hkr hr hQ hB
      hdom hk ht.hp hlμ hgrad,
    fun h1 z hz => expanded_gradient hQ hk.val (h.2.1 z (hsmall z hz).1)
      hl hμ h1 (hgrad z hz)⟩

open PLaplace.Intrinsic
open scoped InnerProductSpace

/-- The equation in original metric units. The source argument is
already normalized by the reference height. The length factor is μ. -/
structure ScaledSolution {X : Type*} [MetricSpace X] (V : X → ℝ × ℝ)
    (o : X) (m : ℕ) (p K μ r : ℝ) (f : ℝ → ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  H : Type
  [top : TopologicalSpace H]
  I : ModelWithCorners ℝ E H
  [bnd : I.Boundaryless]
  [chart : ChartedSpace H X]
  [manifold : IsManifold I ∞ X]
  [bundle : RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [smooth : IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [riemannian : IsRiemannianManifold I X]
  [complete : CompleteSpace X]
  [connected : ConnectedSpace X]
  dim : m = Module.finrank ℝ E - 1
  U : X → ℝ
  value : ∀ y, V y = (U y, ‖mgradient I U y‖ / μ)
  ric : BonnetMyers.ricciBoundedBelowOn (bundleMetric I X) (ball o (r/μ)) ((m:ℝ)*(-(K^2)))
  smoothU : ContMDiffOn I 𝓘(ℝ) 1 U (ball o (2*r/μ))
  weak : letI : MeasurableSpace X := borel X
         letI : BorelSpace X := ⟨rfl⟩
         VolumeTransfer.WeakOn I (dV I X) (ball o (2*r/μ)) p U (fun s => μ^p * f s)
  scaled : letI : MeasurableSpace X := borel X
           letI : BorelSpace X := ⟨rfl⟩
           ∀ φ : X → ℝ, Test I (ball o (2*r/μ)) φ →
             let F := fun z => ‖μ⁻¹ • mgradient I U z‖ ^ (p-2) *
               ⟪μ⁻¹ • mgradient I U z, μ⁻¹ • mgradient I φ z⟫_ℝ
             let H := fun z => f (U z) * φ z
             IntegrableOn F (ball o (2*r/μ)) (dV I X) ∧
             IntegrableOn H (ball o (2*r/μ)) (dV I X) ∧
               (∫ z in ball o (2*r/μ), F z ∂dV I X) =
                 ∫ z in ball o (2*r/μ), H z ∂dV I X

theorem ManifoldData.rescale (h : ManifoldData m p χ C a b K u G f Ω)
    (hp : 1 < p) (hf : ∀ s > 0, 0 < f s) (hr : 0 < r) (hx : 0 < u x)
    (hsub : ball x (2*r/factor f p (u x)) ⊆ Ω) :
    let μ := factor f p (u x)
    Nonempty (ScaledSolution (fun z => (u z / u x, G z / (u x * μ))) x m p K μ r
      (normalized f (u x))) := by
  obtain ⟨ho,_,_,E,H,e₁,e₂,e₃,h₁,I,hI,hX,hi,hg,hg',hm,hc,hd,hdim,hRic,hu,hw,rfl⟩ := h
  let μ := factor f p (u x)
  have hμ : 0 < μ := factor_pos hx hf
  have hs : ball x (r/μ) ⊆ Ω :=
    (ball_subset_ball (div_le_div_of_nonneg_right (by linarith only [hr] : r ≤ 2*r) hμ.le)).trans hsub
  have hw' := (extend_dV hw ho hp hu).mono hsub
  have hgrad (z : X) : ‖mgradient I ((u x)⁻¹ • u) z‖ = ‖mgradient I u z‖ / u x := by
    rw [mgradient_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
      inv_mul_eq_div]
  have hdt : ContDiff ℝ 1 (fun t : ℝ => (u x)⁻¹ * t) := contDiff_const.mul contDiff_id
  refine ⟨{
    E := E
    H := H
    I := I
    dim := by omega
    U := (u x)⁻¹ • u
    value := ?_
    ric := fun z hz => hRic z (hs hz)
    smoothU := hdt.contMDiff.comp_contMDiffOn (hu.mono hsub)
    weak := weak_height hw' hp hf hx
    scaled := weak_scaled hw' hp hf hx }⟩
  intro z
  rw [hgrad,div_div,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]

section Family

variable {Y : ℕ → Type*} [∀ j, MetricSpace (Y j)]
  {U W : ∀ j, Y j → ℝ} {O : ∀ j, Set (Y j)} {y₀ : ∀ j, Y j}
  {κ D ρ τ : ℕ → ℝ} {F : ℕ → ℝ → ℝ}

def scaledBalls (x : ∀ j, Y j) (μ : ℕ → ℝ) (j k : ℕ) : Set (Y j) :=
  {z | μ j * dist z (x j) ≤ (k:ℝ)}

def scaledPair (U W : ∀ j, Y j → ℝ) (x : ∀ j, Y j) (μ : ℕ → ℝ) (j : ℕ) (z : Y j) :
    ℝ × ℝ := (U j z / U j (x j), W j z / (U j (x j) * μ j))

set_option maxHeartbeats 1000000 in
/-- The bounded alternative is eliminated, giving the height and
gradient estimates on the entire expanding ball, and hence the
compactness bounds on each fixed ball in continuation. -/
theorem expanding_selection (hm : 0 < m) (hp : 1 < p)
    (hχ : 1 < χ) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ j, ManifoldData m p χ C a b (κ j) (U j) (W j) (F j) (O j))
    (ht : ∀ j, TailControl (F j) (τ j) L)
    (hr : ∀ j, 0 < ρ j) (hK : ∀ j, 0 ≤ κ j) (hD : ∀ j, 0 ≤ D j)
    (hrb : ∀ j, ρ j * (κ j + D j) ≤ 1)
    (hdom : ∀ j, closedBall (y₀ j) (3*ρ j) ⊆ O j)
    (hlo : ∀ j, ∀ s ∈ Ioc 0 (τ j), factor (F j) p s ≤ D j)
    (hfail : Tendsto (fun j => ρ j * factor (F j) p (U j (y₀ j))) atTop atTop) :
    ∃ (x : ∀ j, Y j) (ℓ : ℕ → ℝ) (A : ℝ), 0 < A ∧
      let γ := (m:ℝ)/(p-1)
      let μ := fun j => factor (F j) p (U j (x j))
      let T := fun j => Real.sqrt (ℓ j*μ j)
      (∀ j, Pick (U j) γ (ρ j) (y₀ j) (x j) (ℓ j)) ∧
      Tendsto (fun j => ℓ j * μ j) atTop atTop ∧ Tendsto T atTop atTop ∧
      Tendsto (fun j => κ j / μ j) atTop (𝓝 0) ∧ Tendsto (fun j => D j / μ j) atTop (𝓝 0) ∧
      (∀ j, (scaledPair U W x μ j (x j)).1 = 1) ∧
      Tendsto (fun j => (1 - (T j)⁻¹) ^ (-(2*γ))) atTop (𝓝 1) ∧
      (∀ᶠ j in atTop, ∀ z : Y j, μ j * dist z (x j) ≤ T j / 2 →
        z ∈ O j ∧ (scaledPair U W x μ j z).1 ∈ Ioc 0 ((1-(T j)⁻¹)^(-(2*γ))) ∧
        (scaledPair U W x μ j z).2 ∈ Icc 0 (A * (scaledPair U W x μ j z).1 ^ (1/p))) ∧
      Continuation.Bounds (scaledBalls x μ) (scaledPair U W x μ) 1 p A := by
  have : ∀ j, ProperSpace (Y j) := fun j => (h j).proper.1
  let γ := (m:ℝ)/(p-1)
  have hγ : 0 < γ := div_pos (by exact_mod_cast hm) (sub_pos.mpr hp)
  have hsub (j : ℕ) : closedBall (y₀ j) (ρ j) ⊆ O j :=
    (closedBall_subset_closedBall (by linarith only [hr j])).trans (hdom j)
  have hy (j : ℕ) := (h j).2.1 _ (hsub j (mem_closedBall_self (hr j).le))
  have hc (j : ℕ) := (h j).proper.2.1.mono (hsub j)
  have hmon (j : ℕ) : MonotoneOn (F j) (Ioi 0) := (ht j).hm.mono Ioi_subset_Ici_self
  obtain ⟨x,ℓ,hpick,halt⟩ := Selection.select hp hγ hr hK hD hrb hy hc
    (fun j => (ht j).hp) hmon hfail
  let μ := fun j => factor (F j) p (U j (x j))
  let T := fun j => Real.sqrt (ℓ j*μ j)
  have hμ (j : ℕ) : 0 < μ j := factor_pos (hpick j).val (ht j).hp
  have hrK (j : ℕ) := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hD j))
    (hr j).le).trans (hrb j)
  have hrD (j : ℕ) := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hK j))
    (hr j).le).trans (hrb j)
  have hτ : ∀ᶠ j in atTop, τ j < U j (x j) :=
    (above_threshold hr hy hrD hlo hfail).mono (fun j hj => hj.trans_le ((hpick j).height hγ))
  obtain ⟨Q,hQ,hbound⟩ := selected_controls hm hp L hχ hC ha hb
  have hsel (j : ℕ) (hj : τ j < U j (x j)) :=
    hbound (h j) (ht j) (hr j) (hK j) (hrK j) (hdom j) (hpick j) hj
  rcases halt with ⟨B,hB,ψ,hψ,hsmall,hbad⟩|⟨hex,hT,hK',hD',hcenter,hupp,hball⟩
  · obtain ⟨j,hj,hj'⟩ := ((hψ.tendsto_atTop.eventually hτ).and
      (hbad (gain γ p Q B) (gain_pos γ p hQ hB))).exists
    exact (hj'.not_ge ((hsel _ hj).1 B hB (hsmall j))).elim
  have hres : ∀ᶠ j in atTop, ∀ z : Y j, μ j * dist z (x j) ≤ T j / 2 →
      z ∈ O j ∧ (scaledPair U W x μ j z).1 ∈ Ioc 0 ((1-(T j)⁻¹)^(-(2*γ))) ∧
      (scaledPair U W x μ j z).2 ∈ Icc 0 (2*Q * (scaledPair U W x μ j z).1 ^ (1/p)) := by
    filter_upwards [hτ,hex.eventually (eventually_ge_atTop 1),
      hT.eventually (eventually_gt_atTop 2),hball] with j hj h1 h2 hb'
    intro z hz
    change 2 < T j at h2
    have ht2 : T j ^ 2 = ℓ j * μ j := Real.sq_sqrt (mul_pos (hpick j).pos (hμ j)).le
    have hz' : z ∈ ball (x j) (ℓ j/4) := by
      apply mem_ball.mpr
      apply lt_of_mul_lt_mul_left _ (hμ j).le
      linarith only [hz,ht2,mul_lt_mul_of_pos_right h2 (by linarith : 0 < T j)]
    obtain ⟨hy',hh⟩ := hb' z (hz.trans (half_le_self (by linarith only [h2] : 0 ≤ T j)))
    have hzΩ := hsub j (ball_subset_closedBall hy')
    exact ⟨hzΩ,⟨div_pos ((h j).2.1 z hzΩ) (hpick j).val,hh⟩,
      div_nonneg ((h j).proper.2.2 z) (mul_pos (hpick j).val (hμ j)).le,
      (hsel j hj).2 h1 z hz'⟩
  refine ⟨x,ℓ,2*Q,by positivity,hpick,hex,hT,hK',hD',hcenter,hupp,hres,
    zero_lt_one,hp,by positivity,?_,?_⟩
  · intro j k
    exact ⟨x j,by simp [scaledBalls]⟩
  intro k e he
  filter_upwards [hres,hT.eventually (eventually_ge_atTop (2*(k:ℝ))),
    hupp.eventually (gt_mem_nhds (lt_add_of_pos_right 1 he))] with j hj htj hε
  intro z hz
  change μ j * dist z (x j) ≤ (k:ℝ) at hz
  change 2*(k:ℝ) ≤ T j at htj
  obtain ⟨_,h0,hgrad⟩ := hj z (by linarith only [hz,htj])
  exact ⟨⟨h0.1,h0.2.trans (le_of_lt hε)⟩,hgrad⟩


omit [∀ j, MetricSpace (Y j)] in
theorem bounds_subsequence {B : (j : ℕ) → ℕ → Set (Y j)}
    {V : (j : ℕ) → Y j → ℝ × ℝ} (h : Continuation.Bounds B V a p C)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Continuation.Bounds (X := fun j => Y (ψ j)) (fun j => B (ψ j))
      (fun j => V (ψ j)) a p C :=
  ⟨h.ha,h.hp,h.hC,fun j => h.center (ψ j),
    fun k e he => hψ.tendsto_atTop.eventually (h.local_bound k e he)⟩

set_option maxHeartbeats 900000 in
/-- The selected weak equations, compactness of normalized sources, and
the bounds for continuation hold along a single subsequence. -/
theorem compact_selection {β A₀ : ℝ} (hm : 0 < m) (hp : 1 < p)
    (hχ : 1 < χ) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ j, ManifoldData m p χ C a b (κ j) (U j) (W j) (F j) (O j))
    (ht : ∀ j, TailControl (F j) (τ j) L)
    (hr : ∀ j, 0 < ρ j) (hK : ∀ j, 0 ≤ κ j) (hD : ∀ j, 0 ≤ D j)
    (hrb : ∀ j, ρ j * (κ j + D j) ≤ 1)
    (hdom : ∀ j, closedBall (y₀ j) (3*ρ j) ⊆ O j)
    (hlo : ∀ j, ∀ s ∈ Ioc 0 (τ j), factor (F j) p s ≤ D j)
    (hβ : 0 < β) (hA₀ : 1 ≤ A₀)
    (hratio : ∀ j, ∀ s > τ j, ∀ t ≥ s,
      Scale.H (F j) p t / Scale.H (F j) p s ≤ A₀ * (t / s)^β)
    (hfail : Tendsto (fun j => ρ j * factor (F j) p (U j (y₀ j))) atTop atTop) :
    ∃ (x : ∀ j, Y j) (ℓ : ℕ → ℝ) (A : ℝ), 0 < A ∧
      let γ := (m:ℝ)/(p-1)
      let μ := fun j => factor (F j) p (U j (x j))
      let T := fun j => Real.sqrt (ℓ j*μ j)
      (∀ j, Pick (U j) γ (ρ j) (y₀ j) (x j) (ℓ j)) ∧
      Tendsto (fun j => ℓ j * μ j) atTop atTop ∧ Tendsto T atTop atTop ∧
      Tendsto (fun j => κ j / μ j) atTop (𝓝 0) ∧ Tendsto (fun j => D j / μ j) atTop (𝓝 0) ∧
      (∀ j, (scaledPair U W x μ j (x j)).1 = 1) ∧
      Tendsto (fun j => (1 - (T j)⁻¹) ^ (-(2*γ))) atTop (𝓝 1) ∧
      Continuation.Bounds (scaledBalls x μ) (scaledPair U W x μ) 1 p A ∧
      (∀ r > 0, ∃ N : ℕ, ∀ᶠ j in atTop,
        ball (x j) (2*r/μ j) ⊆ scaledBalls x μ j N ∧
        Nonempty (ScaledSolution (scaledPair U W x μ j) (x j) m p (κ j) (μ j) r
          (normalized (F j) (U j (x j))))) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun j => τ (ψ j) / U (ψ j) (x (ψ j))) atTop (𝓝 0) ∧
        Continuation.Bounds (X := fun j => Y (ψ j)) (fun j => scaledBalls x μ (ψ j))
          (fun j => scaledPair U W x μ (ψ j)) 1 p A ∧
        ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ MonotoneOn g (Ici 0) ∧ SourceLip g ∧
          g 1 = 1 ∧ (∀ s > 0, 0 < g s) ∧ TendstoLocallyUniformlyOn
            (fun j => normalized (F (ψ j)) (U (ψ j) (x (ψ j)))) g atTop (Ioi 0) := by
  obtain ⟨x,ℓ,A,hA,hpick,hex,hT,hκ,hD',hcenter,hupp,hball,hB⟩ :=
    expanding_selection hm hp hχ hC ha hb h ht hr hK hD hrb hdom hlo hfail
  let μ := fun j => factor (F j) p (U j (x j))
  let T := fun j => Real.sqrt (ℓ j*μ j)
  have hμ (j : ℕ) : 0 < μ j := factor_pos (hpick j).val (ht j).hp
  have hrD (j : ℕ) := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hK j))
    (hr j).le).trans (hrb j)
  have hlD (j : ℕ) := (mul_le_mul_of_nonneg_right (hpick j).le_radius (hD j)).trans (hrD j)
  obtain ⟨ψ,hψ,hσ,hg⟩ :=
    expanding_sources hp hβ hA₀ (fun j => (hpick j).pos) (fun j => (hpick j).val)
      hD hlD ht hlo (fun j s hs hle => hratio j s hs _ hle) hex
  refine ⟨x,ℓ,A,hA,hpick,hex,hT,hκ,hD',hcenter,hupp,hB,?_,
    ψ,hψ,hσ,bounds_subsequence hB hψ,hg⟩
  intro r hr'
  obtain ⟨N,hN⟩ := exists_nat_gt (2*r)
  refine ⟨N,?_⟩
  filter_upwards [hball,hT.eventually (eventually_ge_atTop (4*r))] with j hj hlarge
  have hin (z : Y j) (hz : z ∈ ball (x j) (2*r/μ j)) :
      μ j * dist z (x j) < 2*r := by
    rw [mul_comm]
    exact (lt_div_iff₀ (hμ j)).mp (mem_ball.mp hz)
  refine ⟨fun z hz => ((hin z hz).trans hN).le,
    (h j).rescale hp (ht j).hp hr' (hpick j).val ?_⟩
  intro z hz
  change 4*r ≤ T j at hlarge
  have hs : μ j * dist z (x j) ≤ T j/2 := by linarith only [hin z hz,hlarge]
  exact (hj z hs).1

end Family
end PLaplace.Selection
end
