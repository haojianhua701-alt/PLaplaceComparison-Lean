module

public import DropSpace
public import DropDual
public import DropEnergy

/-! # Energy tests in the Hilbert realization of the Dirichlet form -/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop
open Set Filter Topology MeasureTheory

open scoped InnerProductSpace

variable {X E V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {h W : X → ℝ} {D : X → E} {B C χ : ℝ}

structure Source (μ : Measure X) (h : X → ℝ) : Prop where
  integral : Integrable h μ
  one : ∫ x, h x ∂μ = 1
  nonneg : 0 ≤ᵐ[μ] h
  bounded : ∃ L, ∀ᵐ x ∂μ, ‖h x‖ ≤ L

namespace Space

variable {A : Space μ E V} {u : V} {η β δ : ℝ}
  (hh : Source μ h) (hs : A.Solution h u)

include hh hs in
theorem sign :
    ∀ᵐ x ∂μ, 0 ≤ A.val u x ∧ (A.val u x = 0 → A.grad u x = 0) := by
  obtain ⟨v,hv⟩ := A.negative u
  let f := fun x => if A.val u x ≤ 0 then A.val u x ^ 2 + ‖A.grad u x‖ ^ 2 else 0
  have he : A.form u v =ᵐ[μ] f := by
    filter_upwards [hv] with x hx
    unfold form integrand f
    rw [hx.1,hx.2]
    by_cases h0 : A.val u x ≤ 0
    · rw [ite_eq_left h0,ite_eq_left h0,min_eq_left h0,real_inner_self_eq_norm_sq,pow_two (A.val u x)]
    rw [ite_eq_right h0,ite_eq_right h0,min_eq_right (le_of_not_ge h0),inner_zero_right,
      mul_zero,add_zero]
  have hi : Integrable f μ := (A.hi u v).congr he
  have hle : (∫ x, f x ∂μ) ≤ 0 := by
    rw [← integral_congr_ae he,hs v]
    apply integral_nonpos_of_ae
    filter_upwards [hh.nonneg,hv] with x hx hx'
    rw [hx'.1]
    exact mul_nonpos_of_nonneg_of_nonpos hx (min_le_right _ _)
  filter_upwards [negative_part (P := A.val u) (G := fun x => ‖A.grad u x‖) hi hle] with x hx
  exact ⟨hx.1,fun h0 => norm_eq_zero.mp (hx.2 h0)⟩

include hh hs in
theorem test_weight (hη : 0 < η) (hδ : 0 < δ) :
    let f := fun x => weight η δ (A.val u x) * ‖A.grad u x‖ ^ 2
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ δ^(-η)/η := by
  have hnn := sign hh hs
  let F := fun t => δ^(-η) - (t+δ)^(-η)
  let F' := fun t => η * weight η δ t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (F' t) t := by
    have hv := ((hasDerivAt_id' t).add_const δ).rpow_const (p := -η)
      (Or.inl (add_pos_of_nonneg_of_pos ht hδ).ne')
    refine (hv.const_sub (δ^(-η))).congr_deriv ?_
    unfold F' weight
    change -(1 * (-η) * (t+δ)^(-η-1)) = _
    rw [show -η-1 = -(1+η) by ring]
    ring
  have hb (t : ℝ) (ht : 0 ≤ t) : |F' t| ≤ F' 0 := by
    unfold F' weight
    rw [zero_add, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ
      (le_add_of_nonneg_left ht) (by linarith)) hη.le
  obtain ⟨v,hv⟩ := A.compose u (hnn.mono fun _ hx => hx.1) F F'
    (by simp [F]) hd ⟨_,hb⟩
  let f := fun x => weight η δ (A.val u x) * ‖A.grad u x‖ ^ 2
  have hl : ∀ᵐ x ∂μ, η*f x ≤ A.form u v x := by
    filter_upwards [hnn,hv] with x hx hx'
    have ht := hx.1
    have hn : 0 ≤ F (A.val u x) := sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos hδ (le_add_of_nonneg_left ht) (neg_nonpos.mpr hη.le))
    rw [form,integrand,hx'.1,hx'.2,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact (mul_assoc η (weight η δ (A.val u x)) (‖A.grad u x‖^2)).ge.trans
      (le_add_of_nonneg_left (mul_nonneg ht hn))
  have hfm : AEStronglyMeasurable f μ :=
    (((A.hm u).add_const δ).pow_const (-(1+η))).aestronglyMeasurable.mul
      ((A.hg u).pow 2)
  have hi : Integrable f μ := by
    apply ((A.hi u v).const_mul η⁻¹).mono' hfm
    filter_upwards [hnn,hl] with x hx hx'
    have ht := hx.1
    have hfx : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg (add_nonneg ht hδ.le) _)
      (sq_nonneg _)
    rw [Real.norm_of_nonneg hfx,le_inv_mul_iff₀ hη]
    exact hx'
  have hj := integral_mono_ae (hi.const_mul η) (A.hi u v) hl
  change (∫ x, η*f x ∂μ) ≤ ∫ x, A.form u v x ∂μ at hj
  rw [integral_const_mul,hs v] at hj
  refine ⟨hi,(le_div_iff₀' hη).mpr (hj.trans ?_)⟩
  by_cases hv' : Integrable (fun x => h x * A.val v x) μ
  · have hm := integral_mono_ae hv' (hh.integral.mul_const (δ^(-η))) (by
      filter_upwards [hh.nonneg,hnn,hv] with x hx h0 h1
      rw [h1.1]
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg (add_nonneg h0.1 hδ.le) _)) hx)
    rwa [integral_mul_const,hh.one,one_mul] at hm
  rw [integral_undef hv']
  positivity

include hh hs in
theorem power_bounds (hS : A.Sobolev χ C) :
    PowerBounds μ χ C (A.val u) (fun x => ‖A.grad u x‖) := by
  intro η hη hη' δ hδ
  have hdp := hδ.1
  obtain ⟨hi,he⟩ := test_weight hh hs hη hdp
  refine ⟨hi,he,?_⟩
  let β := (1-η)/2
  have hβ : 0 < β := half_pos (sub_pos.mpr hη')
  have hnn := sign hh hs
  let F' := fun t => β*(t+δ)^(β-1)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (z β δ) (F' t) t := by
    have hv := ((hasDerivAt_id' t).add_const δ).rpow_const (p := β)
      (Or.inl (add_pos_of_nonneg_of_pos ht hdp).ne')
    exact (hv.sub_const (δ^β)).congr_deriv (by unfold F'; ring)
  have hb (t : ℝ) (ht : 0 ≤ t) : |F' t| ≤ F' 0 := by
    unfold F'
    rw [zero_add,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hdp
      (le_add_of_nonneg_left ht) (by unfold β; linarith)) hβ.le
  obtain ⟨v,hv⟩ := A.compose u (hnn.mono fun _ hx => hx.1) (z β δ) F'
    (by simp [z]) hd ⟨_,hb⟩
  have hz : (fun x => |A.val v x| ^ (2*χ)) =ᵐ[μ]
      (fun x => z β δ (A.val u x) ^ (2*χ)) := by
    filter_upwards [hnn,hv] with x hx hx'
    rw [hx'.1,abs_of_nonneg (z_nonneg hdp hβ hx.1)]
  have hE : A.form v v =ᵐ[μ] fun x =>
      z β δ (A.val u x)^2 + β^2 * (weight η δ (A.val u x) * ‖A.grad u x‖^2) := by
    filter_upwards [hnn,hv] with x hx hx'
    have ht := add_nonneg hx.1 hdp.le
    rw [A.diagonal,hx'.1,hx'.2,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    unfold F' weight
    rw [mul_pow,← Real.rpow_mul_natCast ht,
      show (β-1)*((2:ℕ):ℝ) = -(1+η) by unfold β; norm_num; ring,mul_assoc]
  obtain ⟨hz',hle⟩ := hS v
  rw [integral_congr_ae hz,← A.total v,integral_congr_ae hE] at hle
  exact ⟨hz'.congr hz,hle⟩


/-- H¹ data on the domain. The last field is the zero-trace rule for
the minimum of a zero-boundary function and a nonnegative H¹ function.
The scaled gradient of W is D. -/
structure Local (A : Space μ E V) (W : X → ℝ) (D : X → E) : Prop where
  hm : Measurable W
  int : Integrable W μ
  pair : ∀ v, Integrable (integrand (A.val v) (A.grad v) W D) μ
  trunc : ∀ m : ℝ, W ≤ᵐ[μ] (fun _ => m) → ∀ v, ∀ τ : ℝ, 0 < τ →
    ∃ w, ∀ᵐ x ∂μ, A.val w x = min (A.val v x) (τ*(m-W x)) ∧
      A.grad w x = if τ*(m-W x) < A.val v x then (-τ) • D x else A.grad v x

def Subsolution (A : Space μ E V) (W : X → ℝ) (D : X → E) : Prop :=
  ∀ v, 0 ≤ᵐ[μ] A.val v → ∫ x, integrand (A.val v) (A.grad v) W D x ∂μ ≤ 0


/-- Approximation by nonnegative compactly supported tests in the energy
norm. Here S can be the image of the smooth compactly supported functions. -/
def DenseTests (A : Space μ E V) (S : Set V) : Prop :=
  ∀ v, 0 ≤ᵐ[μ] A.val v → v ∈ closure {w | w ∈ S ∧ 0 ≤ᵐ[μ] A.val w}

private theorem cross_bound (τ : ℝ) (u v w : ℝ) (a b d : E) :
    2*τ * ((u*w+⟪a,d⟫_ℝ) - (v*w+⟪b,d⟫_ℝ)) ≤
    u^2+‖a‖^2 - 2*(u*v+⟪a,b⟫_ℝ) + (v^2+‖b‖^2) + τ^2*(w^2+‖d‖^2) := by
  have h := sq_nonneg ‖a-b-τ • d‖
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_smul_right,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
  linarith only [h,sq_nonneg (u-v-τ*w)]

/-- A weak inequality tested only on a dense core extends to the
Dirichlet space by polarization. No linearity of pointwise choices
of representatives is needed. -/
theorem extend_subsolution {S : Set V} (hW : A.Local W D)
    (hE : Integrable (fun y => W y ^ 2 + ‖D y‖ ^ 2) μ)
    (hd : A.DenseTests S)
    (hw : ∀ v ∈ S, 0 ≤ᵐ[μ] A.val v → ∫ y, integrand (A.val v) (A.grad v) W D y ∂μ ≤ 0) :
    A.Subsolution W D := by
  intro v hv
  let P := fun u => integrand (A.val u) (A.grad u) W D
  let p := ∫ y, P v y ∂μ
  let e := ∫ y, W y ^ 2 + ‖D y‖ ^ 2 ∂μ
  change p ≤ 0
  by_contra! hp
  let τ := p / (|e|+1)
  have ht : 0 < τ := by unfold τ; positivity
  have hclosed : IsClosed {u : V | 2*τ*p ≤ ‖v-u‖^2 + τ^2*e} :=
    isClosed_le continuous_const
      (((continuous_const.sub continuous_id).norm.pow 2).add continuous_const)
  have hsub : {u | u ∈ S ∧ 0 ≤ᵐ[μ] A.val u} ⊆ {u : V | 2*τ*p ≤ ‖v-u‖^2 + τ^2*e} := by
    intro u hu
    have h1 : Integrable (A.form v v) μ := A.hi v v
    have h2 : Integrable (A.form v u) μ := A.hi v u
    have h3 : Integrable (A.form u u) μ := A.hi u u
    have h4 := h1.sub (h2.const_mul 2)
    have h5 := h4.add h3
    have hv' : Integrable (P v) μ := hW.pair v
    have hu' : Integrable (P u) μ := hW.pair u
    have hh := integral_mono_ae ((hv'.sub hu').const_mul (2*τ)) (h5.add (hE.const_mul (τ^2))) (by
      filter_upwards with y
      simp only [Pi.add_apply,Pi.sub_apply,A.diagonal]
      exact cross_bound _ _ _ _ _ _ _)
    rw [integral_const_mul,integral_sub' hv' hu',integral_add' h5 (hE.const_mul _),
      integral_add' h4 h3,integral_sub' h1 (h2.const_mul _),integral_const_mul,
      integral_const_mul,A.total,A.total,show (∫ y, A.form v u y ∂μ) = ⟪v,u⟫_ℝ from A.norm v u,
      ← norm_sub_sq_real] at hh
    have hn : (∫ y, P u y ∂μ) ≤ 0 := hw u hu.1 hu.2
    exact (mul_le_mul_of_nonneg_left (show p ≤ p - (∫ y, P u y ∂μ) by linarith only [hn]) (by positivity : 0 ≤ 2*τ)).trans hh
  have hle : 2*τ*p ≤ ‖v-v‖^2 + τ^2*e := closure_minimal hsub hclosed (hd v hv)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hle
  have he : τ * (|e|+1) = p := div_mul_cancel₀ _ (by positivity)
  have he' := mul_le_mul_of_nonneg_left (le_abs_self e) ht.le
  have hsmall : τ*e < 2*p := by linarith only [ht,hp,he,he']
  linarith only [hle,mul_lt_mul_of_pos_left hsmall ht]

variable [IsProbabilityMeasure μ]

include hh hs in
theorem average {m d : ℝ}
    (hW : A.Local W D) (hw : A.Subsolution W D)
    (hd : d ≤ ∫ x, A.val u x ∂μ) (hm : 0 ≤ m) (hu : W ≤ᵐ[μ] (fun _ => m)) :
    (∫ x, h x * W x ∂μ) ≤ (1-d)*m := by
  obtain ⟨L,hL⟩ := hh.bounded
  have hiW := hW.int.bdd_mul hh.integral.aestronglyMeasurable hL
  have hi := (A.integrable u).1
  have hJ : Integrable (fun x => h x * (m-W x)) μ :=
    ((integrable_const m).sub hW.int).bdd_mul hh.integral.aestronglyMeasurable hL
  have hp := sign hh hs
  apply dual_average hi hh.integral hh.one hiW (hW.pair u)
    (hw u (hp.mono fun _ hx => hx.1)) hd hm
  apply duality (V := fun x => m-W x) (A.hm u) (measurable_const.sub hW.hm)
    ((hi.const_mul m).sub (hW.pair u))
  · filter_upwards [hp] with x hx
    refine ⟨hx.1,fun hz => ?_⟩
    simp [integrand,hz,hx.2 hz]
  intro τ hτ
  obtain ⟨v,hv⟩ := hW.trunc m hu u τ hτ
  refine ⟨A.form u v,A.hi u v,?_,?_⟩
  · rw [hs v,← integral_const_mul]
    apply integral_mono_ae ((A.integrable v).1.bdd_mul hh.integral.aestronglyMeasurable hL)
      (hJ.const_mul τ)
    filter_upwards [hv,hh.nonneg] with x hx hn
    rw [hx.1,mul_left_comm τ]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hn
  filter_upwards [hv] with x hx
  unfold form integrand
  rw [hx.1,hx.2]
  by_cases ht : τ*(m-W x) < A.val u x
  · simp only [ite_eq_left ht,min_eq_right ht.le,real_inner_smul_right,Pi.sub_apply]
    ring
  simp only [ite_eq_right ht,min_eq_left (le_of_not_gt ht),real_inner_self_eq_norm_sq,← pow_two]
  positivity

include hh hs in
theorem cutoff_mass {ξ : V} (hξ : ∀ᵐ x ∂μ, A.val ξ x ≤ 1 ∧ ‖A.grad ξ x‖ ≤ B)
    (he : ∀ᵐ x ∂μ, h x * A.val ξ x = h x) :
    1 ≤ (∫ x, A.val u x ∂μ) + B * ∫ x, ‖A.grad u x‖ ∂μ := by
  obtain ⟨hi,hG⟩ := A.integrable u
  rw [← hh.one,← integral_congr_ae (show (fun x => h x * A.val ξ x) =ᵐ[μ] h from he),
    ← hs ξ,← integral_const_mul,← integral_add hi (hG.const_mul B)]
  apply integral_mono_ae (A.hi u ξ) (hi.add (hG.const_mul B))
  filter_upwards [hξ,sign hh hs] with x hx hp
  apply add_le_add (mul_le_of_le_one_right hp.1 hx.1)
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hx.2
    (norm_nonneg _)).trans_eq (mul_comm _ _))

end Space

/-- Normalized restriction to a measurable neighborhood. -/
theorem local_source [IsProbabilityMeasure μ] {U : Set X} (hm : MeasurableSet U)
    (hp : 0 < μ.real U) :
    ∃ h, Source μ h ∧ ∀ x ∉ U, h x = 0 := by
  let h := U.indicator fun _ => (μ.real U)⁻¹
  refine ⟨h,⟨(integrable_const _).indicator hm,?_,?_,?_⟩,fun x hx => indicator_of_notMem hx _⟩
  · unfold h
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_inv_cancel₀ hp.ne']
  · filter_upwards with x
    change 0 ≤ h x
    unfold h
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (inv_pos.mpr hp).le
    rw [indicator_of_notMem hx]
  refine ⟨‖(μ.real U)⁻¹‖,?_⟩
  filter_upwards with x
  unfold h
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx,norm_zero]
  exact norm_nonneg _

namespace Space

/-- Uniform center drop on a normalized ball. The constants are independent
of the Hilbert model, the ball, its center, the subsolution and its bound. -/
theorem center (hχ : 1 < χ) (hC : 0 < C) (B : ℝ) :
    ∃ θ ∈ Ioc (0:ℝ) 1, ∀ {X E V : Type*} [MeasurableSpace X] [TopologicalSpace X]
      [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (A : Space μ E V) (x : X), (∀ U : Set X, IsOpen U → x ∈ U → 0 < μ.real U) →
      A.Sobolev χ C → ∀ ξ, (∀ᵐ y ∂μ, A.val ξ y ≤ 1 ∧ ‖A.grad ξ y‖ ≤ B) →
      (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᵐ y ∂μ, y ∈ U → A.val ξ y = 1) → ∀ (W : X → ℝ) (D : X → E),
      A.Local W D → A.Subsolution W D → ContinuousAt W x →
      ∀ m, 0 ≤ m → W ≤ᵐ[μ] (fun _ => m) → W x ≤ (1-θ)*m := by
  obtain ⟨θ,hθ,hbound⟩ := mass_bound hχ hC B
  refine ⟨θ,hθ,?_⟩
  intro X E V _ _ _ μ _ _ _ _ _ _ A x hopen hS ξ hξ h1 W D hW hw hc m hm hu
  by_contra! hx
  obtain ⟨ℓ,hℓ,hl⟩ := exists_between hx
  obtain ⟨O,ho,hxO,h1⟩ := h1
  obtain ⟨U,hU,hopenU,hxU⟩ := mem_nhds_iff.mp ((hc.eventually (lt_mem_nhds hl)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ O from ho.mem_nhds hxO))
  obtain ⟨h,hh,hsupp⟩ := local_source hopenU.measurableSet (hopen U hopenU hxU)
  obtain ⟨L,hL⟩ := hh.bounded
  obtain ⟨u,hs,_⟩ := A.solve hh.integral.aestronglyMeasurable hL
  have he : ∀ᵐ y ∂μ, h y * A.val ξ y = h y := by
    filter_upwards [h1] with y h1y
    by_cases hy : y ∈ U
    · rw [h1y (hU hy).2,mul_one]
    rw [hsupp y hy,zero_mul]
  obtain ⟨hi,hG⟩ := A.integrable u
  have hd := hbound μ _ _ hi hG ((sign hh hs).mono fun _ h => h.1) (power_bounds hh hs hS)
    (cutoff_mass hh hs hξ he)
  have htop := average hh hs hW hw hd hm hu
  have hlow := integral_mono_ae (hh.integral.mul_const ℓ)
    (hW.int.bdd_mul hh.integral.aestronglyMeasurable hL) (by
      filter_upwards [hh.nonneg] with y hn
      by_cases hy : y ∈ U
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hU hy).1) hn
      rw [hsupp y hy,zero_mul,zero_mul])
  rw [integral_mul_const,hh.one,one_mul] at hlow
  exact hℓ.not_ge (hlow.trans htop)

end Space

namespace Space

/-- Ordinary normalized local Sobolev inequality for the length G of
the unweighted gradient. -/
def BallSobolev (A : Space μ E V) (G : V → X → ℝ) (r χ C : ℝ) : Prop :=
  ∀ v, Integrable (fun y => |A.val v y| ^ (2*χ)) μ ∧
    Integrable (fun y => A.val v y ^ 2 + r^2 * G v y ^ 2) μ ∧
    (∫ y, |A.val v y| ^ (2*χ) ∂μ)^χ⁻¹ ≤ C *
      ∫ y, A.val v y ^ 2 + r^2 * G v y ^ 2 ∂μ

theorem elliptic {A : Space μ E V} {G : V → X → ℝ} {r a : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hS : A.BallSobolev G r χ C)
    (hl : ∀ v, ∀ᵐ y ∂μ, a * (r^2 * G v y ^ 2) ≤ ‖A.grad v y‖ ^ 2) :
    A.Sobolev χ (C*(1+a⁻¹)) := by
  intro v
  obtain ⟨hi,hJ,hSob⟩ := hS v
  refine ⟨hi,hSob.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← A.total,← integral_const_mul]
  apply integral_mono_ae hJ ((A.hi v v).const_mul _)
  filter_upwards [hl v] with y hy
  change _ ≤ _ * A.form v v y
  rw [A.diagonal]
  have h1 := (le_inv_mul_iff₀ ha).mpr hy
  have h2 := mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg (A.val v y))
  linarith only [h1,h2,sq_nonneg ‖A.grad v y‖]

section
variable [MetricSpace X] (A : Space μ E V)

/-- Compactly supported Lipschitz functions on the ball belong to the
Dirichlet space and the unweighted gradient is bounded by the Lipschitz
constant. The metric space X denotes the open ball with the restricted
distance. -/
def LipschitzTests (G : V → X → ℝ) (x : X) (r : ℝ) : Prop :=
  ∀ (f : X → ℝ) (L : ℝ), 0 ≤ L → (∀ y z, |f y - f z| ≤ L * dist y z) →
    (∃ ρ < r, ∀ y, ρ ≤ dist y x → f y = 0) →
    ∃ v, A.val v =ᵐ[μ] f ∧ ∀ᵐ y ∂μ, |G v y| ≤ L

theorem cutoff {G : V → X → ℝ} {r b : ℝ} (x : X) (hr : 0 < r) (hb : 0 < b)
    (hlip : A.LipschitzTests G x r)
    (hu : ∀ v, ∀ᵐ y ∂μ, ‖A.grad v y‖ ^ 2 ≤ b * (r^2 * G v y ^ 2)) :
    ∃ ξ, (∀ᵐ y ∂μ, A.val ξ y ≤ 1 ∧ ‖A.grad ξ y‖ ≤ 4 * Real.sqrt b) ∧
      (∀ᵐ y ∂μ, y ∈ Metric.ball x (r/2) → A.val ξ y = 1) := by
  let f (y : X) := min (max (3-(4/r)*dist y x) 0) 1
  have hL : 0 ≤ 4/r := by positivity
  have hl (y z : X) : |f y - f z| ≤ (4/r)*dist y z := by
    unfold f
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    apply max_le
    · apply (abs_max_sub_max_le_abs _ _ _).trans
      rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg hL,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) hL
    rw [sub_self,abs_zero]
    exact mul_nonneg hL dist_nonneg
  have hs (y : X) (hy : 3*r/4 ≤ dist y x) : f y = 0 := by
    have ht : 3 ≤ (4/r)*dist y x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith
    unfold f
    rw [max_eq_right (sub_nonpos.mpr ht),min_eq_left zero_le_one]
  obtain ⟨ξ,hξ,hgrad⟩ := hlip f _ hL hl ⟨3*r/4,by linarith,hs⟩
  refine ⟨ξ,?_,?_⟩
  · filter_upwards [hξ,hgrad,hu ξ] with y hy hG hy'
    refine ⟨by rw [hy]; exact min_le_right _ _,?_⟩
    apply le_of_sq_le_sq _ (by positivity)
    apply hy'.trans
    have hm := pow_le_pow_left₀ (abs_nonneg _) hG 2
    rw [sq_abs] at hm
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (sq_nonneg r)) hb.le
    apply hle.trans_eq
    rw [mul_pow, Real.sq_sqrt hb.le,← mul_pow,mul_div_cancel₀ _ hr.ne',mul_comm]
  filter_upwards [hξ] with y hy hdy
  have ht : (4/r)*dist y x < 2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
    linarith only [Metric.mem_ball.mp hdy]
  rw [hy]
  exact min_eq_right ((show 1 ≤ 3-(4/r)*dist y x by linarith).trans (le_max_left _ _))

end

/-- Conditional form of the metric-ball conclusion. μ is the normalized
measure, G is the length of the unweighted gradient and A.grad encodes
the weighted energy. All quantitative input is independent of W. -/
theorem center_ball {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    ∃ θ ∈ Ioc (0:ℝ) 1, ∀ {X E V : Type*} [MeasurableSpace X] [MetricSpace X]
      [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (A : Space μ E V) (G : V → X → ℝ) (x : X) (r : ℝ), 0 < r →
      (∀ U : Set X, IsOpen U → x ∈ U → 0 < μ.real U) →
      A.BallSobolev G r χ C → A.LipschitzTests G x r →
      (∀ v, ∀ᵐ y ∂μ, a * (r^2 * G v y ^ 2) ≤ ‖A.grad v y‖ ^ 2) →
      (∀ v, ∀ᵐ y ∂μ, ‖A.grad v y‖ ^ 2 ≤ b * (r^2 * G v y ^ 2)) →
      ∀ (S : Set V), A.DenseTests S → ∀ (W : X → ℝ) (D : X → E), A.Local W D →
      Integrable (fun y => W y ^ 2 + ‖D y‖ ^ 2) μ →
      (∀ v ∈ S, 0 ≤ᵐ[μ] A.val v → ∫ y, integrand (A.val v) (A.grad v) W D y ∂μ ≤ 0) →
      Continuous W →
      (∀ y, 0 ≤ W y) → BddAbove (Set.range W) → W x ≤ (1-θ)*sSup (Set.range W) := by
  obtain ⟨θ,hθ,hd⟩ := center hχ (show 0 < C*(1+a⁻¹) by positivity) (4*Real.sqrt b)
  refine ⟨θ,hθ,?_⟩
  intro X E V _ _ _ μ _ _ _ _ _ _ A G x r hr ho hS hlip hl hu S hS' W D hW hE htest hc hn hm
  have hw := extend_subsolution hW hE hS' htest
  obtain ⟨ξ,hξ,h1⟩ := A.cutoff x hr hb hlip hu
  have hSup (y : X) : W y ≤ sSup (Set.range W) := le_csSup hm (Set.mem_range_self y)
  refine hd A x ho (elliptic ha hC hS hl) ξ hξ ?_ W D hW hw hc.continuousAt _
    ((hn x).trans (hSup x)) (Eventually.of_forall hSup)
  exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self (half_pos hr),h1⟩

end Space

end PLaplace.Dirichlet.Drop
end
