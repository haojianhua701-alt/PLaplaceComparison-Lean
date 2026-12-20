module

public import ConformalCurvature
public import ConformalProfile
public import RiemannianFrame

@[expose] public section
/-! # The two identities for the normal intermediate Schouten curvature -/
noncomputable section
namespace PLaplace.Normal.LocalData
open Set Filter Topology MeasureTheory Measure Flux Hyperbolic Existence Conformal
open scoped Classical
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : LocalData ι E) {p K : ℝ} {ω U Y f : ℝ → ℝ}

theorem normal_composition (hn : 2 < (Fintype.card (Option ι) : ℝ))
    (hω : ContDiffAt ℝ 2 ω (d.V d.x)) (p : ℝ) :
    Real.exp (2 * ω (d.V d.x)) * d.rescaledNormal p (ω ∘ d.V) - d.schoutenNormal p =
      -(p-1) * deriv (deriv ω) (d.V d.x) * d.W d.x -
      deriv ω (d.V d.x) * (d.W d.x) ^ (1 - p/2) * d.pLaplacian p 0 -
      ((Fintype.card (Option ι):ℝ)-p)/2 * (deriv ω (d.V d.x))^2 * d.W d.x := by
  have h₀ : (d.W d.x) ^ (1-p/2) * d.pLaplacian p 0 =
      Bochner.tr d.chart.H + (p-2)*d.chart.H none none := by
    rw [d.axis_op,← mul_assoc,← Real.rpow_add d.w_pos,
      show 1-p/2+(p/2-1)=0 by ring,Real.rpow_zero,one_mul]
  have hs : (∑ i, (part (d.e i) d.V d.x)^2) = d.W d.x := by
    simp [d.dv,d.W_value]
  have hv : (part (d.e none) d.V d.x)^2 = d.W d.x := by
    simp [d.dv,d.W_value]
  have hc : (∑ i, part (d.e i) (part (d.e i) (ω ∘ d.V)) d.x) =
      deriv (deriv ω) (d.V d.x) * d.W d.x + deriv ω (d.V d.x) * Bochner.tr d.chart.H := by
    simp_rw [d.conformal_second hω,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [hs]
    rfl
  have hg : (∑ i, (part (d.e i) (ω ∘ d.V) d.x)^2) =
      (deriv ω (d.V d.x))^2 * d.W d.x := by
    simp_rw [d.conformal_first d.smooth_V hω,mul_pow,← Finset.mul_sum,hs]
  have he := d.normal_change hn (hω.comp d.x d.smooth_V) p
  rw [Function.comp_apply,hc,hg,d.conformal_second hω,d.conformal_first d.smooth_V hω,
    mul_pow,hv] at he
  rw [he,mul_assoc (deriv ω _) ((d.W d.x)^(1-p/2)),h₀]
  ring

/-- Passing from the Ricci lower bound to the intermediate Schouten
bound uses the excesses in the transverse directions separately. -/
theorem schouten_lower (hn : 2 < (Fintype.card (Option ι):ℝ))
    (hp : (3*(Fintype.card (Option ι):ℝ)-4)/(2*(Fintype.card (Option ι):ℝ)-3) ≤ p)
    (hpn : p ≤ (Fintype.card (Option ι):ℝ))
    (hr : ∀ i, -((Fintype.card (Option ι):ℝ)-1) * K^2 ≤ d.coordinateRicci i i d.x) :
    -(((Fintype.card (Option ι):ℝ)+p-2)/2 * K^2) ≤ d.schoutenNormal p := by
  let n : ℝ := Fintype.card (Option ι)
  let D (i : Option ι) := d.coordinateRicci i i d.x + (n-1)*K^2
  have hD (i : Option ι) : 0 ≤ D i := by
    unfold D n
    linarith only [hr i]
  have ht : D none ≤ ∑ i, D i :=
    Finset.single_le_sum (f := D) (fun i _ => hD i) (Finset.mem_univ none)
  have ht' : (∑ i, D i) = d.scalarAt + n*((n-1)*K^2) := by
    have hv : d.scalarAt = ∑ i, d.coordinateRicci i i d.x := by
      simp [scalarAt,d.hg0,ite_mul]
    rw [hv]
    simp only [D,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rfl
  have ha := ricci_transfer hn hp hpn (hD none) ht
  rw [ht'] at ha
  have hn' : 1 < n := one_lt_two.trans hn
  have hid : d.schoutenNormal p + ((n+p-2)/2*K^2) =
      ((p-2)*D none+(n-p)/(2*(n-1))*(d.scalarAt+n*((n-1)*K^2)))/(n-2) := by
    dsimp only [schoutenNormal,D]
    rw [d.hG0,ite_eq_left rfl,mul_one]
    unfold n at hn' ⊢
    field_simp [(sub_pos.mpr hn).ne',(sub_pos.mpr hn').ne']
    ring
  have hpos : 0 ≤ d.schoutenNormal p + ((n+p-2)/2*K^2) := ha.trans hid.ge
  unfold n at hpos
  linarith only [hpos]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {O : Set E}

/-- The curvature defect is the exact scalar change for the weak equation.
The model coefficient and both derivatives of the conformal factor
are computed, including the case of a nonintegral exponent. -/
theorem weak_normal_change (hn : 2 < (Fintype.card (Option ι):ℝ))
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K) (ht : 0 < d.V d.x)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hO : O ∈ 𝓝 d.x)
    (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (U ∘ d.V) f O) (hω : ContDiffAt ℝ 2 ω (d.V d.x)) :
    Real.exp (2 * ω (d.V d.x)) * d.rescaledNormal p (ω ∘ d.V) - d.schoutenNormal p =
      Conformal.change (Fintype.card (Option ι)) p
        ((Fintype.card ι:ℝ) * (C K (d.V d.x) / S K (d.V d.x)))
        (deriv ω (d.V d.x)) (deriv (deriv ω) (d.V d.x)) (source p U f (d.V d.x)) (d.W d.x) := by
  obtain ⟨ha,hr,_⟩ := profile_coefficients h hk ht hf
  have hu := profile_smooth h hk ht hf
  have hu' : ContDiffAt ℝ 2 U (d.V d.x) :=
    hu.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (show (2:ℕ) ≤ 3 by decide)))
  have axis := (d.inverse_axis hu' ha (d.weak_comp hO hsy hu ha
    (hf.contDiffAt (Ioi_mem_nhds (h.pos _ ht.le))) he)).self_of_nhds
  simp only [zero_smul,add_zero,hr] at axis
  have hw : (d.W d.x) ^ (1-p/2) * (d.W d.x)^(p/2) = d.W d.x := by
    rw [← Real.rpow_add d.w_pos,sub_add_cancel,Real.rpow_one]
  rw [d.normal_composition hn hω,axis]
  unfold Conformal.change radial gap
  linear_combination (source p U f (d.V d.x) -
    (Fintype.card ι:ℝ) * (C K (d.V d.x) / S K (d.V d.x))) * deriv ω (d.V d.x) * hw

end PLaplace.Normal.LocalData
end

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open scoped Manifold InnerProductSpace ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- At a regular point the coordinate system is built from the metric and
the scalar. In these coordinates the first unit vector points along the
gradient, and all curvature terms are defined by differentiating metrics. -/
theorem conformal_normal_manifold (x : M) (V : M → ℝ) (hn : 3 ≤ Module.finrank ℝ E)
    (hv : ContMDiffAt I 𝓘(ℝ) 3 V x) (hreg : mgradient I V x ≠ 0)
    (p : ℝ) {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (V x)) :
    ∃ d : LocalData (Fin (Module.finrank ℝ E - 1)) E, Represents I x V d ∧
      d.V d.x = V x ∧ d.W d.x = ‖mgradient I V x‖^2 ∧
      Real.exp (2 * φ (V x)) * d.rescaledNormal p (φ ∘ d.V) - d.schoutenNormal p =
        -(p-1) * deriv (deriv φ) (V x) * ‖mgradient I V x‖^2 -
        deriv φ (V x) * (‖mgradient I V x‖^2) ^ (1 - p/2) * d.pLaplacian p 0 -
        ((Module.finrank ℝ E:ℝ)-p)/2 * (deriv φ (V x))^2 * ‖mgradient I V x‖^2 := by
  obtain ⟨d,hd⟩ := regular_frame x V (by omega) hv hreg
  refine ⟨d,hd,?_⟩
  obtain ⟨e,b,_,_,_,he,_,hx,_,hV,hc,_,_⟩ := hd
  have hval : d.V d.x = V x := by
    rw [hV,hx,Function.comp_apply,he,Function.comp_apply,
      (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hw : d.W d.x = ‖mgradient I V x‖^2 := by rw [d.W_value,hc]
  have hdim : Fintype.card (Option (Fin (Module.finrank ℝ E - 1))) = Module.finrank ℝ E := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  have hn' : 2 < (Fintype.card (Option (Fin (Module.finrank ℝ E - 1))) : ℝ) := by
    rw [hdim]
    exact_mod_cast (show 2 < Module.finrank ℝ E by omega)
  rw [← hval] at hφ
  refine ⟨hval,hw,?_⟩
  simpa only [hval,hw,hdim] using d.normal_composition hn' hφ p

end PLaplace.Normal
end
