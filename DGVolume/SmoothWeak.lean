module

public import ExcessTest
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! # Smooth tests and the weak equation

A compactly supported Lipschitz test will be decomposed into finitely many
chart tests. The test condition below carries differentiability almost
everywhere so the gradient of each sum is computed on a common full set.
-/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] {ν : Measure M} {Ω : Set M}
  {p : ℝ} {u φ ψ : M → ℝ} {f : ℝ → ℝ}

variable (I) in
def pairFlux (p : ℝ) (u φ : M → ℝ) (x : M) :=
  ‖mgradient I u x‖ ^ (p-2) * ⟪mgradient I u x, mgradient I φ x⟫_ℝ

variable (I) in
/-- The weak equation for smooth compactly supported tests only. -/
def SmoothWeakOn (ν : Measure M) (Ω : Set M) (p : ℝ) (u : M → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    IntegrableOn (pairFlux I p u φ) Ω ν ∧
    IntegrableOn (fun x => f (u x) * φ x) Ω ν ∧
    (∫ x in Ω, pairFlux I p u φ x ∂ν) = ∫ x in Ω, f (u x) * φ x ∂ν

variable (I) in
def Admissible (ν : Measure M) (Ω : Set M) (p : ℝ) (u : M → ℝ) (f : ℝ → ℝ)
    (φ : M → ℝ) : Prop :=
  (∀ᵐ x ∂ν.restrict Ω, MDifferentiableAt I 𝓘(ℝ) φ x) ∧
  IntegrableOn (pairFlux I p u φ) Ω ν ∧
  IntegrableOn (fun x => f (u x) * φ x) Ω ν ∧
  (∫ x in Ω, pairFlux I p u φ x ∂ν) = ∫ x in Ω, f (u x) * φ x ∂ν

theorem Admissible.zero : Admissible I ν Ω p u f 0 := by
  have h : pairFlux I p u 0 = 0 := by
    funext x
    have hz : mgradient I (0 : M → ℝ) x = 0 :=
      mgradient_eq_zero_iff.mpr mvfderiv_zero
    simp [pairFlux,hz]
  refine ⟨Eventually.of_forall (fun x => mdifferentiableAt_const),?_⟩
  simp [h]
  exact integrable_zero _ _ _

theorem Admissible.add (hφ : Admissible I ν Ω p u f φ) (hψ : Admissible I ν Ω p u f ψ) :
    Admissible I ν Ω p u f (φ + ψ) := by
  obtain ⟨ha,hb,hc,hd⟩ := hφ
  obtain ⟨ha',hb',hc',hd'⟩ := hψ
  have hF : pairFlux I p u (φ+ψ) =ᵐ[ν.restrict Ω] pairFlux I p u φ + pairFlux I p u ψ := by
    filter_upwards [ha,ha'] with x hx hy
    have he : mgradient I (φ+ψ) x = mgradient I φ x + mgradient I ψ x := by
      simp only [mgradient_def,mvfderiv_add hx hy,map_add]
    simp only [Pi.add_apply,pairFlux,he,inner_add_right,mul_add]
  have hG : (fun x => f (u x) * (φ+ψ) x) =
      (fun x => f (u x)*φ x) + (fun x => f (u x)*ψ x) := by
    funext x
    simp only [Pi.add_apply,mul_add]
  rw [Admissible,hG]
  refine ⟨?_, (hb.integrable.add hb'.integrable).congr hF.symm,
    hc.integrable.add hc'.integrable,?_⟩
  · filter_upwards [ha,ha'] with x hx hy
    exact hx.add hy
  rw [integral_congr_ae hF,integral_add' hb hb',integral_add' hc hc',hd,hd']

private theorem bounded_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {B G : X → ℝ} (hb : Integrable B μ)
    (hf : ∀ j, Integrable (F j) μ) (hle : ∀ j x, ‖F j x‖ ≤ B x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (G x))) :
    Integrable G μ ∧ Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
  have hm := fun j => (hf j).aestronglyMeasurable
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence B hm hb
      (fun j => Eventually.of_forall (hle j)) ht⟩
  filter_upwards [ht] with x hx
  exact le_of_tendsto hx.norm (Eventually.of_forall fun j => hle j x)

omit [MeasurableSpace M] in
theorem pairFlux_le (x : M) (hp : 1 < p) :
    ‖pairFlux I p u φ x‖ ≤ ‖mgradient I u x‖ ^ (p-1) * ‖mgradient I φ x‖ := by
  unfold pairFlux
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
    (Real.rpow_nonneg (norm_nonneg _) (p-2))).trans_eq
  rw [← mul_assoc,← Real.rpow_add_one' (norm_nonneg _) (by linarith : p-2+1 ≠ 0),
    show p-2+1=p-1 by ring]

variable [BorelSpace M] [IsLocallyFiniteMeasure ν]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable [ProperSpace M]

theorem admissible_of_smooth_limit (hΩ : IsOpen Ω)
    (hp : 1 < p) (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I ν Ω p u f)
    {K : Set M} (hc : IsCompact K) (hs : K ⊆ Ω)
    {C B : ℝ} {w : ℕ → M → ℝ}
    (hsmooth : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (w j)) (hsupp : ∀ j, tsupport (w j) ⊆ K)
    (hbound : ∀ j x, ‖w j x‖ ≤ C) (hgrad : ∀ j, ∀ x ∈ K, ‖mgradient I (w j) x‖ ≤ B)
    (hlim : ∀ x, Tendsto (fun j => w j x) atTop (𝓝 (φ x)))
    (hD : ∀ᵐ x ∂ν, MDifferentiableAt I 𝓘(ℝ) φ x ∧
      ∀ v : TangentSpace I x, Tendsto (fun j => mvfderiv I (w j) x v) atTop
        (𝓝 (mvfderiv I φ x v))) :
    Admissible I ν Ω p u f φ := by
  have htest (j : ℕ) := hw (w j) (hsmooth j)
    (hc.of_isClosed_subset (isClosed_tsupport _) (hsupp j)) ((hsupp j).trans hs)
  let A := K.indicator (fun x => ‖mgradient I u x‖ ^ (p-1) * B)
  let D := K.indicator (fun x => ‖f (u x)‖ * C)
  have hiA : Integrable A (ν.restrict Ω) := by
    apply Integrable.restrict
    apply (integrable_indicator_iff hc.measurableSet).mpr
    exact ((((continuousOn_norm_mgradient hΩ hd).mono hs).rpow_const
      (fun _ _ => Or.inr (sub_pos.mpr hp).le)).mul continuousOn_const).integrableOn_compact hc
  have hiD : Integrable D (ν.restrict Ω) := by
    obtain ⟨L,hL,hKL,hLΩ⟩ := exists_compact_between hc hΩ hs
    obtain ⟨χ,hχ,hzero,_⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior I hc.isClosed hKL (n := ⊤)
    have hts : tsupport χ ⊆ L := by
      apply closure_minimal _ hL.isClosed
      intro x hx
      exact Classical.byContradiction fun hn => hx (hzero x hn)
    have hi := (hw χ χ.2 (hL.of_isClosed_subset (isClosed_tsupport _) hts)
      (hts.trans hLΩ)).2.1
    apply ((hi.integrable.norm.mul_const C).indicator hc.measurableSet).congr
    filter_upwards with x
    by_cases hx : x ∈ K
    · have hone : χ x = 1 := hχ.self_of_nhdsSet x hx
      simp [D,hx,hone]
    simp [D,hx]
  have hA (j : ℕ) (x : M) : ‖pairFlux I p u (w j) x‖ ≤ A x := by
    by_cases hx : x ∈ K
    · unfold A
      rw [indicator_of_mem hx]
      exact (pairFlux_le x hp).trans
        (mul_le_mul_of_nonneg_left (hgrad j x hx) (Real.rpow_nonneg (norm_nonneg _) _))
    have h0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsupp j h))
    have hz : mgradient I (w j) x = 0 :=
      mgradient_eq_zero_iff.mpr (h0.mvfderiv_eq.trans mvfderiv_zero)
    simp [A,hx,pairFlux,hz]
  have hD' (j : ℕ) (x : M) : ‖f (u x) * w j x‖ ≤ D x := by
    by_cases hx : x ∈ K
    · unfold D
      rw [indicator_of_mem hx,norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound j x) (norm_nonneg _)
    have h0 : w j x = 0 := (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsupp j h))).eq_of_nhds
    simp [D,hx,h0]
  have ht : ∀ᵐ x ∂ν.restrict Ω, Tendsto (fun j => pairFlux I p u (w j) x) atTop
      (𝓝 (pairFlux I p u φ x)) := by
    filter_upwards [ae_restrict_of_ae hD] with x hx
    simp only [pairFlux,inner_mgradient_right]
    exact (hx.2 (mgradient I u x)).const_mul _
  obtain ⟨h1,h2⟩ := bounded_limit (F := fun j => pairFlux I p u (w j))
    (G := pairFlux I p u φ) hiA (fun j => (htest j).1) hA ht
  obtain ⟨h3,h4⟩ := bounded_limit (G := fun x => f (u x) * φ x)
    (F := fun j x => f (u x) * w j x) hiD (fun j => (htest j).2.1) hD'
    (Eventually.of_forall fun x => (hlim x).const_mul _)
  refine ⟨ae_restrict_of_ae (hD.mono fun _ hx => hx.1),h1,h3,?_⟩
  exact tendsto_nhds_unique (h2.congr' (Eventually.of_forall fun j => (htest j).2.2)) h4

end PLaplace.VolumeTransfer
end
