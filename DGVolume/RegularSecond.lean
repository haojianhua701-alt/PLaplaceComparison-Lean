module

public import RegularDifference
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.DifferenceQuotient

/-! # Local weak second derivatives on the regular set -/

@[expose] public section
noncomputable section
namespace PLaplace.Regular

open Metric Set Filter MeasureTheory TopologicalSpace Topology
open Bundle Manifold TauCeti.Manifold PLaplace.VolumeTransfer
open scoped ENNReal ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {z : E} {r C : ℝ} {D : E → E →L[ℝ] ℝ}

private theorem quotient_norm {K : Set E} (hK : IsCompact K) (hs : K ⊆ ball z r)
    (hr : 0 < r) (hd : ContinuousOn D (closedBall z (2*r)))
    (he : ∀ v : E, ‖v‖ ≤ r → (∫ y in closedBall z r,
      ‖D (y+v) - D y‖ ^ 2 ∂μ) ≤ C * ‖v‖ ^ 2)
    (v w : E) {t : ℝ} (ht : t ≠ 0) (ht' : ‖t • v‖ ≤ r) :
    eLpNorm (fun y => t⁻¹ * (D (y + t • v) w - D y w)) 2 (μ.restrict K) ≤
      ENNReal.ofReal (Real.sqrt (C * ‖v‖^2 * ‖w‖^2)) := by
  let J := closedBall z r
  let F (y : E) := D (y + t • v) - D y
  let g (y : E) := t⁻¹ * (D (y + t • v) w - D y w)
  have hsub : K ⊆ J := hs.trans ball_subset_closedBall
  have hc : ContinuousOn F J := by
    refine (hd.comp (continuousOn_id.add continuousOn_const) ?_).sub
      (hd.mono (closedBall_subset_closedBall (by linarith : r ≤ 2*r)))
    intro y hy
    rw [mem_closedBall]
    refine (dist_triangle _ y _).trans ?_
    change dist (y + t • v) y + dist y z ≤ 2*r
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith [mem_closedBall.mp hy]
  have hg : ContinuousOn g K :=
    continuousOn_const.mul ((hc.mono hsub).clm_apply continuousOn_const)
  have hgm := (hg.integrableOn_compact (μ := μ) hK).aestronglyMeasurable
  have hmem : MemLp g 2 (μ.restrict K) :=
    (memLp_two_iff_integrable_sq_norm hgm).mpr ((hg.norm.pow 2).integrableOn_compact hK)
  have hj : IntegrableOn (fun y => ‖F y‖^2) J μ :=
    (hc.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hg2 : (∫ y in K, ‖g y‖^2 ∂μ) ≤ C * ‖v‖^2 * ‖w‖^2 := by
    calc
      _ ≤ ∫ y in K, (t⁻¹ ^ 2 * ‖w‖^2) * ‖F y‖^2 ∂μ := by
        refine setIntegral_mono_on ((hg.norm.pow 2).integrableOn_compact hK)
          ((hj.mono_set hsub).const_mul _) hK.measurableSet ?_
        intro y _
        change ‖t⁻¹ * F y w‖^2 ≤ _
        rw [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]
        calc
          _ ≤ t⁻¹ ^ 2 * (‖F y‖ * ‖w‖)^2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) ((F y).le_opNorm w) 2) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ t⁻¹ ^ 2 * ‖w‖^2 * (C * ‖t • v‖^2) := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (setIntegral_mono_set hj (ae_of_all _ fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ h => hsub h)).trans (he _ ht')
      _ = _ := by
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        field_simp
  change eLpNorm g 2 (μ.restrict K) ≤ _
  rw [← ofReal_lpNorm hmem,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hgm]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_ofNat]
  simpa only [Real.sqrt_eq_rpow,one_div,Real.rpow_two] using Real.sqrt_le_sqrt hg2

theorem weak_second_on_ball (hr : 0 < r) (hd : ContinuousOn D (closedBall z (2*r)))
    (he : ∀ v : E, ‖v‖ ≤ r → (∫ y in closedBall z r,
      ‖D (y+v) - D y‖ ^ 2 ∂μ) ≤ C * ‖v‖ ^ 2) (v w : E) :
    ∃ g : Lp ℝ 2 (μ.restrict (ball z r)), ‖g‖ ≤ Real.sqrt (C * ‖v‖^2 * ‖w‖^2) ∧
      TauCeti.HasWeakLineDerivOn μ (⟨ball z r,isOpen_ball⟩ : Opens E) (fun y => D y w) g v := by
  have hc : ContinuousOn (fun y => D y w) (ball z r) :=
    (hd.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith : r ≤ 2*r)))).clm_apply continuousOn_const
  refine TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
    (Ω := ⟨ball z r,isOpen_ball⟩) (hc.locallyIntegrableOn measurableSet_ball) v
    (Real.sqrt_nonneg _) ?_
  intro K hs hK
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t • v) 0 :=
      continuousAt_id.smul continuousAt_const
    exact (by simpa using h.tendsto : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,ht.eventually (closedBall_mem_nhds 0 hr)] with t ht0 htv
  change dist (t • v) 0 ≤ r at htv
  rw [dist_zero_right] at htv
  exact quotient_norm hK hs hr hd he v w ht0 htv

end

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

attribute [local instance] differenceContinuous differenceBorel differenceIsBorel

/-- Every component of the differential has a weak derivative in every
direction on a common neighborhood of a regular point. -/
theorem regular_weak_second {x : M} {Ω : Set M} {u : M → ℝ} {f : ℝ → ℝ} {p : ℝ}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (TauCeti.riemannianVolume I M) Ω p u f)
    (hf : ContDiffAt ℝ 1 f (u x)) (hp : 1 < p) (hreg : mgradient I u x ≠ 0) :
    let e := extChartAt I x
    let U := u ∘ e.symm
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ closedBall (e x) (2*r) ⊆ e.target ∧
      ∀ v w : E, ∃ g : Lp ℝ 2 (μ.restrict (ball (e x) r)),
        ‖g‖ ≤ Real.sqrt (C * ‖v‖^2 * ‖w‖^2) ∧
        TauCeti.HasWeakLineDerivOn μ (⟨ball (e x) r,isOpen_ball⟩ : Opens E)
          (fun y => fderiv ℝ U y w) g v := by
  obtain ⟨r,C,hr,hC,hs,hd,he⟩ := regular_energy ho hx hu hw hf hp hreg
  exact ⟨r,C,hr,hC,hs,weak_second_on_ball hr hd he⟩

end PLaplace.Regular
end
