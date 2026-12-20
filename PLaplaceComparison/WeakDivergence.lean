module

public import PLaplaceComparison.NormalDifferential
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section


/-!
# Weak divergence equations on an open coordinate patch

The components need only be C¹ on the patch. Multiplication by the
test function gives globally differentiable functions of compact
support, so integration by parts creates no boundary contribution.
The integral identity first gives an almost-everywhere statement.
Continuity of the residual then gives the equation at every point.
-/

namespace PLaplace.Normal
open Filter Set Function MeasureTheory Measure
open scoped Topology ContDiff

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem compact_product_integrable {G φ : E → ℝ}
    (hU : IsOpen U) (hg : ContinuousOn G U)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => G x * φ x) μ := by
  have hc : Continuous (fun x => G x * φ x) := by
    apply continuous_of_tsupport
    intro x hx
    have hmem : x ∈ U := hs (tsupport_smul_subset_right G φ hx)
    exact (hg.continuousAt (hU.mem_nhds hmem)).mul hφ.continuousAt
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.mul_left (f := G) hk)

private theorem integral_part_zero (v : E) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    Integrable (part v g) μ ∧ (∫ x, part v g x ∂μ) = 0 := by
  exact ⟨TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := μ) hg hk v,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := μ) hg hk v⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem test_product {G φ : E → ℝ}
    (hG : ∀ y ∈ U, ContDiffAt ℝ 1 G y) (hφ : ContDiff ℝ 1 φ)
    (hs : tsupport φ ⊆ U) (v : E) :
    ContDiff ℝ 1 (fun x => G x * φ x) ∧
      ∀ x, part v (fun y => G y * φ y) x = G x * part v φ x + φ x * part v G x := by
  have ho (x : E) (hx : x ∉ U) : φ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hG x hx).mul hφ.contDiffAt
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ho x hx] with y hy
    simp [hy]
  intro x
  unfold part
  by_cases hx : x ∈ U
  · rw [fderiv_fun_mul ((hG x hx).differentiableAt (by norm_num)) (hφ.differentiable (by norm_num) x)]
    simp
  have he : (fun y => G y * φ y) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [ho x hx] with y hy
    simp [hy]
  rw [he.fderiv_eq,(ho x hx).fderiv_eq,(ho x hx).eq_of_nhds]
  simp

theorem weak_to_pointwise {e : ι → E} {F : ι → E → ℝ} {f : E → ℝ}
    (hU : IsOpen U) (hF : ∀ i, ∀ y ∈ U, ContDiffAt ℝ 1 (F i) y)
    (hf : ContinuousOn f U)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, (∑ i, F i x * part (e i) φ x) ∂μ) = ∫ x, f x * φ x ∂μ) :
    ∀ x ∈ U, -(∑ i, part (e i) (F i) x) = f x := by
  let D := fun x => ∑ i, part (e i) (F i) x
  have hc : ContinuousOn D U := by
    apply continuousOn_finsetSum
    intro i _ y hy
    exact (part_regularAt (n := 0) (hF i y hy) (e i)).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun x => D x + f x) U := hc.add hf
  have hae : ∀ᵐ x ∂μ, x ∈ U → D x + f x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hr.locallyIntegrableOn hU.measurableSet)
    intro φ hφ hk hs
    let P := fun i x => F i x * φ x
    have ht (i : ι) := test_product (hF i) (hφ.of_le (by simp)) hs (e i)
    have ha (i : ι) : Integrable (part (e i) (P i)) μ ∧
        (∫ x, part (e i) (P i) x ∂μ) = 0 :=
      integral_part_zero (e i) (ht i).1 (HasCompactSupport.mul_left (f := F i) hk)
    let A := fun x => ∑ i, part (e i) (P i) x
    have hi : Integrable A μ :=
      integrable_finsetSum Finset.univ (f := fun i => part (e i) (P i)) (fun i _ => (ha i).1)
    have hz : (∫ x, A x ∂μ) = 0 := by
      unfold A
      rw [integral_finsetSum Finset.univ (f := fun i => part (e i) (P i)) (fun i _ => (ha i).1)]
      exact Finset.sum_eq_zero fun i _ => (ha i).2
    have hD := compact_product_integrable (μ := μ) hU hc hφ.continuous hk hs
    have hfi := compact_product_integrable (μ := μ) hU hf hφ.continuous hk hs
    have he : (∫ x, f x * φ x ∂μ) = 0 - ∫ x, D x * φ x ∂μ := by
      rw [← hw φ hφ hk hs,← hz,← integral_sub hi hD]
      apply integral_congr_ae
      filter_upwards with x
      have hp (i : ι) :
          part (e i) (P i) x = F i x * part (e i) φ x + φ x * part (e i) (F i) x :=
        (ht i).2 x
      unfold A D
      simp only [hp,Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    simp only [smul_eq_mul,add_mul, mul_comm (φ _) _]
    rw [integral_add hD hfi,he]
    ring
  have he : (fun x => D x + f x) =ᵐ[μ.restrict U] (fun _ => 0) :=
    (ae_restrict_iff' hU.measurableSet).mpr hae
  intro x hx
  have ha : D x + f x = 0 := eqOn_open_of_ae_eq he hU hr continuousOn_const hx
  change -D x = f x
  exact (neg_eq_of_add_eq_zero_right ha)

end PLaplace.Normal
