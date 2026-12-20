module

public import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth approximation of compactly supported Euclidean Lipschitz tests

The support of every mollification lies in one compact subset of the
open domain. The derivative bounds retain the original Lipschitz constant.
Intersecting the full measure sets for finitely many basis vectors gives
one exceptional set independent of the direction.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Smoothing

open ContinuousLinearMap Filter Metric MeasureTheory Set
open scoped Convolution ContDiff NNReal Pointwise Topology

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : ℝ≥0} {ψ : E → ℝ} {V : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem on_basis {φ : ℕ → E → ℝ} {x : E}
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (hb : ∀ i, Tendsto (fun j => fderiv ℝ (φ j) x (b i)) atTop
      (𝓝 (fderiv ℝ ψ x (b i)))) (v : E) :
    Tendsto (fun j => fderiv ℝ (φ j) x v) atTop (𝓝 (fderiv ℝ ψ x v)) := by
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (hb i)

/-- Mollifiers with one common support and one exceptional set for all
directions, for any additive Haar measure. -/
theorem mollify_haar (μ : Measure E) [μ.IsAddHaarMeasure]
    (hψ : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hV : IsOpen V)
    (hs : tsupport ψ ⊆ V) :
    ∃ φ : ℕ → E → ℝ, ∃ S : Set E, ∃ C > 0, IsCompact S ∧ S ⊆ V ∧
      (∀ j, ContDiff ℝ ∞ (φ j)) ∧ (∀ j, tsupport (φ j) ⊆ S) ∧
      (∀ j x, ‖φ j x‖ ≤ C) ∧ (∀ j x, ‖fderiv ℝ (φ j) x‖ ≤ (L : ℝ)) ∧
      (∀ x, Tendsto (fun j => φ j x) atTop (𝓝 (ψ x))) ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ ψ x ∧
        ∀ v : E, Tendsto (fun j => fderiv ℝ (φ j) x v) atTop (𝓝 (fderiv ℝ ψ x v))) := by
  obtain ⟨R,hR,hRV⟩ := IsCompact.exists_cthickening_subset_open hc hV hs
  let ρ : ℕ → ContDiffBump (0 : E) := fun j =>
    { rIn := R / (2 * ((j:ℝ) + 1))
      rOut := R / ((j:ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left hR (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) }
  have ht : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0) := by
    change Tendsto (fun j : ℕ => R / ((j:ℝ) + 1)) atTop (𝓝 0)
    have hden : Tendsto (fun j : ℕ => (j:ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ))
        (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hden
  have hratio : ∀ᶠ j in atTop, (ρ j).rOut ≤ 2 * (ρ j).rIn := by
    refine .of_forall fun j => le_of_eq ?_
    change R / ((j:ℝ) + 1) = 2 * (R / (2 * ((j:ℝ) + 1)))
    field_simp
  have hb (j : ℕ) : (ρ j).rOut ≤ R :=
    div_le_self hR.le (le_add_of_nonneg_left (Nat.cast_nonneg j))
  let S := closedBall (0 : E) R + tsupport ψ
  have hS : IsCompact S := (isCompact_closedBall _ _).add hc
  have hsub : S ⊆ V := by
    rintro _ ⟨z,hz,y,hy,rfl⟩
    apply hRV
    apply mem_cthickening_of_dist_le _ _ _ _ hy
    simpa only [dist_eq_norm_sub, add_sub_cancel_right, sub_zero] using mem_closedBall.mp hz
  let φ : ℕ → E → ℝ := fun j => (ρ j).normed μ ⋆[lsmul ℝ ℝ, μ] ψ
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hC₀ : 0 < C + 1 := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hC 0)) one_pos
  refine ⟨φ,S,C+1,hC₀,hS,hsub,?_,?_,?_,?_,?_,?_⟩
  · exact fun j => (ρ j).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ j).contDiff_normed hψ.continuous.locallyIntegrable
  · intro j
    apply closure_minimal _ hS.isClosed
    refine (support_convolution_subset (μ := μ) (f := (ρ j).normed μ) (g := ψ)
      (lsmul ℝ ℝ)).trans (Set.add_subset_add ?_ subset_closure)
    exact (ρ j).support_normed_eq.subset.trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (hb j)))
  · intro j x
    rw [← dist_zero_right]
    exact dist_convolution_le (μ := μ) (g := ψ) (x₀ := x) (z₀ := 0)
      hC₀.le (ρ j).support_normed_eq.subset (ρ j).nonneg_normed
      (ρ j).integral_normed hψ.continuous.aestronglyMeasurable (fun y _ => by
        rw [dist_zero_right]
        exact (hC y).trans (le_add_of_nonneg_right zero_le_one))
  · intro j x
    exact ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
      (hψ.norm_fderiv_normed_convolution_apply_le (μ := μ) (ρ j) x)
  · exact fun x => ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := μ) (φ := ρ) ht hψ.continuous x
  let b := Module.finBasis ℝ E
  have he (i : Fin (Module.finrank ℝ E)) :
      ∀ᵐ x ∂μ, Tendsto (fun j => fderiv ℝ (φ j) x (b i)) atTop (𝓝 (lineDeriv ℝ ψ x (b i))) :=
    hψ.ae_tendsto_fderiv_normed_convolution_apply (μ := μ) (ρ := ρ) ht hratio (b i)
  filter_upwards [hψ.ae_differentiableAt (μ := μ), ae_all_iff.mpr he] with x hx hxb
  refine ⟨hx,on_basis b ?_⟩
  intro i
  rw [← hx.lineDeriv_eq_fderiv]
  exact hxb i

end Haar

/-- The Lebesgue volume version in a finite-dimensional real inner product space. -/
theorem mollify {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : ℝ≥0} {ψ : E → ℝ} {V : Set E}
    (hψ : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hV : IsOpen V)
    (hs : tsupport ψ ⊆ V) :
    ∃ φ : ℕ → E → ℝ, ∃ S : Set E, ∃ C > 0, IsCompact S ∧ S ⊆ V ∧
      (∀ j, ContDiff ℝ ∞ (φ j)) ∧ (∀ j, tsupport (φ j) ⊆ S) ∧
      (∀ j x, ‖φ j x‖ ≤ C) ∧ (∀ j x, ‖fderiv ℝ (φ j) x‖ ≤ (L : ℝ)) ∧
      (∀ x, Tendsto (fun j => φ j x) atTop (𝓝 (ψ x))) ∧
      (∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ ψ x ∧
        ∀ v : E, Tendsto (fun j => fderiv ℝ (φ j) x v) atTop (𝓝 (fderiv ℝ ψ x v))) :=
  mollify_haar volume hψ hc hV hs

end PLaplace.Smoothing
