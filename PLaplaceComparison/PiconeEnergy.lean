module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section


/-!
# Finite p-energy of a compactly supported Lipschitz test

Pair the point and its Fréchet differential before applying the
coefficient field. This gives measurability of the scalar norm directly,
without any measurable structure on the target F.
-/

namespace PLaplace.Picone
open MeasureTheory Filter
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem energy_integrable (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (A : E → (E →L[ℝ] ℝ) →L[ℝ] F) {η : E → ℝ} {L : ℝ≥0} {p : ℝ}
    (hA : Continuous A) (hη : LipschitzWith L η) (hc : HasCompactSupport η) (hp : 1 < p) :
    Integrable (fun x => ‖A x (fderiv ℝ η x)‖ ^ p) μ := by
  classical
  have hp₀ := zero_lt_one.trans hp
  have hm : Measurable (fun x => ‖A x (fderiv ℝ η x)‖ ^ p) := by
    have h : Continuous (fun z : E × (E →L[ℝ] ℝ) => ‖A z.1 z.2‖ ^ p) :=
      ((hA.comp continuous_fst).clm_apply continuous_snd).norm.rpow_const
        (fun _ => Or.inr hp₀.le)
    exact h.measurable.comp (measurable_id.prodMk (measurable_fderiv ℝ η))
  have hbound : Continuous (fun x => (‖A x‖ * (L : ℝ)) ^ p) := by
    have hn := Continuous.norm (f := A) hA
    have hL : Continuous (fun _ : E => (L : ℝ)) := continuous_const
    exact (hn.mul hL).rpow_const (fun _ => Or.inr hp₀.le)
  have hi : IntegrableOn (fun x => (‖A x‖ * (L : ℝ)) ^ p) (tsupport η) μ :=
    hbound.continuousOn.integrableOn_compact hc
  have hs : Function.support (fun x => ‖A x (fderiv ℝ η x)‖ ^ p) ⊆ tsupport η := by
    intro x hx
    by_contra hn
    apply hx
    simp [fderiv_of_notMem_tsupport ℝ hn, Real.zero_rpow hp₀.ne']
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  apply Integrable.mono' hi hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply Real.rpow_le_rpow (norm_nonneg _) _ hp₀.le
  exact ((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hη) (norm_nonneg _))

end PLaplace.Picone
