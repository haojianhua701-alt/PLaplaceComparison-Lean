module

public import PLaplaceCombined
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# Euclidean weak identity for a positive radial branch

We disintegrate a Haar integral along the rays from the origin. The
one-dimensional primitive is the radial flux times the test function.
Its value at zero vanishes, so there is no Dirac mass at the pole.
-/

namespace PLaplace.InitialBranch

open MeasureTheory Set Metric Filter Function
open scoped Topology NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {p R : ℝ} {f U Y : ℝ → ℝ} {φ : E → ℝ}

section Polar

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Polar integration for a general integrable scalar function with vanishing
weighted integral on each ray. The angular dependence is unrestricted. -/
private theorem zero_integral_of_rays (μ : Measure E) [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = m + 1) {g : E → ℝ} (hg : Integrable g μ)
    (hray : ∀ θ : sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ), r ^ m * g (r • (θ : E))) = 0) :
    (∫ x, g x ∂μ) = 0 := by
  have hd : 0 < Module.finrank ℝ E := by rw [hdim]; exact Nat.succ_pos m
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  let e := homeomorphUnitSphereProd E
  let F := fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (e.symm z).1
  have he := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim, Nat.add_sub_cancel] at he
  have hF : Integrable F (μ.toSphere.prod (Measure.volumeIoiPow m)) := by
    rw [← he.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    simpa only [comp_def, F, e, Homeomorph.symm_apply_apply] using
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp
        (hg.integrableOn)
  have hθ (θ : sphere (0 : E) 1) :
      (∫ r, F (θ, r) ∂Measure.volumeIoiPow m) = 0 := by
    simp only [F, e, homeomorphUnitSphereProd_symm_apply_coe, Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r ^ m) • g (r • (θ : E)))]
    · refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) (hray θ)
      intro r hr
      change (Real.toNNReal (r ^ m) : ℝ) * g (r • (θ : E)) = r ^ m * g (r • (θ : E))
      rw [Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  calc
    _ = ∫ x : ({0}ᶜ : Set E), g x.1 ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
    _ = ∫ z, F z ∂μ.toSphere.prod (Measure.volumeIoiPow m) := by
      simpa only [F, e, Homeomorph.symm_apply_apply] using
        he.integral_comp (Homeomorph.measurableEmbedding _) F
    _ = 0 := by rw [integral_prod _ hF]; simp only [hθ, integral_zero]

end Polar

/-- Explicit vector flux with its value at the origin fixed by scalar multiplication. -/
def radialFlux (p : ℝ) (Y : ℝ → ℝ) (x : E) : E :=
  (-((Y ‖x‖) ^ (p - 1))) • (‖x‖⁻¹ • x)

private theorem flux_continuous (h : InitialBranch m p id f U Y) :
    Continuous (radialFlux (E := E) p Y) := by
  have hc : Continuous (fun x : E => Y ‖x‖ ^ (p - 1)) :=
    (h.cy.comp_continuous continuous_norm (fun x => norm_nonneg x)).rpow_const
      (fun _ => Or.inr (sub_nonneg.mpr h.hp.le))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hnorm (v : E) : ‖radialFlux p Y v‖ = ‖Y ‖v‖ ^ (p - 1)‖ := by
      by_cases hv : v = 0
      · simp [hv, radialFlux, h.pole, Real.zero_rpow (sub_pos.mpr h.hp).ne']
      rw [radialFlux, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs (‖v‖⁻¹),
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),
        mul_one]
    have hz : radialFlux p Y (0 : E) = 0 := by simp [radialFlux]
    rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hnorm, norm_zero, h.pole, Real.zero_rpow (sub_pos.mpr h.hp).ne'] using
      hc.norm.continuousAt.tendsto (x := (0 : E))
  · exact hc.continuousAt.neg.smul
      ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id)

private theorem off_test (hs : tsupport φ ⊆ ball 0 R) {x : E} (hx : R ≤ ‖x‖) :
    φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  have hn : x ∉ tsupport φ := fun h => hx.not_gt (mem_ball_zero_iff.mp (hs h))
  exact ⟨(notMem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds, fderiv_of_notMem_tsupport ℝ hn⟩

private theorem ray_weak (h : InitialBranch m p id f U Y) (hR : 0 < R)
    (hU : ∀ t ∈ Icc 0 R, 0 < U t)
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ ball 0 R)
    (θ : E) (hθ : ‖θ‖ = 1) :
    (∫ r in Ioi (0 : ℝ), r ^ m *
      (f (U ‖r • θ‖) * φ (r • θ) - fderiv ℝ φ (r • θ) (radialFlux p Y (r • θ)))) = 0 := by
  have hn (t : ℝ) (ht : 0 ≤ t) : ‖t • θ‖ = t := by
    rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  have hφR := (off_test hs (x := R • θ) (hn R hR.le).ge).1
  have hcy : ContinuousOn (fun t => Y t ^ (p-1)) (Icc 0 R) :=
    (h.cy.mono Icc_subset_Ici_self).rpow_const fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)
  have ht : Continuous (fun t : ℝ => t • θ) := continuous_id.smul continuous_const
  have hc : ContinuousOn (fun t : ℝ => t^m * Y t ^ (p-1) * φ (t • θ)) (Icc 0 R) :=
    ((continuousOn_id.pow m).mul hcy).mul (hφ.continuous.comp ht).continuousOn
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self : Ioc 0 R ⊆ Ioi 0) ?_, ← intervalIntegral.integral_of_le hR.le]
  · apply Eq.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hc ?_ ?_)
    · simp [hφR, zero_pow h.hm.ne']
    · intro t ht'
      have hd : HasDerivAt (fun r : ℝ => φ (r • θ)) (fderiv ℝ φ (t • θ) θ) t := by
        have he : HasDerivAt (fun r : ℝ => r • θ) θ t := by
          simpa using (hasDerivAt_id' t).smul_const θ
        exact (hφ.differentiable (by norm_num) (t • θ)).hasFDerivAt.comp_hasDerivAt t he
      have hflux : HasDerivAt (fun r : ℝ => r^m * Y r ^ (p-1)) (t^m * f (U t)) t :=
        h.flux t ht'.1 (fun r hr => hU r ⟨hr.1, hr.2.trans ht'.2.le⟩)
      convert hflux.mul hd using 1
      rw [radialFlux, hn t ht'.1.le, smul_smul t⁻¹ t, inv_mul_cancel₀ ht'.1.ne', one_smul,
        map_smul, smul_eq_mul]
      ring
    · have hfc : ContinuousOn (fun t : ℝ => f (U ‖t • θ‖)) (Icc 0 R) := by
        apply h.fc.comp (h.cu.comp ht.norm.continuousOn (fun _ _ => norm_nonneg _))
        intro t ht'
        simpa only [comp_apply, hn t ht'.1, mem_Ioi] using hU t ht'
      have hfd := ((hφ.continuous_fderiv (by norm_num)).comp ht).clm_apply
        ((flux_continuous h).comp ht)
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hR.le]
      exact (continuousOn_id.pow m).mul
        ((hfc.mul (hφ.continuous.comp ht).continuousOn).sub hfd.continuousOn)
  · intro t ht'
    have ht0 : 0 < t := ht'.1
    have hRt : R < t := not_le.mp fun hle => ht'.2 ⟨ht0, hle⟩
    obtain ⟨hp,hd⟩ := off_test hs (x := t • θ) ((hn t ht0.le).symm ▸ hRt.le)
    simp [hp, hd]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Weak identity for every C¹ test function supported in the open ball.
The two integrals are over the whole vector space. Both integrands vanish
off the test support, even if the radial branch stops outside the ball. -/
theorem radial_weak (μ : Measure E) [μ.IsAddHaarMeasure]
    (h : InitialBranch m p id f U Y) (hdim : Module.finrank ℝ E = m + 1)
    (hR : 0 < R) (hU : ∀ t ∈ Icc 0 (2*R), 0 < U t)
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ ball 0 (2*R)) :
    Integrable (fun x => fderiv ℝ φ x (radialFlux p Y x)) μ ∧
    Integrable (fun x => f (U ‖x‖) * φ x) μ ∧
      (∫ x, fderiv ℝ φ x (radialFlux p Y x) ∂μ) = ∫ x, f (U ‖x‖) * φ x ∂μ := by
  have h1 : Integrable (fun x => fderiv ℝ φ x (radialFlux p Y x)) μ := by
    have hc := (hφ.continuous_fderiv (by norm_num)).clm_apply (flux_continuous h)
    apply (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) (2*R))).integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [(off_test hs (not_le.mp (mt mem_closedBall_zero_iff.mpr hx)).le).2]
    rfl
  have h2 : Integrable (fun x => f (U ‖x‖) * φ x) μ := by
    have hc : ContinuousOn (fun x : E => f (U ‖x‖)) (closedBall 0 (2*R)) :=
      h.fc.comp (h.cu.comp continuous_norm.continuousOn (fun _ _ => norm_nonneg _))
        (fun x hx => hU ‖x‖ ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩)
    apply ((hc.mul hφ.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall (0 : E) (2*R))).integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [Pi.mul_apply, (off_test hs (not_le.mp (mt mem_closedBall_zero_iff.mpr hx)).le).1, mul_zero]
  refine ⟨h1, h2, Eq.symm (sub_eq_zero.mp ?_)⟩
  rw [← integral_sub h2 h1]
  apply zero_integral_of_rays μ hdim (h2.sub h1)
  intro θ
  exact ray_weak h (by positivity : 0 < 2 * R) hU hφ hs θ.1
    (mem_sphere_zero_iff_norm.mp θ.2)

end

end PLaplace.InitialBranch
