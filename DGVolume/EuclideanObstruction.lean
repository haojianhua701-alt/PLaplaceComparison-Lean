module

public import EuclideanRegular
public import RadialWeak

@[expose] public section

/-! # Euclidean test solutions for Proposition 3.6 -/

noncomputable section
namespace PLaplace.Euclidean
open MeasureTheory Set Metric InnerProductSpace InitialBranch
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {p C R : ℝ} {f U Y : ℝ → ℝ}

def grad (u : E → ℝ) (x : E) : E :=
  (toDual ℝ E).symm (fderiv ℝ u x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_grad (u : E → ℝ) (x : E) : ‖grad u x‖ = ‖fderiv ℝ u x‖ :=
  (toDual ℝ E).symm.norm_map _

/-- The tests may be C¹. Both integrals are over the whole space, with
integrands vanishing off the support. -/
def BallSolution (μ : Measure E) (p : ℝ) (f : ℝ → ℝ) (r : ℝ) (u : E → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (ball 0 r) ∧ (∀ x ∈ ball (0:E) r, 0 < u x) ∧
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ ball 0 r →
      let L := fun x => fderiv ℝ φ x (‖grad u x‖ ^ (p-2) • grad u x)
      Integrable L μ ∧ Integrable (fun x => f (u x) * φ x) μ ∧
        (∫ x, L x ∂μ) = ∫ x, f (u x) * φ x ∂μ

variable (μ : Measure E) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ E = m + 1)

include hdim in
theorem ball_solution (h : InitialBranch m p id f U Y)
    (hR : 0 < R) (hU : ∀ t ∈ Icc 0 (2*R), 0 < U t) :
    BallSolution μ p f (2*R) (fun x : E => U ‖x‖) := by
  refine ⟨h.radial_C1 hR hU,fun x hx => hU _ ⟨norm_nonneg _,(mem_ball_zero_iff.mp hx).le⟩,?_⟩
  intro φ hφ hs
  let u : E → ℝ := fun x => U ‖x‖
  have he : (fun x => fderiv ℝ φ x (‖grad u x‖ ^ (p-2) • grad u x)) =
      fun x => fderiv ℝ φ x (radialFlux p Y x) := by
    funext x
    by_cases hx : x ∈ ball (0:E) (2*R)
    · have hg : grad u x = field Y x := by
        unfold grad u
        rw [(h.radial_fderiv hR hU hx).fderiv]
        exact (toDual ℝ E).symm_apply_apply _
      rw [hg,h.flux_vector]
      rfl
    rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun hx' => hx (hs hx'))]
    rfl
  dsimp only
  rw [he]
  exact radial_weak μ h hdim hR hU hφ hs

include hdim

/-- The uniform ball estimate is the premise of the implication in the paper.
The radial solutions to which we apply it are constructed in Lean. -/
theorem proposition_3_6_necessary
    (hm : 0 < m) (hp : 1 < p) (hc : ContinuousOn f (Ici 0))
    (hmf : MonotoneOn f (Ici 0)) (hf : ∀ s > 0, 0 < f s)
    (hest : ∀ R > 0, ∀ u : E → ℝ, BallSolution μ p f (2*R) u →
      ∀ x ∈ ball (0:E) R, ‖grad (fun z => Real.log (u z)) x‖ +
        Scale.H f p (u x) ^ (1/p) ≤ C/R) :
    ∀ b > 0, b * f b / (∫ t in (0:ℝ)..b, f t) ≤ 3 ^ p * p * C ^ p / (p-1) := by
  apply Manuscript.radial_necessary hm hp hc hmf hf
  intro U Y h R hR hU
  have hb := hest R hR _ (ball_solution μ hdim h hR hU) 0 (mem_ball_self hR)
  rw [norm_zero] at hb
  have h0 := hU 0 ⟨le_rfl,by positivity⟩
  have hH : 0 ≤ Scale.H f p (U 0) :=
    div_nonneg (hf _ h0).le (Real.rpow_nonneg h0.le _)
  have h1 : R * Scale.H f p (U 0) ^ (1/p) ≤ C := by
    rw [mul_comm]
    exact (le_div_iff₀ hR).mp ((le_add_of_nonneg_left (norm_nonneg _)).trans hb)
  have hp' : 0 < p := by linarith
  have h2 := Real.rpow_le_rpow (mul_nonneg hR.le (Real.rpow_nonneg hH _)) h1 hp'.le
  rwa [Real.mul_rpow hR.le (Real.rpow_nonneg hH _),one_div,
    Real.rpow_inv_rpow hH hp'.ne'] at h2

theorem proposition_3_6_exponential (hm : 0 < m) (hp : 1 < p) (hC : 0 < C) :
    ∃ R > 0, ∃ u : E → ℝ, BallSolution μ p Real.exp (2*R) u ∧
      ∃ x ∈ ball (0:E) R, C/R < ‖grad (fun z => Real.log (u z)) x‖ := by
  obtain ⟨U,Y,h,_,⟨R,hR,hU,r,hr,hb⟩,_⟩ := Manuscript.radial_exponential_test hm hp hC
  have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hdim]; omega : 0 < Module.finrank ℝ E)
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let x := r • (‖v‖⁻¹ • v)
  have hn : ‖x‖ = r := by
    unfold x
    rw [norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg hr.1.le,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),mul_one]
  refine ⟨R,hR,_,ball_solution μ hdim h hR hU,x,mem_ball_zero_iff.mpr (hn.trans_lt hr.2),?_⟩
  have hle : r ≤ 2*R := by linarith [hr.2]
  have hu := hU r ⟨hr.1.le,hle⟩
  have hd := h.du r hr.1 (fun s hs => hU s ⟨hs.1,hs.2.trans hle⟩)
  have hg := h.radial_fderiv hR hU (x := x) (mem_ball_zero_iff.mpr (by rw [hn]; linarith [hr.2]))
  have ht : ‖innerSL ℝ (field Y x)‖ = ‖field Y x‖ := (toDual ℝ E).norm_map _
  rw [(hd.log hu.ne').deriv,abs_div,abs_neg,abs_of_nonneg (h.nonneg _ hr.1.le),
      abs_of_pos hu] at hb
  rw [norm_grad,(hg.log (by rw [hn];exact hu.ne')).fderiv,norm_smul,ht,h.field_norm,
      hn,norm_inv,Real.norm_of_nonneg hu.le, mul_comm,← div_eq_mul_inv]
  exact (div_lt_iff₀ hR).mpr (by rwa [mul_comm])

end PLaplace.Euclidean
end
