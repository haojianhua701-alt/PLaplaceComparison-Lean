module

public import PLaplaceComparison.FluxDivergence
public import PLaplaceComparison.VolumeDerivative
public import PLaplaceComparison.WeakDivergence

@[expose] public section


/-! # From the weak integral equation to the differential equation

The integral equality is tested on a neighborhood. Only the evaluation
point is required to be regular. Continuity, integration by parts and
the formula for the Riemannian volume density give the classical
equation on a possibly smaller neighborhood. The smoothness of the
coordinate representative at the point is used explicitly.
-/

namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)
open Set Function MeasureTheory Measure
open scoped ContDiff

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

def WeakOn (μ : Measure E) (p : ℝ) (v : E → ℝ) (f : ℝ → ℝ) (O : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    (∫ x, (∑ i, d.weightedFlux p (density d.G) v i x * part (d.e i) φ x) ∂μ) =
      ∫ x, density d.G x * f (v x) * φ x ∂μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem volume_pos_near :
    ∀ᶠ y in 𝓝 d.x, 0 < Matrix.det (Matrix.of (fun i j => d.G i j y)) := by
  have idG : Matrix.of (fun i j => d.G i j d.x) = 1 := by
    ext i j
    simp [d.hG0,Matrix.one_apply]
  have hpos : 0 < Matrix.det (Matrix.of (fun i j => d.G i j d.x)) := by
    rw [idG,Matrix.det_one]
    exact zero_lt_one
  have hi : ∀ i j, (∑ k, d.g i k d.x * d.G k j d.x) = if i=j then 1 else 0 := by
    intro i j
    simp [d.hg0,d.hG0]
  have hρ := (density_deriv (d.e none) (fun i j => (d.hG i j).of_le (by norm_num))
    d.symm hi hpos).1
  have h0 : 0 < density d.G d.x := Real.sqrt_pos.2 hpos
  filter_upwards [hρ.continuousAt.eventually (lt_mem_nhds h0)] with y hy
  exact Real.sqrt_pos.1 hy

theorem regular_weak {O : Set E} {p : ℝ} {v : E → ℝ} {f : ℝ → ℝ}
    (hO : O ∈ 𝓝 d.x) (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (hv : ContDiffAt ℝ 2 v d.x) (hw : 0 < d.Q v d.x)
    (hf : ContDiffAt ℝ 1 f (v d.x)) (he : d.WeakOn μ p v f O) :
    ∀ᶠ y in 𝓝 d.x, -d.pOp p v y = f (v y) := by
  have hg : ∀ᶠ y in 𝓝 d.x, ∀ i j, ContDiffAt ℝ 1 (d.g i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((d.hg i j).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp)
  have hG : ∀ᶠ y in 𝓝 d.x, ∀ i j, ContDiffAt ℝ 1 (d.G i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((d.hG i j).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp)
  have hw' := (d.q_reg hg.self_of_nhds hv).continuousAt.eventually (lt_mem_nhds hw)
  have hi := d.inverse_swap hsy d.inv
  have hD : ∀ᶠ y in 𝓝 d.x, y ∈ O ∧
      (∀ i, ContDiffAt ℝ 1 (d.weightedFlux p (density d.G) v i) y) ∧
      ContinuousAt (fun z => density d.G z * f (v z)) y ∧ 0 < density d.G y ∧
      (∑ i, part (d.e i) (d.weightedFlux p (density d.G) v i) y) =
         density d.G y * d.pOp p v y := by
    filter_upwards [hO,hg,hG,hi.eventually_nhds,d.inv,d.volume_pos_near,
      hv.eventually (by simp),hw',hv.continuousAt.eventually (hf.eventually (by simp))]
      with y hy hgy hGy hiy hjy hdy hvy hwy hfy
    have h (i : Option ι) := density_deriv (d.e i) hGy d.symm hiy.self_of_nhds hdy
    have hρ := (h none).1
    refine ⟨hy,d.flux_reg p hgy hρ hvy hwy,
      hρ.continuousAt.mul (hfy.continuousAt.comp hvy.continuousAt),Real.sqrt_pos.2 hdy,?_⟩
    exact d.p_div p hgy hGy hiy hjy hρ (fun i => (h i).2) hvy hwy
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hD
  have hr := weak_to_pointwise (μ:=μ) (U:=U) (e:=d.e)
    (F:=d.weightedFlux p (density d.G) v) (f:=fun z => density d.G z * f (v z))
    ho (fun i y hy => (hU hy).2.1 i)
    (continuousOn_of_forall_continuousAt (fun y hy => (hU hy).2.2.1))
    (fun φ hs hk ht => he φ hs hk (ht.trans (fun _ hy => (hU hy).1)))
  filter_upwards [ho.mem_nhds hx] with y hy
  have heq := hr y hy
  rw [(hU hy).2.2.2.2,← mul_neg] at heq
  exact mul_left_cancel₀ (hU hy).2.2.2.1.ne' heq

theorem weak_comp {O : Set E} {p : ℝ} {U f : ℝ → ℝ}
    (hO : O ∈ 𝓝 d.x) (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (hu : ContDiffAt ℝ 3 U (d.V d.x)) (ha : deriv U (d.V d.x) < 0)
    (hf : ContDiffAt ℝ 1 f (U (d.V d.x))) (he : d.WeakOn μ p (U ∘ d.V) f O) :
    ∀ᶠ y in 𝓝 d.x, -d.pOp p (U ∘ d.V) y = f (U (d.V y)) := by
  have hu₂ : ContDiffAt ℝ 2 U (d.V d.x) :=
    hu.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (show (2:ℕ) ≤ 3 by decide)))
  apply d.regular_weak hO hsy (hu₂.comp _ d.smooth_V) _ hf he
  rw [d.q_comp (d.smooth_V.of_le (by norm_num)) (hu₂.of_le (by norm_num))]
  exact mul_pos (sq_pos_of_ne_zero ha.ne) d.w_pos

end
end PLaplace.Normal.LocalData
