module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A truncation proof of the dual inequality

The dual test is the smaller of P and τ V where V is nonnegative. This
allows V to have a nonzero boundary trace. On the first region, the
energy and mass have the same sign. On the second, the factor τ cancels.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop
open Set Filter Topology MeasureTheory


variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {P G V F H : X → ℝ}

theorem negative_part
    (hi : Integrable (fun x => if P x ≤ 0 then P x ^ 2 + G x ^ 2 else 0) μ)
    (hn : ∫ x, (if P x ≤ 0 then P x ^ 2 + G x ^ 2 else 0) ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, 0 ≤ P x ∧ (P x = 0 → G x = 0) := by
  have he : 0 ≤ᵐ[μ] (fun x => if P x ≤ 0 then P x ^ 2 + G x ^ 2 else 0) := by
    filter_upwards with x
    change 0 ≤ _
    split <;> positivity
  have hz := (integral_eq_zero_iff_of_nonneg_ae he hi).mp
    (hn.antisymm (integral_nonneg_of_ae he))
  filter_upwards [hz] with x hx
  change (if P x ≤ 0 then P x ^ 2 + G x ^ 2 else 0) = 0 at hx
  split at hx
  · have hp : P x = 0 := by nlinarith only [hx,sq_nonneg (G x)]
    exact ⟨hp.ge,fun _ => by nlinarith only [hx,sq_nonneg (P x)]⟩
  · rename_i hx'
    exact ⟨(lt_of_not_ge hx').le,fun h => (hx' h.le).elim⟩

theorem duality (hP : Measurable P) (hV : Measurable V)
    (hf : Integrable F μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ P x ∧ (P x = 0 → F x = 0))
    (htest : ∀ τ : ℝ, 0 < τ → ∃ J : X → ℝ,
        Integrable J μ ∧ (∫ x, J x ∂μ) ≤ τ * ∫ x, H x ∂μ ∧
        ∀ᵐ x ∂μ, if τ * V x < P x then J x = τ * F x else 0 ≤ J x) :
    (∫ x, F x ∂μ) ≤ ∫ x, H x ∂μ := by
  let A := fun τ : ℝ => {x | τ * V x < P x}
  have hm (τ : ℝ) : MeasurableSet (A τ) := measurableSet_lt (hV.const_mul τ) hP
  have hlim : Tendsto (fun τ => ∫ x, (A τ).indicator F x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, F x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun τ => (hf.indicator (hm τ)).aestronglyMeasurable
    · refine Eventually.of_forall fun τ => Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ A τ
      · rw [indicator_of_mem hx]
      rw [indicator_of_notMem hx,norm_zero]
      exact norm_nonneg _
    filter_upwards [hn] with x hx
    rcases hx.1.eq_or_lt with hy|hy
    · have hz := hx.2 hy.symm
      apply tendsto_const_nhds.congr'
      filter_upwards with τ
      simp [indicator,hz]
    have ht : Tendsto (fun τ => τ * V x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using
        (show Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (V x)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds hy)] with τ hτ
    exact (Set.indicator_of_mem (show x ∈ A τ from hτ) F).symm
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  obtain ⟨J,hJ,hj,hj'⟩ := htest τ hτ
  apply le_of_mul_le_mul_left _ (show 0 < τ from hτ)
  rw [← integral_const_mul]
  refine (integral_mono_ae ((hf.indicator (hm τ)).const_mul τ) hJ ?_).trans hj
  filter_upwards [hj'] with x hx
  split at hx
  · rename_i he
    rw [Set.indicator_of_mem (show x ∈ A τ from he),hx]
  rename_i he
  rw [Set.indicator_of_notMem (show x ∉ A τ from he),mul_zero]
  exact hx

theorem dual_average {m d : ℝ} {W h XW : X → ℝ}
    (hP : Integrable P μ) (hh : Integrable h μ) (h1 : ∫ x, h x ∂μ = 1)
    (hw : Integrable (fun x => h x * W x) μ)
    (hX : Integrable XW μ)
    (hs : ∫ x, XW x ∂μ ≤ 0)
    (hd : d ≤ ∫ x, P x ∂μ) (hm : 0 ≤ m)
    (he : (∫ x, m * P x - XW x ∂μ) ≤ ∫ x, h x * (m-W x) ∂μ) :
    (∫ x, h x * W x ∂μ) ≤ (1-d)*m := by
  simp only [mul_sub] at he
  rw [integral_sub (hP.const_mul _) hX,integral_const_mul,integral_sub (hh.mul_const _) hw,
    integral_mul_const,h1] at he
  linarith only [he,hs,mul_le_mul_of_nonneg_left hd hm]


end PLaplace.Dirichlet.Drop
end
