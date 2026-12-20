module

public import PLaplaceComparison.RegularPoint
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-!
# The maximum test in normal coordinates

At a local maximum, the derivatives of the squared gradient vanish
along every coordinate line. The signs of the second derivatives
are obtained by the one-dimensional mean value theorem.
-/
namespace PLaplace.Normal.LocalData
open Filter Set Topology

/-- A positive second derivative would make the function strictly
increasing on a sufficiently short interval to the right. -/
theorem second_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hm : IsLocalMax f 0) (ha : HasDerivAt f a 0)
    (hb : HasDerivAt (deriv f) b 0) : b ≤ 0 := by
  by_contra! hpos
  have ht := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0:ℝ) ∉ Ioi 0 by simp)).mp hb.hasDerivWithinAt
  obtain ⟨r,hr,hsl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (lt_mem_nhds hpos))
  have hd (t : ℝ) (h : t ∈ Ioo 0 r) : 0 < deriv f t := by
    have hs : 0 < slope (deriv f) 0 t := hsl h
    rw [slope_def_field,hm.deriv_eq_zero,sub_zero,sub_zero] at hs
    simpa only [zero_mul] using (lt_div_iff₀ h.1).mp hs
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0 :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hmax⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 r from
    Ioo_mem_nhdsGT hr).and ht').exists
  have hc : ContinuousOn f (Icc 0 s) := by
    intro t h
    rcases h.1.eq_or_lt with he | h0
    · rw [← he]
      exact ha.continuousAt.continuousWithinAt
    exact (differentiableAt_of_deriv_ne_zero
      (hd t ⟨h0,h.2.trans_lt hs.2⟩).ne').continuousAt.continuousWithinAt
  have hi := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) s) hc (by
    rw [interior_Icc]
    exact fun t h => hd t ⟨h.1,h.2.trans hs.2⟩)
  exact not_lt_of_ge hmax (hi (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem maximum_jet (d : LocalData ι E) {p : ℝ} (hp : 1 < p)
    (hm : IsLocalMax d.W d.x) :
    (∀ i, d.chart.H none i = 0) ∧ d.Lp p 1 ≤ 0 := by
  have hmax (i : Option ι) : IsLocalMax (d.chart.w i) 0 := by
    have hc : Continuous (fun t : ℝ => d.x + t • d.e i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hm' : IsLocalMax d.W (d.x + (0:ℝ) • d.e i) := by simpa using hm
    exact hm'.comp_continuous (g := fun t : ℝ => d.x + t • d.e i) (b := 0) hc.continuousAt
  have hz (i : Option ι) : d.chart.H none i = 0 := by
    have he := ((d.chart.w_data i).2.1.deriv.symm.trans (hmax i).deriv_eq_zero)
    exact (mul_eq_zero.mp he).resolve_left (mul_pos (by norm_num) d.chart.hc).ne'
  have hn (i : Option ι) : w2 d.chart.c d.chart.H d.chart.T d.chart.B i ≤ 0 :=
    second_nonpos (hmax i) (d.chart.w_data i).2.1 (d.chart.w_data i).2.2
  refine ⟨hz,?_⟩
  rw [d.Lp_eq,d.chart.operator_eq,L,linearized_sum p d.chart.c d.chart.hc]
  apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (sq_nonneg _) _)
  simp [Z,X,hz,Fintype.sum_option]
  have ht := Finset.sum_nonpos (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hn (some i))
  nlinarith only [ht, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.le) (hn none)]

end PLaplace.Normal.LocalData
