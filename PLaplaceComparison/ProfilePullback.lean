module

public import PLaplaceComparison.FieldChain

@[expose] public section


/-! # A regular point of a solution u = U ∘ V
Only the original equation for the composite is assumed near the point.
The inverse equation is obtained by differentiating the composition. -/

namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)

variable {p : ℝ} {U f : ℝ → ℝ}

noncomputable def source (p : ℝ) (U f : ℝ → ℝ) (s : ℝ) :=
  f (U s) / |deriv U s|^(p-1)

noncomputable def rate (p : ℝ) (U f : ℝ → ℝ) (s : ℝ) :=
  source p U f s - (p-1) * deriv (deriv U) s / deriv U s

theorem smooth_rate {s : ℝ} (p : ℝ) (hu : ContDiffAt ℝ 3 U s)
    (ha : deriv U s < 0) (hf : ContDiffAt ℝ 1 f (U s)) :
    ContDiffAt ℝ 1 (source p U f) s ∧ ContDiffAt ℝ 1 (rate p U f) s := by
  have hdu : ContDiffAt ℝ 2 (deriv U) s := part_regularAt (n:=2) hu 1
  have hd : ContDiffAt ℝ 1 (deriv U) s := hdu.of_le (by norm_num)
  have hdd : ContDiffAt ℝ 1 (deriv (deriv U)) s := part_regularAt (n:=1) hdu 1
  have hs : ContDiffAt ℝ 1 (source p U f) s := by
    have he : (fun x => |deriv U x|) =ᶠ[𝓝 s] (fun x => -deriv U x) :=
      (hd.continuousAt.eventually (gt_mem_nhds ha)).mono (fun x hx => abs_of_neg hx)
    have habs : ContDiffAt ℝ 1 (fun x => |deriv U x|) s := hd.neg.congr_of_eventuallyEq he
    have hpos := abs_pos.mpr ha.ne
    exact (hf.comp s (hu.of_le (by norm_num))).div
      (habs.rpow_const_of_ne hpos.ne') (Real.rpow_pos_of_pos hpos (p-1)).ne'
  exact ⟨hs,hs.sub ((contDiffAt_const.mul hdd).div hd ha.ne)⟩

theorem inverse_eq {y : E}
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hv : ContDiffAt ℝ 2 d.V y) (hu : ContDiffAt ℝ 2 U (d.V y))
    (ha : deriv U (d.V y) < 0) (hw : 0 < d.W y)
    (he : -d.pOp p (U ∘ d.V) y = f (U (d.V y))) :
    d.pOp p d.V y = rate p U f (d.V y) * (d.W y)^(p/2) +
      source p U f (d.V y) * (1-(d.W y)^(p/2)) := by
  rw [d.pOp_comp hg hv hu ha hw] at he
  have hpw : |deriv U (d.V y)|^(p-1) =
      |deriv U (d.V y)|^(p-2)*(-deriv U (d.V y)) := by
    rw [show p-1 = p-2+1 by ring, Real.rpow_add_one (abs_pos.mpr ha.ne).ne', abs_of_neg ha]
  have hpos := Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) (p-2)
  unfold rate source
  rw [← he,hpw]
  change d.pOp p d.V y = _ * (d.Q d.V y)^(p/2) + _ * (1 - (d.Q d.V y)^(p/2))
  field_simp [ha.ne,hpos.ne']
  ring

theorem line_V :
    HasDerivAt (fun t : ℝ => d.V (d.x+t • d.e none)) d.c 0 := by
  simpa only [d.dv,ite_true] using
    part_curveAt (d.smooth_V.of_le (by norm_num)) (d.e none)

theorem inverse_near (hu : ContDiffAt ℝ 2 U (d.V d.x))
    (ha : deriv U (d.V d.x) < 0)
    (he : ∀ᶠ y in 𝓝 d.x, -d.pOp p (U ∘ d.V) y = f (U (d.V y))) :
    ∀ᶠ y in 𝓝 d.x, d.pOp p d.V y = rate p U f (d.V y) * (d.W y)^(p/2) +
      source p U f (d.V y) * (1-(d.W y)^(p/2)) := by
  have hdu : ContDiffAt ℝ 1 (deriv U) (d.V d.x) := part_regularAt (n:=1) hu 1
  have hg : ∀ᶠ y in 𝓝 d.x, ∀ i j, ContDiffAt ℝ 1 (d.g i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((d.hg i j).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by simp)
  filter_upwards [hg,d.smooth_V.eventually (by simp),
    d.hv.continuousAt.eventually (hu.eventually (by simp)),
    d.hv.continuousAt.eventually (hdu.continuousAt.eventually (gt_mem_nhds ha)),
    d.smooth_W.continuousAt.eventually (lt_mem_nhds d.w_pos),he] with y hg' hv' hu' ha' hw' he'
  exact d.inverse_eq hg' hv' hu' ha' hw' he'

theorem inverse_axis (hu : ContDiffAt ℝ 2 U (d.V d.x)) (ha : deriv U (d.V d.x) < 0)
    (he : ∀ᶠ y in 𝓝 d.x, -d.pOp p (U ∘ d.V) y = f (U (d.V y))) :
    d.pLaplacian p =ᶠ[𝓝 (0:ℝ)] fun t =>
      rate p U f (d.V (d.x+t • d.e none)) * (d.W (d.x+t • d.e none))^(p/2) +
      source p U f (d.V (d.x+t • d.e none)) * (1-(d.W (d.x+t • d.e none))^(p/2)) := by
  have hline : Continuous (fun t : ℝ => d.x+t • d.e none) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : ℝ => d.x+t • d.e none) (𝓝 0) (𝓝 d.x) := by
    simpa using hline.tendsto 0
  filter_upwards [hlim.eventually (d.inverse_near hu ha he)] with t ht
  rw [← d.pOp_axis]
  exact ht

end
end PLaplace.Normal.LocalData
