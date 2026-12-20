module

public import CriticalApproximation
public import CriticalPlateau
public import PerturbWindow
public import UnscaledCharts

/-! # The critical power identity before using any classification theorem -/
@[expose] public section
noncomputable section
namespace PLaplace.Selection
open Set Filter Topology Metric PLaplace.Existence PLaplace.Continuation PLaplace.Phase.Slide
open PLaplace.VolumeTransfer PLaplace.Intrinsic
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open Bundle Manifold MeasureTheory TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

universe v

variable {m : ℕ} {p χ C l b a : ℝ}
  {X : Type v} [MetricSpace X] {u G : X → ℝ} {f g : ℝ → ℝ}

set_option maxHeartbeats 1500000 in
theorem critical_power [Nonempty X]
    (hm : 0 < m) (hp : 1 < p) (hpn : p < (m:ℝ)+1)
    (hχ : 1 < χ) (hC : 0 < C) (hl : 0 < l) (hb : 0 < b)
    (h : ManifoldData m p χ C l b 0 u G f univ) (hbd : BddAbove (range u))
    (hf : ContinuousOn f (Ici 0)) (hc : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hmon : MonotoneOn f (Ici 0))
    (hpo : ∀ s ∈ Ioc 0 (sSup (range u)), s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x))
    (hforms : BallForms.{v} m p) :
    ∃ c > 0, ∀ s ∈ Ioc 0 (sSup (range u)), f s = c*s^(((m:ℝ)+1)*p/((m:ℝ)+1-p)-1) := by
  let a := sSup (range u)
  have hv (x : X) : u x ∈ Ioc 0 a := ⟨h.2.1 _ (mem_univ _),le_csSup hbd (mem_range_self _)⟩
  have ha : 0 < a := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (hv x).1.trans_le (hv x).2
  have hfa := hpos a ha
  have hsrc (x : X) : |f (u x)| ≤ f a := by
    rw [abs_of_pos (hpos _ (hv x).1)]
    exact hmon (hv x).1.le ha.le (hv x).2
  obtain ⟨A,hA,hest⟩ := shifted_family.{v} m hp hχ hC hl hb
  let T := A*(a^(1-1/p)+(f a)^(1/p))
  have hT : 0 ≤ T := by unfold T; positivity
  have hgrad (x : X) : G x ≤ T * (u x)^(1/p) := by
    have hh := hest (x := x) h le_rfl one_pos hfa.le (subset_univ _) (fun y _ => hsrc y) x
      (mem_ball_self one_pos)
    rw [inv_one,add_zero,one_mul] at hh
    unfold T
    rw [mul_assoc,add_mul]
    refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hA.le)
    calc
      _ = (u x)^(1-1/p) * (u x)^(1/p) := by
        rw [← Real.rpow_add (hv x).1,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hv x).1.le (hv x).2
        (sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans hp)).mpr (by linarith))))
        (Real.rpow_nonneg (hv x).1.le _)
  have hLip := Hyperbolic.sourceLip_of_c2 hc
  obtain ⟨q,hq,hk,hf',hqL,hpow|⟨c,hac,hi,hs⟩⟩ :=
    critical_plateau_window hm hp hpn hf hpos hmon hLip ha hpo (T*a^(1/p))
  · exact hpow
  obtain ⟨k,hk',hi',hs'⟩ := perturb_window hqL ha hac hi hs
  let d := recurve q k (q.hk.trans hk'.le)
  have hdb : d.b = a := hq
  have hdk : 0 < d.k := hk.symm.trans_lt hk'
  obtain ⟨D,hconv,he,hagree,hc',hslope⟩ := approximate_plateau ha (hc.of_le (by norm_num)) hf hpos hmon d hf'
  obtain ⟨z,_,hz,hz'⟩ := exists_seq_tendsto_sSup (range_nonempty u) hbd
  choose o ho using hz'
  let V := fun (_ : ℕ) (x : X) => (u x,G x)
  let μ : ℕ → ℝ := fun _ => 1
  have hnn := h.proper.2.2
  have hbounds : Bounds (X := fun _ => X) (scaledBalls (Y := fun _ => X) o μ) V d.b p T := by
    rw [hdb]
    refine ⟨ha,hp,hT,?_,?_⟩
    · intro i N
      exact ⟨o i,by simp [scaledBalls]⟩
    intro N ε hε
    exact Eventually.of_forall fun _ x _ =>
      ⟨⟨(hv x).1,(hv x).2.trans (le_add_of_nonneg_right hε.le)⟩,hnn x,hgrad x⟩
  exfalso
  refine exclude_flat (κ := fun _ => 0) (c := c) hbounds hconv hqL hc' hslope
    hdk he (fun _ => one_pos) (fun _ => le_rfl) (by simp [μ])
    (hdb.trans_lt hac) ?_ ?_ ?_ ?_ hforms
  · rw [hdb]; exact hi'
  · rw [hdb]; exact hs'
  · rw [hdb]
    exact hz.congr' (Eventually.of_forall fun j => (ho j).symm)
  intro r hr
  obtain ⟨N,hN⟩ := exists_nat_gt (2*r)
  refine ⟨N,Eventually.of_forall fun i => ⟨?_,h.unchanged hp
    (fun x => hagree i _ (hv x).2) (o i) r⟩⟩
  intro x hx
  change 1*dist x (o i) ≤ (N:ℝ)
  rw [one_mul]
  have hx' := mem_ball.mp hx
  simp only [μ,div_one] at hx'
  exact (hx'.trans hN).le

end PLaplace.Selection
end
