module

public import PoleLinear

/-!
# First variation with respect to the shooting height

Compactness supplies limits for every central-height sequence.
Uniqueness of the weighted linearized equation identifies all such
limits, including at the singular initial radius.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology PLaplace.Existence

variable {m : ℕ} {p R b : ℝ}

namespace Pole

theorem cluster (d : Problem m p) (hl : SourceLip d.f)
    (hf : ContDiffOn ℝ 2 d.f (Ioi 0)) (hb : 0 < b) (hr : 0 < R)
    (hu : ∀ t ∈ Icc 0 R, 0 < u d b t) {W : ℝ → Prop}
    (hW : ∃ᶠ x in 𝓝[≠] b, W x) :
    ∃ φ P, Linearized d b R φ P ∧ ∃ z : ℕ → ℝ, (∀ n, W (z n)) ∧
      (∀ t ∈ Icc 0 R, Tendsto (fun n => qU d b (z n) t) atTop (𝓝 (φ t))) ∧
      (∀ t ∈ Icc 0 R, Tendsto (fun n => qP d b (z n) t) atTop (𝓝 (P t))) := by
  obtain ⟨L,hL,hB⟩ := quotient_bounds d hl hb hr hu
  obtain ⟨x,hx,hx'⟩ := exists_seq_forall_of_frequently (hW.and_eventually hB)
  have hcu (v : ℝ) : ContinuousOn (u d v) (Icc 0 R) :=
    (change_branch d v).cu.mono Icc_subset_Ici_self
  have hi (n : ℕ) : qU d b (x n) 0 = 1 := by
    rw [qU,change_initial d (hx' n).2.pos,change_initial d hb,div_self (sub_ne_zero.mpr (hx' n).2.ne)]
  obtain ⟨κ,hκ,φ,hφ,hu'⟩ := compact_deriv
    (F := fun n => qU d b (x n)) (G := fun n => qY d b (x n))
    hr hL (fun n => ((hcu (x n)).sub (hcu b)).div_const _) hi
    (fun n _ ht => qU_deriv d b (x n) ht.1) (fun n => (hx' n).2.speed)
  obtain ⟨σ,hσ,P,hP,hp'⟩ := compact_deriv
    (F := fun n => qP d b (x (κ n))) (G := fun n => qF d b (x (κ n)))
    (c := 0) hr hL
    (fun n => ((flux_cont d b).sub (flux_cont d (x (κ n)))).div_const _)
    (fun n => by simp only [qP,flux_zero,sub_zero,zero_div])
    (fun n _ ht => qP_deriv d hu (hx' (κ n)).2.profile ht) (fun n => (hx' (κ n)).2.source)
  let z := fun n => x (κ (σ n))
  have hz : Tendsto z atTop (𝓝 b) :=
    ((hx.comp hκ.tendsto_atTop).comp hσ.tendsto_atTop).mono_right nhdsWithin_le_nhds
  have hlim (t : ℝ) (ht : t ∈ Icc 0 R) :
      Tendsto (fun n => qU d b (z n) t) atTop (𝓝 (φ t)) := (hu' t ht).comp hσ.tendsto_atTop
  exact ⟨φ,P,linearized_limit d hl hf hb hr hu hz (fun n => (hx' (κ (σ n))).2)
    hφ hP hlim hp',z,fun n => (hx' (κ (σ n))).1,hlim,hp'⟩

theorem derivatives (d : Problem m p) (hl : SourceLip d.f)
    (hf : ContDiffOn ℝ 2 d.f (Ioi 0)) (hb : 0 < b) (hr : 0 < R)
    (hu : ∀ t ∈ Icc 0 R, 0 < u d b t) {φ P : ℝ → ℝ} (h : Linearized d b R φ P)
    (t : ℝ) (ht : t ∈ Icc 0 R) :
    HasDerivAt (fun x => u d x t) (φ t) b ∧ HasDerivAt (fun x => flux d x t) (-P t) b := by
  have hlim : Tendsto (fun x => qU d b x t) (𝓝[≠] b) (𝓝 (φ t)) := by
    intro S hS
    change ∀ᶠ x in 𝓝[≠] b, qU d b x t ∈ S
    by_contra hbad
    obtain ⟨ψ,Q,hk,z,hz,hz',_⟩ := cluster d hl hf hb hr hu (not_eventually.mp hbad)
    have he := (h.unique hk hf hr hu t ht).1
    rw [he] at hS
    obtain ⟨n,hn⟩ := ((hz' t ht).eventually hS).exists
    exact hz n hn
  have hlim' : Tendsto (fun x => qP d b x t) (𝓝[≠] b) (𝓝 (P t)) := by
    intro S hS
    change ∀ᶠ x in 𝓝[≠] b, qP d b x t ∈ S
    by_contra hbad
    obtain ⟨ψ,Q,hk,z,hz,_,hz'⟩ := cluster d hl hf hb hr hu (not_eventually.mp hbad)
    have he := (h.unique hk hf hr hu t ht).2
    rw [he] at hS
    obtain ⟨n,hn⟩ := ((hz' t ht).eventually hS).exists
    exact hz n hn
  constructor
  · apply hasDerivAt_iff_tendsto_slope.mpr
    exact hlim.congr' (Eventually.of_forall fun x => by simp only [slope_def_field,qU])
  apply hasDerivAt_iff_tendsto_slope.mpr
  exact hlim'.neg.congr' (Eventually.of_forall fun x => by
    simp only [slope_def_field,qP,← neg_div,neg_sub])

end Pole

open Pole in
/-- The first variation is normalized at zero. Its signed weighted
flux is the negative of the height derivative of the original flux. -/
theorem pole_variation (d : Problem m p) (hl : SourceLip d.f)
    (hf : ContDiffOn ℝ 2 d.f (Ioi 0)) (hb : 0 < b) (hr : 0 < R)
    (hu : ∀ t ∈ Icc 0 R, 0 < (changeHeight d b).U t) :
    ∃ φ P : ℝ → ℝ, φ 0 = 1 ∧ P 0 = 0 ∧ ContinuousOn φ (Icc 0 R) ∧
      ContinuousOn P (Icc 0 R) ∧
      (∀ t ∈ Icc 0 R, HasDerivAt (fun x => (changeHeight d x).U t) (φ t) b) ∧
      (∀ t ∈ Icc 0 R, HasDerivAt
        (fun x => weight d.k t ^ m * (changeHeight d x).Y t ^ (p-1)) (-P t) b) ∧
      (∀ t ∈ Ioo 0 R, HasDerivAt φ (P t * (changeHeight d b).Y t /
        ((p-1) * (weight d.k t ^ m * (changeHeight d b).Y t ^ (p-1)))) t) ∧
      (∀ t ∈ Ioo 0 R, HasDerivAt P
        (-(weight d.k t ^ m * deriv d.f ((changeHeight d b).U t) * φ t)) t) := by
  obtain ⟨φ,P,h,_⟩ := Pole.cluster d hl hf hb hr hu (W := fun _ => True)
    (Eventually.of_forall (fun _ => trivial)).frequently
  have hd := derivatives d hl hf hb hr hu h
  exact ⟨φ,P,h.init,h.zero,h.cφ,h.cP,fun t ht => (hd t ht).1,fun t ht => (hd t ht).2,h.dφ,h.dP⟩

end PLaplace.Phase.Slide
end
