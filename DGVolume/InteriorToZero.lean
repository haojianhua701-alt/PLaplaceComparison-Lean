module

public import ExtendParameter

@[expose] public section

/-! Uniqueness of the initial-height derivative allows us to use the
same variation on every interval lying before the first zero. -/
noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology Flux Existence

variable {m : ℕ} {p b : ℝ}

/-- Local positive-interval data for the height and flux derivatives. -/
def InteriorVariation (d : Problem m p) (b R : ℝ) : Prop :=
  ∃ φ P : ℝ → ℝ, φ 0 = 1 ∧ P 0 = 0 ∧ ContinuousOn φ (Icc 0 R) ∧ ContinuousOn P (Icc 0 R) ∧
    (∀ t ∈ Icc 0 R, HasDerivAt (fun x => (changeHeight d x).U t) (φ t) b) ∧
    (∀ t ∈ Icc 0 R, HasDerivAt
      (fun x => weight d.k t ^ m * (changeHeight d x).Y t ^ (p-1)) (-P t) b) ∧
    (∀ t ∈ Ioo 0 R, HasDerivAt φ (P t * (changeHeight d b).Y t /
      ((p-1) * (weight d.k t ^ m * (changeHeight d b).Y t ^ (p-1)))) t) ∧
    (∀ t ∈ Ioo 0 R, HasDerivAt P
      (-(weight d.k t ^ m * deriv d.f ((changeHeight d b).U t) * φ t)) t)

theorem join_variations (d : Problem m p) (hl : SourceLip d.f) (hk : 0 < d.k)
    (hb : b ∈ crossingHeights d)
    (hv : ∀ T ∈ Ioo 0 (firstZero d b), InteriorVariation d b T) :
    let R := firstZero d b
    ∃ φ P : ℝ → ℝ, φ 0 = 1 ∧ P 0 = 0 ∧ ContinuousOn φ (Icc 0 R) ∧ ContinuousOn P (Icc 0 R) ∧
      HasDerivAt (fun x => (changeHeight d x).U R) (φ R) b ∧
      (∀ t ∈ Ioo 0 R, HasDerivAt φ (P t * (changeHeight d b).Y t /
        ((p-1) * (weight d.k t ^ m * (changeHeight d b).Y t ^ (p-1)))) t) ∧
      (∀ t ∈ Ioo 0 R, HasDerivAt P
        (-(weight d.k t ^ m * deriv d.f ((changeHeight d b).U t) * φ t)) t) := by
  let R := firstZero d b
  let F := fun t x => (changeHeight d x).U t
  let G := fun t x => weight d.k t ^ m * (changeHeight d x).Y t ^ (p-1)
  let φ := fun t => deriv (F t) b
  let P := fun t => -deriv (G t) b
  have hr : 0 < R := (hits_of_crossing d hb).1
  have h0 : φ 0 = 1 ∧ P 0 = 0 := by
    obtain ⟨u,v,hu,hv',_,_,hf,hg,_⟩ := hv _ ⟨half_pos hr,half_lt_self hr⟩
    have ha := left_mem_Icc.mpr (half_pos hr).le
    exact ⟨(hf _ ha).deriv.trans hu,by
      unfold P G; rw [(hg _ ha).deriv,neg_neg,hv']⟩
  have hpt (t : ℝ) (ht : t ∈ Ico 0 R) :
      ContinuousWithinAt φ (Ico 0 R) t ∧ ContinuousWithinAt P (Ico 0 R) t ∧
      HasDerivAt (F t) (φ t) b ∧ HasDerivAt (G t) (-P t) b := by
    obtain ⟨T,htT,hT⟩ := exists_between ht.2
    obtain ⟨u,v,_,_,cu,cv,hf,hg,_⟩ := hv T ⟨ht.1.trans_lt htT,hT⟩
    have hi : t ∈ Icc 0 T := ⟨ht.1,htT.le⟩
    have hn : Icc 0 T ∈ 𝓝[Ico 0 R] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)]
        with s hs hs'
      exact ⟨hs.1,hs'.le⟩
    have hu : EqOn φ u (Icc 0 T) := fun s hs => (hf s hs).deriv
    have hw : EqOn P v (Icc 0 T) := fun s hs => by
      unfold P G; rw [(hg s hs).deriv,neg_neg]
    refine ⟨((cu.congr hu) _ hi).mono_of_mem_nhdsWithin hn,
      ((cv.congr hw) _ hi).mono_of_mem_nhdsWithin hn,?_,?_⟩
    · rw [hu hi]; exact hf _ hi
    rw [hw hi]; exact hg _ hi
  obtain ⟨ψ,Q,hψ,hQ,cψ,cQ,hder⟩ := close_variation d hl hk hb φ P
    (fun t ht => (hpt t ht).2.2.1) (fun t ht => (hpt t ht).2.2.2)
    (fun t ht => (hpt t ht).1) (fun t ht => (hpt t ht).2.1)
  have hz : (0:ℝ) ∈ Ico 0 (firstZero d b) := ⟨le_rfl,hr⟩
  refine ⟨ψ,Q,(hψ hz).trans h0.1,(hQ hz).trans h0.2,cψ,cQ,hder,?_⟩
  have pair (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt ψ (Q t * (changeHeight d b).Y t /
        ((p-1) * (weight d.k t ^ m * (changeHeight d b).Y t ^ (p-1)))) t ∧
      HasDerivAt Q (-(weight d.k t ^ m * deriv d.f ((changeHeight d b).U t) * ψ t)) t := by
    obtain ⟨T,htT,hT⟩ := exists_between ht.2
    obtain ⟨u,v,_,_,_,_,hf,hg,du,dv⟩ := hv T ⟨ht.1.trans htT,hT⟩
    have eqs : ∀ᶠ x in 𝓝 t, ψ x = u x ∧ Q x = v x := by
      filter_upwards [Ioo_mem_nhds ht.1 htT] with x hx
      have hi : x ∈ Ico 0 (firstZero d b) := ⟨hx.1.le,hx.2.trans hT⟩
      rw [hψ hi,hQ hi]
      exact ⟨(hf x (Ioo_subset_Icc_self hx)).deriv,by
        unfold P G; rw [(hg x (Ioo_subset_Icc_self hx)).deriv,neg_neg]⟩
    rw [eqs.self_of_nhds.2,eqs.self_of_nhds.1]
    exact ⟨(du t ⟨ht.1,htT⟩).congr_of_eventuallyEq (eqs.mono fun _ he => he.1),
      (dv t ⟨ht.1,htT⟩).congr_of_eventuallyEq (eqs.mono fun _ he => he.2)⟩
  exact ⟨fun t ht => (pair t ht).1,fun t ht => (pair t ht).2⟩

end PLaplace.Phase.Slide
end
