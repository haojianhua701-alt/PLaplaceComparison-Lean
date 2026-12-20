module

public import ContinuationSpeed

/-! # Uniform positive curvature perturbation in the blow-up argument -/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide PLaplace.Manuscript

variable {m : ℕ} {p a b c L : ℝ} {d : Problem m p} {f : ℝ → ℝ}

def recurve (d : Problem m p) (k : ℝ) (hk : 0 ≤ k) : Problem m p :=
  Problem.ofData k d.b d.f d.data.dim d.data.hp hk d.data.hb
    d.data.hf d.data.hfpos d.data.hfm

theorem perturb_window (hl : SourceLip d.f) (ha : 0 < a) (hac : a < c)
    (hi : Icc a c ⊆ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 a, b < atLevel d c s) :
    ∃ k : ℝ, ∃ hk : d.k < k,
      Icc a c ⊆ crossingHeights (recurve d k (d.hk.trans hk.le)) ∧
      ∀ s ∈ Icc 0 a, b < atLevel (recurve d k (d.hk.trans hk.le)) c s := by
  obtain ⟨k,_,hk,ht⟩ := exists_seq_strictAnti_tendsto' (lt_add_one d.k)
  let P (i : ℕ) := recurve d (k i) (d.hk.trans (hk i).1.le)
  have hconv : Problem.Converges P d :=
    ⟨ht,tendsto_const_nhds,fun _ _ => tendsto_const_nhds⟩
  have hfirst : ∀ᶠ i in atTop, Icc a c ⊆ crossingHeights (P i) := by
    by_contra hn
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    choose x hx hno using fun i => Set.not_subset.mp (hbad i)
    have hmem (i : ℕ) : x i ∈ admissible m p d.f (k (φ i)) := by
      by_contra h
      exact hno i ⟨ha.trans_le (hx i).1,h⟩
    obtain ⟨z,hz,ψ,hψ,ht'⟩ := isCompact_Icc.tendsto_subseq hx
    exact (hi hz).2 (admissible_limit d.data.dim d.data.hp d.data.hf d.data.hfpos
      d.data.hfm hl d.hk (ha.trans_le hz.1) (κ := fun i => k (φ (ψ i)))
      (fun i => d.hk.trans (hk _).1.le) (fun i => hmem (ψ i))
      (ht.comp (hφ.comp hψ).tendsto_atTop) ht')
  have hspeed : ∀ᶠ i in atTop, ∀ s ∈ Icc 0 a, b < atLevel (P i) c s := by
    by_contra hn
    obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    push Not at hbad
    choose x hx hle using hbad
    obtain ⟨z,hz,ψ,hψ,ht'⟩ := isCompact_Icc.tendsto_subseq hx
    have ht'' := moving_level (hconv.subseq (hφ.comp hψ)) hl
      (hi (right_mem_Icc.mpr hac.le)) tendsto_const_nhds ⟨hz.1,hz.2.trans_lt hac⟩ ht'
      (Eventually.of_forall fun i => (hx (ψ i)).1)
    exact (hs _ hz).not_ge (le_of_tendsto ht'' (Eventually.of_forall fun i => hle (ψ i)))
  obtain ⟨j,hj⟩ := (hfirst.and hspeed).exists
  exact ⟨k j,(hk j).1,hj⟩

theorem subcritical_window (hm : 0 < m) (hp : 1 < p)
    (hf : ContinuousOn f (Ici 0)) (hpos : ∀ s > 0, 0 < f s)
    (hmon : MonotoneOn f (Ici 0)) (hl : SourceLip f)
    (hg : ∀ x > 0, ∀ y ≥ x, f y / f x ≤ (y/x)^L)
    (hsub : p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) 0)
    (ha : 0 < a) (M : ℝ) :
    ∃ d : Problem m p, d.b = a ∧ d.f = f ∧ 0 < d.k ∧
      ∃ c > a, Icc a c ⊆ crossingHeights d ∧ ∀ s ∈ Icc 0 a, M < atLevel d c s := by
  let d := Problem.ofData 0 a f hm hp le_rfl ha hf hpos hmon
  have hcross (b : ℝ) (hb : 0 < b) : b ∈ crossingHeights d := by
    let e := changeHeight d b
    have h₁ : e.b = b := value_at hb
    have he : InitialBranch m p id f e.U e.Y := by
      rw [← weight_flat]
      exact e.branch
    obtain ⟨r,hr,hz,_⟩ := he.lemma_3_4 hf (fun h => (hsub h).1) (fun h => (hsub h).2)
    refine ⟨hb,fun h => ?_⟩
    have hb' : e.b ∈ admissible m p e.f e.k := by rw [h₁]; exact h
    exact (admissible_profile (d := e) hl hb' _ hr.le).ne' hz
  obtain ⟨B,_,hB⟩ := lemma_3_5 (L := L) (K := 0) hm hp le_rfl hpos
    (hmon.mono Ioi_subset_Ici_self) (Or.inr ⟨rfl,rfl,hf.mono Ioi_subset_Ici_self,hl,hg⟩)
    hsub a ha M
  let c := max (a+1) B
  have hc : a < c := (lt_add_one a).trans_le (le_max_left _ _)
  have hcp := ha.trans hc
  have hv (s : ℝ) (hs : s ∈ Icc 0 a) : M < atLevel d c s := by
    let e := changeHeight d c
    have he : e.U 0 = c := e.initial.trans (value_at hcp)
    obtain ⟨R,hR,hz,hU,hY⟩ := (hB c (le_max_right _ _) 0 ⟨le_rfl,le_rfl⟩).2
      _ _ e.branch he
    have hh : hits e R := ⟨hR,hz,hU⟩
    have hi : s ∈ Icc 0 (e.U 0) := by rw [he]; exact ⟨hs.1,hs.2.trans hc.le⟩
    obtain ⟨ht,het,_⟩ := hh.inverse_data hi
    unfold atLevel firstZero
    rw [show endTime (changeHeight d c) = R from hh.eq]
    exact hY _ ht (het.trans_le hs.2)
  obtain ⟨k,hk,hi,hs⟩ := perturb_window (d := d) hl ha hc
    (fun x hx => hcross x (ha.trans_le hx.1)) hv
  exact ⟨recurve d k (d.hk.trans hk.le),rfl,rfl,hk,c,hc,hi,hs⟩

end PLaplace.Continuation
end
