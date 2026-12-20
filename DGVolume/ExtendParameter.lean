module

public import BranchEnergy
public import EnergyBounds
public import TerminalBounds
public import TerminalVariation

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology Flux Existence Variation

variable {m : ℕ} {p b : ℝ}

def state (d : Problem m p) (t : ℝ) : ℝ × ℝ := (d.U t, energy d t)

def stateD (d : Problem m p) (t : ℝ) : ℝ × ℝ :=
  (-d.Y t, -((m:ℝ) * (C d.k t / S d.k t)) * d.Y t ^ p)

theorem state_estimate (d : Problem m p) (hl : SourceLip d.f)
    (hk : 0 < d.k) (hb : b ∈ crossingHeights d) :
    ∃ L > 0, ∀ᶠ x in 𝓝 b, ∀ t ∈ Icc (firstZero d b / 2) (firstZero d b),
      HasDerivAt (state (changeHeight d x)) (stateD (changeHeight d x) t) t ∧
      ‖stateD (changeHeight d x) t - stateD (changeHeight d b) t‖ ≤
        L * ‖state (changeHeight d x) t - state (changeHeight d b) t‖ := by
  obtain ⟨δ,hδ,B,hB,D,hD,he⟩ := terminal_bounds d hl hk hb
  have hM := d.data.hfpos _ hB
  have hJ (s : ℝ) (hs : s ≤ B) :
      ∃ v, |v| ≤ d.f B ∧ HasDerivAt (potential d.f) v s := by
    refine ⟨_,?_,potential_deriv d s⟩
    have h₀ : 0 ≤ d.f 0 := by
      have hf := (d.data.hf 0 le_rfl).tendsto.mono_left
        (nhdsWithin_mono _ (Ioi_subset_Ici_self : Ioi (0:ℝ) ⊆ Ici 0))
      exact ge_of_tendsto hf (show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ d.f y from
        (show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).mono fun y hy => (d.data.hfpos y hy).le)
    have hs' := le_max_right s 0
    rw [abs_of_nonneg (h₀.trans (d.data.hfm le_rfl hs' hs'))]
    exact d.data.hfm hs' hB.le (max_le hs hB.le)
  refine ⟨_,factor_pos d.data.hp hδ hD hM,?_⟩
  filter_upwards [he] with x hx
  intro t ht
  obtain ⟨hy,hu,hk'⟩ := hx t ht
  obtain ⟨hz,hw,_⟩ := he.self_of_nhds t ht
  have ht' := (half_pos (hits_of_crossing d hb).1).trans_le ht.1
  constructor
  · have hg := energy_deriv (changeHeight d x) hk ht' (hδ.trans_le hy)
    rw [neg_mul] at hg
    exact (canonical_deriv (changeHeight d x) ht').prodMk hg
  exact state_bound d.data.hp hδ hD hM hy hz hk' (source_increment hJ hu hw)

theorem parameter_energy (d : Problem m p) {t φ P : ℝ} (ht : 0 < t)
    (hy : 0 < (changeHeight d b).Y t)
    (hU : HasDerivAt (fun x => (changeHeight d x).U t) φ b)
    (hF : HasDerivAt (fun x => weight d.k t ^ m * (changeHeight d x).Y t ^ (p-1)) (-P) b) :
    HasDerivAt (fun x => state (changeHeight d x) t)
      (φ, (changeHeight d b).Y t * (-P / weight d.k t ^ m) +
        d.f (max ((changeHeight d b).U t) 0) * φ) b := by
  have ha := (pow_pos (weight_pos d.k d.hk t ht) m).ne'
  have hp := zero_lt_one.trans d.data.hp
  have hn := sub_pos.mpr d.data.hp
  have hv : HasDerivAt (fun x => (changeHeight d x).Y t ^ (p-1)) (-P / weight d.k t ^ m) b :=
    (hF.div_const _).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (mul_div_cancel_left₀ _ ha).symm)
  have hv' := (hv.rpow_const (p := p/(p-1))
    (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')).const_mul ((p-1)/p)
  have hv'' : HasDerivAt (fun x => (p-1)/p * (changeHeight d x).Y t ^ p)
      ((changeHeight d b).Y t * (-P / weight d.k t ^ m)) b := by
    refine (hv'.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x
      rw [← Real.rpow_mul ((changeHeight d x).branch.nonneg t ht.le),mul_div_cancel₀ _ hn.ne']
    rw [← Real.rpow_mul hy.le,show (p-1)*(p/(p-1)-1) = 1 by field_simp; ring,Real.rpow_one]
    field_simp
  exact hU.prodMk (hv''.add ((potential_deriv d _).comp b hU))


/-- Extend both components of the first variation. The flux variation
is recovered from the variation of energy on the terminal half. -/
theorem close_variation (d : Problem m p) (hl : SourceLip d.f)
    (hk : 0 < d.k) (hb : b ∈ crossingHeights d)
    (φ P : ℝ → ℝ)
    (hφ : ∀ t ∈ Ico 0 (firstZero d b), HasDerivAt (fun x => (changeHeight d x).U t) (φ t) b)
    (hP : ∀ t ∈ Ico 0 (firstZero d b), HasDerivAt
      (fun x => weight d.k t ^ m * (changeHeight d x).Y t ^ (p-1)) (-P t) b)
    (hc : ContinuousOn φ (Ico 0 (firstZero d b)))
    (hc' : ContinuousOn P (Ico 0 (firstZero d b))) :
    ∃ ψ T : ℝ → ℝ, EqOn ψ φ (Ico 0 (firstZero d b)) ∧ EqOn T P (Ico 0 (firstZero d b)) ∧
      ContinuousOn ψ (Icc 0 (firstZero d b)) ∧ ContinuousOn T (Icc 0 (firstZero d b)) ∧
      HasDerivAt (fun x => (changeHeight d x).U (firstZero d b)) (ψ (firstZero d b)) b := by
  let R := firstZero d b
  let q := changeHeight d b
  have hr : 0 < R := (hits_of_crossing d hb).1
  have ha := half_pos hr
  have har := half_lt_self hr
  obtain ⟨δ,hδ,_,_,_,_,he⟩ := terminal_bounds d hl hk hb
  have hy (t : ℝ) (ht : t ∈ Icc (R/2) R) : 0 < q.Y t :=
    hδ.trans_le (he.self_of_nhds t ht).1
  have hpair (t : ℝ) (ht : t ∈ Ico (R/2) R) := parameter_energy d (ha.trans_le ht.1)
    (hy _ (Ico_subset_Icc_self ht)) (hφ t ⟨ha.le.trans ht.1,ht.2⟩) (hP t ⟨ha.le.trans ht.1,ht.2⟩)
  obtain ⟨L,hL,hg⟩ := state_estimate d hl hk hb
  obtain ⟨W,hW,hW'⟩ := extend_parameter har hL
    (F := fun x => state (changeHeight d x)) (G := fun x => stateD (changeHeight d x))
    hg (fun t ht => ⟨_,hpair t ht⟩)
  let A := fun t => (W t).1
  let B := fun t => (d.f (max (q.U t) 0) * A t - (W t).2) * weight d.k t ^ m / q.Y t
  have hA : ContinuousOn A (Icc (R/2) R) := hW.fst
  have hB : ContinuousOn B (Icc (R/2) R) := by
    have hsub : Icc (R/2) R ⊆ Ici (0:ℝ) := fun _ ht => ha.le.trans ht.1
    have hv : ContinuousOn (fun t => max (q.U t) 0) (Icc (R/2) R) :=
      (continuous_id.max (continuous_const (y := (0:ℝ)))).comp_continuousOn (q.cont.mono hsub)
    have hu : ContinuousOn (fun t => d.f (max (q.U t) 0)) (Icc (R/2) R) :=
      d.data.hf.comp hv (fun _ _ => le_max_right _ 0)
    exact (((hu.mul hA).sub hW.snd).mul ((weight_cont d.k).pow m).continuousOn).div
      (q.branch.cy.mono hsub) (fun t ht => (hy t ht).ne')
  have hi (t : ℝ) (ht : t ∈ Ico (R/2) R) : A t = φ t ∧ B t = P t := by
    have hw := (hW' _ (Ico_subset_Icc_self ht)).unique (hpair t ht)
    have hn := (hy t (Ico_subset_Icc_self ht)).ne'
    have hp' := (pow_pos (weight_pos d.k d.hk t (ha.trans_le ht.1)) m).ne'
    unfold B A
    rw [hw]
    refine ⟨rfl,?_⟩
    change (d.f (max (q.U t) 0) * φ t - (q.Y t * (-P t / weight d.k t ^ m) +
      d.f (max (q.U t) 0) * φ t)) * weight d.k t ^ m / q.Y t = P t
    field_simp
    ring
  have patch (u v : ℝ → ℝ) (c : ContinuousOn u (Ico 0 R))
      (c' : ContinuousOn v (Icc (R/2) R)) (e : EqOn v u (Ico (R/2) R)) :
      ∃ z : ℝ → ℝ, EqOn z u (Ico 0 R) ∧ ContinuousOn z (Icc 0 R) ∧ z R = v R := by
    let z := fun t => if t < R then u t else v t
    have eu : EqOn z u (Ico 0 R) := fun _ ht => ite_eq_left ht.2
    have ev : EqOn z v (Icc (R/2) R) := by
      intro t ht
      unfold z
      split
      · exact (e (show t ∈ Ico (R/2) R from ⟨ht.1,by assumption⟩)).symm
      exact rfl
    refine ⟨z,eu,?_,ev (right_mem_Icc.mpr har.le)⟩
    rw [← Icc_union_Icc_eq_Icc ha.le har.le]
    have hs : Icc 0 (R/2) ⊆ Ico 0 R := fun _ ht => ⟨ht.1,ht.2.trans_lt har⟩
    exact ((c.mono hs).congr (eu.mono hs)).union_of_isClosed (c'.congr ev)
      isClosed_Icc isClosed_Icc
  obtain ⟨ψ,hψ,cψ,eψ⟩ := patch φ A hc hA (fun _ ht => (hi _ ht).1)
  obtain ⟨T,hT,cT,_⟩ := patch P B hc' hB (fun _ ht => (hi _ ht).2)
  refine ⟨ψ,T,hψ,hT,cψ,cT,?_⟩
  change HasDerivAt (fun x => (changeHeight d x).U R) (ψ R) b
  rw [eψ]
  exact hasDerivAt_iff_tendsto_slope.mpr
    (hasDerivAt_iff_tendsto_slope.mp (hW' R (right_mem_Icc.mpr har.le))).fst_nhds

end PLaplace.Phase.Slide
end
