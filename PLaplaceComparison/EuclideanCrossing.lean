module

public import PLaplaceComparison.Branch
public import PLaplaceComparison.Endpoint
public import PLaplaceComparison.RadialCritical

@[expose] public section


/-! # The Euclidean first zero, starting with arbitrary central height -/

namespace PLaplace
open Set Existence

theorem Existence.Data.pole_derivative {m : ℕ} {p b : ℝ} {S f U : ℝ → ℝ}
    (d : Data m p b S f) (hc : ContinuousOn U (Ici 0)) (h0 : U 0 = b)
    (he : ∀ t ≥ 0, U t = trial m p b S (clip b f) U t) :
    HasDerivWithinAt U 0 (Ici 0) 0 := by
  have h := d.branch hc h0 (fun t ht _ => he t ht)
  have hd := height_deriv h.cy b 0
  rw [max_self,h.pole,neg_zero] at hd
  exact hd.hasDerivWithinAt.congr (fun x hx => he x hx) (he 0 le_rfl)

namespace Manuscript

/-- Lemma 3.4. The growth assumptions are needed only below the dimension.
A solution and its first zero are outputs. The profile agrees with every
other initial branch up to and including that zero. -/
theorem lemma_3_4 {m : ℕ} {p b : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p) (hb : 0 < b)
    (hf : ContinuousOn f (Ici 0)) (hpos : ∀ s > 0, 0 < f s)
    (hmono : MonotoneOn f (Ici 0)) (hl : SourceLip f)
    (hs : p < (m:ℝ)+1 → ∀ s > 0, s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x))
    (hratio : p < (m:ℝ)+1 → ∃ β A : ℝ,
      0 < β ∧ β < ((m:ℝ)+1)*p/((m:ℝ)+1-p) - p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, 0 < s → s ≤ t →
        (f t / t^(p-1)) / (f s / s^(p-1)) ≤ A*(t/s)^β) :
    ∃ U Y : ℝ → ℝ, ∃ R > 0,
      U 0 = b ∧ Y 0 = 0 ∧ HasDerivWithinAt U 0 (Ici 0) 0 ∧
      ContinuousOn U (Icc 0 R) ∧ ContinuousOn Y (Icc 0 R) ∧
      (∀ r ∈ Ico 0 R, 0 < U r) ∧ U R = 0 ∧
      0 < Y R ∧ HasDerivWithinAt U (-Y R) (Iic R) R ∧
      (∀ r ∈ Ioo 0 R, 0 < Y r ∧ HasDerivAt U (-Y r) r ∧
        HasDerivAt (fun t => t ^ m * Y t ^ (p-1)) (r ^ m * f (U r)) r) ∧
      ∀ V Z, InitialBranch m p id f V Z → V 0 = b →
        EqOn U V (Icc 0 R) ∧ EqOn Y Z (Icc 0 R) := by
  have d : Data m p b id f := ⟨hm,hp,hb,continuousOn_id,rfl,fun _ hr => hr,
    fun _ _ _ _ he => he,hf,hpos,hmono⟩
  obtain ⟨U,hu,h0,he⟩ := d.solve
  have h := d.branch hu h0 (fun t ht _ => he t ht)
  obtain ⟨R,hr,hz,hU,hY,hd⟩ := h.lemma_3_4 hf hs hratio
  refine ⟨U,_,R,hr,h0,h.pole,d.pole_derivative hu h0 he,
    hu.mono Icc_subset_Ici_self,h.cy.mono Icc_subset_Ici_self,hU,hz,hY,hd,?_,?_⟩
  · intro r hmem
    have hx (t : ℝ) (ht : t ∈ Icc 0 r) := hU t ⟨ht.1,ht.2.trans_lt hmem.2⟩
    exact ⟨h.positive_speed continuousOn_id (fun _ ht => ht) hmem.1
      (fun t ht => hx t ⟨ht.1,ht.2.le⟩),h.du r hmem.1 hx,h.flux r hmem.1 hx⟩
  intro V Z hv hv0
  exact h.unique_to_endpoint hv continuousOn_id (fun _ ht => ht) hl (h0.trans hv0.symm) hr hU

end Manuscript
end PLaplace
