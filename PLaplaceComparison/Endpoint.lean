module

public import PLaplaceComparison.Uniqueness

@[expose] public section


/-! Uniqueness up to the closed end of a common interval of positivity. -/
namespace PLaplace
open Set Filter Topology

def SourceLip (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C ≥ 0,
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C*|x-y|

namespace InitialBranch

variable {m : ℕ} {p R : ℝ} {S f U V Y Z : ℝ → ℝ}

private theorem extend_eq (hU : ContinuousOn U (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (hr : 0 < R) (he : EqOn U V (Ico 0 R)) : EqOn U V (Icc 0 R) := by
  intro t ht
  rcases ht.2.eq_or_lt with e | h
  · subst t
    have hh : U =ᶠ[𝓝[<] R] V := by
      filter_upwards [Ioo_mem_nhdsLT hr] with x hx
      exact he ⟨hx.1.le,hx.2⟩
    exact tendsto_nhds_unique
      (((hU.continuousAt (Ici_mem_nhds hr)).tendsto.mono_left nhdsWithin_le_nhds).congr' hh)
      ((hV.continuousAt (Ici_mem_nhds hr)).tendsto.mono_left nhdsWithin_le_nhds)
  exact he ⟨ht.1,h⟩

theorem unique_to_endpoint (h : InitialBranch m p S f U Y) (k : InitialBranch m p S f V Z)
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ r > 0, 0 < S r)
    (hL : SourceLip f) (h0 : U 0 = V 0) (hr : 0 < R)
    (hu : ∀ t ∈ Ico 0 R, 0 < U t) :
    EqOn U V (Icc 0 R) ∧ EqOn Y Z (Icc 0 R) := by
  have both (T : ℝ) (ht : 0 < T) (htr : T ≤ R)
      (hv : ∀ t ∈ Ico 0 T, 0 < V t) :
      EqOn U V (Icc 0 T) ∧ EqOn Y Z (Icc 0 T) := by
    have hh (x : ℝ) (hx : x ∈ Ico 0 T) := h.uniqueness k hc hs hL h0
      (R := x) (fun t ht' => hu t ⟨ht'.1,ht'.2.trans_lt (hx.2.trans_le htr)⟩)
      (fun t ht' => hv t ⟨ht'.1,ht'.2.trans_lt hx.2⟩)
    exact ⟨extend_eq h.cu k.cu ht (fun x hx => (hh x hx).1 (right_mem_Icc.mpr hx.1)),
      extend_eq h.cy k.cy ht (fun x hx => (hh x hx).2 (right_mem_Icc.mpr hx.1))⟩
  rcases k.alternative hc hs with hglob | ⟨Q,hQ,hq,hv,_⟩
  · exact both R hr le_rfl (fun t ht => hglob.pos t ht.1)
  rcases lt_or_ge Q R with hqr | hqr
  · have he := (both Q hQ hqr.le hv).1 (right_mem_Icc.mpr hQ.le)
    exact False.elim ((hu Q ⟨hQ.le,hqr⟩).ne' (he.trans hq))
  exact both R hr le_rfl (fun t ht => hv t ⟨ht.1,ht.2.trans_le hqr⟩)

end InitialBranch
end PLaplace
