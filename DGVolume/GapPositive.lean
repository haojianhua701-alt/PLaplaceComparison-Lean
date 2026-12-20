module

public import GapContact

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

/-- Speeds at bounded heights on branches that reach zero. -/
def Fast (m : ℕ) (p k : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a > 0, ∀ M : ℝ, ∃ B : ℝ, ∀ U Y,
    InitialBranch m p (S k) f U Y → B ≤ U 0 →
    ∀ R > 0, U R = 0 → (∀ t ∈ Ico 0 R, 0 < U t) →
      ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t

variable {d : Problem m p} {B : ℝ}

/-- Continue the strict phase separation along the interval of finite profiles. -/
theorem gap_positive (h : Radial m p (S K) d.f U Y)
    (hK : 0 < K) (hk : K < d.k) (hy : Tendsto Y atTop (𝓝 0))
    (hl : SourceLip d.f) (hmax : IsGreatest (admissible m p d.f d.k) B)
    (hf : Fast m p d.k d.f) {b : ℝ} (hb : max (U 0) B < b) :
    0 < gap (speed U Y) (U 0) (changeHeight d b) := by
  have h0 := h.pos 0 le_rfl
  have hc := speed_cont h hK hy
  have hne (x : ℝ) (hx : max (U 0) B < x) :
      gap (speed U Y) (U 0) (changeHeight d x) ≠ 0 := by
    obtain ⟨hu,hb'⟩ := max_lt_iff.mp hx
    have he := value_at (d := d) (h0.trans hu)
    exact gap_ne_zero h hK hk hy (hits_of_greatest (hb'.trans_eq he.symm) hmax)
      (hu.trans_eq he.symm)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr h0.le⟩ hc
  obtain ⟨N,hN⟩ := hf _ h0 (speed U Y z)
  let x := max b N
  have hx := hb.trans_le (le_max_left b N)
  obtain ⟨hu,hb'⟩ := max_lt_iff.mp hx
  let q := changeHeight d x
  have he : q.b = x := value_at (h0.trans hu)
  have hq : hits q (endTime q) := hits_of_greatest (hb'.trans_eq he.symm) hmax
  have hstart : 0 < gap (speed U Y) (U 0) q := by
    obtain ⟨s,hs,hs'⟩ := (minimum_gap hq h0.le (hu.trans_eq he.symm) hc).1
    rw [hs',sub_pos]
    have hi : s ∈ Icc 0 (q.U 0) := by
      rw [q.initial,he]
      exact ⟨hs.1,hs.2.trans hu.le⟩
    obtain ⟨ht,het,_⟩ := hq.inverse_data hi
    have hbr : InitialBranch m p (S d.k) d.f q.U q.Y := by
      rw [← weight_hyperbolic (hK.trans hk)]
      exact q.branch
    apply lt_of_le_of_lt (hz hs)
    exact hN _ _ hbr (by rw [q.initial,he]; exact le_max_right _ _)
      _ hq.1 hq.2.1 hq.2.2 _ ht (het.trans_le hs.2)
  by_contra! hnon
  have hg := (gap_cont hl h0.le hc hmax).mono
    (show Icc b x ⊆ Ioi (max (U 0) B) from fun _ hu => hb.trans_le hu.1)
  obtain ⟨y,hy',hyz⟩ := intermediate_value_Icc (le_max_left b N) hg
    (show (0:ℝ) ∈ Icc (gap (speed U Y) (U 0) (changeHeight d b))
      (gap (speed U Y) (U 0) q) from ⟨hnon,hstart.le⟩)
  exact hne y (hb.trans_le hy'.1) hyz

end PLaplace.Phase.Slide
end
