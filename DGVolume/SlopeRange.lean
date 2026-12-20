module

public import RadialOrder

@[expose] public section
noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K s b : ℝ} {f U Y : ℝ → ℝ}

/-- The actual speeds of entire profiles at height s. -/
def slopes (m : ℕ) (p K : ℝ) (f : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {v | ∃ U Y, Radial m p (S K) f U Y ∧ ∃ r ≥ 0, U r = s ∧ Y r = v}

/-- Intermediate speeds on any interval of admissible central heights.
This includes the central endpoint where the inverse has no derivative. -/
theorem slopes_segment (d : Problem m p) (hl : SourceLip d.f)
    (hk : 0 < d.k) (hs : 0 < s) (hsb : s ≤ b)
    (ha : Icc s b ⊆ admissible m p d.f d.k) :
    ∃ U Y, Radial m p (S d.k) d.f U Y ∧ U 0 = b ∧
      Icc 0 (speed U Y s) ⊆ slopes m p d.k d.f s := by
  let F := fun x => speed (changeHeight d x).U (changeHeight d x).Y s
  have hc : ContinuousOn F (Icc s b) :=
    (height_speed_cont d hl hk hs).mono fun _ hx => ⟨ha hx,hx.1⟩
  obtain ⟨h,h0⟩ := changed_radial d hl hk (ha (left_mem_Icc.mpr hsb))
  have hz : F s = 0 := by
    have hi := speed_value h hk le_rfl
    rw [h0,h.pole] at hi
    exact hi
  obtain ⟨g,hg⟩ := changed_radial d hl hk (ha (right_mem_Icc.mpr hsb))
  refine ⟨_,_,g,hg,?_⟩
  intro v hv
  have hi : v ∈ Icc (F s) (F b) := by rw [hz]; exact hv
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hsb hc hi
  obtain ⟨q,hq⟩ := changed_radial d hl hk (ha hx)
  obtain ⟨hr,hU⟩ := radius_right ⟨hs,hx.1.trans_eq hq.symm⟩ q.cu (tendsto_zero q hk)
  refine ⟨_,_,q,_,hr,hU,?_⟩
  simpa only [F,speed,ite_eq_right hs.ne'] using he

theorem slopes_segment_of_data (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0)) (hs : 0 < s) (hsb : s ≤ b)
    (ha : Icc s b ⊆ admissible m p f K) :
    ∃ U Y, Radial m p (S K) f U Y ∧ U 0 = b ∧
      Icc 0 (speed U Y s) ⊆ slopes m p K f s := by
  obtain ⟨q,hc,hq,he,_⟩ := positive_extension hpos hfm hf.continuousOn
  let d := Problem.ofData K b q hm hp hK.le (hs.trans_le hsb) hc
    (fun x hx => by rw [he _ hx]; exact hpos x hx) hq
  have hq' : Icc s b ⊆ admissible m p q K := by rwa [admissible_congr he]
  obtain ⟨A,B,hA,h0,hI⟩ := slopes_segment d
    (sourceLip_congr he (sourceLip_of_c2 hf)) hK hs hsb hq'
  have htransfer {U Y : ℝ → ℝ} (h : Radial m p (S K) q U Y) :
      Radial m p (S K) f U Y :=
    ((to_branch h).change_source hf.continuousOn (fun x hx => (he x hx).symm)).entire h.pos
  refine ⟨A,B,htransfer hA,h0,?_⟩
  intro v hv
  obtain ⟨C,D,hC,hv'⟩ := hI hv
  exact ⟨C,D,htransfer hC,hv'⟩

end PLaplace.Phase.Slide

namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}

/-- An unconditional part of Lemma 5.2. All realized speeds lie below
the maximal phase curve. At all small heights, the spectrum also
contains a nondegenerate closed interval starting at zero. -/
theorem slopes_bounds (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p) :
    let b := sSup (admissible m p f K)
    (∀ V Z, Radial m p (S K) f V Z → V 0 = b →
      ∀ s > 0, s ≤ b → slopes m p K f s ⊆ Icc 0 (Slide.speed V Z s)) ∧
    ∃ a > 0, ∀ s ∈ Ioo 0 a, ∃ c > 0, Icc 0 c ⊆ slopes m p K f s := by
  constructor
  · intro V Z g h0 s _ _ v hv
    obtain ⟨U,Y,h,r,hr,rfl,rfl⟩ := hv
    exact ⟨h.nonneg _ hr,((radial_order hm hp hK hf hpos hfm hlim hle hO ht hg).2
      V Z g h0 U Y h r hr).2⟩
  obtain ⟨A,hA,ha⟩ := (lemma_4_2 hm hp hK hf hpos hfm hlim hle hO ht hg K le_rfl).1
  refine ⟨A/2,half_pos hA,?_⟩
  intro s hs
  obtain ⟨U,Y,h,h0,hI⟩ := slopes_segment_of_data hm hp hK hf hpos hfm hs.1 hs.2.le
    (fun _ hx => ha ⟨hs.1.trans_le hx.1,hx.2.trans_lt (half_lt_self hA)⟩)
  refine ⟨_,?_,hI⟩
  rw [Slide.speed,ite_eq_right hs.1.ne']
  exact speed_pos h hK (radius_pos ⟨hs.1,hs.2.trans_eq h0.symm⟩ h.cu (tendsto_zero h hK))

end PLaplace.Manuscript
end
