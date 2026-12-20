module

public import SlopeRange
public import Elasticity
public import HeightDerivative

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology Flux Hyperbolic Existence

variable {m : ℕ} {p K b : ℝ} {f : ℝ → ℝ}

/-- The source in the equation only has prescribed values on positive
heights. Construct the auxiliary initial value problem with its own
continuous extension and transport the elasticity conditions. -/
theorem extend_source (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (he : ∀ s > 0, 0 < elasticity f p s)
    (hem : AntitoneOn (elasticity f p) (Ioi 0)) :
    ∃ d : Problem m p, d.k = K ∧ admissible m p d.f d.k = admissible m p f K ∧
      ContDiffOn ℝ 2 d.f (Ioi 0) ∧ (∀ s > 0, 0 < elasticity d.f p s) ∧
      AntitoneOn (elasticity d.f p) (Ioi 0) := by
  obtain ⟨q,hc,hq,heq,_⟩ := positive_extension hpos hfm hf.continuousOn
  let d := Problem.ofData K 1 q hm hp hK.le zero_lt_one hc
    (fun x hx => by rw [heq _ hx]; exact hpos x hx) hq
  have ha (x : ℝ) (hx : 0 < x) : Scale.H q p x = Scale.H f p x := by
    unfold Scale.H
    rw [heq x hx]
  have hb (x : ℝ) (hx : 0 < x) : elasticity q p x = elasticity f p x := by
    have hh : Scale.H q p =ᶠ[𝓝 x] Scale.H f p := by
      filter_upwards [lt_mem_nhds hx] with y hy using ha y hy
    rw [elasticity,elasticity,hh.deriv_eq,ha x hx]
  refine ⟨d,rfl,congrFun (admissible_congr heq) K,hf.congr heq,?_,?_⟩
  · exact fun s hs => (he _ hs).trans_eq (hb _ hs).symm
  intro a ha' c hc' hac
  exact (hb _ hc').trans_le ((hem ha' hc' hac).trans_eq (hb _ ha').symm)

/-- Once all lower initial heights are known to be admissible, the
continuous family reaches every intermediate speed. -/
theorem realized_lower (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0)) (ha : admissible m p f K = Ioc 0 b)
    {V Z : ℝ → ℝ} (g : Radial m p (S K) f V Z) (hb : V 0 = b)
    {s : ℝ} (hs : s ∈ Ioc 0 b) :
    Icc 0 (speed V Z s) ⊆ slopes m p K f s := by
  have hi : Icc s b ⊆ admissible m p f K := by
    rw [ha]
    exact fun _ ht => ⟨hs.1.trans_le ht.1,ht.2⟩
  obtain ⟨U,Y,h,h0,hI⟩ := slopes_segment_of_data hm hp hK hf hpos hfm hs.1 hs.2 hi
  obtain ⟨hr,hU⟩ := radius_right ⟨hs.1,hs.2.trans_eq h0.symm⟩ h.cu (tendsto_zero h hK)
  have ht := (to_branch h).unique_to_endpoint (to_branch g)
    (fun x _ => (s_deriv hK x).continuousAt.continuousWithinAt)
    (fun _ hx => s_pos hK hx) (sourceLip_of_c2 hf) (h0.trans hb.symm)
    (show 0 < radius U s + 1 by linarith) (fun _ hx => h.pos _ hx.1)
  have hj : radius U s ∈ Icc 0 (radius U s + 1) := ⟨hr,le_add_of_nonneg_right zero_le_one⟩
  have hval := speed_value g hK hr
  rw [← ht.1 hj,hU,← ht.2 hj] at hval
  rw [hval]
  rw [speed,ite_eq_right hs.1.ne'] at hI
  exact hI

end PLaplace.Phase.Slide
end
