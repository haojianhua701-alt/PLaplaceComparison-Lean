module

public import BoundaryComparison
public import EqualPole

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

/-- Comparison at the limiting endpoint. The central height is a
conclusion, including the case where the putative order is reversed. -/
theorem limit_profiles (h : Radial m p (S K) f U Y)
    (g : Radial m p (S k) f V Z) (hK : 0 < K) (hk : K < k)
    (hc : ContinuousOn f (Ici 0)) (hfm : MonotoneOn f (Ici 0))
    (hl : SourceLip f) (hy : Tendsto Y atTop (𝓝 0))
    (hmax : IsGreatest (admissible m p f k) (V 0)) (hf : Fast m p k f) :
    U 0 < V 0 ∧ ∀ r ≥ 0, ∀ t ≥ 0, U r = V t → Y r < Z t := by
  have hk' := hK.trans hk
  let d := Problem.ofData k (max (U 0) (V 0)) f h.hm h.hp hk'.le
    ((h.pos _ le_rfl).trans_le (le_max_left _ _)) hc h.fpos hfm
  have hbr : InitialBranch m p (S k) f d.U d.Y := by
    rw [← weight_hyperbolic hk']
    exact d.branch
  have hbound {t : ℝ} (ht : 0 < t) := boundary_comparison (d := d) h hK hk hy hl hmax hf rfl ht
  have hi : d.U 0 = max (U 0) (V 0) := d.initial
  have hd := decreasing h hK
  have htop : U 0 < V 0 := by
    by_contra! hv
    obtain ⟨r,hr,t,ht,_,hu,he,hlt⟩ :=
      equal_pole (to_branch h) hbr hK hk (hi.trans (max_eq_left hv)).symm
    have hs : d.U t < U 0 := he.symm.trans_lt (hd le_rfl hr.le hr)
    have hle := hbound ht hu hs
    rw [← he,speed_value h hK hr.le] at hle
    exact hlt.not_ge hle
  have hmatch (r : ℝ) (hr : 0 ≤ r) : V r = d.U r ∧ Z r = d.Y r := by
    have h0 : V 0 = d.U 0 := (hi.trans (max_eq_right htop.le)).symm
    have hr' : 0 < r + 1 := by linarith
    have he := (to_branch g).unique_to_endpoint hbr
      (fun x _ => (s_deriv hk' x).continuousAt.continuousWithinAt)
      (fun _ hx => s_pos hk' hx) hl h0 hr' (fun _ ht => g.pos _ ht.1)
    have hr'' : r ∈ Icc 0 (r+1) := ⟨hr,le_add_of_nonneg_right zero_le_one⟩
    exact ⟨he.1 hr'',he.2 hr''⟩
  have hcompare (t : ℝ) (ht : 0 < t) (hs : V t < U 0) : speed U Y (V t) ≤ Z t := by
    obtain ⟨he,he'⟩ := hmatch t ht.le
    rw [he,he']
    apply hbound ht _ (he.symm.trans_lt hs)
    intro r hr
    rw [← (hmatch r hr.1).1]
    exact g.pos _ hr.1
  refine ⟨htop,?_⟩
  intro r hr t ht he
  have ht' := ht.lt_of_ne (by
    intro e
    have hle := hd.antitoneOn le_rfl hr hr
    rw [he,← e] at hle
    exact htop.not_ge hle)
  rcases hr.eq_or_lt with h0|hr'
  · rw [← h0,h.pole]
    exact speed_pos g hk' ht'
  have hs := hd le_rfl hr hr'
  have hs' : U r < V 0 := hs.trans htop
  have hp := h.pos _ hr
  have hd' := decreasing g hk'
  have hlim := tendsto_zero h hK
  have hlim' := tendsto_zero g hk'
  have hx : radius U (U r) = r :=
    hd.injOn (invFunOn_apply_mem hr) hr (invFunOn_apply_eq hr)
  have hz : radius V (U r) = t := by
    rw [he]
    exact hd'.injOn (invFunOn_apply_mem ht) ht (invFunOn_apply_eq ht)
  refine interior_contact (to_branch h) (to_branch g) hK hk hr' ht'
    (fun _ hh => h.pos _ hh.1) (fun _ hh => g.pos _ hh.1)
    hx hz ((radius_cont h.cu hd hlim).continuousAt (Ioc_mem_nhds hp hs))
    ((radius_cont g.cu hd' hlim').continuousAt (Ioc_mem_nhds hp hs')) ?_
  filter_upwards [Ioo_mem_nhds hp hs] with z hi'
  have hv : z ∈ Ioo 0 (V 0) := ⟨hi'.1,hi'.2.trans htop⟩
  have ht₁ := radius_pos hv g.cu hlim'
  have ht₂ := (radius_right (Ioo_subset_Ioc_self hv) g.cu hlim').2
  refine ⟨(radius_right (Ioo_subset_Ioc_self hi') h.cu hlim).2,ht₂,?_⟩
  have ht₃ := hcompare _ ht₁ (ht₂.trans_lt hi'.2)
  rwa [ht₂,speed,ite_eq_right hi'.1.ne'] at ht₃

end PLaplace.Phase.Slide
end
