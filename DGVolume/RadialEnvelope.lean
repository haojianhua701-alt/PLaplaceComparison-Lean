module

public import LimitProfiles
public import SpeedDecay

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

/-- Construct maximal solutions at parameters decreasing to K. The
upper semicontinuity and the strict comparison squeeze their heights. -/
theorem approach_maximum (h : Radial m p (S K) f U Y)
    (g : Radial m p (S K) f V Z) (hK : 0 < K)
    (hc : ContinuousOn f (Ici 0)) (hfm : MonotoneOn f (Ici 0)) (hl : SourceLip f)
    (hm : ∀ k > K, IsGreatest (admissible m p f k) (sSup (admissible m p f k)))
    (hsc : ∀ ε > 0, ∀ᶠ k in 𝓝[Ici K] K, sSup (admissible m p f k) < V 0 + ε)
    (hf : ∀ k > K, Fast m p k f) :
    ∃ (d : Problem m p) (D : ℕ → Problem m p), d.U 0 = V 0 ∧ d.f = f ∧ d.k = K ∧
      Problem.Converges D d ∧
      ∀ i : ℕ, (∀ t ≥ 0, 0 < (D i).U t) ∧ ∀ r ≥ 0, ∀ t ≥ 0,
        U r = (D i).U t → Y r < (D i).Y t := by
  let d := Problem.ofData K (V 0) f g.hm g.hp hK.le (g.pos 0 le_rfl) hc g.fpos hfm
  obtain ⟨k,_,hk,hlim⟩ := exists_seq_strictAnti_tendsto' (lt_add_one K)
  let b := fun n => sSup (admissible m p f (k n))
  have hpos (n : ℕ) : 0 < b n := admissible_pos (hm _ (hk n).1).1
  let D := fun n => Problem.ofData (k n) (b n) f g.hm g.hp (hK.trans (hk n).1).le
    (hpos n) hc g.fpos hfm
  have hu (n : ℕ) : ∀ t ≥ 0, 0 < (D n).U t :=
    admissible_profile (d := D n) hl (hm _ (hk n).1).1
  have hD (n : ℕ) : Radial m p (S (k n)) f (D n).U (D n).Y := by
    rw [← weight_hyperbolic (hK.trans (hk n).1)]
    exact (D n).branch.entire (hu n)
  have hmax (n : ℕ) : IsGreatest (admissible m p f (k n)) ((D n).U 0) := by
    rw [(D n).initial]
    exact hm _ (hk n).1
  have hlow (n : ℕ) : V 0 < b n := by
    have hi := (limit_profiles g (hD n) hK (hk n).1 hc hfm hl (entire_decay g hK)
      (hmax n) (hf _ (hk n).1)).1
    exact hi.trans_eq (D n).initial
  have hb : Tendsto b atTop (𝓝 (V 0)) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans (hlow n),?_⟩
    intro a ha
    have ht : Tendsto k atTop (𝓝[Ici K] K) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun n => (hk n).1.le⟩
    have he := ht.eventually (hsc _ (sub_pos.mpr ha))
    simp only [show V 0 + (a - V 0) = a by ring] at he
    exact he
  refine ⟨d,D,d.initial,rfl,rfl,⟨hlim,hb,fun _ _ => tendsto_const_nhds⟩,fun n => ⟨hu n,?_⟩⟩
  exact (limit_profiles h (hD n) hK (hk n).1 hc hfm hl (entire_decay h hK)
    (hmax n) (hf _ (hk n).1)).2

/-- The sharp speed bound for arbitrary entire radial solutions at fixed
curvature. No assumption that the admissible heights form an interval. -/
theorem envelope (h : Radial m p (S K) f U Y)
    (g : Radial m p (S K) f V Z) (hK : 0 < K)
    (hc : ContinuousOn f (Ici 0)) (hfm : MonotoneOn f (Ici 0)) (hl : SourceLip f)
    (hm : ∀ k > K, IsGreatest (admissible m p f k) (sSup (admissible m p f k)))
    (hsc : ∀ ε > 0, ∀ᶠ k in 𝓝[Ici K] K, sSup (admissible m p f k) < V 0 + ε)
    (hf : ∀ k > K, Fast m p k f) :
    ∀ r ≥ 0, ∀ t ≥ 0, U r = V t → Y r ≤ Z t := by
  obtain ⟨d,D,h0,he,hk,hD,hstrict⟩ := approach_maximum h g hK hc hfm hl hm hsc hf
  have hbr : InitialBranch m p (S K) f d.U d.Y := by
    rw [← weight_hyperbolic hK,← hk,← he]
    exact d.branch
  have hmatch (r : ℝ) (hr : 0 ≤ r) : V r = d.U r ∧ Z r = d.Y r := by
    have hr' : 0 < r + 1 := by linarith
    have hq := (to_branch g).unique_to_endpoint hbr
      (fun x _ => (s_deriv hK x).continuousAt.continuousWithinAt)
      (fun _ hx => s_pos hK hx) hl h0.symm hr' (fun _ ht => g.pos _ ht.1)
    have hi : r ∈ Icc 0 (r+1) := ⟨hr,le_add_of_nonneg_right zero_le_one⟩
    exact ⟨hq.1 hi,hq.2 hi⟩
  intro r hr t ht hrt
  rcases hr.eq_or_lt with ha|ha
  · rw [← ha,h.pole]
    exact g.nonneg t ht
  have ht' : 0 < t + 1 := by linarith
  have hti : t ∈ Icc 0 (t+1) := ⟨ht,le_add_of_nonneg_right zero_le_one⟩
  have hp (x : ℝ) (hx : x ∈ Ico 0 (t+1)) : 0 < d.U x := by
    rw [← (hmatch _ hx.1).1]
    exact g.pos _ hx.1
  have hl' : SourceLip d.f := by rwa [he]
  have hut := (hD.heights hl' ht' hp).tendsto_at hti
  have hyt := hD.moving hl' ht' hp hti (x := fun _ => t)
    (Eventually.of_forall fun _ => ht) tendsto_const_nhds
  have hi : d.U t ∈ Ioo 0 (U 0) := by
    rw [← (hmatch _ ht).1,← hrt]
    exact ⟨h.pos _ hr,Hyperbolic.decreasing h hK le_rfl hr ha⟩
  have hct := (speed_cont h hK (entire_decay h hK)).continuousAt (Icc_mem_nhds hi.1 hi.2)
  have hs : speed U Y (d.U t) ≤ d.Y t := by
    apply le_of_tendsto_of_tendsto (hct.tendsto.comp hut) hyt
    filter_upwards [hut.eventually (isOpen_Ioo.mem_nhds hi)] with i hmem
    obtain ⟨hr',he'⟩ := radius_right (Ioo_subset_Ioc_self hmem) h.cu
      (Hyperbolic.tendsto_zero h hK)
    change speed U Y ((D i).U t) ≤ (D i).Y t
    rw [speed,ite_eq_right hmem.1.ne']
    exact ((hstrict i).2 _ hr' _ ht he').le
  rwa [← (hmatch _ ht).1,← hrt,speed_value h hK hr,← (hmatch _ ht).2] at hs

end PLaplace.Phase.Slide
end
