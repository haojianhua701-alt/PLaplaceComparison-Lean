module

public import HeightSpeed

/-!
# The shooting interval for radial initial values

Finite first zeros persist under perturbation of the central height, and
their radii tend to infinity at any admissible limiting height. These two
facts follow directly from continuous dependence. The last statements
isolate the interval argument from the sign of the shooting derivative.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology PLaplace.Existence

variable {m : ℕ} {p a b : ℝ}

def crossingHeights (d : Problem m p) := Ioi 0 \ admissible m p d.f d.k

def firstZero (d : Problem m p) (b : ℝ) := endTime (changeHeight d b)

theorem hits_of_crossing (d : Problem m p) (hb : b ∈ crossingHeights d) :
    hits (changeHeight d b) (firstZero d b) := by
  let q := changeHeight d b
  have he : q.U 0 = b := q.initial.trans (value_at hb.1)
  rcases q.alternative with hh | ⟨r,hr,hz,hu,_⟩
  · exact (hb.2 ⟨q.U,q.Y,q.branch.entire hh.1,he⟩).elim
  have hh : hits q r := ⟨hr,hz,hu⟩
  change hits q (endTime q)
  rwa [hh.eq]

private theorem closed_at_positive_height (d : Problem m p) (hl : SourceLip d.f)
    (hb : 0 < b) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 b))
    (hm : ∀ n, x n ∈ admissible m p d.f d.k) :
    b ∈ admissible m p d.f d.k :=
  admissible_limit d.data.dim d.data.hp d.data.hf d.data.hfpos d.data.hfm hl d.hk hb
    (κ := fun _ => d.k) (fun _ => d.hk) hm tendsto_const_nhds hx

theorem crossingHeights_open (d : Problem m p) (hl : SourceLip d.f) :
    IsOpen (crossingHeights d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  have hpos : 0 < b := hb.1
  have hnear : ∀ᶠ x in 𝓝 b, x ∉ admissible m p d.f d.k := by
    by_contra hbad
    obtain ⟨x,hx,hm⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
    exact hb.2 (closed_at_positive_height d hl hpos hx (fun n => not_not.mp (hm n)))
  exact (lt_mem_nhds hpos : ∀ᶠ x in 𝓝 b, 0 < x).and hnear

theorem firstZero_continuousAt (d : Problem m p) (hl : SourceLip d.f)
    (hb : b ∈ crossingHeights d) : ContinuousAt (firstZero d) b := by
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  have hd := data_limit (d := d) hb.1 hx
  obtain ⟨hr,hz,hu⟩ := hits_of_crossing d hb
  obtain ⟨ρ,hρ,hxρ⟩ := hd.crossing hl hr hz hu
  apply hρ.congr'
  filter_upwards [hxρ] with n hn
  exact (hits.eq (d := changeHeight d (x n)) (R := ρ n) hn).symm

/-- A convergent sequence of crossing heights cannot have bounded first
zeros if the limiting profile is entire. -/
theorem firstZero_tendsto_atTop (d : Problem m p) (hl : SourceLip d.f)
    (hb : b ∈ admissible m p d.f d.k) :
    Tendsto (firstZero d) (𝓝[crossingHeights d] b) atTop := by
  let q := changeHeight d b
  have hq : ∀ t ≥ 0, 0 < q.U t := admissible_profile (d := q) hl (by
    change (changeHeight d b).b ∈ admissible m p d.f d.k
    rw [value_at (admissible_pos hb)]
    exact hb)
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  obtain ⟨hxt,hxi⟩ := tendsto_nhdsWithin_iff.mp hx
  have hd := data_limit (d := d) (admissible_pos hb) hxt
  apply tendsto_atTop.mpr
  intro T
  let R := max T 1
  have hr : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0,left_mem_Icc.mpr hr.le⟩
    (q.cont.mono (show Icc 0 R ⊆ Ici 0 from Icc_subset_Ici_self))
  have hu := hd.heights hl hr (fun _ ht => hq _ ht.1)
  filter_upwards [hxi,Metric.tendstoUniformlyOn_iff.mp hu _ (hq z hz.1)] with n hn hclose
  obtain ⟨hp,hzero,_⟩ := hits_of_crossing d hn
  by_contra! he
  have ht : firstZero d (x n) ∈ Icc 0 R :=
    ⟨hp.le,he.le.trans (le_max_left T 1)⟩
  have hle : q.U z ≤ q.U (firstZero d (x n)) := hmin ht
  have hdist := hclose _ ht
  rw [hzero,Real.dist_eq,abs_lt] at hdist
  change -q.U z < _ ∧ _ < q.U z at hdist
  linarith only [hdist.1,hdist.2,hle]

/-- A negative first-zero derivative gives strict decrease on each
closed subinterval of the crossing set. -/
theorem firstZero_decreasing_on (d : Problem m p) (hl : SourceLip d.f)
    (hder : ∀ b ∈ crossingHeights d, ∃ v < 0, HasDerivAt (firstZero d) v b)
    (hab : Icc a b ⊆ crossingHeights d) : StrictAntiOn (firstZero d) (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun _ hx => (firstZero_continuousAt d hl (hab hx)).continuousWithinAt
  intro x hx
  obtain ⟨v,hv,hd⟩ := hder x (hab (interior_subset hx))
  rwa [hd.deriv]

/-- No bounded right-hand endpoint of an interval of crossing heights
can be admissible when the first-zero derivative is negative. -/
theorem no_right_endpoint (d : Problem m p) (hl : SourceLip d.f)
    (hder : ∀ b ∈ crossingHeights d, ∃ v < 0, HasDerivAt (firstZero d) v b)
    (hab : a < b) (hgap : Ico a b ⊆ crossingHeights d) :
    b ∉ admissible m p d.f d.k := by
  intro hb
  obtain ⟨x,_,hx,hlim⟩ := exists_seq_strictMono_tendsto' hab
  have ht : Tendsto x atTop (𝓝[crossingHeights d] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,.of_forall fun n => hgap (Ioo_subset_Ico_self (hx n))⟩
  have hf := (firstZero_tendsto_atTop d hl hb).comp ht
  obtain ⟨n,hn⟩ := (hf.eventually (eventually_gt_atTop (firstZero d a))).exists
  have hsub : Icc a (x n) ⊆ crossingHeights d :=
    fun _ ht => hgap ⟨ht.1,ht.2.trans_lt (hx n).2⟩
  have hlt := (hx n).1
  exact (firstZero_decreasing_on d hl hder hsub
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).not_ge hn.le

/-- A smaller positive height than an entire initial height is also
entire, conditional on the derivative sign on the crossing set. -/
theorem downward_admissible (d : Problem m p) (hl : SourceLip d.f)
    (hder : ∀ b ∈ crossingHeights d, ∃ v < 0, HasDerivAt (firstZero d) v b)
    (hb : b ∈ admissible m p d.f d.k) (ha : a ∈ Ioc 0 b) :
    a ∈ admissible m p d.f d.k := by
  by_contra hno
  let A := admissible m p d.f d.k ∩ Ici a
  have hne : A.Nonempty := ⟨b,hb,ha.2⟩
  have hlo : ∀ x ∈ A, a ≤ x := fun _ hx => hx.2
  have hbd : BddBelow A := ⟨a,fun _ hx => hx.2⟩
  have hai : a ≤ sInf A := le_csInf hne hlo
  obtain ⟨x,_,hlim,hx⟩ := exists_seq_tendsto_sInf hne hbd
  have hi := closed_at_positive_height d hl (ha.1.trans_le hai) hlim (fun n => (hx n).1)
  have hs : a < sInf A := lt_of_le_of_ne hai (fun he => hno (he.symm ▸ hi))
  refine no_right_endpoint d hl hder hs ?_ hi
  intro t ht
  exact ⟨ha.1.trans_le ht.1,fun h => ht.2.not_ge (csInf_le hbd ⟨h,ht.1⟩)⟩

/-- The shooting set is an interval once the derivative sign has been
established. The supremum is attained by closedness at positive heights. -/
theorem admissible_interval_of_negative (d : Problem m p) (hl : SourceLip d.f)
    (hder : ∀ b ∈ crossingHeights d, ∃ v < 0, HasDerivAt (firstZero d) v b)
    (hne : (admissible m p d.f d.k).Nonempty) (hbd : BddAbove (admissible m p d.f d.k)) :
    admissible m p d.f d.k = Ioc 0 (sSup (admissible m p d.f d.k)) := by
  have hg := greatest_height d.data.dim d.data.hp d.data.hf d.data.hfpos d.data.hfm
    hl d.hk hne hbd
  exact Subset.antisymm (fun _ hx => ⟨admissible_pos hx,hg.2 hx⟩)
    (fun _ hx => downward_admissible d hl hder hg.1 hx)

end PLaplace.Phase.Slide
end
