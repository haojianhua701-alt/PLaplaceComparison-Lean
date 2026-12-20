module

public import PLaplaceComparison.Endpoint

@[expose] public section


/-!
# Compactness of dilated monotone sources

Only the tail of the sequence needs a common Lipschitz constant on
a fixed positive interval. Its extent can depend on the interval.
Convergence is imposed only at positive heights. The value of the
limit at zero is determined by the right limit.
-/

namespace PLaplace.Existence
open Set Filter Topology

variable {F : ℕ → ℝ → ℝ} {V : ℝ → ℝ} {a b L ε : ℝ}

private theorem source_cluster (hm : ∀ n, MonotoneOn (F n) (Ici 0))
    (hp : ∀ n, ∀ x ≥ 0, 0 ≤ F n x) (hb : ∀ x > 0, ∃ B, ∀ᶠ n in atTop, F n x ≤ B) :
    ∃ V : ℝ → ℝ, MapClusterPt V atTop (fun n t => F n (max t 0)) := by
  have h (t : ℝ) : ∃ C : ℝ, ∀ n, F n (max t 0) ≤ C := by
    have h0 := le_max_right t (0:ℝ)
    obtain ⟨B,hB⟩ := hb (max t 0 + 1) (by linarith)
    have hf : IsBoundedUnder (· ≤ ·) atTop (fun n => F n (max t 0 + 1)) := ⟨B,hB⟩
    obtain ⟨C,hC⟩ := hf.bddAbove_range
    exact ⟨C,fun n => (hm n h0 (show 0 ≤ max t 0 + 1 by linarith)
      (show max t 0 ≤ max t 0 + 1 by linarith)).trans (hC ⟨n,rfl⟩)⟩
  choose C hC using h
  have hc : IsCompact (Set.pi univ (fun t : ℝ => Icc 0 (C t))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨U,_,hU⟩ := hc.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun n t => F n (max t 0))
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall
      (fun n t _ => ⟨hp n _ (le_max_right _ _),hC t n⟩))))
  exact ⟨U,hU⟩

private theorem source_lipschitz
    (hu : MapClusterPt V atTop (fun n t => F n (max t 0))) (ha : 0 < a)
    (hl : ∀ᶠ n in atTop, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |F n s - F n t| ≤ L * |s-t|)
    (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
    |V s - V t| ≤ L * |s-t| := by
  by_contra! hlt
  have he : ∀ᶠ v : ℝ → ℝ in 𝓝 V, L * |s-t| < |v s - v t| :=
    (((continuous_apply s).sub (continuous_apply t)).abs.continuousAt).eventually
      (lt_mem_nhds hlt)
  obtain ⟨n,hn,hn'⟩ := ((hu.frequently he).and_eventually hl).exists
  simp only [max_eq_left (ha.le.trans hs.1),max_eq_left (ha.le.trans ht.1)] at hn
  exact (not_lt_of_ge (hn' s hs t ht)) hn

private theorem source_approximation
    (hu : MapClusterPt V atTop (fun n t => F n (max t 0))) (ha : 0 < a)
    (hl : ∀ᶠ n in atTop, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |F n s - F n t| ≤ L * |s-t|) (he : 0 < ε) :
    ∃ᶠ n in atTop, ∀ s ∈ Icc a b, |V s - F n s| < ε := by
  have he' : 0 < ε/3 := by positivity
  have hsmall (x : ℝ) : {t : ℝ | L * |t-x| < ε/3} ∈ 𝓝 x := by
    have hc : Continuous (fun t : ℝ => L * |t-x|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using he'))
  obtain ⟨T,hT,hcov⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
    (fun x => {t : ℝ | L * |t-x| < ε/3}) (fun x _ => hsmall x)
  have hclose : ∀ᶠ v : ℝ → ℝ in 𝓝 V, ∀ x ∈ T, |V x - v x| < ε/3 := by
    refine (eventually_all_finset T).mpr ?_
    intro x _
    have hc : Continuous (fun v : ℝ → ℝ => |V x-v x|) :=
      (continuous_const.sub (continuous_apply x)).abs
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using he'))
  apply ((hu.frequently hclose).and_eventually hl).mono
  rintro n ⟨hn,hnl⟩ s hs
  obtain ⟨x,hx,hnear⟩ := mem_iUnion₂.mp (hcov hs)
  have hxr := hT x hx
  have hn' := hn x hx
  simp only [max_eq_left (ha.le.trans hxr.1)] at hn'
  have h1 := (source_lipschitz hu ha hl s hs x hxr).trans_lt hnear
  have h2 := (hnl s hs x hxr).trans_lt hnear
  rw [abs_lt] at h1 h2 hn' ⊢
  constructor <;> linarith

private theorem source_extension
    (hn : ∀ t > 0, 0 ≤ V t) (hm : MonotoneOn V (Ioi 0)) (hl : SourceLip V) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ici 0) ∧ MonotoneOn f (Ici 0) ∧
      SourceLip f ∧ ∀ t > 0, f t = V t := by
  let A := V '' Ioi 0
  have hne : A.Nonempty := ⟨V 1,1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩
  have hbb : BddBelow A := ⟨0,by
    rintro _ ⟨t,ht,rfl⟩
    exact hn t ht⟩
  let f (t : ℝ) := if 0 < t then V t else sInf A
  have h0 : f 0 = sInf A := ite_eq_right (lt_irrefl _)
  have he (t : ℝ) (ht : 0 < t) : f t = V t := ite_eq_left ht
  have hf : MonotoneOn f (Ici 0) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with e | hlt
    · rw [e]
    have hyt : 0 < y := (show 0 ≤ x from hx).trans_lt hlt
    rw [he y hyt]
    rcases (show 0 ≤ x from hx).eq_or_lt with ex | hxt
    · rw [← ex,h0]
      exact csInf_le hbb ⟨y,hyt,rfl⟩
    rw [he x hxt]
    exact hm hxt hyt hxy
  have hfL : SourceLip f := by
    intro x y hx hxy
    obtain ⟨C,hC,hC'⟩ := hl x y hx hxy
    refine ⟨C,hC,?_⟩
    intro s hs t ht
    rw [he s (hx.trans_le hs.1), he t (hx.trans_le ht.1)]
    exact hC' s hs t ht
  refine ⟨f,?_,hf,hfL,he⟩
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with ex | hxt
  · subst x
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ha.trans_le (hf le_rfl hy hy)
    intro b hb
    rw [h0] at hb
    obtain ⟨_,⟨t,ht,rfl⟩,hbt⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with y hy hyt
    rw [← he t ht] at hbt
    have ht' : 0 ≤ t := le_of_lt ht
    have hyt' : y ≤ t := le_of_lt hyt
    exact (hf hy ht' hyt').trans_lt hbt
  obtain ⟨L,_,hL⟩ := hfL (x/2) (x+1) (by linarith) (by linarith)
  have hxi : x ∈ Ioo (x/2) (x+1) := ⟨by linarith,by linarith⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hc : Continuous (fun t : ℝ => L * |t-x|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  have hs : {t : ℝ | L*|t-x| < ε} ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (isOpen_Ioo.mem_nhds hxi))
  refine ⟨δ,hδ,?_⟩
  intro t _ ht
  obtain ⟨hnear,hti⟩ := hsub (Metric.mem_ball.mpr ht)
  rw [Real.dist_eq]
  exact (hL _ (Ioo_subset_Icc_self hti) _ (Ioo_subset_Icc_self hxi)).trans_lt hnear

theorem compact_source (F : ℕ → ℝ → ℝ)
    (hm : ∀ n, MonotoneOn (F n) (Ici 0))
    (hp : ∀ n, ∀ x ≥ 0, 0 ≤ F n x)
    (hb : ∀ x > 0, ∃ B, ∀ᶠ n in atTop, F n x ≤ B)
    (hl : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ L ≥ 0, ∀ᶠ n in atTop,
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F n x-F n y| ≤ L*|x-y|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ, ContinuousOn f (Ici 0) ∧
      MonotoneOn f (Ici 0) ∧ SourceLip f ∧
      ∀ x > 0, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨V,hV⟩ := source_cluster hm hp hb
  have hvL : SourceLip V := by
    intro a b ha hab
    obtain ⟨L,hL,hL'⟩ := hl a b ha hab
    exact ⟨L,hL,source_lipschitz hV ha hL'⟩
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hdiag (k : ℕ) :
      ∃ᶠ n in atTop, ∀ x ∈ Icc (δ k) ((k:ℝ)+1), |V x - F n x| < δ k := by
    have h1 : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have ha : δ k ≤ 1 := (div_le_one (by positivity)).mpr h1
    obtain ⟨_,_,hL⟩ := hl _ _ (hδ k) (ha.trans h1)
    exact source_approximation hV (hδ k) hL (hδ k)
  obtain ⟨φ,hφ,hφ'⟩ := extraction_forall_of_frequently hdiag
  have hv (x : ℝ) (hx : 0 < x) : Tendsto (fun n => F (φ n) x) atTop (𝓝 (V x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually (gt_mem_nhds he),hlim.eventually (gt_mem_nhds hx),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)] with n hn hl' hh
    rw [dist_comm,Real.dist_eq]
    exact (hφ' n x ⟨hl'.le,by linarith⟩).trans hn
  have hvp (x : ℝ) (hx : 0 < x) : 0 ≤ V x :=
    ge_of_tendsto (hv x hx) (Eventually.of_forall (fun n => hp (φ n) x hx.le))
  have hvm : MonotoneOn V (Ioi 0) := by
    intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto' (hv _ hx) (hv _ hy)
      (fun n => hm (φ n) (show 0 ≤ x from le_of_lt hx) (show 0 ≤ y from le_of_lt hy) hxy)
  obtain ⟨f,hc,hmono,hLip,he⟩ := source_extension hvp hvm hvL
  refine ⟨φ,hφ,f,hc,hmono,hLip,?_⟩
  intro x hx
  rw [he x hx]
  exact hv x hx

end PLaplace.Existence
