module

public import PLaplaceComparison.Radial

@[expose] public section


/-!
# Compactness for approximate radial profiles

A product cluster point inherits each local Lipschitz estimate.
Finitely many evaluations then control the sup norm on a fixed compact
interval. Diagonal extraction gives a subsequence on the whole half-line.
-/

namespace PLaplace.Existence
open Set Filter Topology

private theorem profile_cluster (u : ℕ → ℝ → ℝ)
    (hb : ∀ t ≥ 0, ∃ C : ℝ, ∀ n, |u n t| ≤ C) :
    ∃ U : ℝ → ℝ, MapClusterPt U atTop (fun n t => u n (max t 0)) := by
  choose C hC using fun t : ℝ => hb (max t 0) (le_max_right t 0)
  have hc : IsCompact (Set.pi univ (fun t : ℝ => Icc (-(C t)) (C t))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨U,_,hU⟩ := hc.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun n t => u n (max t 0))
    (le_principal_iff.mpr (Filter.mem_map.mpr
      (Eventually.of_forall (fun n t _ => abs_le.mp (hC t n)))))
  exact ⟨U,hU⟩

private theorem small_weight (x L ε : ℝ) (he : 0 < ε) :
    {t : ℝ | L * |t-x| < ε} ∈ 𝓝 x := by
  have hc : Continuous (fun t : ℝ => L * |t-x|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using he))

private theorem profile_lipschitz {u : ℕ → ℝ → ℝ} {U : ℝ → ℝ} {R L : ℝ}
    (hu : MapClusterPt U atTop (fun n t => u n (max t 0)))
    (hl : ∀ n, ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, |u n s - u n t| ≤ L * |s-t|)
    (s : ℝ) (hs : s ∈ Icc 0 R) (t : ℝ) (ht : t ∈ Icc 0 R) :
    |U s - U t| ≤ L * |s-t| := by
  by_contra! hlt
  have he : ∀ᶠ v : ℝ → ℝ in 𝓝 U, L * |s-t| < |v s - v t| :=
    (((continuous_apply s).sub (continuous_apply t)).abs.continuousAt).eventually
      (lt_mem_nhds hlt)
  obtain ⟨n, hn⟩ := (hu.frequently he).exists
  simp only [max_eq_left hs.1,max_eq_left ht.1] at hn
  exact (not_lt_of_ge (hl n s hs t ht)) hn

private theorem profile_approximation {u : ℕ → ℝ → ℝ} {U : ℝ → ℝ} {R L ε : ℝ}
    (hu : MapClusterPt U atTop (fun n t => u n (max t 0)))
    (hl : ∀ n, ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, |u n s - u n t| ≤ L * |s-t|)
    (he : 0 < ε) :
    ∃ᶠ n in atTop, ∀ s ∈ Icc 0 R, |U s - u n s| < ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨T,hT,hcov⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).elim_nhds_subcover
    (fun x => {t : ℝ | L * |t-x| < ε/3}) (fun x _ => small_weight x L _ he')
  have hclose : ∀ᶠ v : ℝ → ℝ in 𝓝 U, ∀ x ∈ T, |U x - v x| < ε/3 := by
    refine (eventually_all_finset T).mpr ?_
    intro x _
    have hc : Continuous (fun v : ℝ → ℝ => |U x-v x|) :=
      (continuous_const.sub (continuous_apply x)).abs
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using he'))
  apply (hu.frequently hclose).mono
  intro n hn s hs
  obtain ⟨x,hx,hnear⟩ := mem_iUnion₂.mp (hcov hs)
  have hxr := hT x hx
  have hn' := hn x hx
  simp only [max_eq_left hxr.1] at hn'
  have h1 := (profile_lipschitz hu hl s hs x hxr).trans_lt hnear
  have h2 := (hl n s hs x hxr).trans_lt hnear
  rw [abs_lt] at h1 h2 hn' ⊢
  constructor <;> linarith

theorem compact_profiles (u : ℕ → ℝ → ℝ)
    (hb : ∀ t ≥ 0, ∃ C : ℝ, ∀ n, |u n t| ≤ C)
    (hl : ∀ R > 0, ∃ L ≥ 0, ∀ n, ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R,
      |u n s - u n t| ≤ L * |s-t|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ℝ → ℝ, ContinuousOn U (Ici 0) ∧
      ∀ R > 0, TendstoUniformlyOn (fun n => u (φ n)) U atTop (Icc 0 R) := by
  obtain ⟨U,hu⟩ := profile_cluster u hb
  have hc : ContinuousOn U (Ici 0) := by
    intro x hx
    have hx' : 0 ≤ x := hx
    obtain ⟨L,_,hL⟩ := hl (x+1) (by linarith)
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (small_weight x L ε he) (Iio_mem_nhds (show x < x+1 by linarith)))
    refine ⟨δ,hδ,?_⟩
    intro t ht ht'
    obtain ⟨hnear,hlt⟩ := hsub (Metric.mem_ball.mpr ht')
    rw [Real.dist_eq]
    exact (profile_lipschitz hu hL t ⟨ht,le_of_lt hlt⟩ x ⟨hx',by linarith⟩).trans_lt hnear
  have hdiag (k : ℕ) :
      ∃ᶠ n in atTop, ∀ s ∈ Icc 0 ((k:ℝ)+1), |U s - u n s| < 1 / ((k:ℝ)+1) := by
    obtain ⟨L,_,hL⟩ := hl ((k:ℝ)+1) (by positivity)
    exact profile_approximation hu hL (by positivity)
  obtain ⟨φ,hφ,hφ'⟩ := extraction_forall_of_frequently hdiag
  refine ⟨φ,hφ,U,hc,?_⟩
  intro R _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)] with n hn hr
  intro x hx
  rw [Real.dist_eq]
  exact (hφ' n x ⟨hx.1, hx.2.trans (by linarith)⟩).trans hn

end PLaplace.Existence
