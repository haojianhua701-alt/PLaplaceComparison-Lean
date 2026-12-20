module

public import PLaplaceComparison.LimitProfile

@[expose] public section


/-!
# Nearby branches with larger central height

On each fixed compact interval, solutions whose central heights decrease
to that of an entire branch stay positive for all sufficiently large
indices. The first zero beyond this interval is left unrestricted.
-/

namespace PLaplace.Hyperbolic
open Set Filter Topology Existence

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}

private theorem nearby_data (h : Radial m p (Flux.S K) f U Y) (hk : 0 < K)
    (hf : ContinuousOn f (Ici 0)) (hfm : MonotoneOn f (Ici 0)) (hL : SourceLip f)
    {t : ℝ} (ht : 0 < t) :
    ∃ d : Problem m p, ∃ D : ℕ → Problem m p,
      Problem.Converges D d ∧ SourceLip d.f ∧ EqOn U d.U (Icc 0 t) ∧
      EqOn Y d.Y (Icc 0 t) ∧
      ∀ n, InitialBranch m p (Flux.S K) f (D n).U (D n).Y ∧ U 0 < (D n).U 0 := by
  let Q (b : ℝ) (hb : 0 < b) : Problem m p :=
    Problem.ofData K b f h.hm h.hp hk.le hb hf h.fpos hfm
  have hb := h.pos 0 le_rfl
  let d := Q (U 0) hb
  let D (n : ℕ) := Q (U 0 + 1 / ((n : ℝ) + 1)) (by positivity)
  have hconv : Problem.Converges D d := by
    refine ⟨tendsto_const_nhds, ?_, fun _ _ => tendsto_const_nhds⟩
    change Tendsto (fun n : ℕ => U 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (U 0))
    simpa only [add_zero] using
      (tendsto_const_nhds (x := U 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hbranch (b : ℝ) (hb' : 0 < b) :
      InitialBranch m p (Flux.S K) f (Q b hb').U (Q b hb').Y := by
    rw [← weight_hyperbolic hk]
    exact (Q b hb').branch
  have hi : InitialBranch m p (Flux.S K) f U Y :=
    ⟨h.hm, h.hp, hb, h.nonneg, h.pole, h.cu, h.cy, fun r hr _ => h.du r hr,
      fun r hr _ => h.flux r hr, h.fpos, h.fmono, h.fc⟩
  have hc : ContinuousOn (Flux.S K) (Ici 0) :=
    (continuous_iff_continuousAt.mpr (fun t => (Flux.s_deriv hk t).continuousAt)).continuousOn
  obtain ⟨hu,hy⟩ := hi.unique_to_endpoint (hbranch _ hb) hc (fun _ hr => Flux.s_pos hk hr)
    hL d.initial.symm ht (fun s hs => h.pos s hs.1)
  refine ⟨d,D,hconv,hL,hu,hy,?_⟩
  intro n
  refine ⟨hbranch _ _,?_⟩
  rw [(D n).initial]
  change U 0 < U 0 + 1 / ((n : ℝ) + 1)
  exact lt_add_of_pos_right _ (by positivity)

private theorem nearby_choose (h : Radial m p (Flux.S K) f U Y) (hk : 0 < K)
    {d : Problem m p} {D : ℕ → Problem m p} {t ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (hu : EqOn U d.U (Icc 0 t)) (hy : EqOn Y d.Y (Icc 0 t))
    (hD : ∀ n, InitialBranch m p (Flux.S K) f (D n).U (D n).Y ∧ U 0 < (D n).U 0)
    (hU : TendstoUniformlyOn (fun n => (D n).U) d.U atTop (Icc 0 t))
    (hY : TendstoUniformlyOn (fun n => (D n).Y) d.Y atTop (Icc 0 t)) :
    ∃ V Z : ℝ → ℝ, InitialBranch m p (Flux.S K) f V Z ∧ U 0 < V 0 ∧
      (∀ s ∈ Icc 0 t, 0 < V s) ∧ |V t - U t| < ε ∧ |Z t - Y t| < ε := by
  have hp := h.pos t ht.le
  obtain ⟨n,h1,h2⟩ := ((Metric.tendstoUniformlyOn_iff.mp hU _ (lt_min hp he)).and
    (Metric.tendstoUniformlyOn_iff.mp hY _ he)).exists
  have hnear (s : ℝ) (hs : s ∈ Icc 0 t) : |U s - (D n).U s| < min (U t) ε := by
    rw [hu hs, ← Real.dist_eq]
    exact h1 s hs
  have htp : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  refine ⟨(D n).U,(D n).Y,(hD n).1,(hD n).2,?_,?_,?_⟩
  · intro s hs
    have hle : U t ≤ U s := (decreasing h hk).antitoneOn hs.1 ht.le hs.2
    have hlt := (lt_min_iff.mp (hnear s hs)).1
    linarith only [hle, (abs_lt.mp hlt).2]
  · rw [abs_sub_comm]
    exact (lt_min_iff.mp (hnear _ htp)).2
  rw [hy htp, abs_sub_comm, ← Real.dist_eq]
  exact h2 t htp

/-- Every finite positive interval of an entire profile persists for some
larger central value. The height and speed at its end converge together. -/
theorem nearby (h : Radial m p (Flux.S K) f U Y) (hk : 0 < K)
    (hf : ContinuousOn f (Ici 0)) (hfm : MonotoneOn f (Ici 0)) (hL : SourceLip f) :
    ∀ t > 0, ∀ ε > 0, ∃ V Z : ℝ → ℝ, InitialBranch m p (Flux.S K) f V Z ∧
      U 0 < V 0 ∧ (∀ s ∈ Icc 0 t, 0 < V s) ∧ |V t - U t| < ε ∧ |Z t - Y t| < ε := by
  intro t ht ε he
  obtain ⟨d,D,hconv,hL',hu,hy,hD⟩ := nearby_data h hk hf hfm hL ht
  have hp (s : ℝ) (hs : s ∈ Ico 0 t) : 0 < d.U s := by
    rw [← hu ⟨hs.1,hs.2.le⟩]
    exact h.pos s hs.1
  exact nearby_choose h hk ht he hu hy hD
    (hconv.heights hL' ht hp) (hconv.speeds hL' ht hp)

end PLaplace.Hyperbolic
