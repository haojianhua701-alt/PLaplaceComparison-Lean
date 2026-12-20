module

public import GapPositive

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {d : Problem m p} {B : ℝ}

theorem boundary_comparison (h : Radial m p (S K) d.f U Y)
    (hK : 0 < K) (hk : K < d.k) (hy : Tendsto Y atTop (𝓝 0))
    (hl : SourceLip d.f) (hmax : IsGreatest (admissible m p d.f d.k) B)
    (hf : Fast m p d.k d.f) (hb : d.b = max (U 0) B)
    {t : ℝ} (ht : 0 < t) (hu : ∀ r ∈ Icc 0 t, 0 < d.U r)
    (hs : d.U t < U 0) : speed U Y (d.U t) ≤ d.Y t := by
  obtain ⟨x,_,hx,hlim⟩ := exists_seq_strictAnti_tendsto' (lt_add_one d.b)
  let D := fun n => changeHeight d (x n)
  have hx' (n : ℕ) : (D n).b = x n := value_at (d.data.hb.trans (hx n).1)
  have hd : Problem.Converges D d :=
    ⟨tendsto_const_nhds,hlim.congr' (Eventually.of_forall fun n => (hx' n).symm),
     fun _ _ => tendsto_const_nhds⟩
  have hu' (r : ℝ) (hr : r ∈ Ico 0 t) := hu r (Ico_subset_Icc_self hr)
  have hc := speed_cont h hK hy
  have ht' : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  have hui := hd.heights hl ht hu'
  have hut := hui.tendsto_at ht'
  have hyt := hd.moving hl ht hu' ht' (x := fun _ => t)
    (Eventually.of_forall fun _ => ht.le) tendsto_const_nhds
  have hft := (hc.continuousAt (Icc_mem_nhds (hu _ ht') hs)).tendsto.comp hut
  apply le_of_tendsto_of_tendsto hft hyt
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht'⟩
    (d.cont.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hui _ (hu q hq),
    hut.eventually (gt_mem_nhds hs)] with n hn hlt
  have hpos (r : ℝ) (hr : r ∈ Icc 0 t) : 0 < (D n).U r := by
    have he := hn r hr
    have hle : d.U q ≤ d.U r := hmin hr
    rw [Real.dist_eq,abs_lt] at he
    linarith
  have he : max (U 0) B < x n := by rw [← hb]; exact (hx n).1
  have hg : 0 < gap (speed U Y) (U 0) (D n) := gap_positive h hK hk hy hl hmax hf he
  have hR : hits (D n) (endTime (D n)) :=
    hits_of_greatest (((max_lt_iff.mp he).2).trans_eq (hx' n).symm) hmax
  have htR : t ≤ endTime (D n) := by
    by_contra! hbad
    exact (hpos _ ⟨hR.1.le,hbad.le⟩).ne' hR.2.1
  have hbd := ((max_lt_iff.mp he).1).trans_eq (hx' n).symm
  have hh := hg.trans_le ((minimum_gap hR (h.pos 0 le_rfl).le hbd hc).2
    ((D n).U t) ⟨(hpos _ ht').le, hlt.le⟩)
  have hi := (strict_decrease (D n).branch (D n).data.hc (D n).data.hs hR.2.2).injOn
  have ht'' : t ∈ Icc 0 (endTime (D n)) := ⟨ht.le,htR⟩
  have hinv := hi (invFunOn_apply_mem ht'') ht'' (invFunOn_apply_eq ht'')
  rw [Problem.speedAt,hinv] at hh
  exact (sub_pos.mp hh).le

end PLaplace.Phase.Slide
end
