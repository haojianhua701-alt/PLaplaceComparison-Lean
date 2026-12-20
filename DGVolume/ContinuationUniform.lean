module

public import ContinuationBand

/-!
# Uniform control on a moving family of comparison profiles

The active set for the comparison cannot approach zero height. Once
this is known, only bounds on the source derivatives on compact positive
intervals are used. Convergence of the source derivatives is unnecessary.
-/
@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide
open PLaplace.Normal PLaplace.Normal.LocalData

variable {m : ℕ} {p a C R s : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

theorem source_deriv {U f : ℝ → ℝ} {t : ℝ} (p : ℝ)
    (hu : ContDiffAt ℝ 3 U t) (ha : deriv U t < 0) (hf : ContDiffAt ℝ 1 f (U t)) :
    deriv (source p U f) t = deriv f (U t) * deriv U t / |deriv U t|^(p-1) -
      source p U f t * (source p U f t - rate p U f t) := by
  have hdu : ContDiffAt ℝ 2 (deriv U) t := part_regularAt (n := 2) hu 1
  have hd := hdu.differentiableAt (by norm_num)
  have hh : HasDerivAt (fun s => |deriv U s|) (-deriv (deriv U) t) t := by
    apply hd.hasDerivAt.neg.congr_of_eventuallyEq
    exact (hdu.continuousAt.eventually (gt_mem_nhds ha)).mono fun _ hs => abs_of_neg hs
  have he : HasDerivAt (fun s => |deriv U s| ^ (p-1))
      ((p-1) * deriv (deriv U) t / deriv U t * |deriv U t|^(p-1)) t := by
    convert hh.rpow_const (p := p-1) (Or.inl (abs_pos.mpr ha.ne).ne') using 1
    rw [Real.rpow_sub_one (abs_pos.mpr ha.ne).ne' (p-1),abs_of_neg ha]
    field_simp [ha.ne]
  have hb := (hf.differentiableAt one_ne_zero).hasDerivAt.comp t
    (hu.differentiableAt (by norm_num)).hasDerivAt
  have hy := (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) (p-1)).ne'
  have hq := (hb.fun_div he hy).deriv
  change deriv (source p U f) t = _ at hq
  rw [hq,rate,sub_sub_cancel,source,Function.comp_apply]
  field_simp

theorem size_estimate (h : hits d R) (hk : 0 < d.k) (hf : ContDiffOn ℝ 1 d.f (Ioi 0))
    (hs : s ∈ Ioo 0 d.b) {L : ℝ} (hL : |deriv d.f s| ≤ L) :
    let t := invFunOn d.U (Icc 0 R) s
    let y := d.speedAt R s
    let A := (m:ℝ) * (Flux.C d.k t / weight d.k t)
    let B := d.f s / y^(p-1)
    size p d.U d.f t ≤ |A| + |(m:ℝ)*d.k^2 - A^2/m| + |B| +
      (L * y / y^(p-1) + |B*(B-A)|) := by
  obtain ⟨ht,heq,_⟩ := inverse_regular h hs
  obtain ⟨hu,ha,hflux⟩ := finite_regular h hk hf ht
  let t := invFunOn d.U (Icc 0 R) s
  have hrate := (radial_rate_near d.data.dim hk.le ht.1 hu ha hflux).self_of_nhds
  have hdr := radial_rate d.data.dim hk.le ht.1 hu ha hflux
  have hdf := source_deriv p hu ha (hf.contDiffAt (Ioi_mem_nhds (heq.symm ▸ hs.1)))
  have hpos := speed_positive h (show s ∈ Ico 0 d.b from ⟨hs.1.le,hs.2⟩)
  have hdy : |deriv d.U t| = d.speedAt R s := by
    rw [(d.branch.du _ ht.1 (fun _ hx => h.2.2 _ ⟨hx.1,hx.2.trans_lt ht.2⟩)).deriv,
      abs_neg,abs_of_pos (show 0 < d.Y t from hpos)]
    rfl
  have hB : source p d.U d.f t = d.f s / d.speedAt R s ^ (p-1) := by
    rw [source,hdy,heq]
  dsimp only
  rw [size,hdf,heq,show |deriv d.U _| = _ from hdy,
    show deriv (rate p d.U d.f) t = _ from eq_sub_of_add_eq hdr,hrate,hB]
  refine add_le_add le_rfl ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
  rw [abs_div,abs_mul,hdy,abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL hpos.le)
    (Real.rpow_pos_of_pos hpos _).le

def slopes (D : ℕ → Problem m p) : Prop :=
  ∀ s > 0, ∀ t > s, ∃ L : ℝ, ∀ n, ∀ y ∈ Icc s t, |deriv (D n).f y| ≤ L

variable {ρ z : ℕ → ℝ}

theorem moving_size (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (h : hits d R) (hz : ∀ n, hits (D n) (ρ n))
    (hk : ∀ n, 0 < (D n).k) (hf : ∀ n, ContDiffOn ℝ 1 (D n).f (Ioi 0))
    (hslope : slopes D) (ha : a < d.b) (ha' : ∀ n, a < (D n).b)
    (hi : ∀ n, z n ∈ band (D n) (ρ n) a C)
    (hs : s ∈ Icc 0 a) (ht : Tendsto z atTop (𝓝 s)) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      size p (D n).U (D n).f (invFunOn (D n).U (Icc 0 (ρ n)) (z n)) ≤ M := by
  obtain ⟨σ,hσ,hc⟩ := hd.crossing hl h.1 h.2.1 h.2.2
  have hr : Tendsto ρ atTop (𝓝 R) := hσ.congr' (hc.mono fun n hn =>
    hits.unique (d := D n) hn (hz n))
  have hi' (i : ℕ) := band_interior (hz i) (ha' i) (hi i)
  have hs' : s ∈ Ico 0 d.b := ⟨hs.1,hs.2.trans_lt ha⟩
  have hv := hd.speed_at_height hl h.1 h.2.1 h.2.2 hr (Eventually.of_forall hz)
    (Ico_subset_Icc_self hs') (Eventually.of_forall fun i => Ioo_subset_Icc_self (hi' i)) ht
  have he : s ∈ band d R a C := by
    refine ⟨hs,le_of_tendsto_of_tendsto (hv.pow 2)
      ((tendsto_const_nhds (x := (2:ℝ))).mul (((tendsto_const_nhds (x := C)).mul
        (ht.rpow_const (p := 1/p) (Or.inr
          (div_nonneg zero_le_one (zero_le_one.trans d.data.hp.le))))).pow 2)) ?_⟩
    exact Eventually.of_forall fun n => (hi n).2
  have hs0 := (band_interior h ha he).1
  obtain ⟨L,hL⟩ := hslope (s/2) (half_pos hs0) (s+1) ((half_lt_self hs0).trans (lt_add_one s))
  have hfs := source_limit (F := fun n => (D n).f) d.data.hf
    (fun n => (D n).data.hfm) hd.f hs0 ht
  have hu := hd.heights hl h.1 h.2.2
  have htime := inverse_converges d.branch (fun i => (D i).branch) d.data.hc d.data.hs
    (fun i => (D i).data.hc) (fun i => (D i).data.hs) h.2.2
    (fun _ hx => hu.mono (Icc_subset_Icc_right hx.2.le)) hr (Eventually.of_forall hz) h.1 h.2.1
    (by rw [d.initial]; exact Ico_subset_Icc_self hs')
    (Eventually.of_forall fun i => by rw [(D i).initial]; exact Ioo_subset_Icc_self (hi' i)) ht
  have hty := (inverse_regular h (show s ∈ Ioo 0 d.b from ⟨hs0,hs'.2⟩)).1.1
  have hA := (tendsto_const_nhds (x := (m:ℝ))).mul
    (((Real.continuous_cosh.tendsto _).comp (hd.k.mul htime)).div (weight_tendsto hd.k htime) (d.data.hs _ hty).ne')
  have hA' := ((tendsto_const_nhds (x := (m:ℝ))).mul (hd.k.pow 2)).sub
    ((hA.pow 2).div_const (m:ℝ))
  have hy := speed_positive h hs'
  have hyp := hv.rpow_const (p := p-1) (Or.inl hy.ne')
  have hn := (Real.rpow_pos_of_pos hy (p-1)).ne'
  have hB := hfs.div hyp hn
  have hB' := (((tendsto_const_nhds (x := L)).mul hv).div hyp hn).add
    (hB.mul (hB.sub hA)).abs
  have hb := ((hA.abs.add hA'.abs).add hB.abs).add hB'
  obtain ⟨M,hM⟩ := hb.bddAbove_range
  refine ⟨M,?_⟩
  filter_upwards [ht.eventually (Icc_mem_nhds (half_lt_self hs0) (lt_add_one s))] with i hi₁
  exact (size_estimate (hz i) (hk i) (hf i) (hi' i) (hL i _ hi₁)).trans (hM ⟨i,rfl⟩)

theorem uniform_size (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (h : hits d R) (hk : ∀ n, 0 < (D n).k)
    (hf : ∀ n, ContDiffOn ℝ 1 (D n).f (Ioi 0))
    (hslope : slopes D) (ha : a < d.b) (C : ℝ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, hits (D n) (endTime (D n)) ∧ a < (D n).b ∧
      ∀ y ∈ band (D n) (endTime (D n)) a C,
        size p (D n).U (D n).f (invFunOn (D n).U (Icc 0 (endTime (D n))) y) ≤ M := by
  obtain ⟨ρ,_,hρ⟩ := hd.crossing hl h.1 h.2.1 h.2.2
  have hz : ∀ᶠ n in atTop, hits (D n) (endTime (D n)) ∧ a < (D n).b := by
    filter_upwards [hρ,hd.b.eventually (lt_mem_nhds ha)] with n hn hb
    have hh : hits (D n) (ρ n) := hn
    rw [hh.eq]
    exact ⟨hh,hb⟩
  by_contra hn
  have hfail (j : ℕ) :
      ∃ n ≥ j, hits (D n) (endTime (D n)) ∧ a < (D n).b ∧
        ∃ y ∈ band (D n) (endTime (D n)) a C,
          (j:ℝ) < size p (D n).U (D n).f (invFunOn (D n).U (Icc 0 (endTime (D n))) y) := by
    by_contra! hno
    apply hn
    refine ⟨j,?_⟩
    filter_upwards [hz,eventually_ge_atTop j] with n h1 h2
    exact ⟨h1.1,h1.2,hno _ h2 h1.1 h1.2⟩
  choose φ hφ hh hb y hy hy' using hfail
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨s,hs,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq (show ∀ i, y i ∈ Icc 0 a from
    fun i => (hy i).1)
  have hg := ht.comp hψ.tendsto_atTop
  have hd' : Problem.Converges (fun n => D (φ (ψ n))) d :=
    ⟨hd.k.comp hg,hd.b.comp hg,fun x hx => (hd.f x hx).comp hg⟩
  have hs' : slopes (fun n => D (φ (ψ n))) := by
    intro x hx t htx
    obtain ⟨L,hL⟩ := hslope x hx t htx
    exact ⟨L,fun _ => hL _⟩
  obtain ⟨M,hM⟩ := moving_size hd' hl h (ρ := fun n => endTime (D (φ (ψ n))))
    (fun n => hh (ψ n)) (fun _ => hk _) (fun _ => hf _) hs' ha (fun _ => hb _)
    (C := C) (z := y ∘ ψ) (fun n => hy (ψ n)) hs hlim
  obtain ⟨i,hi,hi'⟩ := (hM.and ((tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually
    (eventually_ge_atTop M))).exists
  exact (hy' (ψ i)).not_ge (hi.trans hi')

end PLaplace.Continuation
end
