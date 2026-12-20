module

public import ShootingGap
public import EntireSpeed
public import PhaseContact

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {d : Problem m p}

theorem to_branch (h : Radial m p (S K) f U Y) :
    InitialBranch m p (S K) f U Y :=
  ⟨h.hm,h.hp,h.pos 0 le_rfl,h.nonneg,h.pole,h.cu,h.cy,fun r hr _ => h.du r hr,
    fun r hr _ => h.flux r hr,h.fpos,h.fmono,h.fc⟩

theorem hits.inv_cont (h : hits d R) :
    ContinuousOn (invFunOn d.U (Icc 0 R)) (Icc 0 (d.U 0)) := by
  intro s hs
  apply tendsto_iff_seq_tendsto.mpr
  intro z hzl
  obtain ⟨hzt,hzi⟩ := tendsto_nhdsWithin_iff.mp hzl
  have hu : ∀ t ∈ Ioo 0 R, TendstoUniformlyOn (fun _ : ℕ => d.U) d.U atTop (Icc 0 t) := by
    intro t _
    exact Metric.tendstoUniformlyOn_iff.mpr (fun _ he =>
      Eventually.of_forall (fun _ _ _ => by rwa [dist_self]))
  exact inverse_converges d.branch (fun _ => d.branch) d.data.hc d.data.hs
    (fun _ => d.data.hc) (fun _ => d.data.hs) h.2.2 hu (ρ := fun _ => R)
    tendsto_const_nhds (Eventually.of_forall (fun _ => ⟨h.1,h.2.1,h.2.2⟩))
    h.1 h.2.1 hs hzi hzt

theorem hits.inverse_data (h : hits d R) {s : ℝ} (hs : s ∈ Icc 0 (d.U 0)) :
    let t := invFunOn d.U (Icc 0 R) s
    t ∈ Icc 0 R ∧ d.U t = s ∧ (s < d.U 0 → 0 < t) ∧
      (0 < s → ∀ x ∈ Icc 0 t, 0 < d.U x) := by
  obtain ⟨ht,he⟩ := inverse_on_branch d.cont h.1 h.2.1 hs
  refine ⟨ht,he,?_,?_⟩
  · intro hlt
    exact ht.1.lt_of_ne fun h0 => hlt.ne (he.symm.trans (congrArg d.U h0.symm))
  · intro hp x hx
    have hlt := ht.2.lt_of_ne fun e => hp.ne'
      (he.symm.trans ((congrArg d.U e).trans h.2.1))
    exact h.2.2 x ⟨hx.1,hx.2.trans_lt hlt⟩

theorem gap_ne_zero (h : Radial m p (S K) d.f U Y)
    (hK : 0 < K) (hk : K < d.k) (hy : Tendsto Y atTop (𝓝 0))
    (hR : hits d R) (hab : U 0 < d.b) : gap (speed U Y) (U 0) d ≠ 0 := by
  intro hz
  obtain ⟨⟨s,hs,he⟩,hle⟩ := minimum_gap hR (h.pos 0 le_rfl).le hab (speed_cont h hK hy)
  rw [hz] at he hle
  have heq := (sub_eq_zero.mp he.symm)
  have hs0 : 0 < s := hs.1.lt_of_ne (by
    intro e
    subst s
    rw [speed_zero] at heq
    exact (Problem.speedAt_endpoints hR.1 hR.2.1 hR.2.2).2.1.ne' heq)
  have hb : U 0 < d.U 0 := by rwa [d.initial]
  have hsi : s ∈ Icc 0 (d.U 0) := ⟨hs.1,hs.2.trans hb.le⟩
  obtain ⟨ht,het,htp,hup⟩ := hR.inverse_data hsi
  have ht' := htp (hs.2.trans_lt hb)
  have hs' : s < U 0 := hs.2.lt_of_ne (by
    intro e
    rw [e,speed_value h hK le_rfl,h.pole] at heq
    rw [← e] at heq
    exact (d.branch.positive_speed d.data.hc d.data.hs ht'
      (fun _ hx => hup hs0 _ (Ico_subset_Icc_self hx))).ne' heq)
  have hi : s ∈ Ioo 0 (U 0) := ⟨hs0,hs'⟩
  have hd := decreasing h hK
  have hl := tendsto_zero h hK
  have hr := radius_pos hi h.cu hl
  have ca := (radius_cont h.cu hd hl).continuousAt
    (Ioc_mem_nhds hs0 hs')
  have cb := hR.inv_cont.continuousAt (Icc_mem_nhds hs0 (hs'.trans hb))
  have h' := d.branch
  rw [weight_hyperbolic (hK.trans hk)] at h'
  have hg := interior_contact (s := s) (a := radius U) (b := invFunOn d.U (Icc 0 R))
    (to_branch h) h' hK hk hr ht'
    (fun _ hx => h.pos _ hx.1) (hup hs0) rfl rfl ca cb
  have hevent : ∀ᶠ z in 𝓝 s, U (radius U z) = z ∧
      d.U (invFunOn d.U (Icc 0 R) z) = z ∧ Y (radius U z) ≤ d.speedAt R z := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with z hz'
    have hz'' : z ∈ Icc 0 (d.U 0) := ⟨hz'.1.le,hz'.2.le.trans hb.le⟩
    refine ⟨(radius_right (Ioo_subset_Ioc_self hz') h.cu hl).2,
      (hR.inverse_data hz'').2.1,?_⟩
    have hi' := sub_nonneg.mp (hle z (Ioo_subset_Icc_self hz'))
    rwa [speed,ite_eq_right hz'.1.ne'] at hi'
  rw [speed,ite_eq_right hs0.ne'] at heq
  exact (hg hevent).ne heq.symm

end PLaplace.Phase.Slide
end
