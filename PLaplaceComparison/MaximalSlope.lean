module

public import PLaplaceComparison.SpectralEndpoint

@[expose] public section


/-!
# The maximal branch and the larger characteristic root

An upper barrier that starts at a positive radius prevents a later
first zero. At a maximal positive height this excludes every limiting
slope strictly between the two nonnegative characteristic roots.
-/

namespace PLaplace.Hyperbolic
open Set Filter Topology Flux
noncomputable section

variable {m : ℕ} {p K l c t : ℝ} {f U Y : ℝ → ℝ}

theorem characteristic_below_endpoint (hm : 0 < m) (hk : 0 < K) (hp : 1 < p)
    (hl : 0 ≤ l) (hsub : l < ((m:ℝ)*K/p)^p) :
    ∃ α > (m:ℝ)*K/p,
      IsGreatest {x : ℝ | 0 ≤ x ∧ characteristic m p K l x = 0} α := by
  let a := (m:ℝ)*K/p
  let B := (m:ℝ)*K/(p-1)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp' := zero_lt_one.trans hp
  have hq := sub_pos.mpr hp
  have ha : 0 < a := div_pos (mul_pos hm' hk) hp'
  have hB : 0 < B := div_pos (mul_pos hm' hk) hq
  have hab : a < B := div_lt_div_of_pos_left (mul_pos hm' hk) hq (sub_lt_self _ zero_lt_one)
  have hi : characteristic m p K l a < 0 :=
    (characteristic_center hm hk hp l).trans_lt (sub_neg.mpr hsub)
  have he : (p-1) * B^p = (m:ℝ)*K*B^(p-1) := by
    rw [Real.rpow_sub_one hB.ne']
    field_simp
    dsimp [B]
    field_simp

  have hj : 0 ≤ characteristic m p K l B := by
    unfold characteristic
    linarith only [hl,he]
  obtain ⟨α,hα,hz⟩ := intermediate_value_Icc hab.le
    (characteristic_cont m K l hp).continuousOn (show (0:ℝ) ∈
      Icc (characteristic m p K l a) (characteristic m p K l B) from ⟨hi.le,hj⟩)
  have haα : a < α := lt_of_le_of_ne hα.1 (fun hh => hi.ne (hh ▸ hz))
  refine ⟨α,haα,⟨ha.le.trans haα.le,hz⟩,?_⟩
  intro x hx
  by_contra! hlt
  exact (characteristic_right (l := l) m hp hk haα.le (haα.le.trans hlt.le) hlt).ne
    (hz.trans hx.2.symm)

theorem upper_barrier_after (h : InitialBranch m p (S K) f U Y)
    (hk : 0 < K) (hc : 0 < c) (ht : 0 < t)
    (hu : ∀ x ∈ Icc 0 t, 0 < U x) (hsmall : Y t < c * U t)
    (hf : ∀ s ∈ Ioc 0 (U t), characteristic m p K (f s / s^(p-1)) c < 0) :
    Radial m p (S K) f U Y := by
  have hp := sub_pos.mpr h.hp
  have hb (r : ℝ) (hr : t ≤ r) (hv : ∀ x ∈ Icc 0 r, 0 < U x) : Y r < c * U r := by
    have hr0 := ht.le.trans hr
    have hanti : AntitoneOn U (Icc 0 r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (h.cu.mono Icc_subset_Ici_self)
      · rw [interior_Icc]
        exact fun x hx => (h.du x hx.1 (fun _ hy =>
          hv _ (Icc_subset_Icc_right hx.2.le hy))).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      rw [(h.du x hx.1 (fun _ hy => hv _ (Icc_subset_Icc_right hx.2.le hy))).deriv]
      exact neg_nonpos.mpr (h.nonneg _ hx.1.le)
    have hrp := hv _ (right_mem_Icc.mpr hr0)
    have htp := hu _ (right_mem_Icc.mpr ht.le)
    have hsub : Icc t r ⊆ Icc 0 r := Icc_subset_Icc_left ht.le
    have hcont : ContinuousOn (fun x => (Y x / U x)^(p-1)) (Icc t r) :=
      (((h.cy.mono Icc_subset_Ici_self).div (h.cu.mono Icc_subset_Ici_self)
        (fun x hx => (hv x hx).ne')).rpow_const (fun _ _ => Or.inr hp.le)).mono hsub
    apply (div_lt_iff₀ hrp).mp
    apply (Real.rpow_lt_rpow_iff (div_nonneg (h.nonneg _ hr0) hrp.le) hc.le hp).mp
    apply no_upcross_interval hr hcont (Real.rpow_lt_rpow
      (div_nonneg (h.nonneg _ ht.le) htp.le) ((div_lt_iff₀ htp).mpr hsmall) hp)
    intro x hx he
    have hx0 := ht.trans hx.1
    have hux : ∀ y ∈ Icc 0 x, 0 < U y := fun _ hy => hv _ (Icc_subset_Icc_right hx.2 hy)
    have hxp := hux _ (right_mem_Icc.mpr hx0.le)
    have he' : Y x / U x = c :=
      (Real.rpow_left_inj (div_nonneg (h.nonneg x hx0.le) hxp.le) hc.le hp.ne').mp he
    refine ⟨_,?_,Riccati.equation h hk hx0 hux⟩
    rw [he']
    have ht' := hf _ ⟨hxp,hanti ⟨ht.le,hr⟩ ⟨hx0.le,hx.2⟩ hx.1.le⟩
    have hs : K < C K x / S K x := by
      apply (lt_div_iff₀ (s_pos hk hx0)).mpr
      unfold S C
      rw [mul_div_cancel₀ _ hk.ne']
      exact Real.sinh_lt_cosh _
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
    have hd := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs hm)
      (Real.rpow_pos_of_pos hc (p-1))
    unfold characteristic at ht'
    linarith only [ht',hd]
  rcases h.alternative (fun x _ => (s_deriv hk x).continuousAt.continuousWithinAt)
      (fun _ hx => s_pos hk hx) with hrad | ⟨R,hR,hzero,hpos,hy,_⟩
  · exact hrad
  have htR : t < R := by
    by_contra! hle
    exact (hu _ ⟨hR.le,hle⟩).ne' hzero
  have hle : Y R ≤ c * U R := by
    have hY := (h.cy.continuousAt (Ici_mem_nhds hR)).tendsto
    have hU := (h.cu.continuousAt (Ici_mem_nhds hR)).tendsto
    apply le_of_tendsto_of_tendsto (hY.mono_left (nhdsWithin_le_nhds (s := Iio R)))
      ((tendsto_const_nhds.mul hU).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT htR] with x hx
    exact (hb x hx.1.le (fun _ hy' => hpos _ ⟨hy'.1,hy'.2.trans_lt hx.2⟩)).le
  rw [hzero,mul_zero] at hle
  exact ((not_le.mpr hy) hle).elim

variable (h : Radial m p (S K) f U Y) (hk : 0 < K)
include h hk

/-- The larger central values need only be approximable at each fixed
radius in the positive interval. -/
theorem lower_for_maximal
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hmax : ∀ V Z : ℝ → ℝ, Radial m p (S K) f V Z → V 0 ≤ U 0)
    (hnear : ∀ t > 0, ∀ ε > 0, ∃ V Z : ℝ → ℝ, InitialBranch m p (S K) f V Z ∧
      U 0 < V 0 ∧ (∀ s ∈ Icc 0 t, 0 < V s) ∧ |V t - U t| < ε ∧ |Z t - Y t| < ε)
    (hc : 0 < c) (hpc : characteristic m p K l c < 0) :
    ∀ᶠ t in atTop, c ≤ Y t / U t := by
  have hpol : Tendsto (fun s => characteristic m p K (f s / s^(p-1)) c)
      (𝓝[>] 0) (𝓝 (characteristic m p K l c)) :=
    (hlim.add_const ((p-1) * c^p)).sub_const ((m:ℝ)*K*c^(p-1))
  obtain ⟨η,hη,hgp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hpol.eventually (gt_mem_nhds hpc))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_zero h hk).eventually (gt_mem_nhds hη)] with t ht hu
  have hu' : U t < η := hu
  by_contra! hz
  have hd : 0 < c*U t - Y t := sub_pos.mpr ((div_lt_iff₀ (h.pos _ ht.le)).mp hz)
  let ε := min (η-U t) ((c*U t-Y t)/(c+1))
  have hε : 0 < ε := lt_min (sub_pos.mpr hu') (div_pos hd (by positivity))
  obtain ⟨V,Z,hb,hv0,hv,hvt,hzt⟩ := hnear t ht ε hε
  have hvη : V t < η := by
    have hi := (le_abs_self _).trans_lt (hvt.trans_le (min_le_left _ _))
    linarith only [hi]
  have hsmall : Z t < c * V t := by
    have h1 := (abs_lt.mp hvt).1
    have h2 := (abs_lt.mp hzt).2
    have h3 : ε * (c+1) ≤ c*U t-Y t :=
      (le_div_iff₀ (by positivity : 0 < c+1)).mp (min_le_right _ _)
    linarith only [h3,h2,mul_lt_mul_of_pos_left h1 hc]
  have hf : ∀ s ∈ Ioc 0 (V t), characteristic m p K (f s / s^(p-1)) c < 0 :=
    fun s hs => hgp (show s ∈ Ioo 0 η from ⟨hs.1,hs.2.trans_lt hvη⟩)
  exact (not_le.mpr hv0) (hmax V Z (upper_barrier_after hb hk hc ht hv hsmall hf))

/-- Proposition 4.10, first limit for a maximal radial solution. -/
theorem maximal_slope (hl : 0 ≤ l)
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hmax : ∀ V Z : ℝ → ℝ, Radial m p (S K) f V Z → V 0 ≤ U 0)
    (hnear : ∀ t > 0, ∀ ε > 0, ∃ V Z : ℝ → ℝ, InitialBranch m p (S K) f V Z ∧
      U 0 < V 0 ∧ (∀ s ∈ Icc 0 t, 0 < V s) ∧ |V t - U t| < ε ∧ |Z t - Y t| < ε) :
    ∃ α : ℝ, IsGreatest {x : ℝ | 0 ≤ x ∧
      l + (p-1) * x^p - (m:ℝ)*K*x^(p-1) = 0} α ∧
      Tendsto (fun t => Y t / U t) atTop (𝓝 α) := by
  rcases hle.eq_or_lt with he | hlt
  · subst l
    exact ⟨_,characteristic_endpoint h.hm hk h.hp, spectral_endpoint h hk hlim⟩
  obtain ⟨α,ha,hα⟩ := characteristic_below_endpoint h.hm hk h.hp hl hlt
  refine ⟨α,hα,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro d hd
    obtain ⟨x,hx,hxα⟩ := exists_between (max_lt ha hd)
    have hax : (m:ℝ)*K/p < x := (le_max_left _ _).trans_lt hx
    have hdx : d < x := (le_max_right _ _).trans_lt hx
    have hp := zero_lt_one.trans h.hp
    have hxp : 0 < x := lt_of_le_of_lt (by positivity : 0 ≤ (m:ℝ)*K/p) hax
    have hpx := characteristic_right (l := l) m h.hp hk hax.le ha.le hxα
    rw [hα.1.2] at hpx
    filter_upwards [lower_for_maximal h hk hlim hmax hnear hxp hpx] with t ht
    exact hdx.trans_le ht
  intro d hd
  exact upper_at_infinity h hk hl hlim hα hd

end
end PLaplace.Hyperbolic
