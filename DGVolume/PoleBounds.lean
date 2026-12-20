module

public import HeightDerivative

/-!
# Bounds for central-height difference quotients at the pole

On any compact positive part of the reference trajectory, the height
and speed quotients are bounded uniformly in the initial value. The
speed estimate compares the two fluxes by a constant factor and remains
valid at radius zero, where the speeds vanish.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide.Pole
open Set Filter Topology PLaplace.Existence

variable {m : ℕ} {p R b x : ℝ}

abbrev u (d : Problem m p) (b : ℝ) := (changeHeight d b).U
abbrev y (d : Problem m p) (b : ℝ) := (changeHeight d b).Y

def flux (d : Problem m p) (b t : ℝ) :=
  weight d.k t ^ m * y d b t ^ (p-1)

def qU (d : Problem m p) (b x t : ℝ) := (u d x t - u d b t) / (x-b)
def qY (d : Problem m p) (b x t : ℝ) := (y d b t - y d x t) / (x-b)
def qF (d : Problem m p) (b x t : ℝ) :=
  weight d.k t ^ m * ((d.f (u d b t) - d.f (u d x t)) / (x-b))
def qP (d : Problem m p) (b x t : ℝ) := (flux d b t - flux d x t) / (x-b)

theorem change_branch (d : Problem m p) (b : ℝ) :
    InitialBranch m p (weight d.k) d.f (u d b) (y d b) :=
  (changeHeight d b).branch

theorem change_initial (d : Problem m p) (hb : 0 < b) : u d b 0 = b :=
  (changeHeight d b).initial.trans (value_at hb)

theorem qU_deriv (d : Problem m p) (b x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (qU d b x) (qY d b x t) t := by
  have h := ((canonical_deriv (changeHeight d x) ht).fun_sub
    (canonical_deriv (changeHeight d b) ht)).div_const (x-b)
  refine h.congr_deriv ?_
  unfold qY y
  ring

structure Bounds (d : Problem m p) (b R L x : ℝ) : Prop where
  pos : 0 < x
  ne : x ≠ b
  profile : ∀ t ∈ Icc 0 R, 0 < u d x t
  height : ∀ t ∈ Icc 0 R, |qU d b x t| ≤ L
  speed : ∀ t ∈ Icc 0 R, |qY d b x t| ≤ L
  source : ∀ t ∈ Icc 0 R, |qF d b x t| ≤ L

private theorem near_profiles (d : Problem m p) (hl : SourceLip d.f)
    (hb : 0 < b) (hr : 0 < R) (hu : ∀ t ∈ Icc 0 R, 0 < u d b t) :
    ∃ a B D : ℝ, 0 < a ∧ a ≤ B ∧ 0 ≤ D ∧
      ∀ᶠ x in 𝓝 b, ∀ t ∈ Icc 0 R, u d x t ∈ Icc a B ∧ y d x t ≤ D := by
  have hi : (Icc 0 R).Nonempty := ⟨0,left_mem_Icc.mpr hr.le⟩
  have hc : ContinuousOn (u d b) (Icc 0 R) :=
    (change_branch d b).cu.mono Icc_subset_Ici_self
  have hcy : ContinuousOn (y d b) (Icc 0 R) :=
    (change_branch d b).cy.mono Icc_subset_Ici_self
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn hi hc
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn hi hc
  obtain ⟨w,hw,hY⟩ := isCompact_Icc.exists_isMaxOn hi hcy
  have hpos := hu t ht
  have hn := (change_branch d b).nonneg w hw.1
  let a := u d b t / 2
  have ha : 0 < a := half_pos hpos
  refine ⟨a,u d b z+a,y d b w+1,ha,le_add_of_nonneg_left (hu z hz).le,by positivity,?_⟩
  by_contra hbad
  obtain ⟨x,hx,hbad'⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  have hd := data_limit (d := d) hb hx
  have hp (r : ℝ) (h : r ∈ Ico 0 R) := hu r (Ico_subset_Icc_self h)
  obtain ⟨n,h1,h2⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hd.heights hl hr hp) a ha).and
    (Metric.tendstoUniformlyOn_iff.mp (hd.speeds hl hr hp) 1 one_pos)).exists
  apply hbad' n
  intro r h
  have hu' : |u d b r - u d (x n) r| < a := by simpa only [Real.dist_eq] using h1 r h
  have hy' : |y d b r - y d (x n) r| < 1 := by simpa only [Real.dist_eq] using h2 r h
  have hc' : u d b t ≤ u d b r := hmin h
  have hc'' : u d b r ≤ u d b z := hmax h
  have hy'' : y d b r ≤ y d b w := hY h
  rw [abs_lt] at hu' hy'
  unfold a at *
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem quotient_bounds (d : Problem m p) (hl : SourceLip d.f)
    (hb : 0 < b) (hr : 0 < R) (hu : ∀ t ∈ Icc 0 R, 0 < u d b t) :
    ∃ L ≥ 0, ∀ᶠ x in 𝓝[≠] b, Bounds d b R L x := by
  obtain ⟨a,B,D,ha,hab,hD,hnear⟩ := near_profiles d hl hb hr hu
  obtain ⟨C,hC,hf⟩ := hl a B ha hab
  have hfp := d.data.hfpos a ha
  have hp := sub_pos.mpr d.data.hp
  let l := C / (d.f a * (p-1))
  have hL : 0 ≤ l := by unfold l; positivity
  let A := Real.exp (D*l*R)
  have hA : 0 < A := Real.exp_pos _
  let G := weight d.k R ^ m
  have hG : 0 < G := pow_pos (d.data.hs _ hr) m
  let L := max A (max (D*(l*A)) (G*(C*A)))
  refine ⟨L,hA.le.trans (le_max_left _ _),?_⟩
  have he {r t : ℝ} (h : r ∈ Icc a B) (h' : t ∈ Icc a B) :
      d.f r ≤ Real.exp (l*|r-t| * (p-1))*d.f t :=
    InitialBranch.exponential_ratio d.data.hp hfp hC (change_branch d b).fmono ha hf h h'
  have hn := hnear.self_of_nhds
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds hb),self_mem_nhdsWithin] with x hx hxp hne
  have hxb : x ≠ b := hne
  have hx' (t : ℝ) (ht : t ∈ Icc 0 R) := ha.trans_le (hx t ht).1.1
  have hX := change_branch d x
  have hB := change_branch d b
  have hbound (t : ℝ) (ht : t ∈ Icc 0 R) :
      |u d x t - u d b t| ≤ |x-b| * A := by
    have hh := hX.height_control hB d.data.hc d.data.hs hx' hu hL hD
      (fun r h => (hx r h).2) (fun r h => (hn r h).2)
      (fun r h => he (hx r h).1 (hn r h).1) (fun r h => he (hn r h).1 (hx r h).1) ht
    rw [change_initial d hxp,change_initial d hb] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hD hL))) (abs_nonneg _))
  have hden := abs_pos.mpr (sub_ne_zero.mpr hxb)
  refine ⟨hxp,hxb,hx',?_,?_,?_⟩
  · intro t ht
    apply le_trans _ (le_max_left _ _)
    rw [qU,abs_div,div_le_iff₀ hden,mul_comm A]
    exact hbound t ht
  · intro t ht
    apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    let c := l * (|x-b| * A)
    have hc : 0 ≤ c := by unfold c; positivity
    have hi (z : ℝ) (hz : z ∈ Icc 0 t) : z ∈ Icc 0 R := ⟨hz.1,hz.2.trans ht.2⟩
    have H {r v : ℝ} (h : r ∈ Icc a B) (h' : v ∈ Icc a B) (hv : |r-v| ≤ |x-b| * A) :
        d.f r ≤ Real.exp (c*(p-1))*d.f v :=
      (he h h').trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hL) hp.le))
        (d.data.hfpos v (ha.trans_le h'.1)).le)
    have h1 := hX.speed_difference hB d.data.hc d.data.hs
      (fun z hz => hx' z (hi z hz)) (fun z hz => hu z (hi z hz))
      (fun z hz => H (hx z (hi z hz)).1 (hn z (hi z hz)).1 (hbound z (hi z hz))) ht.1
    have h2 := hB.speed_difference hX d.data.hc d.data.hs
      (fun z hz => hu z (hi z hz)) (fun z hz => hx' z (hi z hz))
      (fun z hz => H (hn z (hi z hz)).1 (hx z (hi z hz)).1
        (by rw [abs_sub_comm]; exact hbound z (hi z hz))) ht.1
    rw [qY,abs_div,div_le_iff₀ hden,show D*(l*A)*|x-b| = D*c by unfold c; ring]
    exact abs_le.mpr ⟨by linarith only [h1.trans (mul_le_mul_of_nonneg_right (hx t ht).2 hc)],
      h2.trans (mul_le_mul_of_nonneg_right (hn t ht).2 hc)⟩
  · intro t ht
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    have hs : 0 ≤ weight d.k t := d.data.hz.ge.trans (d.data.hm le_rfl ht.1 ht.1)
    rw [qF,abs_mul,abs_of_nonneg (pow_nonneg hs m),abs_div]
    refine mul_le_mul (pow_le_pow_left₀ hs (d.data.hm ht.1 hr.le ht.2) _) ?_
      (div_nonneg (abs_nonneg _) hden.le) hG.le
    rw [div_le_iff₀ hden,abs_sub_comm]
    exact (hf _ (hx t ht).1 _ (hn t ht).1).trans
      ((mul_le_mul_of_nonneg_left (hbound t ht) hC).trans_eq (by ring))

end PLaplace.Phase.Slide.Pole
end
