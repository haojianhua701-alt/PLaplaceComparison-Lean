module

public import LocalDropBound
public import Selection

/-!
# Point selection and the logarithmic gradient estimate

The length of the gradient of v = −log u is denoted by F. The
differential data are needed only in the regular part of selected
balls. Their scale is F(x), with x the selected point.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop.Superlevel
open Set Filter Topology MeasureTheory Metric PLaplace.Normal PLaplace.Existence
open scoped Interval

variable {p K D R δ t χ C a b : ℝ}

private theorem choose_t (hp : 1 < p) (hδ : 0 < δ) :
    ∃ t ∈ Ioo (0:ℝ) (1/2), (1-t)^(-p) ≤ 1+δ ∧ t^2 ≤ δ ∧
      t^p ≤ δ ∧ t^p*2/(p-1) ≤ δ := by
  have hp' := zero_lt_one.trans hp
  have h1 : ContinuousAt (fun v : ℝ => (1-v)^(-p)) 0 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
  have h2 : ContinuousAt (fun v : ℝ => v^2) 0 := continuousAt_id.pow 2
  have h3 : ContinuousAt (fun v : ℝ => v^p) 0 :=
    continuousAt_id.rpow_const (Or.inr hp'.le)
  have h4 : ContinuousAt (fun v : ℝ => v^p*2/(p-1)) 0 :=
    (h3.mul continuousAt_const).div_const _
  have he : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t < 1/2 ∧ (1-t)^(-p) < 1+δ ∧ t^2 < δ ∧
      t^p < δ ∧ t^p*2/(p-1) < δ := by
    refine (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)).and ?_
    refine (h1.eventually (gt_mem_nhds ?_)).and ((h2.eventually (gt_mem_nhds ?_)).and
      ((h3.eventually (gt_mem_nhds ?_)).and (h4.eventually (gt_mem_nhds ?_))))
    all_goals simp [Real.zero_rpow hp'.ne',hδ]
  obtain ⟨s,hs,h0,h1',h2',h3',h4'⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s from
    self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,⟨hs,h0⟩,h1'.le,h2'.le,h3'.le,h4'.le⟩

variable {M : Type*} [MetricSpace M] {F v : M → ℝ} {h : ℝ → ℝ} {x o y : M}

theorem select_gradient [ProperSpace M] (hR : 0 < R) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (ht : t ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ ball o R) (hF : ContinuousOn F (ball o (2*R)))
    (hbad : 8/t*(R⁻¹+K+D) < F y) :
    ∃ x, 0 < F x ∧ K / F x ≤ t ∧ D / F x ≤ t ∧
      closedBall x (F x)⁻¹ ⊆ ball o (2*R) ∧
      ∀ z ∈ closedBall x (F x)⁻¹, F z / F x ≤ (1-t)⁻¹ := by
  let r := Selection.radius R K D
  obtain ⟨hr,hr',hrK⟩ := Selection.radius_bounds hR hK hD
  have hsub : closedBall y r ⊆ ball o (2*R) := by
    intro z hz
    apply mem_ball.mpr
    linarith only [mem_closedBall.mp hz,dist_triangle z y o,mem_ball.mp hy,
      show r ≤ R/8 from hr',hR]
  have ht0 := ht.1
  have ht1 : t < 1 := by linarith [ht.2]
  have hbase : 0 < R⁻¹+K+D := by positivity
  have hfy : 0 < F y := lt_trans (by positivity) hbad
  obtain ⟨x,l,hs⟩ := Selection.exists_pick (by norm_num : (0:ℝ)<1/2) hr hfy (hF.mono hsub)
  have hfx := hs.val
  have hscale : 1 ≤ t*(l*F x) := by
    have he : t*(r*(8/t*(R⁻¹+K+D))) = 1 := by
      unfold r Selection.radius
      field_simp
    have hw := hs.weighted
    rw [show (2:ℝ)*(1/2) = 1 by norm_num,Real.rpow_one,Real.rpow_one] at hw
    exact he.ge.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hbad.le hr.le).trans hw) ht0.le)
  have hsmall : (F x)⁻¹ ≤ t*l := by
    rw [← one_div,div_le_iff₀ hfx,mul_assoc]
    exact hscale
  have hk : (K+D) / F x ≤ t := by
    rw [div_eq_mul_inv]
    have hu := mul_le_mul_of_nonneg_left hs.le_radius ht0.le
    have he := mul_le_mul_of_nonneg_left (hsmall.trans hu) (add_nonneg hK hD)
    linarith only [he,mul_le_mul_of_nonneg_left hrK ht0.le,ht0]
  have hn (z : M) (hz : z ∈ closedBall x (F x)⁻¹) :
      z ∈ ball y r ∧ F z / F x ≤ (1-t)⁻¹ := by
    have h1 := hs.nearby (by norm_num) ht1 z ((mem_closedBall.mp hz).trans hsmall)
    rw [show (2:ℝ)*(1/2) = 1 by norm_num,Real.rpow_neg (sub_pos.mpr ht1).le,
      Real.rpow_one] at h1
    exact h1
  exact ⟨x,hfx,(div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) hfx.le).trans hk,
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hK) hfx.le).trans hk,
    fun z hz => hsub (ball_subset_closedBall (hn z hz).1),fun z hz => (hn z hz).2⟩

/-- Normalization by a constant length dilation. -/
def sqgrad (F : M → ℝ) (x y : M) := (F y / F x)^2

def correction (p : ℝ) (F v : M → ℝ) (h : ℝ → ℝ) (x y : M) :=
  (sqgrad F x y)^(p/2)/p - ((∫ s in v x..v y, h s) / (F x)^p)/(p-1)

private theorem correction_size {Ω : Set M} (hΩ : IsPreconnected Ω)
    (hv : ContinuousOn v Ω) (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hp : 1 < p) (hd : 0 ≤ D) (hh : ∀ z ∈ Ω, |h (v z)| ≤ D^p)
    (hf : 0 < F x) (ht : D / F x ≤ t) (ho : |v y - v x| ≤ 2) :
    |correction p F v h x y - (sqgrad F x y)^(p/2)/p| ≤ t^p*2/(p-1) := by
  have hb (s : ℝ) (hs : s ∈ Ι (v x) (v y)) : ‖h s‖ ≤ D^p := by
    have he : s ∈ v '' Ω := by
      rcases le_total (v x) (v y) with h1|h1
      · rw [uIoc_of_le h1] at hs
        exact hΩ.intermediate_value hx hy hv ⟨hs.1.le,hs.2⟩
      rw [uIoc_of_ge h1] at hs
      exact hΩ.intermediate_value hy hx hv ⟨hs.1.le,hs.2⟩
    obtain ⟨z,hz,rfl⟩ := he
    rw [Real.norm_eq_abs]
    exact hh z hz
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at hi
  rw [correction,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hf _),abs_of_pos (sub_pos.mpr hp)]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hp).le
  have h1 := div_le_div_of_nonneg_right
    (hi.trans (mul_le_mul_of_nonneg_left ho (Real.rpow_nonneg hd p))) (Real.rpow_nonneg hf.le p)
  have h2 := Real.rpow_le_rpow (div_nonneg hd hf.le) ht (zero_lt_one.trans hp).le
  rw [Real.div_rpow hd hf.le] at h2
  exact h1.trans (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h2 (by norm_num))

open PLaplace.Normal.LocalData
open scoped Classical

/-- Identification of the regular coordinates with the variables on a
scaled ball. The PDE input is the integral identity in the chart.
The trace and corrected Bochner identities are derived below. -/
def Frame (ι : Type) [Fintype ι] (p v₀ v₁ w L g R d : ℝ) (f : ℝ → ℝ)
    (H : Option ι → Option ι → ℝ) : Prop :=
  ∃ (q : LocalData ι (EuclideanSpace ℝ (Option ι))) (O : Set (EuclideanSpace ℝ (Option ι))),
    O ∈ 𝓝 q.x ∧ (∀ᶠ y in 𝓝 q.x, ∀ i j, q.G i j y = q.G j i y) ∧
    (∀ s ∈ uIcc v₀ (q.V q.x), ContDiffAt ℝ 1 f (expNeg s)) ∧
    q.WeakOn volume p (expNeg ∘ q.V) f O ∧
    v₁ = q.V q.x ∧ w = q.W q.x ∧ L = (1/10:ℝ)^2 * q.divLinear p (q.corrected p v₀ f) ∧
    R = ric00 q.chart.B ∧ H = q.chart.H ∧
    d = q.c * part (q.e none) (q.corrected p v₀ f) q.x ∧
    |part (q.e none) (q.corrected p v₀ f) q.x| ≤ g

theorem Frame.identities {ι : Type} [Fintype ι] {v₀ v₁ w L g R d : ℝ}
    {H : Option ι → Option ι → ℝ} {f : ℝ → ℝ}
    (P : Frame ι p v₀ v₁ w L g R d f H) (hp : 1 < p) :
    let h := source p expNeg f v₁
    0 < w ∧ |d| ≤ w^((1:ℝ)/2)*g ∧
    w^(p/2-1)*weightedTrace p H = (p-1)*w^(p/2) + h ∧
    L = (1/10:ℝ)^2*(w^(p-2)*(weightedEnergy p H + w*R) +
      p*(p-1)*w^(p/2-1)*d + h*w^(p/2) - h^2) := by
  obtain ⟨q,O,hO,hsy,hf,hw,rfl,rfl,rfl,rfl,rfl,rfl,hg⟩ := P
  have he := q.weak_comp hO hsy (exp_smooth _) (exp_deriv_neg _) (hf _ right_mem_uIcc) hw
  have hid := q.lemma_2_3 hp hf he
  have htr := (q.log_axis he).self_of_nhds
  simp only [q.axis_op,zero_smul,add_zero] at htr
  have hc := q.hc
  refine ⟨by rw [q.W_value]; exact sq_pos_of_pos hc,?_,?_,?_⟩
  · rw [q.W_value,← Real.sqrt_eq_rpow,Real.sqrt_sq hc.le,abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hg hc.le
  · have ht : weightedTrace p q.chart.H =
        Bochner.tr q.chart.H + (p-2)*q.chart.H none none := by
      unfold weightedTrace Bochner.tr
      rw [Fintype.sum_option,Fintype.sum_option]
      simp
      ring
    rw [ht]
    exact htr
  · rw [hid,← q.W_value]

/-- Classical local inputs at scale λ = F(x). The ball Y carries
normalized volume. Its radius 1/10 in the dilated metric leaves the
original comparison inequality valid on the concentric tenfold ball. -/
def AtScale (ι : Type) [Fintype ι] (p χ C a b K : ℝ) (F v : M → ℝ)
    (f : ℝ → ℝ) (x : M) : Prop :=
  ∃ (Y E V : Type) (_ : MeasurableSpace Y) (_ : MetricSpace Y)
    (_ : BorelSpace Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
    (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
    (A : Space μ E V) (S : Set V) (y₀ : Y) (π : Y → M)
    (L g R d : Y → ℝ) (G : Y → E) (H : Y → Option ι → Option ι → ℝ),
    π y₀ = x ∧ (∀ y, π y ∈ closedBall x (F x)⁻¹) ∧
    Nonempty (Ball A S y₀ χ C a b (1/10)) ∧
    Nonempty (Patch A S (fun y => correction p F v (source p expNeg f) x (π y)) L G (1/(3*p))) ∧
    ∀ᵐ y ∂μ, 1/(2*p) < correction p F v (source p expNeg f) x (π y) →
      0 ≤ g y ∧ a*((1/10:ℝ)^2*g y^2) ≤ ‖G y‖^2 ∧
      -(Fintype.card (Option ι):ℝ)*(K/F x)^2 ≤ R y ∧
      Frame ι p (v x) (v (π y)) (sqgrad F x (π y)) (L y) (g y) (R y) (d y)
        (fun s => f s / (F x)^p) (H y)

omit [MetricSpace M] in
private theorem sqgrad_bound (hp : 1 < p) (ht : t < 1) (hδ : (1-t)^(-p) ≤ 1+δ)
    (hf : 0 ≤ F y) (hx : 0 < F x) (hxy : F y / F x ≤ (1-t)⁻¹) :
    (sqgrad F x y)^(p/2) ≤ 1+δ := by
  have he : (sqgrad F x y)^(p/2) = (F y / F x)^p := by
    unfold sqgrad
    rw [← Real.rpow_natCast,← Real.rpow_mul (div_nonneg hf hx.le),Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  refine (Real.rpow_le_rpow (div_nonneg hf hx.le) hxy (zero_lt_one.trans hp).le).trans ?_
  rwa [Real.inv_rpow (sub_pos.mpr ht).le,← Real.rpow_neg (sub_pos.mpr ht).le]

omit [MetricSpace M] in
private theorem small_source {ι : Type} [Fintype ι] {f : ℝ → ℝ} {L g R d : ℝ}
    {H : Option ι → Option ι → ℝ} (hp : 1 < p) (hD : 0 ≤ D) (hf : 0 < F x)
    (hsmall : D / F x ≤ t) (ht : t^p ≤ δ)
    (hh : |source p expNeg f (v y)| ≤ D^p)
    (hG : 0 ≤ g) (hR : -(Fintype.card (Option ι):ℝ)*(K/F x)^2 ≤ R)
    (P : Frame ι p (v x) (v y) (sqgrad F x y) L g R d (fun s => f s / (F x)^p) H) :
    let w := sqgrad F x y
    let z := source p expNeg (fun s => f s / (F x)^p) (v y)
    0 < w ∧ |z| ≤ δ ∧ 0 ≤ g ∧ |d| ≤ w^((1:ℝ)/2)*g ∧
    -(Fintype.card (Option ι):ℝ)*(K/F x)^2 ≤ R ∧
    w^(p/2-1)*weightedTrace p H = (p-1)*w^(p/2) + z ∧
    L = (1/10:ℝ)^2*(w^(p-2)*(weightedEnergy p H + w*R) +
      p*(p-1)*w^(p/2-1)*d + z*w^(p/2) - z^2) := by
  obtain ⟨hw,hd,htr,hL⟩ := P.identities hp
  refine ⟨hw,?_,hG,hd,hR,htr,hL⟩
  have he : source p expNeg (fun s => f s / (F x)^p) (v y) =
      source p expNeg f (v y) / (F x)^p := by
    unfold source
    rw [div_right_comm]
  rw [he,abs_div,abs_of_pos (Real.rpow_pos_of_pos hf _)]
  apply (div_le_div_of_nonneg_right hh (Real.rpow_nonneg hf.le _)).trans
  rw [← Real.div_rpow hD hf.le]
  exact (Real.rpow_le_rpow (div_nonneg hD hf.le) hsmall (zero_lt_one.trans hp).le).trans ht

set_option maxHeartbeats 650000 in
/-- The point selection, normalization and contradiction in Proposition
2.4. F is the gradient length of v = −log u. The metric mean-value
property and the scaled regular-coordinate realization are explicit
inputs. The active region has F(x)/12 < F(z) ≤ 2 F(x), which gives
uniform ellipticity there. No gradient bound is used as an input. -/
theorem logarithmic (ι : Type) [Fintype ι] (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    ∃ B > 0, ∀ {M : Type*} [MetricSpace M] [ProperSpace M] {o : M} {R K D : ℝ},
      0 < R → 0 ≤ K → 0 ≤ D → IsPreconnected (ball o (2*R)) →
      ∀ (F v : M → ℝ) (f : ℝ → ℝ),
      ContinuousOn F (ball o (2*R)) → ContinuousOn v (ball o (2*R)) →
      (∀ y ∈ ball o (2*R), 0 ≤ F y) →
      (∀ y ∈ ball o (2*R), |source p expNeg f (v y)| ≤ D^p) →
      (∀ (x : M) (s L : ℝ), 0 < s → closedBall x s ⊆ ball o (2*R) →
        (∀ z ∈ closedBall x s, F z ≤ L) → ∀ z ∈ closedBall x s, |v z-v x| ≤ s*L) →
      (∀ x : M, 0 < F x → K ≤ F x → closedBall x (F x)⁻¹ ⊆ ball o (2*R) →
        (∀ z ∈ closedBall x (F x)⁻¹, F z ≤ 2*F x) →
        (∀ z ∈ closedBall x (F x)⁻¹,
          1/(3*p) < correction p F v (source p expNeg f) x z → F x / 12 < F z) →
        AtScale ι p χ C a b K F v f x) →
      ∀ y ∈ ball o R, F y ≤ B*(R⁻¹+K+D) := by
  obtain ⟨ε,hε,hex⟩ := log_exclusion ι ha hb hχ hC (by norm_num : (0:ℝ)<1/10) hp
  have hp' := zero_lt_one.trans hp
  let δ := min ε (1/(4*p))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨t,ht,hq,hk,hd,hshift⟩ := choose_t hp hδ
  have ht0 := ht.1
  have ht1 : t < 1 := by linarith [ht.2]
  refine ⟨8/t,by positivity,?_⟩
  intro M _ _ o R K D hR hK hD hΩ F v f hF hv hn hh hmv hreg y hy
  by_contra! hbad
  obtain ⟨x,hx,hK',hD',hsub,hnear⟩ := select_gradient hR hK hD ht hy hF hbad
  have hbound (z : M) (hz : z ∈ closedBall x (F x)⁻¹) : F z ≤ 2*F x := by
    apply (div_le_iff₀ hx).mp
    apply (hnear z hz).trans
    rw [← one_div,div_le_iff₀ (sub_pos.mpr ht1)]
    linarith [ht.2]
  have hos := hmv x _ _ (inv_pos.mpr hx) hsub hbound
  have hosc (z : M) (hz : z ∈ closedBall x (F x)⁻¹) : |v z - v x| ≤ 2 := by
    apply (hos z hz).trans_eq
    field_simp
  have hc (z : M) (hz : z ∈ closedBall x (F x)⁻¹) :
      |correction p F v (source p expNeg f) x z - (sqgrad F x z)^(p/2)/p| ≤ δ :=
    (correction_size hΩ hv (hsub (mem_closedBall_self (inv_nonneg.mpr hx.le)))
      (hsub hz) hp hD hh hx hD' (hosc z hz)).trans hshift
  have hpos (z : M) (hz : z ∈ closedBall x (F x)⁻¹)
      (ha' : 1/(3*p) < correction p F v (source p expNeg f) x z) : F x / 12 < F z := by
    have h0 := div_nonneg (hn z (hsub hz)) hx.le
    have he : (sqgrad F x z)^(p/2) = (F z / F x)^p := by
      unfold sqgrad
      rw [← Real.rpow_natCast,← Real.rpow_mul h0,Nat.cast_ofNat,
        mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have h1 := (abs_le.mp (hc z hz)).2
    rw [he] at h1
    have h2 : δ ≤ 1/(4*p) := min_le_right _ _
    have h3 : 1/(3*p) - 1/(4*p) < (F z / F x)^p / p := by linarith only [ha',h1,h2]
    rw [← div_div,← div_div,← sub_div] at h3
    have h4 : (1:ℝ)/12 < (F z / F x)^p := by
      linarith only [(div_lt_div_iff_of_pos_right hp').mp h3]
    by_contra! h
    have hr : F z / F x ≤ 1/12 := (div_le_iff₀ hx).mpr (by linarith only [h])
    exact h4.not_ge ((Real.rpow_le_self_of_le_one h0 (hr.trans (by norm_num)) hp.le).trans hr)
  have hKR : K ≤ F x := (div_le_one hx).mp (hK'.trans ht1.le)
  obtain ⟨Y,E,V,mY,dY,bY,μ,hμ,e₁,e₂,v₁,v₂,v₃,A,S,y₀,π,L,g,Ric,d,G,H,hπ,hmap,
    ⟨Q⟩,⟨P⟩,hraw⟩ := hreg x hx hKR hsub hbound hpos
  have hK2 := (pow_le_pow_left₀ (div_nonneg hK hx.le) hK' 2).trans (hk.trans hδε)
  have hl := hex Q P (fun z => sqgrad F x (π z))
    (fun z => source p expNeg (fun s => f s / (F x)^p) (v (π z))) g Ric d H
    (K/F x) hK2
    (fun z => sqgrad_bound hp ht1 (hq.trans (by linarith))
      (hn _ (hsub (hmap z))) hx (hnear _ (hmap z)))
    (fun z => (hc _ (hmap z)).trans hδε)
  suffices hlt : correction p F v (source p expNeg f) x (π y₀) < 1/p by
    simp [hπ,correction,sqgrad,hx.ne'] at hlt
  apply hl
  filter_upwards [hraw] with z hz hz'
  obtain ⟨hg,hG,hRic,hP⟩ := hz hz'
  obtain ⟨hw,hh',hg',hd',hR',htr,hL⟩ :=
    small_source hp hD hx hD' (hd.trans hδε) (hh _ (hsub (hmap z))) hg hRic hP
  exact ⟨hw,hh',hg',hd',hR',hG,htr,hL⟩

/-- Gradient-length control along geodesics and the chart data at
the selected scales, separated from the bound on the source. -/
def Geometry (ι : Type) [Fintype ι] (p χ C a b K R : ℝ) (o : M)
    (F v : M → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ (x : M) (s L : ℝ), 0 < s → closedBall x s ⊆ ball o (2*R) →
    (∀ z ∈ closedBall x s, F z ≤ L) → ∀ z ∈ closedBall x s, |v z-v x| ≤ s*L) ∧
  (∀ x : M, 0 < F x → K ≤ F x → closedBall x (F x)⁻¹ ⊆ ball o (2*R) →
    (∀ z ∈ closedBall x (F x)⁻¹, F z ≤ 2*F x) →
    (∀ z ∈ closedBall x (F x)⁻¹,
      1/(3*p) < correction p F v (source p expNeg f) x z → F x / 12 < F z) →
    AtScale ι p χ C a b K F v f x)

/-- Apply the same estimate to the positive shifts u + s. The shift
is chosen equal to the value of u at the evaluation point. -/
theorem shifted (ι : Type) [Fintype ι] (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    ∃ A > 0, ∀ {M : Type*} [MetricSpace M] [ProperSpace M] {o : M} {R K B : ℝ},
      0 < R → 0 ≤ K → 0 ≤ B → IsPreconnected (ball o (2*R)) →
      ∀ (G u : M → ℝ) (f : ℝ → ℝ),
      ContinuousOn G (ball o (2*R)) → ContinuousOn u (ball o (2*R)) →
      (∀ y ∈ ball o (2*R), 0 ≤ G y) → (∀ y ∈ ball o (2*R), 0 < u y) →
      (∀ y ∈ ball o (2*R), |f (u y)| ≤ B) →
      (∀ s > 0, Geometry ι p χ C a b K R o (fun z => G z / (u z+s))
        (fun z => -Real.log (u z+s)) (fun t => f (t-s))) →
      ∀ y ∈ ball o R, G y ≤ A*((R⁻¹+K)*u y + B^(1/p)*(u y)^(1/p)) := by
  obtain ⟨A,hA,he⟩ := logarithmic ι hp ha hb hχ hC
  refine ⟨2*A,by positivity,?_⟩
  intro M _ _ o R K B hR hK hB ho G u f hG hu hn hpos hf hgeo y hy
  let s := u y
  have hs : 0 < s := hpos _ (ball_subset_ball (by linarith : R ≤ 2*R) hy)
  have hsum (z : M) (hz : z ∈ ball o (2*R)) : 0 < u z + s := add_pos (hpos z hz) hs
  have hp' := zero_lt_one.trans hp
  let D := (B/s^(p-1))^(1/p)
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : D^p = B/s^(p-1) := by
    unfold D
    rw [one_div,Real.rpow_inv_rpow (by positivity) hp'.ne']
  have hD'' : D*s = B^(1/p)*s^(1/p) := by
    unfold D
    rw [Real.div_rpow hB (by positivity),← Real.rpow_mul hs.le,
      show (p-1)*(1/p)=1-1/p by rw [mul_one_div,sub_div,div_self hp'.ne'],Real.rpow_sub hs,Real.rpow_one]
    have hsp := Real.rpow_pos_of_pos hs (1/p)
    field_simp
  have hsrc (z : M) (hz : z ∈ ball o (2*R)) :
      |source p expNeg (fun t => f (t-s)) (-Real.log (u z+s))| ≤ D^p := by
    simp only [exp_source,neg_neg,Real.exp_log (hsum _ hz),add_sub_cancel_right,abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (hsum _ hz) _),hD']
    exact div_le_div₀ hB (hf _ hz) (by positivity)
      (Real.rpow_le_rpow hs.le (le_add_of_nonneg_left (hpos _ hz).le) (sub_pos.mpr hp).le)
  have hf' := hu.add (continuousOn_const (c := s))
  have hle := he hR hK hD ho (fun z => G z / (u z+s))
    (fun z => -Real.log (u z+s)) (fun t => f (t-s))
    (hG.div hf' (fun z hz => (hsum z hz).ne'))
    (hf'.log (fun z hz => (hsum z hz).ne')).neg
    (fun z hz => div_nonneg (hn z hz) (hsum z hz).le) hsrc
    (hgeo s hs).1 (hgeo s hs).2 y hy
  apply ((div_le_iff₀ (show 0 < u y+s from add_pos hs hs)).mp hle).trans_eq
  change A*(R⁻¹+K+D)*(s+s) = 2*A*((R⁻¹+K)*s + B^(1/p)*s^(1/p))
  rw [← hD'']
  ring

end PLaplace.Dirichlet.Drop.Superlevel
end
