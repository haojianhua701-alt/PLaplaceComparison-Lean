module

public import PLaplaceApplications

/-! # A strong minimum principle for the local contact inequality

The direction fields need not be differentiable. Only their pointwise
quadratic form enters the test. On a compact ball we subtract the
Gaussian from a nonnegative function. A zero in the open ball forces
a contact in the annulus unless the center is also zero.
-/

@[expose] public section
noncomputable section
namespace PLaplace.Contact
open Set Filter Topology Metric
open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def along (u : E → ℝ) (x v : E) (t : ℝ) := u (x + t • v)

def gaussian (a ε : ℝ) (c x : E) := ε * Real.exp (-a * ‖x-c‖^2)

private theorem gaussian_deriv (a ε : ℝ) (c x v : E) (t : ℝ) :
    HasDerivAt (along (gaussian a ε c) x v)
      (along (gaussian a ε c) x v t * (-2*a*(⟪x-c,v⟫_ℝ+t*‖v‖^2))) t := by
  let Q (s : ℝ) := ‖x-c‖^2 + 2*(s*⟪x-c,v⟫_ℝ) + s^2*‖v‖^2
  have he : along (gaussian a ε c) x v = fun s => ε * Real.exp (-a * Q s) := by
    funext s
    simp only [along,gaussian,Q,add_sub_right_comm x (s • v) c,norm_add_sq_real,
      real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [he]
  have hd : HasDerivAt Q (2*⟪x-c,v⟫_ℝ + 2*t*‖v‖^2) t := by
    have ht := hasDerivAt_id' t
    refine ((((ht.mul_const ⟪x-c,v⟫_ℝ).const_mul 2).const_add (‖x-c‖^2)).add
      ((ht.pow 2).mul_const (‖v‖^2))).congr_deriv ?_
    ring
  refine ((hd.const_mul (-a)).exp.const_mul ε).congr_deriv ?_
  ring

private theorem gaussian_test {u : E → ℝ} {a ε : ℝ} {c x : E} (v : E)
    (hm : IsLocalMax (fun y => gaussian a ε c y - u y) x)
    (hu : ContDiffAt ℝ 2 (along u x v) 0) :
    deriv (along u x v) 0 = gaussian a ε c x * (-2*a*⟪x-c,v⟫_ℝ) ∧
      gaussian a ε c x * (4*a^2*⟪x-c,v⟫_ℝ^2 - 2*a*‖v‖^2) ≤ deriv (deriv (along u x v)) 0 := by
  let g := along (gaussian a ε c) x v
  let w := along u x v
  have hm' : IsLocalMax (fun t => g t - w t) 0 := by
    have h : IsLocalMax (fun y => gaussian a ε c y - u y) (x + (0:ℝ) • v) := by simpa using hm
    exact h.comp_continuous (g := fun t : ℝ => x + t • v) (b := 0)
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hg : HasDerivAt g (gaussian a ε c x * (-2*a*⟪x-c,v⟫_ℝ)) 0 := by
    simpa only [zero_mul,add_zero,along,zero_smul] using gaussian_deriv a ε c x v 0
  have hw : HasDerivAt w (deriv w 0) 0 := (hu.differentiableAt (by norm_num)).hasDerivAt
  have h₁ := hg.fun_sub hw
  refine ⟨(sub_eq_zero.mp (h₁.deriv.symm.trans hm'.deriv_eq_zero)).symm,?_⟩
  have hg' : HasDerivAt (deriv g)
      (gaussian a ε c x * (4*a^2*⟪x-c,v⟫_ℝ^2 - 2*a*‖v‖^2)) 0 := by
    have he : deriv g = fun s => g s * (-2*a*(⟪x-c,v⟫_ℝ+s*‖v‖^2)) :=
      funext fun s => (gaussian_deriv a ε c x v s).deriv
    rw [he]
    refine (hg.fun_mul ((((hasDerivAt_id' (0:ℝ)).mul_const (‖v‖^2)).const_add
      ⟪x-c,v⟫_ℝ).const_mul (-2*a))).congr_deriv ?_
    simp only [g,along,zero_smul,add_zero]
    ring
  have hw' : HasDerivAt (deriv w) (deriv (deriv w) 0) 0 :=
    ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have he : deriv (fun s => g s - w s) =ᶠ[𝓝 0] fun s => deriv g s - deriv w s := by
    filter_upwards [hu.eventually (by norm_num)] with s hs
    exact ((gaussian_deriv a ε c x v s).differentiableAt.hasDerivAt.fun_sub
      (hs.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact sub_nonpos.mp (Normal.LocalData.second_nonpos hm' h₁
    ((hg'.fun_sub hw').congr_of_eventuallyEq he))

/-- A local, uniformly elliptic upper inequality on u. The second derivatives
are taken on straight lines, with all coefficients frozen at the test point. -/
def UpperInequality (u : E → ℝ) (X : E → ι → E) (κ Λ B : ℝ) (x : E) : Prop :=
  (∀ v : E, κ*‖v‖^2 ≤ ∑ i, ⟪v,X x i⟫_ℝ^2) ∧
  (∑ i, ‖X x i‖^2) ≤ Λ ∧
  (∀ i, ContDiffAt ℝ 2 (along u x (X x i)) 0) ∧
  (∑ i, deriv (deriv (along u x (X x i))) 0) ≤
    B * (u x + ∑ i, |deriv (along u x (X x i)) 0|)


private theorem no_gaussian_max {u : E → ℝ} {X : E → ι → E}
    {c x : E} {a ε r R κ Λ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hr : 0 < r) (hx : r ≤ ‖x-c‖) (hx' : ‖x-c‖ ≤ R)
    (hε : 0 < ε) (ha : 1 ≤ a)
    (hlarge : 2*Λ + B*(1 + (Fintype.card ι:ℝ)*R^2 + Λ) < 4*a*κ*r^2)
    (h : UpperInequality u X κ Λ B x)
    (hm : IsLocalMax (fun y => gaussian a ε c y - u y) x)
    (hval : u x ≤ gaussian a ε c x) : False := by
  obtain ⟨hlo,hhi,hreg,hop⟩ := h
  let W := gaussian a ε c x
  have hw : 0 < W := mul_pos hε (Real.exp_pos _)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  let S (i : ι) := along u x (X x i)
  have hjet (i : ι) := gaussian_test (X x i) hm (hreg i)
  have hsum : W*(4*a^2*κ*r^2 - 2*a*Λ) ≤ ∑ i, deriv (deriv (S i)) 0 := by
    calc
      _ ≤ ∑ i, W * (4*a^2*⟪x-c,X x i⟫_ℝ^2 - 2*a*‖X x i‖^2) := by
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hw.le
        refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left hhi (by positivity))
        rw [mul_assoc (4*a^2)]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx 2) hκ.le).trans (hlo _))
          (by positivity)
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hjet i).2
  have hgrad : (∑ i, |deriv (S i) 0|) ≤ W*a*((Fintype.card ι:ℝ)*R^2 + Λ) := by
    calc
      _ ≤ ∑ i, W*a*(R^2 + ‖X x i‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        have he : deriv (S i) 0 = W*(-2*a*⟪x-c,X x i⟫_ℝ) := (hjet i).1
        rw [he,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hw,abs_of_pos ha',
          abs_of_pos (show (0:ℝ)<2 by norm_num)]
        have hi : 2*|⟪x-c,X x i⟫_ℝ| ≤ R^2+‖X x i‖^2 := by
          nlinarith [abs_real_inner_le_norm (x-c) (X x i),sq_nonneg (‖x-c‖-‖X x i‖),
            pow_le_pow_left₀ (norm_nonneg _) hx' 2]
        linarith only [mul_le_mul_of_nonneg_left hi (mul_pos hw ha').le]
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_univ,nsmul_eq_mul]
        gcongr
  have hv : u x ≤ W*a := hval.trans (le_mul_of_one_le_right hw.le ha)
  have hh := hsum.trans (hop.trans (mul_le_mul_of_nonneg_left (add_le_add hv hgrad) hB))
  linarith only [hh,mul_lt_mul_of_pos_left hlarge (mul_pos hw ha')]

/-- A zero at an interior point excludes a positive value at the center.
The bound on the trace and the lower ellipticity constant are uniform
only on this ball. -/
theorem zero_at_center [FiniteDimensional ℝ E] {u : E → ℝ}
    {X : E → ι → E} {c z : E} {R κ Λ B : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B)
    (hc : ContinuousOn u (closedBall c R)) (hu : ∀ x ∈ closedBall c R, 0 ≤ u x)
    (hp : ∀ x ∈ ball c R, UpperInequality u X κ Λ B x)
    (hz : z ∈ ball c R) (hu0 : u z = 0) : u c = 0 := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hc' := hc.continuousAt (closedBall_mem_nhds c hR)
  apply le_antisymm _ (hu c (mem_closedBall_self hR.le))
  by_contra! huc
  let ε := u c / 2
  have hε : 0 < ε := half_pos huc
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp (hc'.eventually (lt_mem_nhds (half_lt_self huc)))
  let D := 2*Λ + B*(1 + (Fintype.card ι:ℝ)*R^2 + Λ)
  obtain ⟨a,ha⟩ := exists_gt (max 1 (D / (4*κ*r^2)))
  have ha1 := (le_max_left _ _).trans ha.le
  have ha0 := zero_lt_one.trans_le ha1
  have hb : D < 4*a*κ*r^2 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 4*κ*r^2)).mp
      ((le_max_right _ _).trans_lt ha)
    linarith only [h]
  have hg : Continuous (gaussian a ε c) := by unfold gaussian; fun_prop
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall c R).exists_isMaxOn
    (nonempty_closedBall.mpr hR.le) (hg.continuousOn.sub hc)
  have hx' : gaussian a ε c z - u z ≤ gaussian a ε c x - u x :=
    hmax (ball_subset_closedBall hz)
  simp only [hu0,sub_zero] at hx'
  have hw : 0 < gaussian a ε c z := mul_pos hε (Real.exp_pos _)
  have hpos : u x < gaussian a ε c x := sub_pos.mp (hw.trans_le hx')
  have hxo : x ∈ ball c R := by
    have he : gaussian a ε c z ≤ gaussian a ε c x :=
      hx'.trans (sub_le_self _ (hu x hx))
    have hi := Real.exp_le_exp.mp (le_of_mul_le_mul_left he hε)
    have hs : ‖x-c‖^2 ≤ ‖z-c‖^2 := le_of_mul_le_mul_left (by linarith only [hi]) ha0
    rw [mem_ball,dist_eq_norm]
    rw [mem_ball,dist_eq_norm] at hz
    nlinarith [norm_nonneg (z-c)]
  have hnear : r ≤ ‖x-c‖ := by
    by_contra! h
    have he : ε < u x := hsmall (show x ∈ ball c r by rwa [mem_ball,dist_eq_norm])
    have hx1 : Real.exp (-a*‖x-c‖^2) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) (sq_nonneg _))
    exact (he.trans hpos).not_ge (mul_le_of_le_one_right hε.le hx1)
  have hloc : IsLocalMax (fun y => gaussian a ε c y - u y) x :=
    hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hxo) ball_subset_closedBall)
  exact no_gaussian_max hκ hB hr hnear (by simpa [mem_closedBall,dist_eq_norm] using hx)
    hε ha1 hb (hp x hxo) hloc hpos.le


/-- A zero is an interior point of the zero set. -/
theorem zero_near [FiniteDimensional ℝ E] {u : E → ℝ}
    {X : E → ι → E} {z : E} {R κ Λ B : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hc : ContinuousOn u (ball z R)) (hu : ∀ x ∈ ball z R, 0 ≤ u x)
    (hp : ∀ x ∈ ball z R, UpperInequality u X κ Λ B x)
    (hu0 : u z = 0) : ∀ᶠ y in 𝓝 z, u y = 0 := by
  filter_upwards [ball_mem_nhds z (half_pos hR)] with y hy
  have hs : closedBall y (R / 2) ⊆ ball z R := by
    intro x hx
    rw [mem_ball]
    exact (dist_triangle x y z).trans_lt (by
      linarith only [mem_closedBall.mp hx,mem_ball.mp hy])
  exact zero_at_center hκ hB (hc.mono hs) (fun x hx => hu x (hs hx))
    (fun x hx => hp x (hs (ball_subset_closedBall hx))) (mem_ball_comm.mp hy) hu0

/-- The chart inequalities suffice for propagation, even if their constants
depend on the chart. This formulation applies to a connected regular component. -/
theorem propagate_chart (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {w : Y → ℝ} (hw : Continuous w) (hle : ∀ y, w y ≤ 1)
    (hp : ∀ y, w y = 1 → ∃ (P : E → Y) (q : Y → E) (z : E) (X : E → ι → E)
      (R κ B Λ : ℝ), 0 < R ∧ 0 < κ ∧ 0 ≤ B ∧
      P z = y ∧ q y = z ∧ ContinuousAt q y ∧ ContinuousOn P (ball z R) ∧
      P ∘ q =ᶠ[𝓝 y] id ∧ ∀ x ∈ ball z R,
        UpperInequality (fun a => 1-w (P a)) X κ Λ B x)
    (hex : ∃ y, w y = 1) (y : Y) : w y = 1 := by
  refine propagate hw (fun x hx => ?_) hex y
  obtain ⟨P,q,z,X,R,κ,B,Λ,hR,hκ,hB,hz,hq,hqc,hP,hinv,hop⟩ := hp x hx
  have hc : ContinuousOn (fun a => 1-w (P a)) (ball z R) :=
    continuousOn_const.sub (hw.comp_continuousOn hP)
  have h := zero_near hR hκ hB hc (fun a _ => sub_nonneg.mpr (hle _)) hop
    (by rw [hz,hx,sub_self])
  have ht : Tendsto q (𝓝 x) (𝓝 z) := hq ▸ hqc.tendsto
  filter_upwards [ht.eventually h,hinv] with t h₁ h₂
  have he : 1 - w (P (q t)) = 0 := h₁
  rw [show P (q t) = t from h₂] at he
  exact (sub_eq_zero.mp he).symm

end PLaplace.Contact
end
