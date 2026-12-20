module

public import FactorExtrema

@[expose] public section
/-! # Short path estimates for radial conformal changes -/

noncomputable section
namespace PLaplace.Conformal
open Set Filter Topology MeasureTheory

variable {ρ P h q : ℝ → ℝ}

private theorem along_mono {F D : ℝ → ℝ} (hF : Continuous F)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (D t) t)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ D t) : MonotoneOn F (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF.continuousOn
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro t ht
  rw [(hd t ht).deriv]
  exact hn t ht

/-- The length of the whole path controls the primitive at every
intermediate time. Only the scalar speed estimate on the open path is
used. The height and speed may be extended constantly at the ends. -/
theorem path_excursion (hp : ∀ x > 0, HasDerivAt P (ρ x) x)
    (hρ : ∀ x > 0, 0 < ρ x) (hc : ContinuousOn ρ (Ioi 0))
    (hh : Continuous h) (hq : Continuous q) (hpos : ∀ t, 0 < h t)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ h t ∧ |deriv h t| ≤ q t) :
    ∀ s ∈ Icc (0:ℝ) 1, |P (h s) - P (h 0)| ≤ ∫ t in (0:ℝ)..1, ρ (h t) * q t := by
  let W := fun x => ∫ t in (0:ℝ)..x, ρ (h t) * q t
  let F := P ∘ h
  have hg : Continuous (fun t => ρ (h t) * q t) :=
    (hc.comp_continuous hh hpos).mul hq
  have hw (x : ℝ) : HasDerivAt W (ρ (h x)*q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hw' : Continuous W := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun x =>
    (hp _ (hpos x)).continuousAt.comp hh.continuousAt
  have df (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F (ρ (h t)*deriv h t) t :=
    (hp _ (hpos t)).comp t (hd t ht).1.hasDerivAt
  have hm := along_mono hw' (fun t _ => hw t) (fun t ht =>
    mul_nonneg (hρ _ (hpos t)).le ((abs_nonneg _).trans (hd t ht).2))
  have h₁ := along_mono (hw'.sub hf) (fun t ht => (hw t).sub (df t ht))
    (fun t ht => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (abs_le.mp (hd t ht).2).2 (hρ _ (hpos t)).le))
  have h₂ := along_mono (hw'.add hf) (fun t ht => (hw t).add (df t ht))
    (fun t ht => by
      rw [← mul_add]
      exact mul_nonneg (hρ _ (hpos t)).le (neg_le_iff_add_nonneg'.mp
        (abs_le.mp (hd t ht).2).1))
  intro s hs
  have hW0 : W 0 = 0 := by simp [W]
  have hplus : W 0 + F 0 ≤ W s + F s := h₂ (left_mem_Icc.mpr zero_le_one) hs hs.1
  have hminus : W 0 - F 0 ≤ W s - F s := h₁ (left_mem_Icc.mpr zero_le_one) hs hs.1
  change |F s - F 0| ≤ W 1
  apply le_trans _ (hm hs (right_mem_Icc.mpr zero_le_one) hs.2)
  rw [abs_le]
  constructor <;> linarith only [hW0,hplus,hminus]

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Smooth curves approximating the length distance. The speed is for
the original metric. The comparison uses the bound on the derivative
of the height, with no assumption on the new length of any subpath. -/
def approximating_curves (i : X → Y) (v : Y → ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ x y : X, ∀ R : ℝ, dist x y < R →
    ∃ (γ : ℝ → X) (q : ℝ → ℝ), γ 0 = x ∧ γ 1 = y ∧ Continuous γ ∧ Continuous q ∧
      (∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (v ∘ i ∘ γ) t ∧ |deriv (v ∘ i ∘ γ) t| ≤ q t) ∧
      dist (i x) (i y) ≤ (∫ t in (0:ℝ)..1, q t) ∧
      (∫ t in (0:ℝ)..1, ρ (v (i (γ t))) * q t) < R

theorem length_estimates (i : X → Y) (v : Y → ℝ)
    (hi : Continuous i) (hv : Continuous v) (hpos : ∀ x, 0 < v (i x))
    (hp : ∀ x > 0, HasDerivAt P (ρ x) x) (hρ : ∀ x > 0, 0 < ρ x)
    (hc : ContinuousOn ρ (Ioi 0)) (hmono : MonotoneOn P (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ P s < M) (hup : ∀ M : ℝ, ∃ s, 0 < s ∧ M < P s)
    (hpaths : approximating_curves i v ρ) :
    (∀ x y, |P (v (i x)) - P (v (i y))| ≤ dist x y) ∧
    (∀ a b : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ x y : X,
      a ≤ v (i x) → v (i x) ≤ b → dist x y < 1 → dist (i x) (i y) ≤ C * dist x y) := by
  constructor
  · intro x y
    by_contra! hlt
    obtain ⟨γ,q,hx,hy,hγ,hq,hd,_,hR⟩ := hpaths x y _ hlt
    have he := path_excursion hp hρ hc (hv.comp (hi.comp hγ)) hq
      (fun t => hpos (γ t)) hd 1 (right_mem_Icc.mpr zero_le_one)
    simp only [Function.comp_apply,hx,hy] at he
    rw [abs_sub_comm] at he
    exact hR.not_ge he
  intro a b ha
  obtain ⟨l,hl,hL⟩ := hlo (P a - 2)
  obtain ⟨u,hu,hU⟩ := hup (max (P a) (P b) + 2)
  have hlu : l ≤ u := by
    by_contra! hlt
    linarith only [hmono hu hl hlt.le,hL,hU,le_max_left (P a) (P b)]
  obtain ⟨c,hc',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu)
    (hc.mono (fun _ hx => hl.trans_le hx.1))
  have hcp := hρ c (hl.trans_le hc'.1)
  refine ⟨2 / ρ c,by positivity,?_⟩
  intro x y hah hbh hxy
  by_cases heq : x = y
  · subst y; simp
  have hdxy := dist_pos.mpr heq
  obtain ⟨γ,q,hx,_,hγ,hq,hd,hbase,hR⟩ := hpaths x y (2*dist x y) (by linarith)
  have he := path_excursion hp hρ hc (hv.comp (hi.comp hγ)) hq
    (fun t => hpos (γ t)) hd
  have hstrip (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : v (i (γ s)) ∈ Icc l u := by
    have his := he s hs
    simp only [Function.comp_apply,hx] at his
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (his.trans_lt (hR.trans_le (by linarith : 2*dist x y ≤ 2)))
    constructor
    · by_contra! hlt
      linarith only [hmono (hpos (γ s)) hl hlt.le,hmono ha (hpos x) hah,hL,h₁]
    · by_contra! hlt
      linarith only [hmono hu (hpos (γ s)) hlt.le,hmono (hpos x) ((hpos x).trans_le hbh) hbh,
        hU,h₂,le_max_right (P a) (P b)]
  have hnq : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ q t := by
    have hn : Ioo (0:ℝ) 1 ⊆ {t | 0 ≤ q t} :=
      fun _ ht => (abs_nonneg _).trans (hd _ ht).2
    have hsub := closure_minimal hn (isClosed_le continuous_const hq)
    rw [closure_Ioo zero_ne_one] at hsub
    exact fun _ ht => hsub ht
  have hg : Continuous (fun t => ρ (v (i (γ t))) * q t) :=
    (hc.comp_continuous (hv.comp (hi.comp hγ)) (fun t => hpos (γ t))).mul hq
  have ht := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
    ((continuous_const.mul hq : Continuous (fun t => ρ c * q t)).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) (fun s hs =>
      mul_le_mul_of_nonneg_right (hmin (hstrip s hs)) (hnq s hs))
  change (∫ t in (0:ℝ)..1, ρ c * q t) ≤ (∫ t in (0:ℝ)..1, ρ (v (i (γ t))) * q t) at ht
  rw [intervalIntegral.integral_const_mul] at ht
  refine hbase.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hcp,mul_comm]
  exact ht.trans hR.le

/-- Completeness follows from primitive divergence and the approximate
length parametrizations. Both metric estimates are derived above. -/
theorem complete_from_curves [CompleteSpace Y] (i : X → Y) (v : Y → ℝ)
    (hi : Topology.IsInducing i) (hv : Continuous v)
    (hdom : ∀ y, y ∈ Set.range i ↔ 0 < v y)
    (hρ : ∀ x > 0, 0 < ρ x) (hc : ContinuousOn ρ (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ t in s..(1:ℝ), ρ t)
    (hup : ∀ M : ℝ, ∃ s, 1 < s ∧ M < ∫ t in (1:ℝ)..s, ρ t)
    (hpaths : approximating_curves i v ρ) : CompleteSpace X := by
  let P := fun x => ∫ t in (1:ℝ)..x, ρ t
  have hp (x : ℝ) (hx : 0 < x) : HasDerivAt P (ρ x) x := by
    have hs : uIcc (1:ℝ) x ⊆ Ioi 0 := fun _ ht => (lt_min one_pos hx).trans_le ht.1
    exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
      (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hx)
      (hc.continuousAt (Ioi_mem_nhds hx))
  have hm : MonotoneOn P (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (hp x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hp x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(hp x (interior_subset hx)).deriv]
    exact (hρ x (interior_subset hx)).le
  have hl (M : ℝ) : ∃ s, 0 < s ∧ P s < M := by
    obtain ⟨s,hs,_,hbig⟩ := hlo (-M)
    refine ⟨s,hs,?_⟩
    rw [show P s = -(∫ t in s..(1:ℝ), ρ t) from intervalIntegral.integral_symm _ _]
    linarith only [hbig]
  have hu (M : ℝ) : ∃ s, 0 < s ∧ M < P s := by
    obtain ⟨s,hs,hbig⟩ := hup M
    exact ⟨s,zero_lt_one.trans hs,hbig⟩
  obtain ⟨h₁,h₂⟩ := length_estimates i v hi.continuous hv
    (fun x => (hdom (i x)).mp ⟨x,rfl⟩) hp hρ hc hm hl hu hpaths
  exact complete_length_metric i v P hi hv hdom hm hl hu h₁ h₂

end PLaplace.Conformal
end

noncomputable section
namespace PLaplace.Conformal
open Set Filter Topology MeasureTheory

/-- The arclength coordinate of the punctured radial geodesic. -/
def lengthCoordinate (ρ : ℝ → ℝ) (x : ℝ) := ∫ t in (1:ℝ)..x, ρ t

def ray (ρ : ℝ → ℝ) : Set ℝ := lengthCoordinate ρ '' Ioi 0

variable {ρ : ℝ → ℝ}

theorem length_coordinate_derivative (hc : ContinuousOn ρ (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lengthCoordinate ρ) (ρ x) x := by
  have hs : uIcc (1:ℝ) x ⊆ Ioi 0 := fun _ ht => (lt_min one_pos hx).trans_le ht.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hx)
    (hc.continuousAt (Ioi_mem_nhds hx))

theorem length_strict_mono (hc : ContinuousOn ρ (Ioi 0)) (hρ : ∀ x > 0, 0 < ρ x) :
    StrictMonoOn (lengthCoordinate ρ) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hx => (length_coordinate_derivative hc hx).continuousAt.continuousWithinAt
  intro t ht
  rw [(length_coordinate_derivative hc (interior_subset ht)).deriv]
  exact hρ t (interior_subset ht)

def pointOnRay (ρ : ℝ → ℝ) (r : ℝ) (hr : 0 < r) : ↥(ray ρ) :=
  ⟨lengthCoordinate ρ r,r,hr,rfl⟩

theorem ray_distance (hc : ContinuousOn ρ (Ioi 0)) (hρ : ∀ x > 0, 0 < ρ x)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    dist (pointOnRay ρ x hx) (pointOnRay ρ y (hx.trans_le hxy)) =
      ∫ t in x..y, ρ t := by
  change dist (lengthCoordinate ρ x) (lengthCoordinate ρ y) = _
  have hi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable ρ volume a b :=
    (hc.mono (ordConnected_Ioi.uIcc_subset ha hb)).intervalIntegrable
  have he : lengthCoordinate ρ x + (∫ t in x..y, ρ t) = lengthCoordinate ρ y :=
    intervalIntegral.integral_add_adjacent_intervals (hi one_pos hx) (hi hx (hx.trans_le hxy))
  rw [dist_comm,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr ((length_strict_mono hc hρ).monotoneOn hx (hx.trans_le hxy) hxy))]
  linarith only [he]

private theorem complete_image {P : ℝ → ℝ} (hc : ContinuousOn P (Ioi 0))
    (hm : StrictMonoOn P (Ioi 0)) :
    CompleteSpace ↥(P '' Ioi 0) ↔
      (∀ M : ℝ, ∃ s, 0 < s ∧ P s < M) ∧ (∀ M : ℝ, ∃ s, 0 < s ∧ M < P s) := by
  rw [completeSpace_coe_iff_isComplete]
  constructor
  · intro H
    have hne : (P '' Ioi 0).Nonempty := ⟨P 1,1,one_pos,rfl⟩
    constructor
    · intro M
      by_contra hnone
      have hlo : BddBelow (P '' Ioi 0) := by
        refine ⟨M,?_⟩
        rintro _ ⟨s,hs,rfl⟩
        exact le_of_not_gt (fun h => hnone ⟨s,hs,h⟩)
      obtain ⟨s,hs,he⟩ := H.isClosed.csInf_mem hne hlo
      have hpos : 0 < s := hs
      have hle := csInf_le hlo (show P (s/2) ∈ P '' Ioi 0 from ⟨_,half_pos hpos,rfl⟩)
      rw [← he] at hle
      exact (hm (half_pos hpos) hpos (half_lt_self hpos)).not_ge hle
    · intro M
      by_contra hnone
      have hup : BddAbove (P '' Ioi 0) := by
        refine ⟨M,?_⟩
        rintro _ ⟨s,hs,rfl⟩
        exact le_of_not_gt (fun h => hnone ⟨s,hs,h⟩)
      obtain ⟨s,hs,he⟩ := H.isClosed.csSup_mem hne hup
      have hpos : 0 < s := hs
      have hle := le_csSup hup (show P (s+1) ∈ P '' Ioi 0 from ⟨_,add_pos hpos one_pos,rfl⟩)
      rw [← he] at hle
      exact (hm hpos (add_pos hpos one_pos) (by linarith)).not_ge hle
  · rintro ⟨hl,hu⟩
    have he : P '' Ioi 0 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨a,ha,h₁⟩ := hl x
      obtain ⟨b,hb,h₂⟩ := hu x
      have hab : a ≤ b := le_of_not_gt fun h => (hm hb ha h).not_ge (h₁.trans h₂).le
      obtain ⟨s,hs,hx⟩ := intermediate_value_Icc hab
        (hc.mono (show Icc a b ⊆ Ioi 0 from fun _ ht => ha.trans_le ht.1))
        (show x ∈ Icc (P a) (P b) from ⟨h₁.le,h₂.le⟩)
      exact ⟨s,ha.trans_le hs.1,hx⟩
    rw [he]
    exact isComplete_univ

/-- Intrinsic completeness of the model radial geodesic is equivalent
to divergence of both end lengths. The metric is evaluated by
`ray_distance`. -/
theorem ray_complete_iff (hc : ContinuousOn ρ (Ioi 0)) (hρ : ∀ x > 0, 0 < ρ x) :
    CompleteSpace ↥(ray ρ) ↔
      (∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ t in s..(1:ℝ), ρ t) ∧
      (∀ M : ℝ, ∃ s, 1 < s ∧ M < ∫ t in (1:ℝ)..s, ρ t) := by
  have hm := length_strict_mono hc hρ
  have hP : ContinuousOn (lengthCoordinate ρ) (Ioi 0) :=
    fun _ hx => (length_coordinate_derivative hc hx).continuousAt.continuousWithinAt
  have h₁ : lengthCoordinate ρ 1 = 0 := by simp [lengthCoordinate]
  rw [ray,complete_image hP hm]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · intro M
      obtain ⟨s,hs,hbig⟩ := hl (-max M 0)
      have hs' : s < 1 := by
        by_contra! hle
        linarith only [hbig,le_max_right M 0,h₁,hm.monotoneOn one_pos hs hle]
      refine ⟨s,hs,hs',?_⟩
      rw [intervalIntegral.integral_symm]
      change M < -lengthCoordinate ρ s
      linarith only [hbig,le_max_left M 0]
    · intro M
      obtain ⟨s,hs,hbig⟩ := hu (max M 0)
      have hs' : 1 < s := by
        by_contra! hle
        linarith only [hbig,le_max_right M 0,h₁,hm.monotoneOn hs one_pos hle]
      exact ⟨s,hs',(le_max_left M 0).trans_lt hbig⟩
  · rintro ⟨hl,hu⟩
    constructor
    · intro M
      obtain ⟨s,hs,_,hbig⟩ := hl (-M)
      refine ⟨s,hs,?_⟩
      rw [lengthCoordinate,intervalIntegral.integral_symm]
      linarith only [hbig]
    · intro M
      obtain ⟨s,hs,hbig⟩ := hu M
      exact ⟨s,zero_lt_one.trans hs,hbig⟩

end PLaplace.Conformal
end

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Filter Topology Flux Hyperbolic Existence Conformal Warped
variable {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}

/-- Two tests for a complete model ray and the normal order at all
positive radii. The single extremal solution tests the entire radial
family and the analytic conditions are precisely the two divergent
length integrals and the radial differential inequality. -/
theorem radial_length_criterion (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p)
    (hn : 2 < (m:ℝ)+1) :
    ∃ V Z, Radial m p (S K) f V Z ∧ V 0 = sSup (admissible m p f K) ∧
    ∀ ω, ContDiffOn ℝ 2 ω (Ioi 0) →
      let ρ := fun s => Real.exp (ω s)
      let model := CompleteSpace ↥(Conformal.ray ρ) ∧ ∀ t > 0, 0 ≤ defect m p K V V ω t t
      (model ↔
        (∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), ρ x) ∧
        (∀ M : ℝ, ∃ s, 1 < s ∧ M < ∫ x in (1:ℝ)..s, ρ x) ∧
        ∀ t > 0, criterion m p K ω t ≤ 0) ∧
      (model ↔ CompleteSpace ↥(Conformal.ray ρ) ∧
        ∀ U Y, Radial m p (S K) f U Y → ∀ r > 0, ∀ t > 0, U r = V t →
          0 ≤ defect m p K V U ω t r) := by
  obtain ⟨V,Z,g,hV,_,hc⟩ := radial_normal_criterion hm hp hK hf hpos hfm hlim hle hO ht hg hn
  refine ⟨V,Z,g,hV,?_⟩
  intro ω hω ρ model
  have hcont : ContinuousOn ρ (Ioi 0) :=
    fun x hx => ((hω.contDiffAt (Ioi_mem_nhds hx)).continuousAt.rexp).continuousWithinAt
  have hR := ray_complete_iff hcont (fun _ _ => Real.exp_pos _)
  have hM : (∀ t > 0, 0 ≤ defect m p K V V ω t t) ↔
      (∀ t > 0, criterion m p K ω t ≤ 0) := by
    constructor
    · intro h t h₀
      have h₁ := h t h₀
      rw [model_criterion hn g hK h₀ (hω.contDiffAt (Ioi_mem_nhds h₀)),neg_nonneg] at h₁
      exact h₁
    · intro h t h₀
      rw [model_criterion hn g hK h₀ (hω.contDiffAt (Ioi_mem_nhds h₀)),neg_nonneg]
      exact h t h₀
  constructor
  · unfold model
    rw [hR,hM,and_assoc]
  · constructor
    · rintro ⟨hC,hord⟩
      exact ⟨hC,(hc ω hω (hR.mp hC).1).mp (hM.mp hord)⟩
    · rintro ⟨hC,hord⟩
      exact ⟨hC,fun t h₀ => hord V Z g t h₀ t h₀ rfl⟩

end PLaplace.Manuscript
end
