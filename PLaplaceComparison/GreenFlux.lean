module

public import PLaplaceComparison.Phase
public import PLaplaceComparison.WeakChart

@[expose] public section

/-! # The Green transform on the open set of intermediate heights

Here m = n - 1. A radial flux identity determines the multiplier of a
compactly supported test function. All powers of the length of the
gradient are handled before any cancellation, including at zero.
-/

open Set Function Filter Topology MeasureTheory
open scoped Classical ContDiff

noncomputable section
namespace PLaplace.Green
open Flux Hyperbolic Phase

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}

/-- The additive constant is the value of the Green function at radius one. -/
def primitive (m : ℕ) (p K A r : ℝ) :=
  A + ∫ t in r..1, (S K t) ^ (-(m:ℝ) / (p-1))

/-- Reciprocal radial flux, as a function of the height. -/
def multiplier (m : ℕ) (p K : ℝ) (U Y : ℝ → ℝ) (s : ℝ) :=
  (S K (radius U s) ^ m * Y (radius U s) ^ (p-1))⁻¹

def source (m : ℕ) (p K : ℝ) (U Y f : ℝ → ℝ) (s w : ℝ) :=
  f s / (S K (radius U s) ^ m * Y (radius U s) ^ (p-1)) * (1 - w ^ (p/2))

theorem primitive_deriv (m : ℕ) (p A : ℝ) (hk : 0 < K) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (primitive m p K A) (-(S K r ^ (-(m:ℝ) / (p-1)))) r := by
  have hc : ContinuousOn (fun t => S K t ^ (-(m:ℝ) / (p-1))) (Ioi 0) := by
    have hs : ContinuousOn (S K) (Ioi 0) :=
      fun x _ => (s_deriv hk x).continuousAt.continuousWithinAt
    exact hs.rpow_const (fun _ hx => Or.inl (s_pos hk hx).ne')
  have hsub : uIcc r 1 ⊆ Ioi (0:ℝ) :=
    fun _ hx => (lt_min hr zero_lt_one).trans_le hx.1
  exact (intervalIntegral.integral_hasDerivAt_left
    (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hr)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hr))).const_add A

variable (h : Radial m p (S K) f U Y) (hk : 0 < K)
include h hk

theorem radius_spec {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    0 < radius U s ∧ U (radius U s) = s := by
  obtain ⟨r,hr,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_zero h hk).eventually (gt_mem_nhds hs.1))).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hr (h.cu.mono Icc_subset_Ici_self)
    (show s ∈ Icc (U r) (U 0) from ⟨hl.le,hs.2.le⟩)
  have hx : 0 ≤ radius U s ∧ U (radius U s) = s :=
    invFunOn_pos (show ∃ t ∈ Ici (0:ℝ), U t = s from ⟨t,ht.1,he⟩)
  refine ⟨hx.1.lt_of_ne ?_,hx.2⟩
  intro heq
  exact hs.2.ne (hx.2.symm.trans (congrArg U heq.symm))

theorem radius_derivative {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    HasDerivAt (radius U) (-Y (radius U s))⁻¹ s := by
  obtain ⟨hr,he⟩ := radius_spec h hk hs
  have hd := decreasing h hk
  have hc : ContinuousAt (radius U) s := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      by_cases ha0 : a < 0
      · filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact ha0.trans (radius_spec h hk ht).1
      have ha' := le_of_not_gt ha0
      have hsa : s < U a := by simpa [he] using hd ha' hr.le ha
      filter_upwards [isOpen_Ioo.mem_nhds hs,gt_mem_nhds hsa] with t ht hta
      obtain ⟨hrt,het⟩ := radius_spec h hk ht
      by_contra! hle
      have hl := hd.antitoneOn hrt.le ha' hle
      rw [het] at hl
      exact (not_le_of_gt hta) hl
    intro a ha
    have ha' := (hr.trans ha).le
    have has : U a < s := by simpa [he] using hd hr.le ha' ha
    filter_upwards [isOpen_Ioo.mem_nhds hs,lt_mem_nhds has] with t ht hat
    obtain ⟨hrt,het⟩ := radius_spec h hk ht
    by_contra! hle
    have hl := hd.antitoneOn ha' hrt.le hle
    rw [het] at hl
    exact (not_le_of_gt hat) hl
  apply HasDerivAt.of_local_left_inverse hc (h.du _ hr)
    (neg_ne_zero.mpr (speed_pos h hk hr).ne')
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact (radius_spec h hk ht).2

theorem transform_derivative (A : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    ∃ b > 0, HasDerivAt (primitive m p K A ∘ radius U) b s ∧
      b ^ (p-1) = multiplier m p K U Y s := by
  have hr := (radius_spec h hk hs).1
  have hS := s_pos hk hr
  have hY := speed_pos h hk hr
  refine ⟨(S K (radius U s)) ^ (-(m:ℝ) / (p-1)) / Y (radius U s),
    div_pos (Real.rpow_pos_of_pos hS _) hY,?_,?_⟩
  · refine ((primitive_deriv m p A hk hr).comp s (radius_derivative h hk hs)).congr_deriv ?_
    rw [inv_neg, neg_mul_neg, ← div_eq_mul_inv]
  unfold multiplier
  rw [Real.div_rpow (Real.rpow_pos_of_pos hS _).le hY.le, ← Real.rpow_mul hS.le,
    div_mul_cancel₀ _ (sub_pos.mpr h.hp).ne', Real.rpow_neg hS.le, Real.rpow_natCast,
    div_eq_mul_inv, mul_inv]

/-- Differentiating the reciprocal flux uses the radial equation directly. -/
theorem multiplier_derivative {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    HasDerivAt (multiplier m p K U Y)
      (multiplier m p K U Y s * f s / Y (radius U s) ^ p) s := by
  obtain ⟨hr,he⟩ := radius_spec h hk hs
  have hS := s_pos hk hr
  have hY := speed_pos h hk hr
  have hYp := Real.rpow_pos_of_pos hY p
  have hd := (h.flux _ hr).comp s (radius_derivative h hk hs)
  rw [he] at hd
  refine (hd.inv (mul_pos (pow_pos hS m) (Real.rpow_pos_of_pos hY (p-1))).ne').congr_deriv ?_
  simp only [comp_apply, multiplier, Real.rpow_sub_one hY.ne']
  field_simp

theorem multiplier_smooth :
    ContDiffOn ℝ 1 (multiplier m p K U Y) (Ioo 0 (U 0)) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
  refine ⟨fun _ hs => (multiplier_derivative h hk hs).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr ?_⟩
  have hc : ContinuousOn (fun s => multiplier m p K U Y s * f s / Y (radius U s) ^ p)
      (Ioo 0 (U 0)) := by
    intro s hs
    have hr := (radius_spec h hk hs).1
    have hY := speed_pos h hk hr
    have hyc : ContinuousAt (Y ∘ radius U) s :=
      (h.cy.continuousAt (Ici_mem_nhds hr)).comp (radius_derivative h hk hs).continuousAt
    exact (((multiplier_derivative h hk hs).continuousAt.mul
      (h.fc.continuousAt (isOpen_Ioi.mem_nhds hs.1))).div
      (hyc.rpow_const (Or.inl hY.ne')) (Real.rpow_pos_of_pos hY p).ne').continuousWithinAt
  exact hc.congr fun _ hs => (multiplier_derivative h hk hs).deriv

theorem source_nonneg {s w : ℝ} (hs : s ∈ Ioo 0 (U 0)) (hw : w ∈ Icc 0 1) :
    0 ≤ source m p K U Y f s w := by
  have hr := (radius_spec h hk hs).1
  have hp : 0 < p := zero_lt_one.trans h.hp
  exact mul_nonneg (div_pos (h.fpos _ hs.1)
    (mul_pos (pow_pos (s_pos hk hr) m) (Real.rpow_pos_of_pos (speed_pos h hk hr) _))).le
    (sub_nonneg.mpr (Real.rpow_le_one hw.1 hw.2 (half_pos hp).le))

end PLaplace.Green

namespace PLaplace.Normal.LocalData
open Green Flux Phase

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)
variable {x : E} {u : E → ℝ} {b p : ℝ} {T : ℝ → ℝ}

private theorem part_chain_at (hu : ContDiffAt ℝ 1 u x)
    (hT : HasDerivAt T b (u x)) (e : E) :
    part e (T ∘ u) x = b * part e u x := by
  unfold part
  rw [(hT.hasFDerivAt.comp x (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
  simp [mul_comm]

private theorem q_chain_at (hu : ContDiffAt ℝ 1 u x)
    (hT : HasDerivAt T b (u x)) :
    d.Q (T ∘ u) x = b ^ 2 * d.Q u x := by
  unfold Q
  simp only [part_chain_at hu hT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem flux_chain_at (ρ : E → ℝ) (hu : ContDiffAt ℝ 1 u x) (hw : 0 ≤ d.Q u x)
    (hT : HasDerivAt T b (u x)) (hb : 0 < b) (i : Option ι) :
    d.weightedFlux p ρ (T ∘ u) i x = b ^ (p-1) * d.weightedFlux p ρ u i x := by
  have hF : d.raisedFlux ρ (T ∘ u) i x = b * d.raisedFlux ρ u i x := by
    unfold raisedFlux
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [part_chain_at hu hT]
    ring
  have hp : (b ^ 2) ^ (p/2-1) * b = b ^ (p-1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hb.le, ← Real.rpow_add_one hb.ne',
      show (2:ℝ) * (p/2-1) + 1 = p-1 by ring]
  unfold weightedFlux
  rw [d.q_chain_at hu hT, hF, Real.mul_rpow (sq_nonneg b) hw, ← hp]
  ring

/-- Contracting the flux with du requires no cancellation by the gradient. -/
theorem flux_contraction (ρ : E → ℝ) (hp : 0 < p) (hw : 0 ≤ d.Q u x) :
    (∑ i, d.weightedFlux p ρ u i x * part (d.e i) u x) = ρ x * (d.Q u x) ^ (p/2) := by
  have hQ : (∑ i, d.raisedFlux ρ u i x * part (d.e i) u x) = ρ x * d.Q u x := by
    unfold raisedFlux Q
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he : (d.Q u x) ^ (p/2-1) * d.Q u x = (d.Q u x) ^ (p/2) := by
    rw [← Real.rpow_add_one' hw (show p/2-1+1 ≠ 0 by linarith), sub_add_cancel]
  unfold weightedFlux
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [hQ, mul_left_comm, he]

variable {m : ℕ} {K : ℝ} {U Y f : ℝ → ℝ}

theorem green_gradient_ratio (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hu : ContDiffAt ℝ 1 u x) (hs : u x ∈ Ioo 0 (U 0)) (hw : 0 ≤ d.Q u x) :
    (d.Q (radius U ∘ u) x) ^ (p/2) = (d.Q u x) ^ (p/2) / Y (radius U (u x)) ^ p := by
  have hY := Hyperbolic.speed_pos h hk (radius_spec h hk hs).1
  rw [d.q_chain_at hu (radius_derivative h hk hs), inv_neg, neg_sq, inv_pow,
    Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) hw, Real.inv_rpow (sq_nonneg _),
    ← Real.rpow_two, ← Real.rpow_mul hY.le, show (2:ℝ) * (p/2) = p by ring,
    inv_mul_eq_div]

/-- The weak equation with a source depending on the point. Both the flux
term and the source term are integrable against each admissible test. -/
def WeakC1 [MeasurableSpace E] (μ : Measure E) (p : ℝ) (u F : E → ℝ) (O : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun x => ∑ i, d.weightedFlux p (density d.G) u i x * part (d.e i) φ x) μ ∧
    Integrable (fun x => density d.G x * F x * φ x) μ ∧
    (∫ x, (∑ i, d.weightedFlux p (density d.G) u i x * part (d.e i) φ x) ∂μ) =
      ∫ x, density d.G x * F x * φ x ∂μ

theorem WeakC1.weakOn [MeasurableSpace E] {μ : Measure E} {O : Set E}
    (he : d.WeakC1 μ p u (f ∘ u) O) : d.WeakOn μ p u f O := by
  intro φ hφ hk hs
  exact (he φ (hφ.of_le (by simp)) hk hs).2.2

private theorem weighted_test {B φ : E → ℝ} {O : Set E}
    (hB : ∀ y ∈ O, ContDiffAt ℝ 1 B y) (hφ : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    ContDiff ℝ 1 (fun y => B y * φ y) ∧ HasCompactSupport (fun y => B y * φ y) ∧
      tsupport (fun y => B y * φ y) ⊆ O := by
  refine ⟨?_,HasCompactSupport.mul_left (f := B) hk,
    fun _ hy => hs (tsupport_smul_subset_right B φ hy)⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ O
  · exact (hB y hy).mul hφ.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs y) hy)] with z hz
  simp [hz]

private theorem green_test_flux (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (A : ℝ) (ρ : E → ℝ) (hu : ContDiffAt ℝ 1 u x) (hs : u x ∈ Ioo 0 (U 0))
    (hw : 0 ≤ d.Q u x) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∑ i, d.weightedFlux p ρ u i x *
      part (d.e i) (fun z => multiplier m p K U Y (u z) * φ z) x) =
    (∑ i, d.weightedFlux p ρ (primitive m p K A ∘ radius U ∘ u) i x * part (d.e i) φ x) +
      ρ x * f (u x) * (multiplier m p K U Y (u x) * φ x) *
        (d.Q (radius U ∘ u) x) ^ (p/2) := by
  let B := multiplier m p K U Y
  let c := B (u x) * f (u x) / Y (radius U (u x)) ^ p
  have hd : HasDerivAt B c (u x) := multiplier_derivative h hk hs
  have ht (e : E) : part e (fun z => B (u z) * φ z) x =
      B (u x) * part e φ x + φ x * (c * part e u x) := by
    have hc := hd.differentiableAt.comp x (hu.differentiableAt (by norm_num))
    have hpart : part e (fun z => (B ∘ u) z * φ z) x =
        (B ∘ u) x * part e φ x + φ x * part e (B ∘ u) x := by
      unfold part
      rw [fderiv_fun_mul hc (hφ.differentiable (by norm_num) x)]
      simp
    rw [part_chain_at hu hd e] at hpart
    exact hpart
  obtain ⟨b,hb,hb',hbq⟩ := transform_derivative h hk A hs
  have hchain (i : Option ι) :
      d.weightedFlux p ρ (primitive m p K A ∘ radius U ∘ u) i x =
        B (u x) * d.weightedFlux p ρ u i x := by
    have hi := d.flux_chain_at (p := p) ρ hu hw hb' hb i
    rw [hbq] at hi
    exact hi
  have hcon := d.flux_contraction ρ (zero_lt_one.trans h.hp) hw
  have hc : ρ x * f (u x) * (multiplier m p K U Y (u x) * φ x) *
      (d.Q (radius U ∘ u) x) ^ (p/2) =
      (φ x * c) * (∑ i, d.weightedFlux p ρ u i x * part (d.e i) u x) := by
    rw [hcon, d.green_gradient_ratio h hk hu hs hw]
    unfold c B
    ring
  rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hchain]
  change d.weightedFlux p ρ u i x * part (d.e i) (fun z => B (u z) * φ z) x = _
  rw [ht]
  ring

private theorem part_off_test {φ : E → ℝ} (hx : x ∉ tsupport φ) (e : E) :
    part e φ x = 0 := by
  unfold part
  rw [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
  simp

private theorem ratio_continuousOn {O : Set E}
    (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hg : ∀ i j, ContinuousOn (d.g i j) O)
    (hu : ∀ x ∈ O, ContDiffAt ℝ 1 u x) (hs : ∀ x ∈ O, u x ∈ Ioo 0 (U 0))
    (hw : ∀ x ∈ O, 0 ≤ d.Q u x) :
    ContinuousOn (fun x => (d.Q (radius U ∘ u) x) ^ (p/2)) O := by
  have hp : 0 < p := zero_lt_one.trans h.hp
  have hQ : ContinuousOn (d.Q u) O := by
    unfold Q
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have hd (e : E) : ContinuousOn (part e u) O :=
      fun x hx => (part_regularAt (n := 0) (hu x hx) e).continuousAt.continuousWithinAt
    exact ((hg i j).mul (hd _)).mul (hd _)
  have hy (x : E) (hx : x ∈ O) : 0 < Y (radius U (u x)) :=
    Hyperbolic.speed_pos h hk (radius_spec h hk (hs x hx)).1
  have hY : ContinuousOn (fun x => Y (radius U (u x))) O := by
    intro x hx
    have hr := (radius_spec h hk (hs x hx)).1
    have hc : ContinuousAt (Y ∘ radius U) (u x) :=
      (h.cy.continuousAt (Ici_mem_nhds hr)).comp (radius_derivative h hk (hs x hx)).continuousAt
    exact (hc.comp (hu x hx).continuousAt).continuousWithinAt
  have hratio : ContinuousOn (fun x => (d.Q u x) ^ (p/2) / Y (radius U (u x)) ^ p) O :=
    (hQ.rpow_const (fun _ _ => Or.inr (half_pos hp).le)).div
      (hY.rpow_const (fun _ _ => Or.inr hp.le))
      (fun x hx => (Real.rpow_pos_of_pos (hy x hx) p).ne')
  exact hratio.congr fun x hx => d.green_gradient_ratio h hk (hu x hx) (hs x hx) (hw x hx)

/-- The weak identity in Proposition 5.1 in a coordinate chart of Ω.
There is no lower bound away from zero for the length of the gradient,
and the upper bound on its length is only needed for the sign below. -/
theorem green_weak [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {O : Set E}
    (h : Radial m p (S K) f U Y) (hk : 0 < K) (A : ℝ)
    (hg : ∀ i j, ContinuousOn (d.g i j) O)
    (hu : ∀ x ∈ O, ContDiffAt ℝ 1 u x) (hs : ∀ x ∈ O, u x ∈ Ioo 0 (U 0))
    (hw : ∀ x ∈ O, 0 ≤ d.Q u x) (he : d.WeakC1 μ p u (f ∘ u) O) :
    d.WeakC1 μ p (primitive m p K A ∘ radius U ∘ u)
      (fun x => Green.source m p K U Y f (u x) (d.Q (radius U ∘ u) x)) O := by
  intro φ hφ hcompact hsub
  let ψ := fun z => multiplier m p K U Y (u z) * φ z
  let ρ := density d.G
  let L := fun x => ∑ i, d.weightedFlux p ρ u i x * part (d.e i) ψ x
  let R := fun x => ρ x * f (u x) * ψ x
  let C := fun x => R x * (d.Q (radius U ∘ u) x) ^ (p/2)
  have hB : ∀ x ∈ O, ContDiffAt ℝ 1 (fun y => multiplier m p K U Y (u y)) x :=
    fun x hx => ((multiplier_smooth h hk).contDiffAt
      (isOpen_Ioo.mem_nhds (hs x hx))).comp x (hu x hx)
  obtain ⟨hψ,hkψ,hsψ⟩ := weighted_test hB hφ hcompact hsub
  have htest : Integrable L μ ∧ Integrable R μ ∧ (∫ x, L x ∂μ) = ∫ x, R x ∂μ :=
    he ψ hψ hkψ hsψ
  obtain ⟨hL,hR,heq⟩ := htest
  have hC : Integrable C μ := by
    have hc := (d.ratio_continuousOn h hk hg hu hs hw).mono hsub
    have hi := hR.integrableOn.mul_continuousOn hc (show IsCompact (tsupport φ) from hcompact)
    apply hi.integrable_of_forall_notMem_eq_zero
    intro x hx
    simp [R,ψ,image_eq_zero_of_notMem_tsupport hx]
  have hleft : (fun x => ∑ i, d.weightedFlux p (density d.G)
      (primitive m p K A ∘ radius U ∘ u) i x * part (d.e i) φ x) =
      (fun x => L x - C x) := by
    funext x
    by_cases hx : x ∈ O
    · exact (eq_sub_iff_add_eq.mpr
        (d.green_test_flux h hk A ρ (hu x hx) (hs x hx) (hw x hx) hφ).symm)
    have ho : x ∉ tsupport φ := mt (@hsub x) hx
    have ho' : x ∉ tsupport ψ := mt (@hsψ x) hx
    have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport ho'
    simp [L,C,R,part_off_test ho,part_off_test ho',hz]
  have hright : (fun x => density d.G x *
      Green.source m p K U Y f (u x) (d.Q (radius U ∘ u) x) * φ x) =
      (fun x => R x - C x) := by
    funext x
    unfold C R ρ ψ Green.source multiplier
    ring
  rw [hleft,hright]
  exact ⟨hL.sub hC,hR.sub hC,by rw [integral_sub hL hC,integral_sub hR hC,heq]⟩

/-- The sharp estimate is used solely to control the sign of the source.
At a critical point the defect factor is one. -/
theorem green_source_sign (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hu : ContDiffAt ℝ 1 u x) (hs : u x ∈ Ioo 0 (U 0)) (hw : 0 ≤ d.Q u x)
    (hbound : d.Q u x ≤ Y (radius U (u x)) ^ 2) :
    0 ≤ Green.source m p K U Y f (u x) (d.Q (radius U ∘ u) x) := by
  have hy := Hyperbolic.speed_pos h hk (radius_spec h hk hs).1
  apply Green.source_nonneg h hk hs
  rw [d.q_chain_at hu (radius_derivative h hk hs), inv_neg, neg_sq, inv_pow, inv_mul_eq_div]
  exact ⟨div_nonneg hw (sq_nonneg _),(div_le_one (sq_pos_of_pos hy)).mpr hbound⟩

theorem green_source_at_critical (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hu : ContDiffAt ℝ 1 u x) (hs : u x ∈ Ioo 0 (U 0)) (hw : d.Q u x = 0) :
    Green.source m p K U Y f (u x) (d.Q (radius U ∘ u) x) =
      f (u x) / (S K (radius U (u x)) ^ m * Y (radius U (u x)) ^ (p-1)) := by
  unfold Green.source
  rw [d.q_chain_at hu (radius_derivative h hk hs),hw,mul_zero,
    Real.zero_rpow (half_pos (zero_lt_one.trans h.hp)).ne',sub_zero,mul_one]

end PLaplace.Normal.LocalData

namespace PLaplace.Green
open Flux

/-! ## The pole in hyperbolic polar coordinates

The radial member of the frame is indexed by none. The remaining vectors
are an orthonormal frame for the unit sphere, lifted at fixed radius. Thus
the Gram matrix of dr² + S_K² g_sphere is diagonal. We compute its volume
density and the flux pairing before integration. The integration theorem
below is stated in these polar coordinates, with an arbitrary finite
angular measure. It does not construct a global polar chart or prove a
change of variables from an abstract Riemannian volume measure.
-/

variable {p K R r : ℝ}

def scale (m : ℕ) (K r : ℝ) : Option (Fin m) → ℝ
  | none => 1
  | some _ => S K r

def gram (m : ℕ) (K r : ℝ) : Matrix (Option (Fin m)) (Option (Fin m)) ℝ :=
  Matrix.diagonal (fun i => (scale m K r i) ^ 2)

theorem polar_density (m : ℕ) (hk : 0 < K) (hr : 0 < r) :
    Real.sqrt (gram m K r).det = S K r ^ m := by
  have he : (gram m K r).det = (S K r ^ m) ^ 2 := by
    rw [gram,Matrix.det_diagonal,Fintype.prod_option]
    simp [scale,← pow_mul,mul_comm]
  rw [he,Real.sqrt_sq (pow_pos (s_pos hk hr) m).le]

def radialFlux (m : ℕ) (p K A r : ℝ) :=
  |deriv (primitive m p K A) r| ^ (p-2) * deriv (primitive m p K A) r

theorem radial_flux (m : ℕ) (A : ℝ) (hp : 1 < p) (hk : 0 < K) (hr : 0 < r) :
    radialFlux m p K A r = -(S K r ^ m)⁻¹ := by
  have hs := s_pos hk hr
  have hb := Real.rpow_pos_of_pos hs (-(m:ℝ)/(p-1))
  unfold radialFlux
  rw [(primitive_deriv m p A hk hr).deriv,abs_neg,abs_of_pos hb,mul_neg,
    ← Real.rpow_add_one hb.ne',show p-2+1 = p-1 by ring,
    ← Real.rpow_mul hs.le,div_mul_cancel₀ _ (sub_pos.mpr hp).ne',
    Real.rpow_neg hs.le,Real.rpow_natCast]

/-- The polar integral of the length of the flux along each ray is R.
In particular this is an integrable singularity at the pole. -/
theorem polar_flux_length (m : ℕ) (A : ℝ) (hp : 1 < p) (hk : 0 < K) (hR : 0 < R) :
    IntervalIntegrable (fun r => Real.sqrt (gram m K r).det * |radialFlux m p K A r|)
      volume 0 R ∧
    (∫ r in (0:ℝ)..R, Real.sqrt (gram m K r).det * |radialFlux m p K A r|) = R := by
  have he : EqOn (fun r => Real.sqrt (gram m K r).det * |radialFlux m p K A r|)
      (fun _ => (1:ℝ)) (uIoo 0 R) := by
    intro t ht
    rw [uIoo_of_lt hR] at ht
    have hS := pow_pos (s_pos hk ht.1) m
    change Real.sqrt (gram m K t).det * |radialFlux m p K A t| = 1
    rw [polar_density m hk ht.1, radial_flux m A hp hk ht.1, abs_neg,
      abs_of_pos (inv_pos.mpr hS), mul_inv_cancel₀ hS.ne']
  refine ⟨intervalIntegrable_const.congr_uIoo he.symm,?_⟩
  rw [intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_const]
  simp

def radialCovector (m : ℕ) (p K A r : ℝ) : Option (Fin m) → ℝ
  | none => deriv (primitive m p K A) r
  | some _ => 0

/-- The test covector has radial component z and arbitrary angular components a. -/
def polarPairing (m : ℕ) (p K A r z : ℝ) (a : Fin m → ℝ) :=
  let D := radialCovector m p K A r
  let T : Option (Fin m) → ℝ := fun i => i.elim z a
  Real.sqrt (gram m K r).det *
    (((∑ i, (D i)^2 / (scale m K r i)^2) ^ (p/2-1)) *
      (∑ i, D i * T i / (scale m K r i)^2))

theorem polar_pairing (m : ℕ) (A z : ℝ) (a : Fin m → ℝ)
    (hp : 1 < p) (hk : 0 < K) (hr : 0 < r) :
    polarPairing m p K A r z a = -z := by
  have he (b : ℝ) : (b ^ 2) ^ (p/2-1) = |b| ^ (p-2) := by
    rw [← sq_abs b,← Real.rpow_two,← Real.rpow_mul (abs_nonneg b),
      show (2:ℝ) * (p/2-1) = p-2 by ring]
  have hs := pow_pos (s_pos hk hr) m
  have hf := radial_flux m A hp hk hr
  unfold radialFlux at hf
  unfold polarPairing
  simp only [Fintype.sum_option,radialCovector,scale,Option.elim,one_pow,div_one,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,Finset.sum_const_zero,add_zero]
  rw [polar_density m hk hr,he,← mul_assoc _ _ z,hf]
  field_simp

/-- Negative divergence tested on each radial line. The sphere at R is
outside the support. All angular derivatives of the test function cancel. -/
theorem polar_ray (m : ℕ) (A : ℝ) (hp : 1 < p) (hk : 0 < K) (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hout : φ R = 0) (a : ℝ → Fin m → ℝ) :
    IntervalIntegrable (fun r => polarPairing m p K A r (deriv φ r) (a r)) volume 0 R ∧
      (∫ r in (0:ℝ)..R, polarPairing m p K A r (deriv φ r) (a r)) = φ 0 := by
  have he : EqOn (fun r => polarPairing m p K A r (deriv φ r) (a r))
      (fun r => -deriv φ r) (uIoo 0 R) := by
    intro r hr
    rw [uIoo_of_lt hR] at hr
    exact polar_pairing m A _ _ hp hk hr.1
  have hi : IntervalIntegrable (deriv φ) volume 0 R :=
    hφ.continuous_deriv_one.intervalIntegrable _ _
  refine ⟨hi.neg.congr_uIoo he.symm,?_⟩
  rw [intervalIntegral.integral_congr_uIoo he,intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun r _ => hφ.differentiable (by norm_num) r) hi,
    hout,zero_sub,neg_neg]

/-- With spherical area measure σ this evaluates to |S^m| times the
value of the test function at the common origin of the rays. -/
theorem polar_distribution {Θ : Type*} [MeasurableSpace Θ] (σ : Measure Θ) [IsFiniteMeasure σ]
    (m : ℕ) (A : ℝ) (hp : 1 < p) (hk : 0 < K) (hR : 0 < R)
    {φ : Θ → ℝ → ℝ} {φ₀ : ℝ} (hφ : ∀ θ, ContDiff ℝ 1 (φ θ))
    (ho : ∀ θ, φ θ 0 = φ₀) (hout : ∀ θ, φ θ R = 0) (a : Θ → ℝ → Fin m → ℝ) :
    Integrable (fun θ => ∫ r in (0:ℝ)..R,
      polarPairing m p K A r (deriv (φ θ) r) (a θ r)) σ ∧
    (∫ θ, (∫ r in (0:ℝ)..R, polarPairing m p K A r (deriv (φ θ) r) (a θ r)) ∂σ) =
      σ.real univ * φ₀ := by
  have he : (fun θ => ∫ r in (0:ℝ)..R,
      polarPairing m p K A r (deriv (φ θ) r) (a θ r)) = (fun _ => φ₀) := by
    funext θ
    exact (polar_ray m A hp hk hR (hφ θ) (hout θ) (a θ)).2.trans (ho θ)
  rw [he,integral_const,smul_eq_mul]
  exact ⟨integrable_const _,rfl⟩

/-- Choosing the additive constant at infinity recovers the improper
integral in the definition of G. The bound at infinity comes from
S'_K > K S_K on the positive ray. -/
theorem primitive_normalization {m : ℕ} (hm : 0 < m) (hp : 1 < p) (hk : 0 < K) :
    ∃ A : ℝ, ∀ r > 0, Tendsto
      (fun R => ∫ t in r..R, (S K t) ^ (-(m:ℝ) / (p-1))) atTop
      (𝓝 (primitive m p K A r)) := by
  let a := -(m:ℝ) / (p-1)
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hm)) (sub_pos.mpr hp)
  let V := primitive m p K 0
  let B := fun x => S K x ^ a / (-a * K)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt B
      (-(S K x ^ a) * C K x / (S K x * K)) x := by
    have hs := s_pos hk hx
    refine (((s_deriv hk x).rpow_const (p := a) (Or.inl hs.ne')).div_const
      (-a * K)).congr_deriv ?_
    rw [Real.rpow_sub_one hs.ne']
    field_simp [ha.ne]
  have hdec : StrictAntiOn (fun x => B x - V x) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · intro x hx
      exact ((hd x hx).continuousAt.sub (primitive_deriv m p 0 hk hx).continuousAt).continuousWithinAt
    intro x hx
    have hx' : 0 < x := interior_subset hx
    have hs := s_pos hk hx'
    have hV : HasDerivAt V (-(S K x ^ a)) x := primitive_deriv m p 0 hk hx'
    rw [((hd x hx').fun_sub hV).deriv,sub_neg,div_lt_iff₀ (mul_pos hs hk),
      neg_mul,neg_mul,neg_lt_neg_iff]
    apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hs a)
    unfold S C
    rw [div_mul_cancel₀ _ hk.ne']
    exact Real.sinh_lt_cosh _
  have hv : StrictAntiOn V (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact fun _ hx => (primitive_deriv m p 0 hk hx).continuousAt.continuousWithinAt
    intro x hx
    have hx' : 0 < x := interior_subset hx
    unfold V
    rw [(primitive_deriv m p 0 hk hx').deriv]
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (s_pos hk hx') _)
  let F := fun x => V (max 1 x)
  have hx (x : ℝ) : 0 < max 1 x := zero_lt_one.trans_le (le_max_left _ _)
  have hanti : Antitone F :=
    fun x y hxy => hv.antitoneOn (hx x) (hx y) (max_le_max le_rfl hxy)
  have hb : BddBelow (range F) := by
    refine ⟨V 1 - B 1,?_⟩
    rintro _ ⟨x,rfl⟩
    have hi : B (max 1 x) - V (max 1 x) ≤ B 1 - V 1 :=
      hdec.antitoneOn zero_lt_one (hx x) (le_max_left _ _)
    have hpos : 0 < B (max 1 x) := div_pos (Real.rpow_pos_of_pos (s_pos hk (hx x)) a)
      (mul_pos (neg_pos.mpr ha) hk)
    change V 1 - B 1 ≤ V (max 1 x)
    linarith
  let L := ⨅ x, F x
  have ht : Tendsto V atTop (𝓝 L) := by
    apply (tendsto_atTop_ciInf hanti hb).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx'
    simp [F,max_eq_right hx']
  refine ⟨-L,?_⟩
  intro r hr
  have hi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      IntervalIntegrable (fun t => S K t ^ a) volume x y := by
    have hc : ContinuousOn (S K) (uIcc x y) :=
      fun z _ => (s_deriv hk z).continuousAt.continuousWithinAt
    exact (hc.rpow_const (p := a)
      (fun _ hz => Or.inl (s_pos hk ((lt_min hx hy).trans_le hz.1)).ne')).intervalIntegrable
  have hlim := (tendsto_const_nhds (x := V r)).sub ht
  rw [show V r - L = primitive m p K (-L) r by unfold V primitive; ring] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have he := intervalIntegral.integral_add_adjacent_intervals (hi hr hR) (hi hR zero_lt_one)
  change (0 + ∫ t in r..1, S K t ^ a) - (0 + ∫ t in R..1, S K t ^ a) =
    ∫ t in r..R, S K t ^ a
  rw [zero_add,zero_add,← he,add_sub_cancel_right]

end PLaplace.Green

namespace PLaplace.Normal.LocalData
open Green Flux Phase

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {p K : ℝ} {U Y f : ℝ → ℝ} {u : E → ℝ}
variable (d : LocalData ι E)

/-- The sign of the density is equivalent to the sharp pointwise bound. -/
theorem green_sign_iff (h : Radial m p (S K) f U Y) (hk : 0 < K)
    {x : E} (hu : ContDiffAt ℝ 1 u x) (hs : u x ∈ Ioo 0 (U 0)) (hw : 0 ≤ d.Q u x) :
    0 ≤ Green.source m p K U Y f (u x) (d.Q (radius U ∘ u) x) ↔
      d.Q u x ≤ Y (radius U (u x)) ^ 2 := by
  refine ⟨?_,d.green_source_sign h hk hu hs hw⟩
  intro hsign
  have hr := (radius_spec h hk hs).1
  have hy := Hyperbolic.speed_pos h hk hr
  have hp := half_pos (zero_lt_one.trans h.hp)
  have hq : 0 ≤ d.Q (radius U ∘ u) x := by
    rw [d.q_chain_at hu (radius_derivative h hk hs)]
    exact mul_nonneg (sq_nonneg _) hw
  have hle : (d.Q (radius U ∘ u) x) ^ (p/2) ≤ 1 := by
    by_contra! hlt
    exact (not_lt_of_ge hsign) (mul_neg_of_pos_of_neg
      (div_pos (h.fpos _ hs.1) (mul_pos (pow_pos (s_pos hk hr) m)
        (Real.rpow_pos_of_pos hy (p-1)))) (sub_neg.mpr hlt))
  have hq1 := (Real.rpow_le_rpow_iff hq zero_le_one hp).mp
    (hle.trans_eq (Real.one_rpow _).symm)
  rw [d.q_chain_at hu (radius_derivative h hk hs),inv_neg,neg_sq,inv_pow,inv_mul_eq_div] at hq1
  exact (div_le_one (sq_pos_of_pos hy)).mp hq1

/-- The normalized Green transform, its weak equation, and the precise
sign criterion in a chart on the region 0 < u < U(0). -/
theorem green_chart [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {O : Set E}
    (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hg : ∀ i j, ContinuousOn (d.g i j) O)
    (hu : ∀ x ∈ O, ContDiffAt ℝ 1 u x) (hs : ∀ x ∈ O, u x ∈ Ioo 0 (U 0))
    (hw : ∀ x ∈ O, 0 ≤ d.Q u x) (he : d.WeakC1 μ p u (f ∘ u) O) :
    ∃ A : ℝ, (∀ r > 0, Tendsto
      (fun R => ∫ t in r..R, (S K t) ^ (-(m:ℝ) / (p-1))) atTop
      (𝓝 (primitive m p K A r))) ∧
      d.WeakC1 μ p (primitive m p K A ∘ radius U ∘ u)
        (fun x => Green.source m p K U Y f (u x) (d.Q (radius U ∘ u) x)) O ∧
      (∀ x ∈ O, 0 ≤ Green.source m p K U Y f (u x) (d.Q (radius U ∘ u) x) ↔
        d.Q u x ≤ Y (radius U (u x)) ^ 2) := by
  obtain ⟨A,hA⟩ := primitive_normalization h.hm h.hp hk
  exact ⟨A,hA,d.green_weak h hk A hg hu hs hw he,
    fun x hx => d.green_sign_iff h hk (hu x hx) (hs x hx) (hw x hx)⟩

end PLaplace.Normal.LocalData
end
