module

public import PLaplaceApplications

@[expose] public section

/-!
# Sign of the initial-value variation at a finite first zero

All derivatives are in the radial variable, which increases towards the
first zero of V. In Green coordinates x one has Z = x Vₓ, B = A/(-ẋ),
q = (-ẋ) W f(V), and c = (-ẋ) W f'(V). The variables P, D, L are
the fluxes B φ̇, B V̇, B Ż. This formulation accommodates a singular B
at the pole. No derivative of φ at either endpoint is required.
-/

namespace PLaplace.Phase.Wronskian
open Set

variable {R p : ℝ} {φ V Z B q c h e P D L : ℝ → ℝ}

/-- The first-order equations for a radial profile and its variation.
Only the fluxes need to have prescribed limits at the pole. -/
structure Data (R p : ℝ) (φ V Z B q c h e P D L : ℝ → ℝ) : Prop where
  radius : 0 < R
  cφ : ContinuousOn φ (Icc 0 R)
  cV : ContinuousOn V (Icc 0 R)
  cZ : ContinuousOn Z (Icc 0 R)
  cP : ContinuousOn P (Icc 0 R)
  cD : ContinuousOn D (Icc 0 R)
  cL : ContinuousOn L (Ico 0 R)
  initial : φ 0 = 1
  poleP : P 0 = 0
  poleD : D 0 = 0
  poleL : L 0 = 0
  positive : ∀ t ∈ Ioo 0 R, 0 < V t
  zeroV : V R = 0
  endZ : 0 < Z R
  xi : MonotoneOn (fun t => Z t / V t) (Ioo 0 R)
  bpos : ∀ t ∈ Ioo 0 R, 0 < B t
  qpos : ∀ t ∈ Ioo 0 R, 0 < q t
  hpos : ∀ t ∈ Ioo 0 R, p < h t
  epos : ∀ t ∈ Ioo 0 R, 0 < e t
  hanti : StrictAntiOn h (Ioo 0 R)
  emono : MonotoneOn e (Ioo 0 R)
  dφ : ∀ t ∈ Ioo 0 R, HasDerivAt φ (P t / B t) t
  dV : ∀ t ∈ Ioo 0 R, HasDerivAt V (D t / B t) t
  dZ : ∀ t ∈ Ioo 0 R, HasDerivAt Z (L t / B t) t
  dP : ∀ t ∈ Ioo 0 R, HasDerivAt P (-(c t * φ t)) t
  dD : ∀ t ∈ Ioo 0 R, HasDerivAt D (e t * q t - c t * V t) t
  dL : ∀ t ∈ Ioo 0 R, HasDerivAt L ((h t - p) * q t - c t * Z t) t

private theorem first_nonpositive {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (ha : 0 < u a)
    (hex : ∃ t ∈ Icc a b, u t ≤ 0) :
    ∃ s ∈ Ioc a b, u s = 0 ∧ ∀ t ∈ Ico a s, 0 < u t := by
  let T := u ⁻¹' ({0} : Set ℝ) ∩ Icc a b
  have hc : IsClosed T := by
    obtain ⟨C,hC,he⟩ := continuousOn_iff_isClosed.mp hu {0} isClosed_singleton
    unfold T
    rw [he]
    exact hC.inter isClosed_Icc
  have hz (t : ℝ) (ht : t ∈ Icc a b) (hle : u t ≤ 0) : ∃ y ∈ T, y ≤ t := by
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' ht.1
      (hu.mono (fun _ hx => ⟨hx.1,hx.2.trans ht.2⟩))
      (show (0:ℝ) ∈ Icc (u t) (u a) from ⟨hle,ha.le⟩)
    exact ⟨y,⟨he,hy.1,hy.2.trans ht.2⟩,hy.2⟩
  obtain ⟨t,ht,hle⟩ := hex
  obtain ⟨y,hy,_⟩ := hz t ht hle
  have hm := hc.isLeast_csInf ⟨y,hy⟩ ⟨a,fun _ hx => hx.2.1⟩
  have he : u (sInf T) = 0 := hm.1.1
  have hlt : a < sInf T := lt_of_le_of_ne hm.1.2.1 (by
    intro eq
    rw [← eq] at he
    exact ha.ne' he)
  refine ⟨sInf T,⟨hlt,hm.1.2.2⟩,he,?_⟩
  intro x hx
  by_contra! hle'
  obtain ⟨z,hz',hzx⟩ := hz x ⟨hx.1,hx.2.le.trans hm.1.2.2⟩ hle'
  exact (not_le.mpr hx.2) ((hm.2 hz').trans hzx)

/-- Negativity of the Wronskian U propagates to the right of a zero of φ.
The quotient φ/ψ then strictly decreases up to the closed endpoint. -/
private theorem propagate {s : ℝ} {ψ J U : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc s R)) (hψ : ContinuousOn ψ (Icc s R))
    (hU : ContinuousOn U (Ico s R))
    (hb : ∀ t ∈ Ioo s R, 0 < B t)
    (hdφ : ∀ t ∈ Ioo s R, HasDerivAt φ (P t / B t) t)
    (hdψ : ∀ t ∈ Ioo s R, HasDerivAt ψ (J t / B t) t)
    (he : ∀ t ∈ Ioo s R, U t = P t * ψ t - φ t * J t)
    (hd : ∀ t ∈ Ioo s R, φ t < 0 → deriv U t < 0)
    (hz : φ s = 0) (hn : U s < 0) (hp : ∀ t ∈ Icc s R, 0 < ψ t) :
    ∀ t ∈ Ioc s R, φ t < 0 := by
  have step (y : ℝ) (hy : y ≤ R) (hu : ∀ t ∈ Ioo s y, U t < 0) :
      ∀ t ∈ Ioc s y, φ t < 0 := by
    have sub : Icc s y ⊆ Icc s R := fun _ ht => ⟨ht.1,ht.2.trans hy⟩
    have hanti : StrictAntiOn (fun t => φ t / ψ t) (Icc s y) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact (hφ.div hψ (fun _ ht => (hp _ ht).ne')).mono sub
      rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Ioo s R := ⟨ht.1,ht.2.trans_le hy⟩
      have hpt := hp _ (Ioo_subset_Icc_self ht')
      rw [((hdφ t ht').fun_div (hdψ t ht') hpt.ne').deriv]
      apply div_neg_of_neg_of_pos _ (pow_pos hpt _)
      rw [div_mul_eq_mul_div,← mul_div_assoc,← sub_div,← he _ ht']
      exact div_neg_of_neg_of_pos (hu _ ht) (hb _ ht')
    intro t ht
    have lt := hanti (left_mem_Icc.mpr (ht.1.le.trans ht.2))
      (Ioc_subset_Icc_self ht) ht.1
    change φ t / ψ t < φ s / ψ s at lt
    rw [hz,zero_div,div_lt_iff₀ (hp _ (sub (Ioc_subset_Icc_self ht))),zero_mul] at lt
    exact lt
  apply step R le_rfl
  intro t ht
  by_contra! hle
  have hc : ContinuousOn U (Icc s t) := hU.mono (fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩)
  obtain ⟨y,hy,he',hpos⟩ := first_nonpositive hc.neg (neg_pos.mpr hn)
    ⟨t,right_mem_Icc.mpr ht.1.le,neg_nonpos.mpr hle⟩
  have hi : ∀ z ∈ Ioo s y, U z < 0 :=
    fun z hz' => neg_pos.mp (hpos z (Ioo_subset_Ico_self hz'))
  have hlt := step y (hy.2.trans ht.2.le) hi
  have hanti : StrictAntiOn U (Icc s y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (fun _ hx => ⟨hx.1,hx.2.trans hy.2⟩))
    rw [interior_Icc]
    exact fun z hz' => hd z ⟨hz'.1,(hz'.2.trans_le hy.2).trans ht.2⟩
      (hlt z (Ioo_subset_Ioc_self hz'))
  have hs' := hanti (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le) hy.1
  exact (hs'.trans hn).ne (neg_eq_zero.mp he')

namespace Data

variable (j : Data R p φ V Z B q c h e P D L)
include j

/-- No terminal derivative sign is needed as an input. -/
theorem end_flux_nonpos : D R ≤ 0 := by
  by_contra! hpos
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp
    (j.cD R (right_mem_Icc.mpr j.radius.le)) (D R) hpos
  obtain ⟨r,hr,hrR⟩ := exists_between (max_lt j.radius (sub_lt_self R hδ))
  obtain ⟨hr0,hrδ⟩ := max_lt_iff.mp hr
  have hm : StrictMonoOn V (Icc r R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (j.cV.mono (fun _ ht => ⟨hr0.le.trans ht.1,ht.2⟩))
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Ioo 0 R := ⟨hr0.trans ht.1,ht.2⟩
    have hclose := hnear (Ioo_subset_Icc_self ht') (by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
      linarith only [hrδ,ht.1])
    rw [Real.dist_eq] at hclose
    rw [(j.dV t ht').deriv]
    exact div_pos (by linarith only [(abs_lt.mp hclose).1]) (j.bpos _ ht')
  have hl := hm (left_mem_Icc.mpr hrR.le) (right_mem_Icc.mpr hrR.le) hrR
  rw [j.zeroV] at hl
  exact (j.positive r ⟨hr0,hrR⟩).not_ge hl.le

theorem deriv_V (t : ℝ) (ht : t ∈ Ioo 0 R) :
    HasDerivAt (fun r => P r * V r - φ r * D r) (-(φ t * e t * q t)) t := by
  have hd := ((j.dP t ht).fun_mul (j.dV t ht)).fun_sub
    ((j.dφ t ht).fun_mul (j.dD t ht))
  exact hd.congr_deriv (by ring)

theorem deriv_Z (t : ℝ) (ht : t ∈ Ioo 0 R) :
    HasDerivAt (fun r => P r * Z r - φ r * L r) (-(φ t * (h t - p) * q t)) t := by
  have hd := ((j.dP t ht).fun_mul (j.dZ t ht)).fun_sub
    ((j.dφ t ht).fun_mul (j.dL t ht))
  exact hd.congr_deriv (by ring)

/-- The first Wronskian produces an interior zero and a strict crossing,
including when φ itself vanishes at R. -/
theorem first_zero :
    ∃ s ∈ Ioo 0 R, φ s = 0 ∧ P s < 0 ∧ ∀ t ∈ Ico 0 s, 0 < φ t := by
  let T (t : ℝ) := P t * V t - φ t * D t
  have h0 : T 0 = 0 := by simp [T,j.poleP,j.poleD]
  have hneg (r : ℝ) (hr : r ∈ Ioc 0 R) (hpos : ∀ t ∈ Ioo 0 r, 0 < φ t) :
      T r < 0 := by
    have hanti : StrictAntiOn T (Icc 0 r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (((j.cP.mul j.cV).sub (j.cφ.mul j.cD)).mono (fun _ hx => ⟨hx.1,hx.2.trans hr.2⟩))
      rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Ioo 0 R := ⟨ht.1,ht.2.trans_le hr.2⟩
      change deriv (fun r => P r * V r - φ r * D r) t < 0
      rw [(j.deriv_V t ht').deriv]
      exact neg_neg_of_pos (mul_pos (mul_pos (hpos _ ht) (j.epos _ ht')) (j.qpos _ ht'))
    exact (hanti (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1).trans_eq h0
  have hex : ∃ t ∈ Icc 0 R, φ t ≤ 0 := by
    by_contra! hpos
    have hn := hneg R ⟨j.radius,le_rfl⟩ (fun _ ht => hpos _ (Ioo_subset_Icc_self ht))
    have he : T R = -(φ R * D R) := by simp [T,j.zeroV]
    rw [he] at hn
    exact hn.not_ge (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (hpos R (right_mem_Icc.mpr j.radius.le)).le j.end_flux_nonpos))
  obtain ⟨s,hs,hz,hu⟩ := first_nonpositive j.cφ (by rw [j.initial]; exact zero_lt_one) hex
  have hn := hneg s hs (fun _ ht => hu _ (Ioo_subset_Ico_self ht))
  have hns : P s * V s < 0 := by simpa only [T,hz,zero_mul,sub_zero] using hn
  have hsR : s < R := lt_of_le_of_ne hs.2 (by
    intro he
    rw [he,j.zeroV,mul_zero] at hns
    exact lt_irrefl _ hns)
  have hps : P s < 0 := by
    by_contra! hle
    exact hns.not_ge (mul_nonneg hle (j.positive s ⟨hs.1,hsR⟩).le)
  exact ⟨s,⟨hs.1,hsR⟩,hz,hps,hu⟩

/-- There is exactly one interior zero. The variation crosses it with
negative derivative and is strictly negative all the way to R. -/
theorem one_crossing :
    ∃ s ∈ Ioo 0 R, φ s = 0 ∧ deriv φ s < 0 ∧
      (∀ t ∈ Ico 0 s, 0 < φ t) ∧ (∀ t ∈ Ioc s R, φ t < 0) := by
  obtain ⟨s,hs,hz,hP,hpos⟩ := j.first_zero
  refine ⟨s,hs,hz,?_,hpos,?_⟩
  · rw [(j.dφ _ hs).deriv]
    exact div_neg_of_neg_of_pos hP (j.bpos _ hs)
  let a := (h s - p) / e s
  have ha : 0 < a := div_pos (sub_pos.mpr (j.hpos _ hs)) (j.epos _ hs)
  let g (t : ℝ) := h t - p - a * e t
  have hg : g s = 0 := by
    unfold g a
    rw [div_mul_cancel₀ _ (j.epos s hs).ne',sub_self]
  have hg' : StrictAntiOn g (Ioo 0 R) := by
    intro x hx y hy hxy
    unfold g
    linarith only [j.hanti hx hy hxy,mul_le_mul_of_nonneg_left (j.emono hx hy hxy.le) ha.le]
  let ψ (t : ℝ) := Z t - a * V t
  let J (t : ℝ) := L t - a * D t
  let T (t : ℝ) := P t * Z t - φ t * L t - a * (P t * V t - φ t * D t)
  have hEq (t : ℝ) : T t = P t * ψ t - φ t * J t := by
    unfold T ψ J
    ring
  have hc : ContinuousOn T (Ico 0 R) := by
    have hZ : ContinuousOn (fun t => P t * Z t - φ t * L t) (Ico 0 R) :=
      ((j.cP.mul j.cZ).mono Ico_subset_Icc_self).sub
        ((j.cφ.mono Ico_subset_Icc_self).mul j.cL)
    exact hZ.sub (continuousOn_const.mul
      (((j.cP.mul j.cV).sub (j.cφ.mul j.cD)).mono Ico_subset_Icc_self))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt T (-(φ t * g t * q t)) t := by
    have hder := (j.deriv_Z t ht).fun_sub ((j.deriv_V t ht).const_mul a)
    exact hder.congr_deriv (by unfold g; ring)
  have hT : T s < 0 := by
    have hanti : StrictAntiOn T (Icc 0 s) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hc.mono (fun _ ht => ⟨ht.1,ht.2.trans_lt hs.2⟩))
      rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Ioo 0 R := ⟨ht.1,ht.2.trans hs.2⟩
      have hx : 0 < g t := hg.symm.trans_lt (hg' ht' hs ht.2)
      rw [(hd t ht').deriv]
      exact neg_neg_of_pos (mul_pos (mul_pos (hpos _ (Ioo_subset_Ico_self ht)) hx) (j.qpos _ ht'))
    have h0 : T 0 = 0 := by simp [T,j.poleP,j.poleD,j.poleL]
    exact (hanti (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1).trans_eq h0
  have hψs : 0 < ψ s := by
    by_contra! hle
    have hn := hT
    rw [hEq,hz,zero_mul,sub_zero] at hn
    exact hn.not_ge (mul_nonneg_of_nonpos_of_nonpos hP.le hle)
  have hψ : ∀ t ∈ Icc s R, 0 < ψ t := by
    intro t ht
    rcases ht.2.eq_or_lt with he | htR
    · simpa [ψ,he,j.zeroV] using j.endZ
    have ht' : t ∈ Ioo 0 R := ⟨hs.1.trans_le ht.1,htR⟩
    have hx : a < Z s / V s := (lt_div_iff₀ (j.positive _ hs)).mpr (sub_pos.mp hψs)
    exact sub_pos.mpr ((lt_div_iff₀ (j.positive _ ht')).mp
      (hx.trans_le (j.xi hs ht' ht.1)))
  have hi : Ioo s R ⊆ Ioo 0 R := fun _ ht => ⟨hs.1.trans ht.1,ht.2⟩
  have hj : Icc s R ⊆ Icc 0 R := fun _ ht => ⟨hs.1.le.trans ht.1,ht.2⟩
  have hdψ (t : ℝ) (ht : t ∈ Ioo s R) : HasDerivAt ψ (J t / B t) t := by
    have hder := (j.dZ t (hi ht)).fun_sub ((j.dV t (hi ht)).const_mul a)
    exact hder.congr_deriv (by unfold J; ring)
  refine propagate (j.cφ.mono hj) ((j.cZ.sub (continuousOn_const.mul j.cV)).mono hj)
    (hc.mono (fun _ ht => ⟨hs.1.le.trans ht.1,ht.2⟩))
    (fun _ ht => j.bpos _ (hi ht)) (fun _ ht => j.dφ _ (hi ht)) hdψ
    (fun t _ => hEq t) ?_ hz hT hψ
  intro t ht hn
  have hx : g t < 0 := (hg' hs (hi ht) ht.1).trans_eq hg
  rw [(hd t (hi ht)).deriv]
  exact neg_neg_of_pos (mul_pos (mul_pos_of_neg_of_neg hn hx) (j.qpos _ (hi ht)))

theorem endpoint_neg : φ R < 0 := by
  obtain ⟨_,hs,_,_,_,hn⟩ := j.one_crossing
  exact hn R ⟨hs.2,le_rfl⟩

end Data
end PLaplace.Phase.Wronskian
