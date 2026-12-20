module

public import WronskianBridge
public import LocalRadius
public import GreenShape

@[expose] public section

/-!
# The first-zero variation in a hyperbolic model

The scaled Green coordinate has a continuous extension by zero at the
pole, even when the Green integral itself diverges. We use the original
radial flux and the actual integral primitive of the source.
-/

noncomputable section
namespace PLaplace.Phase.Wronskian
open Set Filter Topology PLaplace.Flux

variable {m : ℕ} {K p β r R : ℝ} {f V Y φ P : ℝ → ℝ}

def greenScale (K β r : ℝ) : ℝ := Green.tail K β r * S K r ^ β

theorem greenScale_zero (K : ℝ) (hβ : 0 < β) : greenScale K β 0 = 0 := by
  simp [greenScale,S,Real.zero_rpow hβ.ne']

theorem greenScale_pos (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) :
    0 < greenScale K β r :=
  mul_pos (Green.tail_pos hK hβ hr) (Real.rpow_pos_of_pos (s_pos hK hr) _)

theorem greenScale_deriv (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) :
    HasDerivAt (greenScale K β) (-1 + β * (C K r / S K r) * greenScale K β r) r := by
  have hs := s_pos hK hr
  have hd := (Green.tail_deriv hK hβ hr).fun_mul
    ((s_deriv hK r).rpow_const (p := β) (Or.inl hs.ne'))
  refine hd.congr_deriv ?_
  unfold greenScale
  rw [Real.rpow_neg hs.le,Real.rpow_sub_one hs.ne' β]
  have hpow := Real.rpow_pos_of_pos hs β
  field_simp

theorem greenScale_cont (hK : 0 < K) (hβ : 0 < β) :
    ContinuousOn (greenScale K β) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with ht | ht
  · subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    rw [ContinuousWithinAt,greenScale_zero K hβ]
    exact Green.tail_mul_zero hK hβ
  exact (greenScale_deriv hK hβ ht).continuousAt.continuousWithinAt

theorem greenScale_area_deriv (hm : 0 < m) (hp : 1 < p) (hK : 0 < K) (hr : 0 < r) :
    HasDerivAt (fun t => greenScale K ((m:ℝ)/(p-1)) t * S K t ^ m)
      ((Green.shape p K ((m:ℝ)/(p-1)) r - 1) * S K r ^ m) r := by
  have hp' := sub_pos.mpr hp
  have hβ := div_pos (Nat.cast_pos.mpr hm) hp'
  have hs := s_pos hK hr
  have hd := (greenScale_deriv hK hβ hr).fun_mul (Hyperbolic.area_deriv hK hm hr)
  refine hd.congr_deriv ?_
  unfold Green.shape greenScale
  rw [Real.rpow_sub_one hs.ne' ((m:ℝ)/(p-1))]
  field_simp
  ring

theorem greenScale_speed_deriv (j : InitialBranch m p (S K) f V Y)
    (hK : 0 < K) (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < V t) :
    HasDerivAt (fun t => greenScale K ((m:ℝ)/(p-1)) t * Y t)
      (-Y r + greenScale K ((m:ℝ)/(p-1)) r * S K r ^ m * f (V r) * Y r /
        ((p-1) * (S K r ^ m * Y r ^ (p-1)))) r := by
  have hp := sub_pos.mpr j.hp
  have hβ := div_pos (Nat.cast_pos.mpr j.hm) hp
  have hs := s_pos hK hr
  have hy := Slide.speed_pos j hK hr (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hpow := Real.rpow_pos_of_pos hy (p-1)
  have hd := (greenScale_deriv hK hβ hr).fun_mul (Slide.speed_deriv j hK hr hu)
  refine hd.congr_deriv ?_
  field_simp
  ring

/-- The actual source, its integral, the Green-coordinate weight and
the local radial equation give the profile data up to a finite zero. -/
theorem model_profile (j : InitialBranch m p (S K) f V Y)
    (hK : 0 < K) (hR : 0 < R) (hz : V R = 0) (hu : ∀ t ∈ Ico 0 R, 0 < V t)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (he : ∀ s > 0, 0 < elasticity f p s) (hem : AntitoneOn (elasticity f p) (Ioi 0)) :
    Profile R p V Y (fun t => S K t ^ m * Y t ^ (p-1)) (greenScale K ((m:ℝ)/(p-1)))
      (fun t => S K t ^ m) f (fun s => ∫ t in (0:ℝ)..s, f t)
      (Green.shape p K ((m:ℝ)/(p-1))) := by
  have hp := sub_pos.mpr j.hp
  have hp' := zero_lt_one.trans j.hp
  have hβ := div_pos (Nat.cast_pos.mpr j.hm) hp
  have hS : Continuous (S K) := continuous_iff_continuousAt.mpr
    fun t => (s_deriv hK t).continuousAt
  have hy (r : ℝ) (hr : r ∈ Ioc 0 R) : 0 < Y r :=
    Slide.speed_pos j hK hr.1 (fun _ ht => hu _ ⟨ht.1,ht.2.trans_le hr.2⟩)
  have hx (r : ℝ) (hr : r ∈ Ioo 0 R) (t : ℝ) (ht : t ∈ Icc 0 r) : 0 < V t :=
    hu t ⟨ht.1,ht.2.trans_lt hr.2⟩
  obtain ⟨_,_,hJ,ha⟩ := elasticity_source hf j.fpos j.fmono he hem
  obtain ⟨hc,hd,hpos⟩ := source_integral hf j.fpos j.fmono
  exact {
    hp := j.hp
    radius := hR
    cV := j.cu.mono Icc_subset_Ici_self
    cY := j.cy.mono Icc_subset_Ici_self
    cF := (hS.pow m).continuousOn.mul ((j.cy.mono Icc_subset_Ici_self).rpow_const
      (fun _ _ => Or.inr hp.le))
    cg := (greenScale_cont hK hβ).mono Icc_subset_Ici_self
    cμ := (hS.pow m).continuousOn
    cJ := hc
    fpos := j.fpos
    Jpos := hpos
    Vpos := hu
    Ypos := hy
    Fpos := fun t ht => mul_pos (pow_pos (s_pos hK ht.1) m)
      (Real.rpow_pos_of_pos (hy t ht) _)
    gpos := fun _ ht => greenScale_pos hK hβ ht.1
    μpos := fun _ ht => pow_pos (s_pos hK ht.1) m
    endV := hz
    poleF := by simp [j.pole,Real.zero_rpow hp.ne']
    poleG := greenScale_zero K hβ
    zeroJ := by simp
    force := hJ
    ratio := ha
    shape := (Green.shape_antitone hp' hK hβ).mono (fun _ ht => ht.1)
    dJ := hd
    dV := fun t ht => j.du t ht.1 (hx t ht)
    dF := fun t ht => j.flux t ht.1 (hx t ht)
    dA := fun _ ht => greenScale_area_deriv j.hm j.hp hK ht.1
    dZ := fun t ht => greenScale_speed_deriv j hK ht.1 (hx t ht)
  }

/-- For the model profile, only the scalar variation and its flux enter
as independent functions. No sign is imposed on either at the first zero. -/
theorem model_data (j : InitialBranch m p (S K) f V Y)
    (hK : 0 < K) (hR : 0 < R) (hz : V R = 0) (hu : ∀ t ∈ Ico 0 R, 0 < V t)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (he : ∀ s > 0, 0 < elasticity f p s) (hem : AntitoneOn (elasticity f p) (Ioi 0))
    (hcφ : ContinuousOn φ (Icc 0 R)) (hcP : ContinuousOn P (Icc 0 R))
    (hφ : φ 0 = 1) (hP : P 0 = 0)
    (hdφ : ∀ t ∈ Ioo 0 R, HasDerivAt φ
      (P t * Y t / ((p-1) * (S K t ^ m * Y t ^ (p-1)))) t)
    (hdP : ∀ t ∈ Ioo 0 R, HasDerivAt P (-(S K t ^ m * deriv f (V t) * φ t)) t) :
    Data R p φ V (fun t => greenScale K ((m:ℝ)/(p-1)) t * Y t)
      (fun t => (p-1) * (S K t ^ m * Y t ^ (p-1)) / Y t)
      (fun t => S K t ^ m * f (V t)) (fun t => S K t ^ m * deriv f (V t))
      (Green.shape p K ((m:ℝ)/(p-1))) (fun t => elasticity f p (V t)) P
      (fun t => -(p-1) * (S K t ^ m * Y t ^ (p-1)))
      (fun t => -(p-1) * (S K t ^ m * Y t ^ (p-1)) +
        greenScale K ((m:ℝ)/(p-1)) t * S K t ^ m * f (V t)) := by
  have hβ := div_pos (Nat.cast_pos.mpr j.hm) (sub_pos.mpr j.hp)
  exact (model_profile j hK hR hz hu hf he hem).variation
    (fun _ ht => Green.shape_gt (zero_lt_one.trans j.hp) hK hβ ht.1)
    hf he hem hcφ hcP hφ hP hdφ hdP

theorem model_endpoint_neg (j : InitialBranch m p (S K) f V Y)
    (hK : 0 < K) (hR : 0 < R) (hz : V R = 0) (hu : ∀ t ∈ Ico 0 R, 0 < V t)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (he : ∀ s > 0, 0 < elasticity f p s) (hem : AntitoneOn (elasticity f p) (Ioi 0))
    (hcφ : ContinuousOn φ (Icc 0 R)) (hcP : ContinuousOn P (Icc 0 R))
    (hφ : φ 0 = 1) (hP : P 0 = 0)
    (hdφ : ∀ t ∈ Ioo 0 R, HasDerivAt φ
      (P t * Y t / ((p-1) * (S K t ^ m * Y t ^ (p-1)))) t)
    (hdP : ∀ t ∈ Ioo 0 R, HasDerivAt P (-(S K t ^ m * deriv f (V t) * φ t)) t) :
    φ R < 0 :=
  (model_data j hK hR hz hu hf he hem hcφ hcP hφ hP hdφ hdP).endpoint_neg

end PLaplace.Phase.Wronskian
