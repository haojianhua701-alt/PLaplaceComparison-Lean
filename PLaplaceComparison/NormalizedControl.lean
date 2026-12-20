module

public import PLaplaceComparison.Normalize
public import PLaplaceComparison.Endpoint

@[expose] public section


/-! Bounds on rescaled sources. The logarithmic derivative bound is used
only above the threshold. The proof also applies after taking a limit. -/
namespace PLaplace.Existence
open Set Filter Topology

variable {f : ℝ → ℝ} {σ L b : ℝ}

theorem dilation_of_derivative (hz : 0 ≤ σ)
    (hf : ∀ t > 0, 0 < f t) (hd : ∀ t > σ, DifferentiableAt ℝ f t)
    (hl : ∀ t > σ, t * deriv f t ≤ L * f t) :
    ∀ x > σ, ∀ y ≥ x, f y / f x ≤ (y/x)^L := by
  have hder (t : ℝ) (ht : σ < t) :
      HasDerivAt (fun r => f r / r^L)
        ((deriv f t*t^L-f t*(L*t^(L-1)))/(t^L)^2) t :=
    (hd t ht).hasDerivAt.div (Real.hasDerivAt_rpow_const
      (Or.inl (hz.trans_lt ht).ne')) (Real.rpow_pos_of_pos (hz.trans_lt ht) L).ne'
  have hm : AntitoneOn (fun r => f r / r^L) (Ioi σ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi σ)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hx : σ < t := interior_subset ht
    have ht' := hz.trans_lt hx
    rw [(hder t hx).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    calc
      _ = t * deriv f t * t^(L-1) := by rw [Real.rpow_sub_one ht'.ne']; field_simp
      _ ≤ L * f t * t^(L-1) := mul_le_mul_of_nonneg_right (hl t hx) (Real.rpow_nonneg ht'.le _)
      _ = _ := by ring
  intro x hx y hy
  have hxp := hz.trans_lt hx
  have hyp := hxp.trans_le hy
  rw [Real.div_rpow hyp.le hxp.le]
  exact (div_le_div_iff₀ (hf x hxp) (Real.rpow_pos_of_pos hxp L)).mpr
    (by rw [mul_comm (y^L)]; exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hyp L)
      (Real.rpow_pos_of_pos hxp L)).mp (hm hx (hx.trans_le hy) hy))

theorem normalized_cont (hb : 0 < b) (hc : ContinuousOn f (Ici 0)) :
    ContinuousOn (normalized f b) (Ici 0) :=
  (hc.comp (continuousOn_const.mul continuousOn_id)
    (fun _ hx => mul_nonneg hb.le hx)).div_const _

theorem normalized_mono (hb : 0 < b) (hf : 0 < f b) (hm : MonotoneOn f (Ici 0)) :
    MonotoneOn (normalized f b) (Ici 0) :=
  fun _ hx _ hy hxy => div_le_div_of_nonneg_right
    (hm (mul_nonneg hb.le hx) (mul_nonneg hb.le hy) (mul_le_mul_of_nonneg_left hxy hb.le)) hf.le

theorem normalized_pos (hb : 0 < b) (hf : ∀ t > 0, 0 < f t) (x : ℝ) (hx : 0 < x) :
    0 < normalized f b x := div_pos (hf _ (mul_pos hb hx)) (hf b hb)

theorem normalized_lip (hb : 0 < b) (hf : ∀ t > 0, 0 < f t) (hl : SourceLip f) :
    SourceLip (normalized f b) := by
  intro a c ha hac
  obtain ⟨L,hL,he⟩ := hl (b*a) (b*c) (mul_pos hb ha) (mul_le_mul_of_nonneg_left hac hb.le)
  have hfb := hf b hb
  refine ⟨L*b/f b, by positivity,?_⟩
  intro x hx y hy
  have hmem (t : ℝ) (ht : t ∈ Icc a c) : b*t ∈ Icc (b*a) (b*c) :=
    ⟨mul_le_mul_of_nonneg_left ht.1 hb.le,mul_le_mul_of_nonneg_left ht.2 hb.le⟩
  have h := he _ (hmem x hx) _ (hmem y hy)
  rw [← mul_sub,abs_mul,abs_of_pos hb] at h
  unfold normalized
  rw [← sub_div,abs_div,abs_of_pos hfb,div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right h hfb.le

theorem normalized_dilation (hb : 0 < b) (hf : ∀ t > 0, 0 < f t)
    (h : ∀ x > σ, ∀ y ≥ x, f y / f x ≤ (y/x)^L)
    {x y : ℝ} (hx : σ < b*x) (_hx' : 0 < x) (hy : x ≤ y) :
    normalized f b y / normalized f b x ≤ (y/x)^L := by
  have hh := h (b*x) hx (b*y) (mul_le_mul_of_nonneg_left hy hb.le)
  rw [mul_div_mul_left _ _ hb.ne'] at hh
  unfold normalized
  rw [div_div_div_cancel_right₀ (hf b hb).ne']
  exact hh

theorem ratio_lip_aux {g : ℝ → ℝ} {x y A B : ℝ}
    (hL : 0 ≤ L) (ha : 0 < A) (hx : A ≤ x) (hy : x ≤ y)
    (hgy : 0 < g y) (hB : g y ≤ B) (hg : 0 < g x) (he : g y / g x ≤ (y/x)^L) :
    g y - g x ≤ B * (L / A) * (y-x) := by
  have hxp := ha.trans_le hx
  have hyp := hxp.trans_le hy
  let z := Real.log (y/x) * L
  rw [Real.rpow_def_of_pos (div_pos hyp hxp)] at he
  have hyx : g y * Real.exp (-z) ≤ g x := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ hg).mp he)
  have hlog : Real.log (y/x) ≤ (y-x)/A := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
    apply ht.trans
    rw [show y/x-1=(y-x)/x by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hy) ha hx
  calc
    _ ≤ g y * z := by
      linarith only [hyx, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) hgy.le]
    _ ≤ g y * ((y-x)/A * L) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hlog hL) hgy.le
    _ ≤ B * ((y-x)/A * L) := mul_le_mul_of_nonneg_right hB
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hy) ha.le) hL)
    _ = _ := by ring

end PLaplace.Existence
