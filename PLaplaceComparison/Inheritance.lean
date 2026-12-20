module

public import PLaplaceComparison.NormalizedControl
public import PLaplaceComparison.MovingSpeed

@[expose] public section


/-!
# Passing the growth and integral inequalities through a blow-up

The normalized sources need only converge at positive heights. No value at
the origin is used to pass to the limit in their primitives.
-/
namespace PLaplace.Existence
open Set Filter Topology MeasureTheory

variable {p σ q : ℝ} {f g : ℝ → ℝ}

theorem scale_ratio {b s t : ℝ} (hb : 0 < b) (hf : 0 < f b)
    (hs : 0 < s) (ht : 0 < t) :
    Scale.H (normalized f b) p t / Scale.H (normalized f b) p s =
      Scale.H f p (b*t) / Scale.H f p (b*s) := by
  have he (x : ℝ) (hx : 0 < x) :
      Scale.H (normalized f b) p x = Scale.H f p (b*x) / Scale.H f p b := by
    unfold Scale.H normalized
    rw [Real.mul_rpow hb.le hx.le]
    have ha := Real.rpow_pos_of_pos hb (p-1)
    have hc := Real.rpow_pos_of_pos hx (p-1)
    field_simp

  rw [he t ht,he s hs,div_div_div_cancel_right₀
    (show Scale.H f p b ≠ 0 from (div_pos hf (Real.rpow_pos_of_pos hb _)).ne')]

theorem scale_primitive {b s : ℝ} (hb : 0 < b) (hf : 0 < f b)
    (h : b*s*f (b*s) ≤ q*(∫ x in (0:ℝ)..b*s, f x)) :
    s*normalized f b s ≤ q*(∫ x in (0:ℝ)..s, normalized f b x) := by
  unfold normalized
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_left f hb.ne',
    mul_zero,smul_eq_mul,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hf.le
  apply le_of_mul_le_mul_left _ hb
  calc
    _ = b*s*f (b*s) := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

theorem positive_integral_limit {F : ℕ → ℝ → ℝ} (hc : ∀ n, ContinuousOn (F n) (Ici 0))
    (hm : ∀ n, MonotoneOn (F n) (Ici 0)) (hp : ∀ n, ∀ x > 0, 0 < F n x)
    (ht : ∀ s > 0, Tendsto (fun n => F n s) atTop (𝓝 (g s))) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => ∫ x in (0:ℝ)..s, F n x) atTop (𝓝 (∫ x in (0:ℝ)..s, g x)) := by
  obtain ⟨A,hA⟩ := (ht s hs).bddAbove_range
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A)
  · apply Eventually.of_forall
    intro n
    have hh : ContinuousOn (F n) (uIcc 0 s) := by
      rw [uIcc_of_le hs.le]; exact (hc n).mono Icc_subset_Ici_self
    exact (intervalIntegrable_iff.mp hh.intervalIntegrable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    filter_upwards with x hx
    rw [uIoc_of_le hs.le] at hx
    rw [Real.norm_eq_abs,abs_of_pos (hp n x hx.1)]
    exact (hm n hx.1.le hs.le hx.2).trans (hA ⟨n,rfl⟩)
  · exact intervalIntegrable_const
  filter_upwards with x hx
  rw [uIoc_of_le hs.le] at hx
  exact ht _ hx.1

def Subcritical (f : ℝ → ℝ) (p q σ : ℝ) : Prop :=
  (∀ s > σ, s * f s ≤ q * (∫ x in (0:ℝ)..s, f x)) ∧
    ∃ β A : ℝ, 0 < β ∧ β < q-p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, σ < s → s ≤ t → Scale.H f p t / Scale.H f p s ≤ A*(t/s)^β

theorem inherit_subcritical {b : ℕ → ℝ}
    (hc : ContinuousOn f (Ici 0)) (hf : ∀ x > 0, 0 < f x) (hm : MonotoneOn f (Ici 0))
    (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hg : ∀ x > 0, 0 < g x)
    (hl : ∀ s > 0, Tendsto (fun n => normalized f (b n) s) atTop (𝓝 (g s)))
    (h : Subcritical f p q σ) : Subcritical g p q 0 := by
  have cut (s : ℝ) (hs : 0 < s) : ∀ᶠ n in atTop, σ < b n*s :=
    (ht.eventually (eventually_gt_atTop (σ/s))).mono (fun _ hn => (div_lt_iff₀ hs).mp hn)
  obtain ⟨hpo,β,A,hβ,hβ',hA,hr⟩ := h
  constructor
  · intro s hs
    have hi := positive_integral_limit (F := fun n => normalized f (b n))
      (fun n => normalized_cont (hb n) hc)
      (fun n => normalized_mono (hb n) (hf _ (hb n)) hm)
      (fun n => normalized_pos (hb n) hf) hl hs
    exact le_of_tendsto_of_tendsto ((hl s hs).const_mul s) (hi.const_mul q)
      ((cut s hs).mono (fun n hn => scale_primitive (hb n) (hf _ (hb n)) (hpo _ hn)))
  refine ⟨β,A,hβ,hβ',hA,?_⟩
  intro s t hs hst
  have ht' := hs.trans_le hst
  have hH (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => Scale.H (normalized f (b n)) p x) atTop (𝓝 (Scale.H g p x)) :=
    (hl x hx).div_const _
  have hp : 0 < Scale.H g p s := div_pos (hg _ hs) (Real.rpow_pos_of_pos hs _)
  apply le_of_tendsto ((hH t ht').div (hH s hs) hp.ne')
  filter_upwards [cut s hs] with n hn
  simp only [Pi.div_apply]
  rw [scale_ratio (hb n) (hf _ (hb n)) hs ht']
  have hi := hr _ _ hn (mul_le_mul_of_nonneg_left hst (hb n).le)
  rwa [mul_div_mul_left _ _ (hb n).ne'] at hi

end PLaplace.Existence
