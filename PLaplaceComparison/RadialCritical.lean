module

public import PLaplaceComparison.RadialBounds
public import PLaplaceComparison.FirstZero
public import PLaplaceComparison.Subcritical
public import PLaplaceComparison.Critical

@[expose] public section


/-!
# Rigidity of a positive entire Euclidean radial profile

The proof of Lemma 4.11 uses the two identities in `Pohozaev` in logarithmic
time. The integral defining J in the final theorem has lower endpoint zero.
The source has no regularity requirement on the negative half-line.
-/

namespace PLaplace.Pohozaev
open Set
noncomputable section
variable {m : ℕ} {p a q : ℝ} {f U Y J : ℝ → ℝ}

theorem P_nonneg (h : Radial m p id f U Y) (ha : 0 < a)
    (hap : a*p = (m:ℝ)+1-p) (haq : a*q = (m:ℝ)+1)
    (hc : Continuous J) (hJ : ∀ s > 0, HasDerivAt J (f s) s)
    (hs : ∀ s ∈ Ioc 0 (U 0), s*f s ≤ q*J s) (r : ℝ) (hr : 0 < r) :
    0 ≤ P m p a J U Y r := by
  have hp := zero_lt_one.trans h.hp
  have hd (t : ℝ) (ht : 0 < t) := energy_deriv h ht (h.speed_pos_of_euclidean ht)
    (hJ _ (h.pos t ht.le)) hap
  have hmon : MonotoneOn (P m p a J U Y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact ((continuousOn_id.pow (m+1)).mul
        ((continuousOn_const.mul (h.cy.rpow_const (fun _ _ => Or.inr hp.le))).add
          (hc.comp_continuousOn h.cu))).sub
            (continuousOn_const.mul (h.euclidean_flux_cont.mul h.cu))
    · rw [interior_Ici]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro x hx
    have hx' : 0 < x := hx
    rw [(hd x hx).deriv, ← haq, mul_assoc, ← mul_sub]
    exact mul_nonneg (pow_nonneg hx'.le _) (mul_nonneg ha.le
      (sub_nonneg.mpr (hs _ ⟨h.pos x hx'.le, h.euclidean_le hx'⟩)))
  have hzero : P m p a J U Y 0 = 0 := by simp [P, flux, zero_pow h.hm.ne']
  exact hzero ▸ hmon (le_rfl) hr.le hr.le

theorem critical_of_primitive (h : Radial m p id f U Y)
    (ha : 0 < a) (hap : a*p = (m:ℝ)+1-p) (haq : a*q = (m:ℝ)+1)
    (hpq : p < q) (hcrit : ((m:ℝ)+1-p)*q = ((m:ℝ)+1)*p)
    (hf : Continuous f) (hzero : J 0 = 0) (hc : Continuous J)
    (hJ : ∀ s > 0, HasDerivAt J (f s) s)
    (hs : ∀ s ∈ Ioc 0 (U 0), s*f s ≤ q*J s) :
    ∃ c > 0, ∀ s ∈ Ioc 0 (U 0), f s = c * s ^ (q-1) := by
  have hp := zero_lt_one.trans h.hp
  have hb := h.pos 0 le_rfl
  have hpr := primitive_pos h hzero hc hJ
  obtain ⟨C,hC,hbnd⟩ := h.euclidean_bounds
  have hA (r : ℝ) (hr : 0 < r) := source_bound h hr (hbnd r hr).2
    (hpr _ (h.pos r hr.le)).2
  obtain ⟨D,hD,he⟩ := uniform_E h hpq hcrit (hpr _ hb).1
    (primitive_ratio (U 0) f J q hJ hs) hC hA
  let V (t : ℝ) := U (Real.exp t)
  let w (t : ℝ) := Real.exp t ^ (m+1)
  let B (t : ℝ) := E m p U (Real.exp t)
  let R (t : ℝ) := P m p a J U Y (Real.exp t)
  let T (t : ℝ) := Z m p U Y (Real.exp t)
  let R' (t : ℝ) := a*w t*(q*J (V t) - V t*f (V t))
  let T' (t : ℝ) := (p*R t + w t*(V t*f (V t)) - p*(w t*J (V t)))/B t
  have be (t : ℝ) : 0 < B t := E_pos h (Real.exp_pos t)
  have hv (t : ℝ) : 0 < V t := h.pos _ (Real.exp_pos t).le
  have hdr (t : ℝ) : HasDerivAt R (R' t) t := by
    have ht := Real.exp_pos t
    have hd := energy_deriv h ht (h.speed_pos_of_euclidean ht) (hJ _ (hv t)) hap
    refine (hd.comp t (Real.hasDerivAt_exp t)).congr_deriv (Eq.symm ?_)
    dsimp [R',w,V]
    rw [← haq, pow_succ]
    ring
  have hdt (t : ℝ) : HasDerivAt T (T' t) t := by
    have ht := Real.exp_pos t
    have hd := quotient_deriv h ht (h.speed_pos_of_euclidean ht) J hap
    refine (hd.comp t (Real.hasDerivAt_exp t)).congr_deriv (Eq.symm ?_)
    dsimp [T',R,V,w,B]
    rw [← div_div, div_mul_cancel₀ _ ht.ne']
  refine Critical.source_of_bounded_trajectory (P := R) (Z := T) (E := B)
    (P' := R') (Z' := T') (V := V) (weight := w) (C := C * 2 ^ m + C)
    (L := 2 ^ m) ha hp hpq.le hb (by positivity) hD
    (fun t => ⟨be t, he _ (Real.exp_pos t)⟩) (fun t => Z_bound h (Real.exp_pos t))
    (fun t => ⟨P_nonneg h ha hap haq hc hJ hs _ (Real.exp_pos t),
      upper_P h (Real.exp_pos t) ha hC (hbnd _ (Real.exp_pos t)).1 (hA _ (Real.exp_pos t))⟩)
    (fun t => pow_pos (Real.exp_pos t) _) hv ?_ (fun s hs' => (hpr s hs').1) hc hf hJ
    (fun t => hs _ ⟨hv t, h.euclidean_le (Real.exp_pos t)⟩) hdr hdt (fun _ => rfl) ?_
  · intro s ht
    obtain ⟨r,hr,heq⟩ := h.euclidean_range s ht
    exact ⟨Real.log r, by simp only [V,Real.exp_log hr,heq]⟩
  intro t
  exact mul_div_cancel₀ _ (be t).ne'

end
end PLaplace.Pohozaev

namespace PLaplace
open Set
variable {m : ℕ} {p : ℝ} {f U Y : ℝ → ℝ}

/-- Lemma 4.11, with n = m+1. The upper endpoint b equals U(0). -/
theorem Radial.lemma_4_11 (h : Radial m p id f U Y) (hf : ContinuousOn f (Ici 0))
    (hs : ∀ s ∈ Ioc 0 (U 0), s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x)) :
    ∃ c > 0, ∀ s ∈ Ioc 0 (U 0),
      f s = c * s ^ (((m:ℝ)+1)*p/((m:ℝ)+1-p)-1) := by
  have hp := zero_lt_one.trans h.hp
  have hnp := sub_pos.mpr h.euclidean_subdimension
  let a := ((m:ℝ)+1-p)/p
  let q := ((m:ℝ)+1)*p/((m:ℝ)+1-p)
  have ha : 0 < a := div_pos hnp hp
  have hap : a*p = (m:ℝ)+1-p := div_mul_cancel₀ _ hp.ne'
  have haq : a*q = (m:ℝ)+1 := by dsimp [a,q]; field_simp
  have hpq : p < q := (lt_div_iff₀ hnp).mpr (by nlinarith)
  have hcrit : ((m:ℝ)+1-p)*q = ((m:ℝ)+1)*p := mul_div_cancel₀ _ hnp.ne'
  let g (s : ℝ) := f (max s 0)
  have hg : Continuous g := hf.comp_continuous
    (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  have he (s : ℝ) (hs' : 0 ≤ s) : g s = f s := by simp [g,max_eq_left hs']
  have h' : Radial m p id g U Y := by
    refine ⟨h.hm,h.hp,h.pos,h.nonneg,h.pole,h.cu,h.cy,h.du,?_,?_,?_,hg.continuousOn⟩
    · intro r hr
      rw [he _ (h.pos _ hr.le).le]
      exact h.flux r hr
    · intro s hs'
      rw [he s hs'.le]
      exact h.fpos _ hs'
    intro x hx y hy hxy
    rw [he _ (le_of_lt hx), he _ (le_of_lt hy)]
    exact h.fmono hx hy hxy
  let J (s : ℝ) := ∫ x in (0:ℝ)..s, g x
  have hJ (s : ℝ) : HasDerivAt J (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous J := continuous_iff_continuousAt.mpr (fun x => (hJ x).continuousAt)
  have hi : ∀ s ∈ Ioc 0 (U 0), s*g s ≤ q*J s := by
    intro s hmem
    have eq : J s = ∫ x in (0:ℝ)..s, f x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hmem.1.le]
      exact fun x hx => he x hx.1
    rw [eq,he _ hmem.1.le]
    exact hs s hmem
  obtain ⟨c,hc',hc''⟩ := Pohozaev.critical_of_primitive h' ha hap haq hpq hcrit hg
    (by simp [J]) hc (fun s _ => hJ s) hi
  exact ⟨c,hc',fun s ht => (he s ht.1.le).symm.trans (hc'' s ht)⟩

/-- Lemma 3.4 for a given solution of the radial initial value problem.
The dimension range p ≥ n has no growth requirement. -/
theorem InitialBranch.lemma_3_4 (h : InitialBranch m p id f U Y)
    (hf : ContinuousOn f (Ici 0))
    (hs : p < (m:ℝ)+1 → ∀ s > 0, s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x))
    (hratio : p < (m:ℝ)+1 → ∃ β A : ℝ,
      0 < β ∧ β < ((m:ℝ)+1)*p/((m:ℝ)+1-p) - p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, 0 < s → s ≤ t → Scale.H f p t / Scale.H f p s ≤ A*(t/s)^β) :
    ∃ R > 0, U R = 0 ∧ (∀ r ∈ Ico 0 R, 0 < U r) ∧
      0 < Y R ∧ HasDerivWithinAt U (-Y R) (Iic R) R := by
  apply (h.alternative continuousOn_id (fun _ hr => hr)).resolve_left
  intro hrad
  have hn := hrad.euclidean_subdimension
  exact Scale.critical_interval_excludes_growth (p := p) h.initial
    (hrad.lemma_4_11 hf (fun s ht => hs hn s ht.1)) (hratio hn)

end PLaplace
