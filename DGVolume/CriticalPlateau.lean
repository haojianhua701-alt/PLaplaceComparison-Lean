module

public import PerturbWindow

/-! # Critical growth on the range of the solution

Extend by a constant above the supremum. In flat space the large-height
argument does not require divergence of f(s) / s^(p-1) at infinity.
-/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide

variable {m : ℕ} {p a q : ℝ} {f : ℝ → ℝ}

def plateau (f : ℝ → ℝ) (a s : ℝ) : ℝ := f (min s a)

theorem plateau_tail (hf : ContinuousOn f (Ici 0)) (hpos : ∀ s > 0, 0 < f s)
    (hmon : MonotoneOn f (Ici 0)) (hl : SourceLip f) (ha : 0 < a) :
    TailControl (plateau f a) a 0 := by
  refine ⟨ha.le,le_rfl,?_,?_,?_,?_,?_⟩
  · have hmin : Continuous (fun s : ℝ => min s a) := continuous_id.min continuous_const
    exact hf.comp hmin.continuousOn (fun _ hx => le_min hx ha.le)
  · exact fun s hs => hpos _ (lt_min hs ha)
  · exact fun _ hx _ hy hxy =>
      hmon (le_min hx ha.le) (le_min hy ha.le) (min_le_min hxy le_rfl)
  · intro u v hu huv
    obtain ⟨C,hC,hlip⟩ := hl (min u a) v (lt_min hu ha)
      ((min_le_left _ _).trans huv)
    refine ⟨C,hC,?_⟩
    intro x hx y hy
    have h₁ : min x a ∈ Icc (min u a) v :=
      ⟨min_le_min hx.1 le_rfl,(min_le_left _ _).trans hx.2⟩
    have h₂ : min y a ∈ Icc (min u a) v :=
      ⟨min_le_min hy.1 le_rfl,(min_le_left _ _).trans hy.2⟩
    apply (hlip _ h₁ _ h₂).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply (abs_min_sub_min_le_max x a y a).trans
    refine max_le le_rfl ?_
    rw [sub_self,abs_zero]
    exact abs_nonneg (x - y)
  intro x hx y hxy
  unfold plateau
  rw [min_eq_right (hx.le.trans hxy),min_eq_right hx.le,
    div_self (hpos a ha).ne',Real.rpow_zero]

theorem plateau_integral {s : ℝ} (h : 0 ≤ s) (hs : s ≤ a) :
    (∫ x in (0:ℝ)..s, plateau f a x) = ∫ x in (0:ℝ)..s, f x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le h] at hx
  exact congrArg f (min_eq_left (hx.2.trans hs))

/-- The Pohozaev deficit of the extension is affine above a. -/
theorem plateau_deficit (hc : ContinuousOn (plateau f a) (Ici 0))
    (ha : 0 < a) (q : ℝ) {s : ℝ} (hs : a ≤ s) :
    q * (∫ x in (0:ℝ)..s, plateau f a x) - s * plateau f a s =
    q * (∫ x in (0:ℝ)..a, f x) - a * f a + (q - 1) * ((s - a) * f a) := by
  have h₁ : IntervalIntegrable (plateau f a) MeasureTheory.volume (0:ℝ) a :=
    (hc.mono (by rw [uIcc_of_le ha.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have h₂ : IntervalIntegrable (plateau f a) MeasureTheory.volume a s :=
    (hc.mono (by rw [uIcc_of_le hs]; exact fun _ hx => ha.le.trans hx.1)).intervalIntegrable
  have ht : (∫ x in a..s, plateau f a x) = ∫ _ in a..s, f a := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs] at hx
    exact congrArg f (min_eq_right hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    plateau_integral ha.le le_rfl,ht,intervalIntegral.integral_const,smul_eq_mul,
    plateau,min_eq_right hs]
  ring

theorem plateau_pohozaev (hc : ContinuousOn (plateau f a) (Ici 0))
    (ha : 0 < a) (hq : 1 < q) (hpos : 0 < f a)
    (hs : ∀ s ∈ Ioc 0 a, s * f s ≤ q * (∫ x in (0:ℝ)..s, f x)) :
    (∀ s > 0, s * plateau f a s ≤ q * (∫ x in (0:ℝ)..s, plateau f a x)) ∧
      ∀ s > a, s * plateau f a s < q * (∫ x in (0:ℝ)..s, plateau f a x) := by
  have hstrict (s : ℝ) (ht : a < s) :
      s * plateau f a s < q * (∫ x in (0:ℝ)..s, plateau f a x) := by
    rw [← sub_pos,plateau_deficit hc ha q ht.le]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hs a ⟨ha,le_rfl⟩))
      (mul_pos (sub_pos.mpr hq) (mul_pos (sub_pos.mpr ht) hpos))
  refine ⟨?_,hstrict⟩
  intro s ht
  rcases le_or_gt s a with h|h
  · rw [plateau_integral ht.le h,plateau,min_eq_left h]
    exact hs s ⟨ht,h⟩
  exact (hstrict s h).le

theorem plateau_subcritical (ha : 0 < a) (hp : 1 < p) (hq : p < q)
    (hpos : 0 < f a)
    (hs : ∀ s > 0, s * plateau f a s ≤ q * (∫ x in (0:ℝ)..s, plateau f a x)) :
    Subcritical (plateau f a) p q a := by
  refine ⟨fun s h => hs s (ha.trans h),(q-p)/2,1,by linarith,by linarith,le_rfl,?_⟩
  intro s t hst ht
  have hsp := ha.trans hst
  have htp := hsp.trans_le ht
  have hpow : s ^ (p-1) ≤ t ^ (p-1) :=
    Real.rpow_le_rpow hsp.le ht (sub_nonneg.mpr hp.le)
  apply le_trans (b := (1:ℝ))
  · unfold Scale.H plateau
    rw [min_eq_right (hst.le.trans ht),min_eq_right hst.le]
    exact (div_le_one (by positivity)).mpr (div_le_div_of_nonneg_left hpos.le
      (by positivity) hpow)
  rw [one_mul]
  exact Real.one_le_rpow ((one_le_div hsp).mpr ht) (by linarith)

/-- Either the original source is critical throughout the observed
height interval, or all flat profiles starting in a compact interval
cross zero and the largest one has arbitrarily large speed at low levels. -/
theorem critical_plateau_window (hm : 0 < m) (hp : 1 < p) (hpn : p < (m:ℝ)+1)
    (hf : ContinuousOn f (Ici 0)) (hpos : ∀ s > 0, 0 < f s)
    (hmon : MonotoneOn f (Ici 0)) (hl : SourceLip f) (ha : 0 < a)
    (hs : ∀ s ∈ Ioc 0 a, s * f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p)) * (∫ x in (0:ℝ)..s, f x)) (M : ℝ) :
    ∃ d : Problem m p, d.b = a ∧ d.k = 0 ∧ d.f = plateau f a ∧ SourceLip d.f ∧
      ((∃ c > 0, ∀ s ∈ Ioc 0 a, f s = c * s ^ (((m:ℝ)+1)*p/((m:ℝ)+1-p)-1)) ∨
        ∃ c > a, Icc a c ⊆ crossingHeights d ∧ ∀ s ∈ Icc 0 a, M < atLevel d c s) := by
  have h := plateau_tail hf hpos hmon hl ha
  let d := Problem.ofData 0 a (plateau f a) hm hp le_rfl ha h.hc h.hp h.hm
  refine ⟨d,rfl,rfl,rfl,h.hl,?_⟩
  have hpq : p < ((m:ℝ)+1)*p/((m:ℝ)+1-p) := by
    apply (lt_div_iff₀ (sub_pos.mpr hpn)).mpr
    nlinarith only [sq_pos_of_pos (zero_lt_one.trans hp)]
  have hP := (plateau_pohozaev h.hc ha (hp.trans hpq) (hpos a ha) hs).1
  by_cases hpow : ∃ c > 0, ∀ s ∈ Ioc 0 a,
      f s = c * s ^ (((m:ℝ)+1)*p/((m:ℝ)+1-p)-1)
  · exact Or.inl hpow
  right
  have hcross (b : ℝ) (hb : a ≤ b) : b ∈ crossingHeights d := by
    refine ⟨ha.trans_le hb,?_⟩
    rintro ⟨U,Y,hU,he⟩
    have hflat : Radial m p id (plateau f a) U Y := by
      rw [← weight_flat]
      exact hU
    obtain ⟨c,hc,hc'⟩ := hflat.lemma_4_11 h.hc (fun s ht => hP s ht.1)
    apply hpow
    refine ⟨c,hc,?_⟩
    intro s hs'
    have hform := hc' s ⟨hs'.1,hs'.2.trans (hb.trans_eq he.symm)⟩
    rw [plateau,min_eq_left hs'.2] at hform
    exact hform
  have hsub := plateau_subcritical ha hp hpq (hpos a ha) hP
  obtain ⟨B,_,hB⟩ := eventually_fast (K := 0) hm hp h (fun _ => hsub) (Or.inr rfl) a M
  let c := max (a+1) B
  have hc : a < c := (lt_add_one a).trans_le (le_max_left _ _)
  refine ⟨c,hc,fun b hb => hcross b hb.1,?_⟩
  intro s hs'
  let e := changeHeight d c
  have he : e.U 0 = c := e.initial.trans (value_at (ha.trans hc))
  obtain ⟨R,hR,hz,hU,hY⟩ := hB c (le_max_right _ _) 0 ⟨le_rfl,le_rfl⟩ _ _ e.branch he
  have hh : hits e R := ⟨hR,hz,hU⟩
  have hi : s ∈ Icc 0 (e.U 0) := by rw [he]; exact ⟨hs'.1,hs'.2.trans hc.le⟩
  obtain ⟨ht,het,_⟩ := hh.inverse_data hi
  unfold atLevel firstZero
  rw [show endTime (changeHeight d c) = R from hh.eq]
  exact hY _ ht (het.trans_le hs'.2)

end PLaplace.Continuation
end
