module

public import ContinuationUniform

/-! # Approximating the constant continuation without changing the solution -/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology Existence PLaplace.Normal PLaplace.Normal.LocalData

variable {a s t : ℝ} {f : ℝ → ℝ} {m : ℕ} {p : ℝ}

def cap (a : ℝ) (j : ℕ) (s : ℝ) :=
  if s ≤ a then s else a + (s-a) / (1+((j:ℝ)+1)*(s-a))

theorem cap_le (a s : ℝ) (j : ℕ) : min s a ≤ cap a j s ∧ cap a j s ≤ s := by
  unfold cap
  split_ifs with h
  · exact ⟨min_le_left _ _,le_rfl⟩
  have hs := sub_pos.mpr (lt_of_not_ge h)
  rw [min_eq_right (le_of_not_ge h)]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  exact (add_le_add le_rfl (div_le_self hs.le (le_add_of_nonneg_right (by positivity)))).trans_eq
    (by ring)

theorem cap_deriv (a s : ℝ) (j : ℕ) :
    HasDerivAt (cap a j) (1/(1+((j:ℝ)+1)*max (s-a) 0)^2) s := by
  let c : ℝ := (j:ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  let g := fun x => a + (x-a)/(1+c*(x-a))
  have he (x : ℝ) (hx : a ≤ x) : cap a j x = g x := by
    rcases hx.eq_or_lt with rfl | h
    · simp [cap,g]
    exact ite_eq_right h.not_ge
  have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt g (1/(1+c*(x-a))^2) x := by
    have h := (hasDerivAt_id' x).sub_const a
    have hden : 0 < 1+c*(x-a) := add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hc.le (sub_nonneg.mpr hx))
    convert (h.div ((h.const_mul c).const_add 1) hden.ne').const_add a using 1
    ring
  rcases lt_trichotomy s a with h|h|h
  · rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero,add_zero,one_pow,div_one]
    apply (hasDerivAt_id' s).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    exact ite_eq_left hx.le
  · subst s
    rw [sub_self,max_self,mul_zero,add_zero,one_pow,div_one,← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := a)]
    apply HasDerivWithinAt.union
    · exact (hasDerivAt_id' a).hasDerivWithinAt.congr_of_mem
        (fun x hx => ite_eq_left (show x ≤ a from hx)) le_rfl
    have hg := hd a le_rfl
    rw [sub_self,mul_zero,add_zero,one_pow,div_one] at hg
    exact hg.hasDerivWithinAt.congr_of_mem he le_rfl
  rw [max_eq_left (sub_nonneg.mpr h.le)]
  apply (hd s h.le).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with x hx
  exact he x hx.le

theorem cap_c1 (a : ℝ) (j : ℕ) : ContDiff ℝ 1 (cap a j) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (cap_deriv a x j).differentiableAt,?_⟩
  have hd : deriv (cap a j) = fun x => 1/(1+((j:ℝ)+1)*max (x-a) 0)^2 :=
    funext fun x => (cap_deriv a x j).deriv
  rw [hd]
  exact continuous_const.div ((continuous_const.add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))).pow 2)
    (fun x => by positivity)

theorem cap_mono (a : ℝ) (j : ℕ) : Monotone (cap a j) := by
  apply monotone_of_deriv_nonneg ((cap_c1 a j).differentiable one_ne_zero)
  intro x
  rw [(cap_deriv a x j).deriv]
  positivity

theorem cap_tendsto (a s : ℝ) : Tendsto (fun j => cap a j s) atTop (𝓝 (min s a)) := by
  rcases le_or_gt s a with h|h
  · simp [cap,h]
  have ht : Tendsto (fun j : ℕ => ((j:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hu := ht.atTop_mul_const (sub_pos.mpr h)
  have hv : Tendsto (fun j : ℕ => 1+((j:ℝ)+1)*(s-a)) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_left zero_le_one) hu
  have hl := (tendsto_const_nhds (x := s-a)).div_atTop hv
  simp only [cap,ite_eq_right h.not_ge,min_eq_right h.le]
  simpa using (tendsto_const_nhds (x := a)).add hl

theorem approximate_plateau (ha : 0 < a) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hc : ContinuousOn f (Ici 0)) (hpos : ∀ s > 0, 0 < f s) (hm : MonotoneOn f (Ici 0))
    (d : Problem m p) (he : d.f = fun x => f (min x a)) :
    ∃ D : ℕ → Problem m p, Problem.Converges D d ∧ (∀ j, (D j).k = d.k) ∧
      (∀ j, ∀ x ≤ a, (D j).f x = f x) ∧
      (∀ j, ContDiffOn ℝ 1 (D j).f (Ioi 0)) ∧ slopes D := by
  have hm₀ (j : ℕ) : MapsTo (cap a j) (Ici 0) (Ici 0) :=
    fun x hx => (le_min hx ha.le).trans (cap_le a x j).1
  have hmp (j : ℕ) (x : ℝ) (hx : 0 < x) : 0 < cap a j x :=
    (lt_min hx ha).trans_le (cap_le a x j).1
  let D (j : ℕ) := Problem.ofData d.k d.b (f ∘ cap a j) d.data.dim d.data.hp d.hk d.data.hb
    (hc.comp (cap_c1 a j).continuous.continuousOn (hm₀ j))
    (fun x hx => hpos _ (hmp j x hx))
    (fun _ hx _ hy hxy => hm (hm₀ j hx) (hm₀ j hy) (cap_mono a j hxy))
  refine ⟨D,⟨tendsto_const_nhds,tendsto_const_nhds,?_⟩,fun _ => rfl,?_,?_,?_⟩
  · intro x hx
    rw [he]
    exact (hf.continuousOn.continuousAt (Ioi_mem_nhds (lt_min hx ha))).tendsto.comp
      (cap_tendsto a x)
  · intro j x hx
    change f (cap a j x) = _
    simp [cap,hx]
  · exact fun j => hf.comp (cap_c1 a j).contDiffOn (hmp j)
  intro s hs t ht
  have hd : ContinuousOn (deriv f) (Icc (min s a) t) := by
    intro x hx
    have hr := hf.contDiffAt (Ioi_mem_nhds ((lt_min hs ha).trans_le hx.1))
    have hi : ContDiffAt ℝ 0 (deriv f) x := part_regularAt (n := 0) hr 1
    exact hi.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨B,?_⟩
  intro j x hx
  have hx' := hs.trans_le hx.1
  have hc' := cap_deriv a x j
  have hi := (hf.contDiffAt (Ioi_mem_nhds (hmp j x hx'))).differentiableAt one_ne_zero
  change |deriv (f ∘ cap a j) x| ≤ B
  rw [(hi.hasDerivAt.comp x hc').deriv,abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_)
  · rw [← Real.norm_eq_abs]
    exact hB _ ⟨(min_le_min hx.1 le_rfl).trans (cap_le a x j).1,(cap_le a x j).2.trans hx.2⟩
  rw [abs_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

end PLaplace.Continuation
end
