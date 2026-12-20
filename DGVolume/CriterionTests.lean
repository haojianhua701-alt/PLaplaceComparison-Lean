module

public import EuclideanObstruction

@[expose] public section

/-! # From failure of a dilation gap to actual test solutions

The scale in the logarithmic estimate is evaluated away from the pole.
The potential is evaluated at the pole of the very same solution.
-/

noncomputable section
namespace PLaplace.Euclidean
open Set Filter Topology Metric MeasureTheory Existence InitialBranch
open scoped ContDiff

variable {p C q T b : ℝ} {m : ℕ} {f g J U Y : ℝ → ℝ}

/-- The limiting ODE is only used on finite intervals. No differentiability
of a profile with respect to its initial height is needed. -/
theorem select_normalized (hq : 1 < q) (hc : ContinuousOn f (Ici 0))
    (hm : MonotoneOn f (Ici 0)) (hpr : Scale.Primitive J f q)
    (hng : ¬ Scale.DilationGap J q)
    (hL : SourceLip (fun t : ℝ => t ^ (q-1)))
    (hu : InitialBranch m p id (fun t => t ^ (q-1)) U Y)
    (hu0 : U 0 = 1) (hpos : ∀ r ≥ 0, 0 < U r) (C : ℝ) :
    ∃ T > 1, C < T ∧ ∃ b > 0, ∃ e : Problem m p,
      e.k = 0 ∧ e.b = 1 ∧ e.f = normalized f b ∧
      (∀ t ∈ Icc 0 (2*T), 0 < e.U t) ∧ C * e.U 1 < T * e.Y 1 := by
  obtain ⟨B,hB,hl⟩ := Scale.critical_source_locally_uniform hpr (by linarith) hng
  have hr := sub_pos.mpr hq
  let d := Problem.ofData 0 1 (fun t : ℝ => t ^ (q-1)) hu.hm hu.hp le_rfl zero_lt_one
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hr.le))
    (fun _ ht => Real.rpow_pos_of_pos ht _)
    (fun _ hx _ _ hxy => Real.rpow_le_rpow hx hxy hr.le)
  let D := fun j => Problem.ofData 0 1 (normalized f (B j)) hu.hm hu.hp le_rfl zero_lt_one
    (normalized_cont (hB j) hc) (normalized_pos (hB j) hpr.pos)
    (normalized_mono (hB j) (hpr.pos _ (hB j)) hm)
  have hd : Problem.Converges D d := by
    refine ⟨tendsto_const_nhds,tendsto_const_nhds,fun x hx => ?_⟩
    exact hl.tendsto_at hx
  have hy : 0 < Y 1 := hu.positive_speed continuousOn_id (fun _ hx => hx) zero_lt_one
    (fun _ ht => hpos _ ht.1)
  obtain ⟨T,hT⟩ := exists_gt (max (max 1 C) (C * U 1 / Y 1))
  obtain ⟨hT1,hCT⟩ := max_lt_iff.mp (max_lt_iff.mp hT).1
  have he := (div_lt_iff₀ hy).mp (max_lt_iff.mp hT).2
  have h2 : 0 < 2*T := by linarith
  have hm1 : (1:ℝ) ∈ Icc 0 (2*T) := ⟨zero_le_one,by linarith⟩
  have hdb : InitialBranch m p id (fun t => t ^ (q-1)) d.U d.Y := by
    have hb := d.branch
    rw [show d.k = 0 from rfl,weight_flat] at hb
    exact hb
  obtain ⟨hU,hY⟩ := hu.unique_to_endpoint hdb continuousOn_id (fun _ hx => hx) hL
    (hu0.trans d.initial.symm) h2 (fun t ht => hpos t ht.1)
  have hpd (t : ℝ) (ht : t ∈ Icc 0 (2*T)) : 0 < d.U t := by
    rw [← hU ht]; exact hpos _ ht.1
  have hlim := hd.heights hL h2 (fun _ ht => hpd _ (Ico_subset_Icc_self ht))
  have hlim' := hd.speeds hL h2 (fun _ ht => hpd _ (Ico_subset_Icc_self ht))
  rw [hU hm1,hY hm1] at he
  have hdiff := ((hlim'.tendsto_at hm1).const_mul T).sub ((hlim.tendsto_at hm1).const_mul C)
  have he' : ∀ᶠ j in atTop, C * (D j).U 1 < T * (D j).Y 1 := by
    filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr he))] with j hj
    exact sub_pos.mp hj
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1,hm1⟩
    (d.cont.mono Icc_subset_Ici_self)
  obtain ⟨j,hj,hj'⟩ := (he'.and (Metric.tendstoUniformlyOn_iff.mp hlim _ (hpd _ ht))).exists
  refine ⟨T,hT1,hCT,B j,hB j,D j,rfl,rfl,rfl,?_,hj⟩
  intro x hx
  have hx' := hj' x hx
  rw [Real.dist_eq] at hx'
  have hh : d.U t ≤ d.U x := hmin hx
  linarith only [(abs_lt.mp hx').2,hh]

theorem unscale_test (hp : 1 < p) (hm : 0 < m)
    (hc : ContinuousOn f (Ici 0)) (hmo : MonotoneOn f (Ici 0))
    (hf : ∀ s > 0, 0 < f s) (hl : SourceLip f)
    (hT : 1 < T) (hCT : C < T) (hb : 0 < b)
    (e : Problem m p) (hek : e.k = 0) (heb : e.b = 1) (hef : e.f = normalized f b)
    (he : ∀ t ∈ Icc 0 (2*T), 0 < e.U t) (hC : C * e.U 1 < T * e.Y 1) :
    ∃ U Y, InitialBranch m p id f U Y ∧ ∃ R > 0, (∀ t ∈ Icc 0 (2*R), 0 < U t) ∧
      C < R * Scale.H f p (U 0) ^ (1/p) ∧ ∃ r ∈ Ioo 0 R, C * U r < R * Y r := by
  let d := Problem.ofData 0 b f hm hp le_rfl hb hc hf hmo
  have hf' : 0 < Scale.H f p b := div_pos (hf b hb) (Real.rpow_pos_of_pos hb _)
  let μ := Scale.H f p b ^ (1/p)
  have hμ : 0 < μ := Real.rpow_pos_of_pos hf' _
  have hμp : μ ^ p = Scale.H f p b := by
    unfold μ
    rw [one_div,Real.rpow_inv_rpow hf'.le (by linarith)]
  have hd : InitialBranch m p (weight 0) f d.U d.Y := d.branch
  have hx : InitialBranch m p (weight e.k) e.f (fun t => d.U (t/μ)/b)
      (fun t => d.Y (t/μ)/(b*μ)) := by
    rw [hek,hef,← zero_div μ]
    exact Existence.rescale hd d.initial hμ hμp
  have h0 : e.U 0 = d.U (0/μ) / b := by
    rw [e.initial,heb,zero_div,d.initial,show d.b = b from rfl,div_self hb.ne']
  obtain ⟨hU,hY⟩ := e.branch.unique_to_endpoint hx e.data.hc e.data.hs
    (by rw [hef]; exact normalized_lip hb hf hl) h0 (by linarith : 0 < 2*T)
    (fun _ ht => he _ (Ico_subset_Icc_self ht))
  rw [weight_flat] at hd
  refine ⟨d.U,d.Y,hd,T/μ,div_pos (by linarith) hμ,?_,?_,1/μ,⟨by positivity,
    div_lt_div_of_pos_right hT hμ⟩,?_⟩
  · intro t ht
    have ht' : t * μ ∈ Icc 0 (2*T) := by
      refine ⟨mul_nonneg ht.1 hμ.le,(le_div_iff₀ hμ).mp ?_⟩
      rw [mul_div_assoc]; exact ht.2
    have hn := he _ ht'
    rw [hU ht'] at hn
    dsimp only at hn
    rw [mul_div_cancel_right₀ _ hμ.ne'] at hn
    exact (div_pos_iff_of_pos_right hb).mp hn
  · rw [d.initial,show d.b = b from rfl]
    change C < T / μ * μ
    rwa [div_mul_cancel₀ _ hμ.ne']
  · have h1 : (1:ℝ) ∈ Icc 0 (2*T) := ⟨zero_le_one,by linarith⟩
    rw [hU h1,hY h1] at hC
    dsimp only at hC
    field_simp at hC ⊢
    linarith only [hC]

end PLaplace.Euclidean
end
