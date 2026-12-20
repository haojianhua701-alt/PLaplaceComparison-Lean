module

public import HeightDerivative

/-!
# Compactness and identification of linearized trajectories

The bounded derivatives give equicontinuity up to the pole. Passage to
the derivative only involves compact subintervals of the open trajectory.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide.Pole
open Set Filter Topology MeasureTheory PLaplace.Existence

variable {F G : ℕ → ℝ → ℝ} {c L R : ℝ}

theorem compact_deriv (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n, ContinuousOn (F n) (Icc 0 R)) (h0 : ∀ n, F n 0 = c)
    (hd : ∀ n, ∀ t ∈ Ioo 0 R, HasDerivAt (F n) (G n t) t)
    (hg : ∀ n, ∀ t ∈ Icc 0 R, |G n t| ≤ L) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 R) ∧
      ∀ t ∈ Icc 0 R, Tendsto (fun n => F (κ n) t) atTop (𝓝 (f t)) := by
  have lip (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ R) (hxy : x < y) :
      |F n y - F n x| ≤ L * |y-x| := by
    obtain ⟨t,ht,hm⟩ := exists_hasDerivAt_eq_slope (F n) (G n) hxy
      ((hc n).mono (Icc_subset_Icc hx hy))
      (fun z hz => hd n z ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩)
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at hm
    rw [← hm,abs_mul]
    exact mul_le_mul_of_nonneg_right (hg n t ⟨hx.trans ht.1.le,ht.2.le.trans hy⟩) (abs_nonneg _)
  have lip' (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 R) (y : ℝ) (hy : y ∈ Icc 0 R) :
      |F n x - F n y| ≤ L * |x-y| := by
    rcases lt_trichotomy x y with h|h|h
    · rw [abs_sub_comm,abs_sub_comm x]
      exact lip n x y hx.1 hy.2 h
    · simp [h]
    · exact lip n y x hy.1 hx.2 h
  have hi (t : ℝ) (ht : 0 ≤ t) : min t R ∈ Icc 0 R := ⟨le_min ht hr.le,min_le_right ..⟩
  have hb (t : ℝ) (ht : 0 ≤ t) : ∃ C : ℝ, ∀ n, |F n (min t R)| ≤ C := by
    refine ⟨L * |min t R-0| + |c|,fun n => ?_⟩
    have h := (abs_sub_abs_le_abs_sub (F n (min t R)) (F n 0)).trans
      (lip' n _ (hi t ht) 0 (left_mem_Icc.mpr hr.le))
    rw [h0 n] at h
    exact sub_le_iff_le_add.mp h
  obtain ⟨κ,hκ,f,hf,hlm⟩ := compact_profiles (fun n t => F n (min t R)) hb
    (fun _ _ => ⟨L,hl,fun n s hs t ht => (lip' n _ (hi s hs.1) _ (hi t ht.1)).trans
      (mul_le_mul_of_nonneg_left (by
        simp only [min_def]
        split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (s-t),neg_le_abs (s-t)]) hl)⟩)
  refine ⟨κ,hκ,f,hf.mono Icc_subset_Ici_self,fun t ht => ?_⟩
  simpa only [min_eq_left ht.2] using (hlm R hr).tendsto_at ht

theorem deriv_limit {f g : ℝ → ℝ}
    (hd : ∀ n, ∀ t ∈ Ioo 0 R, HasDerivAt (F n) (G n t) t)
    (hg : ∀ n, ∀ t ∈ Icc 0 R, |G n t| ≤ L)
    (hc : ∀ n, ContinuousOn (G n) (Ioo 0 R))
    (hlim : ∀ t ∈ Icc 0 R, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hgLim : ∀ t ∈ Ioo 0 R, Tendsto (fun n => G n t) atTop (𝓝 (g t)))
    (hgc : ContinuousOn g (Ioo 0 R)) :
    ∀ t ∈ Ioo 0 R, HasDerivAt f (g t) t := by
  intro t ht
  have hG (x : ℝ) (hx : x ∈ Ioo 0 R) : ContinuousAt g x :=
    hgc.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hD : HasDerivAt (fun y => ∫ x in t..y, g x) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hgc.mono (ordConnected_Ioo.uIcc_subset ht ht)).intervalIntegrable
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hG t ht) (hG _ ht)
  apply (hD.const_add (f t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  have hsub := ordConnected_Ioo.uIcc_subset ht hy
  have he (n : ℕ) : (∫ x in t..y, G n x) = F n y - F n t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd n x (hsub hx))
      ((hc n).mono hsub).intervalIntegrable
  have hint : Tendsto (fun n => ∫ x in t..y, G n x) atTop (𝓝 (∫ x in t..y, g x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L)
    · exact .of_forall fun n =>
        (intervalIntegrable_iff.mp ((hc n).mono hsub).intervalIntegrable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      filter_upwards with z hz
      rw [Real.norm_eq_abs]
      exact hg n z (Ioo_subset_Icc_self (hsub (uIoc_subset_uIcc hz)))
    · exact intervalIntegrable_const
    · filter_upwards with z hz
      exact hgLim z (hsub (uIoc_subset_uIcc hz))
  simp_rw [he] at hint
  have eq := tendsto_nhds_unique hint
    ((hlim y (Ioo_subset_Icc_self hy)).sub (hlim t (Ioo_subset_Icc_self ht)))
  change f y = f t + ∫ x in t..y, g x
  rw [eq]
  ring

theorem comp_quotient {f : ℝ → ℝ} {s v : ℝ} {x a : ℕ → ℝ}
    (hf : HasDerivAt f c s) (hx : Tendsto x atTop (𝓝 s))
    (h : Tendsto (fun n => (x n-s)/a n) atTop (𝓝 v)) :
    Tendsto (fun n => (f (x n)-f s)/a n) atTop (𝓝 (c*v)) := by
  have ht := hf.continuousAt_div.tendsto.comp hx
  rw [Function.update_self] at ht
  apply (ht.mul h).congr'
  apply Eventually.of_forall
  intro n
  by_cases hn : x n = s
  · simp [hn]
  simp only [Function.comp_apply,Function.update_of_ne hn]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]

end PLaplace.Phase.Slide.Pole
end
