module

public import PoleBounds
public import PoleCompact

/-!
# Uniqueness of the initial-height variation

The linearized flux equation has a bounded logarithmic source factor
on each positive compact part of the reference trajectory.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide.Pole
open Set Filter Topology PLaplace.Existence

section

variable {R C D : ℝ}

private theorem abs_control {X G X' G' : ℝ → ℝ}
    (hX : ContinuousOn X (Icc 0 R)) (hG : ContinuousOn G (Icc 0 R)) (hz : X 0 = 0)
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt X (X' t) t)
    (hg : ∀ t ∈ Ioo 0 R, HasDerivAt G (G' t) t)
    (hb : ∀ t ∈ Ioo 0 R, |X' t| ≤ G' t) :
    ∀ t ∈ Icc 0 R, |X t| ≤ G t - G 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,hz]
  have hs : Icc 0 t ⊆ Icc 0 R := Icc_subset_Icc le_rfl ht.2
  have hi : Ioo 0 t ⊆ Ioo 0 R := Ioo_subset_Ioo le_rfl ht.2
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun t => G t - X t)
    (fun t => G' t - X' t) h ((hG.sub hX).mono hs)
    (fun z hz' => (hg z (hi hz')).fun_sub (hd z (hi hz')))
  obtain ⟨y,hy,he'⟩ := exists_hasDerivAt_eq_slope (fun t => G t + X t)
    (fun t => G' t + X' t) h ((hG.add hX).mono hs)
    (fun z hz' => (hg z (hi hz')).fun_add (hd z (hi hz')))
  rw [hz,eq_div_iff (sub_pos.mpr h).ne'] at he he'
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp (hb y (hi hy))).1 (sub_pos.mpr h).le
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp (hb x (hi hx))).2 (sub_pos.mpr h).le
  exact abs_le.mpr ⟨by linarith only [he',h1],by linarith only [he,h2]⟩

theorem zero_linear {X J F F' d g : ℝ → ℝ} (hr : 0 < R)
    (hX : ContinuousOn X (Icc 0 R)) (hJ : ContinuousOn J (Icc 0 R))
    (hF : ContinuousOn F (Icc 0 R)) (hz : X 0 = 0) (hj : J 0 = 0) (hf : F 0 = 0)
    (hp : ∀ t ∈ Ioo 0 R, 0 < F t) (hp' : ∀ t ∈ Ioo 0 R, 0 < F' t)
    (hFd : ∀ t ∈ Ioo 0 R, HasDerivAt F (F' t) t)
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt X (J t / F t * d t) t)
    (hg : ∀ t ∈ Ioo 0 R, HasDerivAt J (F' t * g t * X t) t)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdb : ∀ t ∈ Ioo 0 R, |d t| ≤ D) (hgb : ∀ t ∈ Ioo 0 R, |g t| ≤ C) :
    ∀ t ∈ Icc 0 R, X t = 0 ∧ J t = 0 := by
  let c := C*D
  have hc : 0 ≤ c := mul_nonneg hC hD
  have hs : ContinuousOn (fun t => |X t| / Real.exp (c*t)) (Icc 0 R) :=
    hX.abs.div (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨r,hr',hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hr.le⟩ hs
  let A := |X r| / Real.exp (c*r)
  let B := fun t => A*Real.exp (c*t)
  have ha : 0 ≤ A := div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hb (t : ℝ) : 0 ≤ B t := mul_nonneg ha (Real.exp_pos _).le
  have he : B r = |X r| := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hbc : ContinuousOn B (Icc 0 R) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hbd (t : ℝ) : HasDerivAt B (B t * c) t := by
    have h : HasDerivAt (fun x : ℝ => c*x) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    exact (h.exp.const_mul A).congr_deriv (by unfold B; ring)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 R) : |J t| ≤ C * B t * F t := by
    have h := abs_control (G := fun x => C * B x * F x)
      (G' := fun x => C * (B x * c) * F x + C * B x * F' x)
      hJ ((continuousOn_const.mul hbc).mul hF) hj hg
      (fun x hx => ((hbd x).const_mul C).mul (hFd x hx)) (by
        intro x hx
        have hx' : |X x| ≤ B x := (div_le_iff₀ (Real.exp_pos _)).mp
          (hmax (Ioo_subset_Icc_self hx))
        rw [abs_mul,abs_mul,abs_of_pos (hp' x hx)]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hgb x hx) (hp' x hx).le)
          hx' (abs_nonneg _) (mul_nonneg (hp' x hx).le hC)
        have h2 := mul_nonneg (mul_nonneg hC (mul_nonneg (hb x) hc)) (hp x hx).le
        linarith only [h1,h2]) t ht
    simpa only [hf,mul_zero,sub_zero] using h
  have hbound' := abs_control (G' := fun x => B x * c) hX hbc hz hd (fun t _ => hbd t)
    (by
      intro t ht
      rw [abs_mul,abs_div,abs_of_pos (hp t ht)]
      have h1 := (div_le_iff₀ (hp t ht)).mpr (hbound t (Ioo_subset_Icc_self ht))
      exact (mul_le_mul h1 (hdb t ht) (abs_nonneg _) (mul_nonneg hC (hb t))).trans_eq
        (by unfold c; ring)) r hr'
  have h0 : B 0 = A := by simp [B]
  have ha' : A = 0 := by linarith only [ha,he,hbound',h0]
  intro t ht
  have ht' : |X t| ≤ B t := (div_le_iff₀ (Real.exp_pos _)).mp (hmax ht)
  have ht'' := hbound t ht
  simp only [B,ha',zero_mul,mul_zero,abs_nonpos_iff] at ht' ht''
  exact ⟨ht',ht''⟩

end

variable {m : ℕ} {p R b t : ℝ}

theorem speed_pos (d : Problem m p) (hu : ∀ t ∈ Icc 0 R, 0 < u d b t)
    (ht : t ∈ Ioo 0 R) : 0 < y d b t :=
  (change_branch d b).positive_speed d.data.hc d.data.hs ht.1
    (fun z hz => hu z ⟨hz.1,hz.2.le.trans ht.2.le⟩)

theorem flux_pos (d : Problem m p) (hu : ∀ t ∈ Icc 0 R, 0 < u d b t)
    (ht : t ∈ Ioo 0 R) : 0 < flux d b t :=
  mul_pos (pow_pos (d.data.hs t ht.1) m) (Real.rpow_pos_of_pos (speed_pos d hu ht) _)

theorem flux_zero (d : Problem m p) (b : ℝ) : flux d b 0 = 0 := by
  simp only [flux,(change_branch d b).pole,Real.zero_rpow (sub_pos.mpr d.data.hp).ne',mul_zero]

theorem flux_cont (d : Problem m p) (b : ℝ) : ContinuousOn (flux d b) (Icc 0 R) :=
  ((change_branch d b).flux_continuity d.data.hc).mono Icc_subset_Ici_self

theorem flux_deriv (d : Problem m p) (hu : ∀ t ∈ Icc 0 R, 0 < u d b t)
    (ht : t ∈ Ioo 0 R) :
    HasDerivAt (flux d b) (weight d.k t ^ m * d.f (u d b t)) t :=
  (change_branch d b).flux t ht.1 (fun z hz => hu z ⟨hz.1,hz.2.trans ht.2.le⟩)

structure Linearized (d : Problem m p) (b R : ℝ) (φ P : ℝ → ℝ) : Prop where
  init : φ 0 = 1
  zero : P 0 = 0
  cφ : ContinuousOn φ (Icc 0 R)
  cP : ContinuousOn P (Icc 0 R)
  dφ : ∀ t ∈ Ioo 0 R, HasDerivAt φ (P t * y d b t / ((p-1) * flux d b t)) t
  dP : ∀ t ∈ Ioo 0 R, HasDerivAt P (-(weight d.k t ^ m * deriv d.f (u d b t) * φ t)) t

theorem Linearized.unique {d : Problem m p} {φ ψ P Q : ℝ → ℝ}
    (h : Linearized d b R φ P) (k : Linearized d b R ψ Q)
    (hf : ContDiffOn ℝ 2 d.f (Ioi 0)) (hr : 0 < R)
    (hu : ∀ t ∈ Icc 0 R, 0 < u d b t) :
    ∀ t ∈ Icc 0 R, φ t = ψ t ∧ P t = Q t := by
  have h0 : (0:ℝ) ∈ Icc 0 R := left_mem_Icc.mpr hr.le
  have hc : ContinuousOn (u d b) (Icc 0 R) := (change_branch d b).cu.mono Icc_subset_Ici_self
  have hcy : ContinuousOn (y d b) (Icc 0 R) := (change_branch d b).cy.mono Icc_subset_Ici_self
  have hfc := hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hfp (x : ℝ) (hx : x ∈ Icc 0 R) := d.data.hfpos _ (hu x hx)
  let g := fun x => -(deriv d.f (u d b x)) / d.f (u d b x)
  let a := fun x => y d b x / (p-1)
  have hcg : ContinuousOn g (Icc 0 R) :=
    ((hfc.comp hc hu).neg).div (hf.continuousOn.comp hc hu) (fun x hx => (hfp x hx).ne')
  have hca : ContinuousOn a (Icc 0 R) := hcy.div_const _
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcg
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hca
  simp only [Real.norm_eq_abs] at hC hD
  have hC' := (abs_nonneg _).trans (hC 0 h0)
  have hD' := (abs_nonneg _).trans (hD 0 h0)
  have hp := sub_pos.mpr d.data.hp
  have hzero := zero_linear (X := fun x => φ x - ψ x) (J := fun x => P x - Q x)
    (F' := fun x => weight d.k x ^ m * d.f (u d b x)) (d := a) (g := g)
    hr (h.cφ.sub k.cφ) (h.cP.sub k.cP) (flux_cont d b)
    (by rw [h.init,k.init,sub_self]) (by rw [h.zero,k.zero,sub_self]) (flux_zero d b)
    (fun _ ht => flux_pos d hu ht)
    (fun t ht => mul_pos (pow_pos (d.data.hs _ ht.1) m) (hfp t (Ioo_subset_Icc_self ht)))
    (fun _ ht => flux_deriv d hu ht)
    (fun t ht => ((h.dφ t ht).fun_sub (k.dφ t ht)).congr_deriv (by
      have hpos := flux_pos d hu ht
      unfold a
      field_simp))
    (fun t ht => ((h.dP t ht).fun_sub (k.dP t ht)).congr_deriv (by
      have hpos := hfp t (Ioo_subset_Icc_self ht)
      unfold g
      field_simp
      ring))
    hC' hD' (fun t ht => hD t (Ioo_subset_Icc_self ht)) (fun t ht => hC t (Ioo_subset_Icc_self ht))
  intro t ht
  exact ⟨sub_eq_zero.mp (hzero t ht).1,sub_eq_zero.mp (hzero t ht).2⟩

/-! ## Subsequence limits on the positive trajectory -/

variable {x v L : ℝ} {z : ℕ → ℝ}

theorem qP_deriv (d : Problem m p)
    (hu : ∀ t ∈ Icc 0 R, 0 < u d b t) (hx : ∀ t ∈ Icc 0 R, 0 < u d x t)
    (ht : t ∈ Ioo 0 R) : HasDerivAt (qP d b x) (qF d b x t) t := by
  refine (((flux_deriv d hu ht).fun_sub (flux_deriv d hx ht)).div_const (x-b)).congr_deriv ?_
  unfold qF
  ring

private theorem source_limit (d : Problem m p) (hf : ContDiffOn ℝ 2 d.f (Ioi 0))
    (hu : 0 < u d b t)
    (hz : Tendsto (fun n => u d (z n) t) atTop (𝓝 (u d b t)))
    (hq : Tendsto (fun n => qU d b (z n) t) atTop (𝓝 v)) :
    Tendsto (fun n => qF d b (z n) t) atTop (𝓝 (-(weight d.k t ^ m * deriv d.f (u d b t) * v))) := by
  have hd := ((hf.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have h := comp_quotient (a := fun n => z n - b) hd hz hq
  rw [mul_assoc]
  apply ((h.const_mul (weight d.k t ^ m)).neg).congr'
  apply Eventually.of_forall
  intro n
  unfold qF
  ring

private theorem speed_limit (d : Problem m p) (ht : 0 < t) (hy : 0 < y d b t)
    (hz : Tendsto (fun n => y d (z n) t) atTop (𝓝 (y d b t)))
    (hq : Tendsto (fun n => qP d b (z n) t) atTop (𝓝 v)) :
    Tendsto (fun n => qY d b (z n) t) atTop (𝓝 (v * y d b t / ((p-1) * flux d b t))) := by
  have hp := sub_pos.mpr d.data.hp
  have hw := pow_pos (d.data.hs t ht) m
  have hy' := Real.rpow_pos_of_pos hy (p-1)
  have hc : Tendsto (fun n => (y d (z n) t ^ (p-1) - y d b t ^ (p-1)) / (z n-b)) atTop
      (𝓝 (-v / weight d.k t ^ m)) := by
    apply (hq.neg.div_const _).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [qP,flux]
    rw [← mul_sub, mul_div_assoc, ← mul_neg, mul_div_cancel_left₀ _ hw.ne', ← neg_div, neg_sub]
  have hd := Real.hasDerivAt_rpow_const (p := (p-1)⁻¹) (Or.inl hy'.ne')
  have h := comp_quotient (a := fun n => z n-b) hd (hz.rpow_const (Or.inl hy.ne')) hc
  have he : v * y d b t / ((p-1) * flux d b t) =
      -((p-1)⁻¹ * (y d b t ^ (p-1)) ^ ((p-1)⁻¹-1) * (-v / weight d.k t ^ m)) := by
    rw [Real.rpow_sub_one hy'.ne',Real.rpow_rpow_inv hy.le hp.ne']
    unfold flux
    field_simp
  rw [he]
  apply h.neg.congr'
  apply Eventually.of_forall
  intro n
  dsimp only [qY]
  rw [Real.rpow_rpow_inv hy.le hp.ne',
    Real.rpow_rpow_inv ((change_branch d (z n)).nonneg t ht.le) hp.ne',← neg_div,neg_sub]

theorem linearized_limit (d : Problem m p) (hl : SourceLip d.f)
    (hf : ContDiffOn ℝ 2 d.f (Ioi 0)) (hb : 0 < b) (hr : 0 < R)
    (hu : ∀ t ∈ Icc 0 R, 0 < u d b t)
    (hz : Tendsto z atTop (𝓝 b)) (hz' : ∀ n, Bounds d b R L (z n))
    {φ P : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 R)) (hP : ContinuousOn P (Icc 0 R))
    (hlim : ∀ t ∈ Icc 0 R, Tendsto (fun n => qU d b (z n) t) atTop (𝓝 (φ t)))
    (hlim' : ∀ t ∈ Icc 0 R, Tendsto (fun n => qP d b (z n) t) atTop (𝓝 (P t))) :
    Linearized d b R φ P := by
  have hc := data_limit (d := d) hb hz
  have h0 := left_mem_Icc.mpr hr.le
  have hpos (t : ℝ) (ht : t ∈ Ico 0 R) := hu _ (Ico_subset_Icc_self ht)
  have hcu (x : ℝ) : ContinuousOn (u d x) (Ioo 0 R) :=
    (change_branch d x).cu.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hcy (x : ℝ) : ContinuousOn (y d x) (Ioo 0 R) :=
    (change_branch d x).cy.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hcw : ContinuousOn (fun t => weight d.k t ^ m) (Ioo 0 R) :=
    (d.data.hc.pow m).mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hm (t : ℝ) (ht : t ∈ Ioo 0 R) := hu _ (Ioo_subset_Icc_self ht)
  refine ⟨?_,?_,hφ,hP,?_,?_⟩
  · refine tendsto_nhds_unique (hlim 0 h0) (tendsto_const_nhds.congr' ?_)
    apply Eventually.of_forall
    intro n
    dsimp only [qU]
    rw [change_initial d (hz' n).pos,change_initial d hb,div_self (sub_ne_zero.mpr (hz' n).ne)]
  · refine tendsto_nhds_unique (hlim' 0 h0) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall (fun n => by simp only [qP,flux_zero,sub_zero,zero_div])
  · refine deriv_limit (F := fun n => qU d b (z n)) (G := fun n => qY d b (z n))
      (g := fun t => P t * y d b t / ((p-1) * flux d b t))
      (fun n _ ht => qU_deriv d b (z n) ht.1) (fun n => (hz' n).speed)
      (fun n => ((hcy b).sub (hcy (z n))).div_const _) hlim ?_ ?_
    · intro t ht
      have ht' := Ioo_subset_Icc_self ht
      exact speed_limit d ht.1 (speed_pos d hu ht)
        ((hc.speeds hl hr hpos).tendsto_at ht') (hlim' t ht')
    exact ((hP.mono Ioo_subset_Icc_self).mul (hcy b)).div
      (continuousOn_const.mul ((flux_cont d b).mono Ioo_subset_Icc_self))
      (fun t ht => (mul_pos (sub_pos.mpr d.data.hp) (flux_pos d hu ht)).ne')
  · refine deriv_limit (F := fun n => qP d b (z n)) (G := fun n => qF d b (z n))
      (g := fun t => -(weight d.k t ^ m * deriv d.f (u d b t) * φ t))
      (fun n _ ht => qP_deriv d hu (hz' n).profile ht) (fun n => (hz' n).source)
      ?_ hlim' ?_ ?_
    · intro n
      exact hcw.mul (((hf.continuousOn.comp (hcu b) hm).sub
        (hf.continuousOn.comp (hcu (z n)) (fun t ht =>
          (hz' n).profile _ (Ioo_subset_Icc_self ht)))).div_const _)
    · intro t ht
      have ht' := Ioo_subset_Icc_self ht
      exact source_limit d hf (hu t ht') ((hc.heights hl hr hpos).tendsto_at ht') (hlim t ht')
    exact ((hcw.mul ((hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).comp
      (hcu b) hm)).mul (hφ.mono Ioo_subset_Icc_self)).neg

end PLaplace.Phase.Slide.Pole
end
