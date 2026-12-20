module

public import ContinuationSpeed

@[expose] public section

noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide

variable {m : ℕ} {p b s a R : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

/-- On the positive part of a crossing profile, regularity follows from
the ODE. No differentiability of the inverse at the pole is used. -/
theorem finite_regular (h : hits d R) (hk : 0 < d.k)
    (hf : ContDiffOn ℝ 1 d.f (Ioi 0)) {t : ℝ} (ht : t ∈ Ioo 0 R) :
    ContDiffAt ℝ 3 d.U t ∧ deriv d.U t < 0 ∧
    ∀ᶠ x in 𝓝 t, HasDerivAt (fun r => weight d.k r ^ m * |deriv d.U r| ^ (p-1))
      (weight d.k x ^ m * d.f (d.U x)) x := by
  have hpos (x : ℝ) (hx : x ∈ Ioo 0 R) (y : ℝ) (hy : y ∈ Icc 0 x) :=
    h.2.2 y ⟨hy.1,hy.2.trans_lt hx.2⟩
  have hd (x : ℝ) (hx : x ∈ Ioo 0 R) := d.branch.du x hx.1 (hpos x hx)
  have hy := d.branch.positive_speed d.data.hc d.data.hs ht.1
    (fun y hy => hpos t ht _ (Ico_subset_Icc_self hy))
  have hN := Ioo_mem_nhds ht.1 ht.2
  refine ⟨?_,by rw [(hd _ ht).deriv]; exact neg_neg_of_pos hy,?_⟩
  · have hu : ContDiffAt ℝ 1 d.U t := by
      apply contDiffAt_one_iff.mpr
      refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (-d.Y x),Ioo 0 R,hN,?_,
        fun x hx => (hd x hx).hasFDerivAt⟩
      intro x hx
      have hh : ContDiffAt ℝ 1 (fun r : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight r) (-d.Y x) :=
        contDiffAt_const.smulRight contDiffAt_id
      exact hh.continuousAt.comp_continuousWithinAt (f := fun r => -d.Y r)
        (d.branch.cy.neg.mono (show Ioo 0 R ⊆ Ici 0 from fun _ hz => hz.1.le) x hx)
    have hs : ContDiffAt ℝ 2 (fun x => weight d.k x ^ m) t := by
      rw [weight_hyperbolic hk]
      exact (((contDiffAt_const.mul contDiffAt_id).sinh).div_const d.k).pow m
    have hs' := hs.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    have hF : ContDiffAt ℝ 2 (fun x => weight d.k x ^ m * d.Y x ^ (p-1)) t := by
      apply (contDiffAt_succ_iff_hasFDerivAt (n:=1)).mpr
      refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (weight d.k x ^ m * d.f (d.U x)),
        ⟨Ioo 0 R,hN,fun x hx => (d.branch.flux x hx.1 (hpos x hx)).hasFDerivAt⟩,?_⟩
      have hft := hf.contDiffAt (Ioi_mem_nhds (h.2.2 _ ⟨ht.1.le,ht.2⟩))
      exact contDiffAt_const.smulRight (hs'.mul (hft.comp _ hu))
    have hP : ContDiffAt ℝ 2 (fun x => d.Y x ^ (p-1)) t := by
      refine (hF.div hs (pow_pos (d.data.hs _ ht.1) m).ne').congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht.1] with x hx
      exact (mul_div_cancel_left₀ _ (pow_pos (d.data.hs _ hx) m).ne').symm
    have hy' : ContDiffAt ℝ 2 d.Y t := by
      refine (hP.rpow_const_of_ne (p := (p-1)⁻¹)
        (Real.rpow_pos_of_pos hy _).ne').congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht.1] with x hx
      rw [← Real.rpow_mul (d.branch.nonneg _ hx.le),
        mul_inv_cancel₀ (sub_pos.mpr d.data.hp).ne',Real.rpow_one]
    apply (contDiffAt_succ_iff_hasFDerivAt (n:=2)).mpr
    exact ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (-d.Y x),
      ⟨Ioo 0 R,hN,fun x hx => (hd x hx).hasFDerivAt⟩,contDiffAt_const.smulRight hy'.neg⟩
  filter_upwards [hN] with x hx
  apply (d.branch.flux x hx.1 (hpos x hx)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy'
  rw [(hd y hy').deriv,abs_neg,abs_of_nonneg (d.branch.nonneg _ hy'.1.le)]

theorem inverse_regular (h : hits d R) (hs : s ∈ Ioo 0 d.b) :
    let t := invFunOn d.U (Icc 0 R) s
    t ∈ Ioo 0 R ∧ d.U t = s ∧
    HasDerivAt (invFunOn d.U (Icc 0 R)) (-d.speedAt R s)⁻¹ s := by
  have hs' := hs
  rw [← d.initial] at hs'
  obtain ⟨ht,he,hr,hu⟩ := h.inverse_data (Ioo_subset_Icc_self hs')
  have hi := hr hs'.2
  have hlt := ht.2.lt_of_ne fun e => hs.1.ne'
    (he.symm.trans ((congrArg d.U e).trans h.2.1))
  refine ⟨⟨hi,hlt⟩,he,?_⟩
  have hc := h.inv_cont.continuousAt (Icc_mem_nhds hs'.1 hs'.2)
  apply HasDerivAt.of_local_left_inverse hc (d.branch.du _ hi (hu hs.1))
    (neg_ne_zero.mpr (speed_positive h ⟨hs.1.le,hs.2⟩).ne')
  filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with y hy
  exact (h.inverse_data hy).2.1

open Bundle Manifold TauCeti.Manifold
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem gradient_finite (h : hits d R) {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hs : u x ∈ Ioo 0 d.b) :
    MDifferentiableAt I 𝓘(ℝ) (invFunOn d.U (Icc 0 R) ∘ u) x ∧
    ‖mgradient I (invFunOn d.U (Icc 0 R) ∘ u) x‖ = ‖mgradient I u x‖ / d.speedAt R (u x) := by
  have hi := (inverse_regular h hs).2.2
  have hp := speed_positive h (show u x ∈ Ico 0 d.b from ⟨hs.1.le,hs.2⟩)
  refine ⟨hi.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp x hu,?_⟩
  rw [mgradient_comp_hasDerivAt hi hu,norm_smul,Real.norm_eq_abs,abs_inv,abs_neg,
    abs_of_pos hp,inv_mul_eq_div]

end PLaplace.Continuation
end

/-! # Uniform coefficient bounds on the active part of a fixed comparison profile -/
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide
open PLaplace.Normal PLaplace.Normal.LocalData

variable {m : ℕ} {p a b C R s g : ℝ} {d : Problem m p}

def band (d : Problem m p) (R a C : ℝ) : Set ℝ :=
  {s ∈ Icc 0 a | d.speedAt R s ^ 2 ≤ 2 * (C * s ^ (1/p)) ^ 2}

theorem band_compact (h : hits d R) (ha : a < d.b) (C : ℝ) :
    IsCompact (band d R a C) := by
  have hr := (Problem.speedAt_continuous h.1 h.2.1 h.2.2).mono
    (Icc_subset_Icc_right ha.le)
  have hp : 0 ≤ 1/p := div_nonneg zero_le_one (zero_le_one.trans d.data.hp.le)
  have hc : Continuous (fun s : ℝ => 2 * (C * s^(1/p))^2) :=
    continuous_const.mul ((continuous_const.mul (Real.continuous_rpow_const hp)).pow 2)
  exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le (hr.pow 2) hc.continuousOn)
    (fun _ hx => hx.1)

theorem active (h : hits d R) (ha : a < d.b) (hs : s ∈ Ioc 0 a)
    (hg : g ∈ Icc 0 (C*s^(1/p))) (hw : 1/2 ≤ (g / d.speedAt R s)^2) :
    s ∈ band d R a C := by
  have hv := speed_positive h (show s ∈ Ico 0 d.b from ⟨hs.1.le,hs.2.trans_lt ha⟩)
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hv)] at hw
  exact ⟨⟨hs.1.le,hs.2⟩,by nlinarith [hg.1,hg.2]⟩

theorem band_interior (h : hits d R) (ha : a < d.b) (hs : s ∈ band d R a C) :
    s ∈ Ioo 0 d.b := by
  have ht := hs.1.2.trans_lt ha
  refine ⟨hs.1.1.lt_of_ne ?_,ht⟩
  intro he
  subst s
  have hp : 0 < 1/p := div_pos one_pos (zero_lt_one.trans d.data.hp)
  have hw := hs.2
  rw [Real.zero_rpow hp.ne',mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hw
  exact (sq_pos_of_pos (speed_positive h ⟨le_rfl,ht⟩)).not_ge hw

def size (p : ℝ) (U f : ℝ → ℝ) (t : ℝ) :=
  |rate p U f t| + |deriv (rate p U f) t| + |source p U f t| + |deriv (source p U f) t|

theorem band_coefficients (h : hits d R) (ha : a < d.b) (hk : 0 < d.k)
    (hf : ContDiffOn ℝ 1 d.f (Ioi 0)) (C : ℝ) :
    ∃ L ≥ d.k, ∀ s ∈ band d R a C, size p d.U d.f (invFunOn d.U (Icc 0 R) s) ≤ L := by
  have hc : ContinuousOn (size p d.U d.f ∘ invFunOn d.U (Icc 0 R)) (band d R a C) := by
    intro s hs
    have hi := band_interior h ha hs
    obtain ⟨ht,he,hd⟩ := inverse_regular h hi
    obtain ⟨hu,hn,_⟩ := finite_regular h hk hf ht
    have hs' := hf.contDiffAt (Ioi_mem_nhds (show 0 < d.U (invFunOn d.U (Icc 0 R) s) by
      rw [he]; exact hi.1))
    obtain ⟨hB,hr⟩ := smooth_rate p hu hn hs'
    have hdB : ContDiffAt ℝ 0 (deriv (source p d.U d.f)) (invFunOn d.U (Icc 0 R) s) :=
      part_regularAt (n := 0) hB 1
    have hdr : ContDiffAt ℝ 0 (deriv (rate p d.U d.f)) (invFunOn d.U (Icc 0 R) s) :=
      part_regularAt (n := 0) hr 1
    have hc' : ContinuousAt (size p d.U d.f) (invFunOn d.U (Icc 0 R) s) :=
      ((hr.continuousAt.abs.add hdr.continuousAt.abs).add hB.continuousAt.abs).add
        hdB.continuousAt.abs
    exact (hc'.comp hd.continuousAt).continuousWithinAt
  obtain ⟨L,hL⟩ := ((band_compact h ha C).image_of_continuousOn hc).bddAbove
  exact ⟨max d.k L,le_max_left _ _,fun _ hs =>
    (hL (mem_image_of_mem _ hs)).trans (le_max_right _ _)⟩

end PLaplace.Continuation
end
