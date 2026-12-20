module

public import PLaplaceComparison.Normalize
public import PLaplaceComparison.Problem
public import PLaplaceComparison.Stability

@[expose] public section


/-!
# Normalization at the central height

The radial change of variable t = μr takes the area radius S_k to
S_{k/μ}. The identity μ^p = f(b)/b^(p-1) fixes the coefficient in
the transformed flux equation. Both the height and the speed are
rescaled on the whole positive interval up to its first endpoint.
-/

namespace PLaplace.Existence
open Set Filter Topology Function

variable {m : ℕ} {p k b μ R a c : ℝ} {f U Y : ℝ → ℝ}

theorem weight_rescale (k t : ℝ) (hμ : 0 < μ) :
    weight (k/μ) t = μ * weight k (t/μ) := by
  by_cases hk : k = 0
  · subst k
    simp [mul_div_cancel₀ _ hμ.ne']
  unfold weight Flux.S
  rw [ite_eq_right (div_ne_zero hk hμ.ne'),ite_eq_right hk, show k/μ*t = k*(t/μ) by ring]
  field_simp

private theorem rescale_coefficient (hb : 0 < b) (hμ : 0 < μ)
    (he : μ^p = Scale.H f p b) : (b*μ)^(p-1)*μ = f b := by
  have hh := (eq_div_iff (Real.rpow_pos_of_pos hb (p-1)).ne').mp he
  rw [Real.mul_rpow hb.le hμ.le, mul_assoc,
    ← Real.rpow_add_one hμ.ne', sub_add_cancel, mul_comm]
  exact hh

theorem rescale (h : InitialBranch m p (weight k) f U Y)
    (h0 : U 0 = b) (hμ : 0 < μ) (he : μ^p = Scale.H f p b) :
    InitialBranch m p (weight (k/μ)) (normalized f b)
      (fun t => U (t/μ)/b) (fun t => Y (t/μ)/(b*μ)) := by
  have hb : 0 < b := h0 ▸ h.initial
  have hf := h.fpos b hb
  have hbm := mul_pos hb hμ
  have hdiv : Continuous (fun t : ℝ => t/μ) := continuous_id.div_const _
  have hmap : MapsTo (fun t : ℝ => t/μ) (Ici 0) (Ici 0) :=
    fun _ ht => div_nonneg ht hμ.le
  have hpos {r : ℝ} (hu : ∀ t ∈ Icc 0 r, 0 < U (t/μ)/b) :
      ∀ t ∈ Icc 0 (r/μ), 0 < U t := by
    intro t ht
    have hh := hu (t*μ) ⟨mul_nonneg ht.1 hμ.le,(le_div_iff₀ hμ).mp ht.2⟩
    rw [mul_div_cancel_right₀ _ hμ.ne'] at hh
    exact (div_pos_iff_of_pos_right hb).mp hh
  have hd (t : ℝ) : HasDerivAt (fun x => x/μ) (1/μ) t :=
    (hasDerivAt_id' t).div_const _
  refine ⟨h.hm,h.hp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [zero_div]
    exact div_pos h.initial hb
  · exact fun t ht => div_nonneg (h.nonneg _ (div_nonneg ht hμ.le)) hbm.le
  · simp [h.pole]
  · exact (h.cu.comp hdiv.continuousOn hmap).div_const _
  · exact (h.cy.comp hdiv.continuousOn hmap).div_const _
  · intro r hr hu
    rw [show -(Y (r/μ) / (b*μ)) = -Y (r/μ) * (1/μ) / b by ring]
    exact ((h.du _ (div_pos hr hμ) (hpos hu)).comp r (hd r)).div_const b
  · intro r hr hu
    have hh := ((h.flux _ (div_pos hr hμ) (hpos hu)).comp r (hd r)).const_mul
      (μ^m/(b*μ)^(p-1))
    have heq : weight (k/μ) r ^ m * normalized f b (U (r/μ)/b) =
        μ^m/(b*μ)^(p-1) * (weight k (r/μ) ^ m * f (U (r/μ)) * (1/μ)) := by
      rw [weight_rescale k r hμ, mul_pow, normalized, mul_div_cancel₀ _ hb.ne',
        ← rescale_coefficient hb hμ he]
      ring
    rw [heq]
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht' := h.nonneg _ (div_nonneg (le_of_lt ht) hμ.le)
    change weight (k/μ) t ^ m * (Y (t/μ)/(b*μ))^(p-1) =
      μ^m/(b*μ)^(p-1) * (weight k (t/μ)^m * Y (t/μ)^(p-1))
    rw [weight_rescale k t hμ, mul_pow, Real.div_rpow ht' hbm.le]
    ring
  · exact fun s hs => div_pos (h.fpos _ (mul_pos hb hs)) hf
  · intro x hx y hy hxy
    exact div_le_div_of_nonneg_right (h.fmono (mul_pos hb hx) (mul_pos hb hy)
      (mul_le_mul_of_nonneg_left hxy hb.le)) hf.le
  · exact (h.fc.comp (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_pos hb ht)).div_const _

/-- A lower bound on the shooting speed, including height zero,
returns to the original interval with the factor bμ. -/
theorem restore_speed (h : InitialBranch m p (weight k) f U Y)
    (h0 : U 0 = b) (hμ : 0 < μ) (he : μ^p = Scale.H f p b)
    {e : Problem m p} (hk : e.k = k/μ) (hb : e.b = 1)
    (hf : e.f = normalized f b) (hl : SourceLip e.f) (hR : 0 < R)
    (hz : e.U R = 0) (hp : ∀ t ∈ Ico 0 R, 0 < e.U t)
    (hc : ∀ s ∈ Icc 0 (a/b), c ≤ e.speedAt R s) :
    ∃ r > 0, U r = 0 ∧ (∀ t ∈ Ico 0 r, 0 < U t) ∧
      ∀ t ∈ Icc 0 r, U t ≤ a → b*μ*c ≤ Y t := by
  have hb' : 0 < b := h0 ▸ h.initial
  have hr : InitialBranch m p (weight e.k) e.f (fun t => U (t/μ)/b)
      (fun t => Y (t/μ)/(b*μ)) := by
    rw [hk,hf]
    exact rescale h h0 hμ he
  have hinit : e.U 0 = U (0/μ)/b := by rw [e.initial,hb,zero_div,h0,div_self hb'.ne']
  obtain ⟨hU,hY⟩ := e.branch.unique_to_endpoint hr e.data.hc e.data.hs hl hinit hR hp
  have heq (t : ℝ) (ht : t ∈ Icc 0 (R/μ)) :
      e.U (t*μ) = U t/b ∧ e.Y (t*μ) = Y t/(b*μ) := by
    have htt : t*μ ∈ Icc 0 R := ⟨mul_nonneg ht.1 hμ.le,(le_div_iff₀ hμ).mp ht.2⟩
    simpa only [mul_div_cancel_right₀ _ hμ.ne'] using And.intro (hU htt) (hY htt)
  refine ⟨R/μ,div_pos hR hμ,?_,?_,?_⟩
  · have hh : U (R/μ)/b = 0 := (hU (right_mem_Icc.mpr hR.le)).symm.trans hz
    exact ((div_eq_iff hb'.ne').mp hh).trans (zero_mul _)
  · intro t ht
    have htt : t*μ ∈ Ico 0 R := ⟨mul_nonneg ht.1 hμ.le,(lt_div_iff₀ hμ).mp ht.2⟩
    apply (div_pos_iff_of_pos_right hb').mp
    rw [← (heq t ⟨ht.1,ht.2.le⟩).1]
    exact hp _ htt
  intro t ht ha
  have htt : t*μ ∈ Icc 0 R := ⟨mul_nonneg ht.1 hμ.le,(le_div_iff₀ hμ).mp ht.2⟩
  have hm := strict_decrease e.branch e.data.hc e.data.hs hp
  have hs : e.U (t*μ) ∈ Icc 0 (a/b) := by
    refine ⟨hz ▸ hm.antitoneOn htt (right_mem_Icc.mpr hR.le) htt.2,?_⟩
    rw [(heq t ht).1]
    exact div_le_div_of_nonneg_right ha hb'.le
  have hs' := hc _ hs
  rw [Problem.speedAt, hm.injOn.leftInvOn_invFunOn htt, (heq t ht).2] at hs'
  rw [mul_comm]
  exact (le_div_iff₀ (mul_pos hb' hμ)).mp hs'

end PLaplace.Existence
