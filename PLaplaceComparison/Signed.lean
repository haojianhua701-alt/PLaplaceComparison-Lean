module

public import PLaplaceComparison.RadialCritical
public import PLaplaceComparison.Hyperbolic

@[expose] public section


/-!
# From the signed radial equation to the decreasing branch

D records the derivative of U on its interval of positivity. The sign of D
is proved by strict monotonicity of the signed flux, including when 1 < p < 2.
The data after the end of the positive interval need only be continuous.
-/

namespace PLaplace

open Set Filter Topology

variable {m : ℕ} {p : ℝ} {S f U D : ℝ → ℝ}

structure SignedBranch (m : ℕ) (p : ℝ) (S f U D : ℝ → ℝ) : Prop where
  hm : 0 < m
  hp : 1 < p
  initial : 0 < U 0
  pole : D 0 = 0
  cu : ContinuousOn U (Ici 0)
  cd : ContinuousOn D (Ici 0)
  du : ∀ r > 0, (∀ t ∈ Icc 0 r, 0 < U t) → HasDerivAt U (D r) r
  flux : ∀ r > 0, (∀ t ∈ Icc 0 r, 0 < U t) →
    HasDerivAt (fun t => S t ^ m * (|D t| ^ (p-2) * (-D t))) (S r ^ m * f (U r)) r
  fpos : ∀ s > 0, 0 < f s
  fmono : MonotoneOn f (Ioi 0)
  fc : ContinuousOn f (Ioi 0)

namespace SignedBranch

theorem signed_power (hp : 1 < p) (x : ℝ) :
    |x| ^ (p-2) * (-x) = if x ≤ 0 then |x| ^ (p-1) else -|x| ^ (p-1) := by
  by_cases hx : x = 0
  · simp [hx,Real.zero_rpow (sub_pos.mpr hp).ne']
  have hpow : |x| ^ (p-2) * |x| = |x| ^ (p-1) := by
    rw [← Real.rpow_add_one (abs_ne_zero.mpr hx), show p-2+1 = p-1 by ring]
  split_ifs with ht
  · rwa [← abs_of_nonpos ht]
  rw [mul_neg, ← hpow, abs_of_pos (lt_of_not_ge ht)]

theorem signed_continuous (hp : 1 < p) :
    Continuous (fun x : ℝ => |x| ^ (p-2) * (-x)) := by
  have hc : Continuous (fun x : ℝ => |x| ^ (p-1)) :=
    continuous_id.abs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le))
  simp_rw [signed_power hp]
  exact continuous_if_le continuous_id continuous_const hc.continuousOn
    hc.neg.continuousOn (fun x he => by
      change x = 0 at he
      simp [he, Real.zero_rpow (sub_pos.mpr hp).ne'])

variable (h : SignedBranch m p S f U D) (hc : ContinuousOn S (Ici 0))
  (hs : ∀ r > 0, 0 < S r)
include h hc hs

theorem negative {R : ℝ} (hR : 0 < R) (hu : ∀ t ∈ Icc 0 R, 0 < U t) :
    D R < 0 := by
  have hm : StrictMonoOn (fun t => S t ^ m * (|D t| ^ (p-2) * (-D t))) (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact ((hc.pow m).mul ((signed_continuous h.hp).comp_continuousOn h.cd)).mono
        Icc_subset_Ici_self
    rw [interior_Icc]
    intro r hr
    rw [(h.flux r hr.1 (fun t ht => hu t ⟨ht.1, ht.2.trans hr.2.le⟩)).deriv]
    exact mul_pos (pow_pos (hs r hr.1) _) (h.fpos _ (hu r ⟨hr.1.le,hr.2.le⟩))
  have hi := hm (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR
  simp only [h.pole, neg_zero, mul_zero] at hi
  by_contra! hd
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hs R hR).le _)
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) (neg_nonpos.mpr hd)))) hi

theorem branch : InitialBranch m p S f U (fun r => |D r|) := by
  refine ⟨h.hm,h.hp,h.initial,fun _ _ => abs_nonneg _,by simp [h.pole],h.cu,h.cd.abs,
    ?_,?_,h.fpos,h.fmono,h.fc⟩
  · intro r hr hu
    have ht := h.negative hc hs hr hu
    simpa only [abs_of_neg ht,neg_neg] using h.du r hr hu
  intro r hr hu
  have ht := h.negative hc hs hr hu
  apply (h.flux r hr hu).congr_of_eventuallyEq
  filter_upwards [(h.cd.continuousAt (Ici_mem_nhds hr)).eventually (gt_mem_nhds ht)] with t ht'
  rw [signed_power h.hp, ite_eq_left (show D t ≤ 0 from le_of_lt ht')]

theorem radial (hu : ∀ r ≥ 0, 0 < U r) :
    Radial m p S f U (fun r => |D r|) :=
  (h.branch hc hs).entire hu

end SignedBranch

theorem SignedBranch.critical_source (h : SignedBranch m p id f U D)
    (hu : ∀ r ≥ 0, 0 < U r) (hf : ContinuousOn f (Ici 0))
    (hs : ∀ s ∈ Ioc 0 (U 0), s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x)) :
    ∃ c > 0, ∀ s ∈ Ioc 0 (U 0),
      f s = c * s ^ (((m:ℝ)+1)*p/((m:ℝ)+1-p)-1) :=
  (h.radial continuousOn_id (fun _ hr => hr) hu).lemma_4_11 hf hs

theorem SignedBranch.first_zero (h : SignedBranch m p id f U D)
    (hf : ContinuousOn f (Ici 0))
    (hs : p < (m:ℝ)+1 → ∀ s > 0, s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x))
    (hratio : p < (m:ℝ)+1 → ∃ β A : ℝ,
      0 < β ∧ β < ((m:ℝ)+1)*p/((m:ℝ)+1-p) - p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, 0 < s → s ≤ t → Scale.H f p t / Scale.H f p s ≤ A*(t/s)^β) :
    ∃ R > 0, U R = 0 ∧ (∀ r ∈ Ico 0 R, 0 < U r) ∧
      0 < |D R| ∧ HasDerivWithinAt U (-|D R|) (Iic R) R :=
  (h.branch continuousOn_id (fun _ hr => hr)).lemma_3_4 hf hs hratio

theorem SignedBranch.hyperbolic {K : ℝ} (h : SignedBranch m p (Flux.S K) f U D)
    (hk : 0 < K) (hu : ∀ r ≥ 0, 0 < U r) :
    Radial m p (Flux.S K) f U (fun r => |D r|) :=
  h.radial (continuous_iff_continuousAt.mpr
    (fun t => (Flux.s_deriv hk t).continuousAt)).continuousOn
    (fun _ hr => Flux.s_pos hk hr) hu

end PLaplace
