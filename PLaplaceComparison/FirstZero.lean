module

public import PLaplaceComparison.Euclidean
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section


/-!
# The first zero of a radial branch

The functions U and Y may be continued by constants after the first
zero. Only continuity is imposed on these extensions. The equations
hold while U remains positive, including trajectories that are
positive at every finite radius. This formulation does not specify
a crossing time or its transversality as data.
-/

namespace PLaplace

open Set Filter Topology

structure InitialBranch (m : ℕ) (p : ℝ) (S f U Y : ℝ → ℝ) : Prop where
  hm : 0 < m
  hp : 1 < p
  initial : 0 < U 0
  nonneg : ∀ r ≥ 0, 0 ≤ Y r
  pole : Y 0 = 0
  cu : ContinuousOn U (Ici 0)
  cy : ContinuousOn Y (Ici 0)
  du : ∀ r > 0, (∀ t ∈ Icc 0 r, 0 < U t) → HasDerivAt U (-Y r) r
  flux : ∀ r > 0, (∀ t ∈ Icc 0 r, 0 < U t) →
    HasDerivAt (fun t => S t ^ m * Y t ^ (p-1)) (S r ^ m * f (U r)) r
  fpos : ∀ s > 0, 0 < f s
  fmono : MonotoneOn f (Ioi 0)
  fc : ContinuousOn f (Ioi 0)

namespace InitialBranch

variable {m : ℕ} {p R : ℝ} {S f U Y : ℝ → ℝ}
variable (h : InitialBranch m p S f U Y)

include h

theorem entire (hu : ∀ r ≥ 0, 0 < U r) : Radial m p S f U Y :=
  ⟨h.hm, h.hp, hu, h.nonneg, h.pole, h.cu, h.cy,
    fun r hr => h.du r hr (fun _ ht => hu _ ht.1),
    fun r hr => h.flux r hr (fun _ ht => hu _ ht.1),
    h.fpos, h.fmono, h.fc⟩

/-- Strict flux growth extends to the end of the positive interval. -/
theorem positive_speed (hc : ContinuousOn S (Ici 0)) (hs : ∀ r > 0, 0 < S r)
    (hR : 0 < R) (hu : ∀ t ∈ Ico 0 R, 0 < U t) : 0 < Y R := by
  have hF : StrictMonoOn (fun x => S x ^ m * Y x ^ (p - 1)) (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact ((hc.pow m).mul
        (h.cy.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)))).mono
        Icc_subset_Ici_self
    rw [interior_Icc]
    intro r hr
    rw [(h.flux r hr.1 (fun t ht => hu t ⟨ht.1, ht.2.trans_lt hr.2⟩)).deriv]
    exact mul_pos (pow_pos (hs _ hr.1) _) (h.fpos _ (hu r ⟨hr.1.le, hr.2⟩))
  have hlt := hF (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR
  refine lt_of_le_of_ne (h.nonneg _ hR.le) ?_
  intro he
  simp [h.pole, ← he, Real.zero_rpow (sub_pos.mpr h.hp).ne'] at hlt

theorem derivative_left (hR : 0 < R) (hu : ∀ t ∈ Ico 0 R, 0 < U t) :
    HasDerivWithinAt U (-Y R) (Iic R) R := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 R) : HasDerivAt U (-Y x) x :=
    h.du _ hx.1 (fun t ht => hu t ⟨ht.1, ht.2.trans_lt hx.2⟩)
  have hm : Ioo 0 R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hR
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 R)
  · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · exact (h.cu R hR.le).mono (fun x hx => hx.1.le)
  · exact hm
  · have hy := (h.cy.continuousAt (Ici_mem_nhds hR)).tendsto.neg
    apply (hy.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hm] with x hx
    exact (hd x hx).deriv.symm

/-- The finite crossing alternative, with the derivative from inside
the positive branch. Only the radial ODE before crossing is used. -/
theorem alternative (hc : ContinuousOn S (Ici 0)) (hs : ∀ r > 0, 0 < S r) :
    Radial m p S f U Y ∨
    ∃ R > 0, U R = 0 ∧ (∀ r ∈ Ico 0 R, 0 < U r) ∧
      0 < Y R ∧ HasDerivWithinAt U (-Y R) (Iic R) R := by
  by_cases hpos : ∀ r ≥ 0, 0 < U r
  · exact Or.inl (h.entire hpos)
  right
  push Not at hpos
  obtain ⟨r, hr, hur⟩ := hpos
  let T := U ⁻¹' ({0} : Set ℝ) ∩ Ici 0
  have hT : IsClosed T := by
    obtain ⟨s, hs', he⟩ := continuousOn_iff_isClosed.mp h.cu {0} isClosed_singleton
    unfold T
    rw [he]
    exact hs'.inter isClosed_Ici
  have hzero (t : ℝ) (ht : 0 ≤ t) (hut : U t ≤ 0) : ∃ x ∈ T, x ≤ t := by
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' ht
      (h.cu.mono Icc_subset_Ici_self) (show (0:ℝ) ∈ Icc (U t) (U 0) from ⟨hut,h.initial.le⟩)
    exact ⟨x, ⟨he, hx.1⟩, hx.2⟩
  obtain ⟨x, hx, _⟩ := hzero r hr hur
  have hm := hT.isLeast_csInf ⟨x,hx⟩ ⟨0, fun _ hy => hy.2⟩
  have he : U (sInf T) = 0 := hm.1.1
  have ht : 0 < sInf T := lt_of_le_of_ne hm.1.2 (by
    intro hh
    rw [← hh] at he
    exact h.initial.ne' he)
  have hu (t : ℝ) (ht : t ∈ Ico 0 (sInf T)) : 0 < U t := by
    by_contra! hn
    obtain ⟨y, hy, hyt⟩ := hzero t ht.1 hn
    exact (not_le.mpr ht.2) ((hm.2 hy).trans hyt)
  exact ⟨sInf T, ht, he, hu, h.positive_speed hc hs ht hu, h.derivative_left ht hu⟩

end InitialBranch

/-- The case p ≥ n in Lemma 3.4 uses no growth assumption. -/
theorem InitialBranch.cross_of_dimension {m : ℕ} {p : ℝ} {f U Y : ℝ → ℝ}
    (h : InitialBranch m p id f U Y) (hdim : (m:ℝ) + 1 ≤ p) :
    ∃ R > 0, U R = 0 ∧ (∀ r ∈ Ico 0 R, 0 < U r) ∧
      0 < Y R ∧ HasDerivWithinAt U (-Y R) (Iic R) R := by
  exact (h.alternative continuousOn_id (fun _ hr => hr)).resolve_left
    (fun he => (not_le.mpr he.euclidean_subdimension) hdim)

end PLaplace
