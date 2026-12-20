module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Contact and propagation, Sections 3 and 4

The metric part of the pole argument uses only comparison, the boundary
minimum estimate and a minimizing segment. No smoothness of the distance
function at the pole is assumed.
-/

open Set Filter Topology

namespace PLaplace.Contact

/-- Continuation in the central height parameter in Lemma 3.7. -/
theorem continue_lt_one {Q : ℝ → ℝ} {a D : ℝ}
    (hc : ContinuousOn Q (Ioc a D))
    (hD : Q D < 1) (havoid : ∀ x ∈ Ioc a D, Q x ≠ 1)
    {b : ℝ} (hb : b ∈ Ioc a D) : Q b < 1 := by
  by_contra! h
  have hsub : Icc b D ⊆ Ioc a D := fun _ hx => ⟨hb.1.trans_le hx.1, hx.2⟩
  obtain ⟨x, hx, hval⟩ :=
    intermediate_value_Icc' hb.2 (hc.mono hsub) (show (1 : ℝ) ∈ Icc (Q D) (Q b) from ⟨hD.le, h⟩)
  exact havoid x (hsub hx) hval

/-- The sign that rules out a contact at a strict curvature gap.
The two inputs describe the tangential square and Ricci excess. -/
theorem strict_gap {k K n sq ric : ℝ} (hn : 1 < n)
    (hK : 0 ≤ K) (hk : K < k) (hsq : 0 ≤ sq) (hr : 0 ≤ ric) :
    0 < sq + ric + (n - 1) * (k^2 - K^2) := by
  have hp : 0 < k^2 - K^2 := by nlinarith
  exact add_pos_of_nonneg_of_pos (add_nonneg hsq hr) (mul_pos (sub_pos.mpr hn) hp)

/-- Equality in the contact identity forces both nonnegative defects to vanish. -/
theorem defects_vanish {sq ric : ℝ} (hsq : 0 ≤ sq) (hr : 0 ≤ ric)
    (h : sq + ric ≤ 0) : sq = 0 ∧ ric = 0 := by
  constructor <;> linarith

variable {X : Type*} [MetricSpace X]

/-- A comparison of the inverse variable is saturated all along a
minimizing segment when its endpoints realize the comparison. -/
theorem segment_saturation {v : X → ℝ} {γ : ℝ → X} {R : ℝ}
    (hcomp : ∀ x y, |v x - v y| ≤ dist x y)
    (ho : v (γ 0) = 0) (he : v (γ R) = R)
    (hseg : ∀ t ∈ Icc (0 : ℝ) R, dist (γ t) (γ 0) ≤ t ∧ dist (γ R) (γ t) ≤ R - t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R) : v (γ t) = t := by
  obtain ⟨h₁,h₂⟩ := hseg t ht
  have a := (le_abs_self _).trans ((hcomp (γ t) (γ 0)).trans h₁)
  have b := (le_abs_self _).trans ((hcomp (γ R) (γ t)).trans h₂)
  linarith

/-- Lemma 4.5, from the pole and boundary estimate to a regular equality point.
Here G is the gradient norm, I the radial integral, and γ ends at the
minimum of u on the sphere. The directional derivative estimate is needed
only at the given interior time. -/
theorem pole_to_regular {u v G : X → ℝ} {U : ℝ → ℝ} {γ : ℝ → X} {R I t : ℝ}
    (hcomp : ∀ x y, |v x - v y| ≤ dist x y)
    (hu : ∀ x, u x = U (v x)) (hpos : ∀ x, 0 ≤ v x)
    (hU : StrictAntiOn U (Ici 0))
    (ho : v (γ 0) = 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) R, dist (γ s) (γ 0) ≤ s ∧ dist (γ R) (γ s) ≤ R - s)
    (hball : I ≤ u (γ 0) - u (γ R)) (hint : I = U 0 - U R)
    (ht : t ∈ Ioo (0 : ℝ) R)
    (hder : deriv U t < 0)
    (hdir : |deriv (u ∘ γ) t| ≤ G (γ t))
    (hgrad : G (γ t) ≤ -deriv U (v (γ t))) :
    v (γ t) = t ∧ 0 < G (γ t) ∧ G (γ t) = -deriv U t := by
  have hR := ht.1.trans ht.2
  have he : v (γ R) = R := by
    have hd := (hseg R ⟨hR.le, le_rfl⟩).1
    have hle := (le_abs_self _).trans ((hcomp (γ R) (γ 0)).trans hd)
    rw [ho, sub_zero] at hle
    refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
    have hh := hU (show v (γ R) ∈ Ici 0 from hpos _) (show R ∈ Ici 0 from hR.le) hlt
    rw [hu, hu, ho, hint] at hball
    linarith
  have hsat := segment_saturation hcomp ho he hseg (Ioo_subset_Icc_self ht)
  have heq : (u ∘ γ) =ᶠ[𝓝 t] U := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hu _).trans (congrArg U (segment_saturation hcomp ho he hseg (Ioo_subset_Icc_self hs)))
  rw [heq.deriv_eq, abs_of_neg hder] at hdir
  rw [hsat] at hgrad
  exact ⟨hsat, (neg_pos.mpr hder).trans_le hdir, le_antisymm hgrad hdir⟩

/-- The open-and-closed step of Lemma 4.6 on a connected regular component.
Local propagation, proved analytically by the strong minimum principle in
the paper, is an explicit hypothesis. -/
theorem propagate {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {w : Y → ℝ} (hw : Continuous w) (hloc : ∀ x, w x = 1 → ∀ᶠ y in 𝓝 x, w y = 1)
    (hex : ∃ x, w x = 1) (y : Y) : w y = 1 := by
  have hopen : IsOpen {x | w x = 1} := isOpen_iff_mem_nhds.mpr fun x hx => hloc x hx
  have hclosed : IsClosed {x | w x = 1} := isClosed_eq hw continuous_const
  have hall := IsClopen.eq_univ (show IsClopen {x | w x = 1} from ⟨hclosed,hopen⟩)
    (show {x | w x = 1}.Nonempty from hex)
  exact (show y ∈ {x | w x = 1} by rw [hall]; exact mem_univ y)

end PLaplace.Contact
