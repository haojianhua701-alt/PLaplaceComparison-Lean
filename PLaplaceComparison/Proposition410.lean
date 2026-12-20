module

public import PLaplaceComparison.MaximalSlope
public import PLaplaceComparison.Phase
public import PLaplaceComparison.Nearby
public import PLaplaceComparison.EndpointBarrier

@[expose] public section


/-!
# Proposition 4.10 on the extremal radial solution

The two limits determine boundary behavior, and the least radial
constant is the supremum of the actual logarithmic derivative.
The extension to other manifolds requires the global comparison.
-/

namespace PLaplace.Hyperbolic
open Set Filter Topology Flux
noncomputable section

variable {m : ℕ} {p K l : ℝ} {f U Y : ℝ → ℝ}
variable (h : Radial m p (S K) f U Y)

include h

theorem abs_deriv_eq {t : ℝ} (ht : 0 < t) : |deriv U t| = Y t := by
  rw [(h.du _ ht).deriv,abs_neg,abs_of_nonneg (h.nonneg _ ht.le)]

/-- The logarithmic gradient bound is finite and sharp among points
of the radial solution itself. -/
theorem radial_best_constant {α : ℝ}
    (hlim : Tendsto (fun t => Y t / U t) atTop (𝓝 α)) :
    IsLeast {B : ℝ | ∀ t > 0, |deriv U t| / U t ≤ B}
      (sSup ((fun t => |deriv U t| / U t) '' Ioi (0:ℝ))) := by
  let z (t : ℝ) := Y t / U t
  let E := (fun t => |deriv U t| / U t) '' Ioi (0:ℝ)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (gt_mem_nhds (lt_add_one α))))
  have hr : 0 < R := (hR R le_rfl).1
  have hcont : ContinuousOn z (Icc 0 R) :=
    (h.cy.div h.cu (fun x hx => (h.pos _ hx).ne')).mono Icc_subset_Ici_self
  obtain ⟨x,hx,hxm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le) hcont
  have hb : BddAbove E := by
    refine ⟨max (z x) (α+1),?_⟩
    rintro _ ⟨t,ht,rfl⟩
    change |deriv U t| / U t ≤ max (z x) (α+1)
    rw [abs_deriv_eq h ht]
    rcases le_total t R with hl | hl
    · exact (hxm ⟨le_of_lt ht, hl⟩).trans (le_max_left _ _)
    exact (le_of_lt (hR t hl).2).trans (le_max_right _ _)
  have hn : E.Nonempty := ⟨_,1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩
  refine ⟨fun t ht => le_csSup hb ⟨t,ht,rfl⟩,?_⟩
  intro B hB
  apply csSup_le hn
  rintro _ ⟨t,ht,rfl⟩
  exact hB t ht

/-- The pole limit in terms of the ordinary derivative. -/
theorem radial_pole_limit (hk : 0 < K) :
    Tendsto (fun r => |deriv U r| ^ p / (U 0 - U r)) (𝓝[>] 0)
      (𝓝 (p * f (U 0) / (((m:ℝ)+1)*(p-1)))) := by
  rw [mul_div_right_comm]
  apply (Phase.pole_ratio h hk).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_deriv_eq h ht]

/-- The limits and optimal radial constant in Proposition 4.10. Maximality
is exactly the defining property of the central height b_K. -/
theorem proposition_4_10_radial (hk : 0 < K) (hl : 0 ≤ l)
    (hf : ContinuousOn f (Ici 0)) (hfm : MonotoneOn f (Ici 0)) (hL : SourceLip f)
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hmax : ∀ V Z : ℝ → ℝ, Radial m p (S K) f V Z → V 0 ≤ U 0) :
    ∃ α : ℝ, IsGreatest {x : ℝ | 0 ≤ x ∧
      l + (p-1) * x^p - (m:ℝ)*K*x^(p-1) = 0} α ∧
      Tendsto (fun t => |deriv U t| / U t) atTop (𝓝 α) ∧
      Tendsto (fun r => |deriv U r| ^ p / (U 0 - U r)) (𝓝[>] 0)
        (𝓝 (p * f (U 0) / (((m:ℝ)+1)*(p-1)))) ∧
      IsLeast {B : ℝ | ∀ t > 0, |deriv U t| / U t ≤ B}
        (sSup ((fun t => |deriv U t| / U t) '' Ioi (0:ℝ))) := by
  obtain ⟨α,hα,ht⟩ := maximal_slope h hk hl hlim hle hmax (nearby h hk hf hfm hL)
  refine ⟨α,hα,?_,radial_pole_limit h hk,radial_best_constant h ht⟩
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  rw [abs_deriv_eq h ht']

omit h in
theorem sourceLip_of_c2 {g : ℝ → ℝ} (hc : ContDiffOn ℝ 2 g (Ioi 0)) : SourceLip g := by
  intro a b ha hab
  have hs : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  have hd : ContinuousOn (deriv g) (Ioi 0) :=
    hc.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) (hd.norm.mono hs)
  have hder (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ g x :=
    (hc.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds (hs hx))
  refine ⟨‖deriv g t‖,norm_nonneg _,?_⟩
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    hder (fun _ hx => hmax hx) hy hx

omit h in
private theorem congr_source {V Z g : ℝ → ℝ}
    (h : Radial m p (S K) f V Z) (heq : ∀ x > 0, f x = g x) :
    Radial m p (S K) g V Z := by
  refine ⟨h.hm,h.hp,h.pos,h.nonneg,h.pole,h.cu,h.cy,h.du,?_,?_,?_,?_⟩
  · intro t ht
    rw [← heq _ (h.pos _ ht.le)]
    exact h.flux t ht
  · intro x hx
    rw [← heq _ hx]
    exact h.fpos _ hx
  · intro x hx y hy hxy
    rw [← heq _ hx,← heq _ hy]
    exact h.fmono hx hy hxy
  exact h.fc.congr (fun _ hx => (heq _ hx).symm)

/-- The positive-source assumptions from Theorem 1.3 suffice. In particular,
the value of f at zero is arbitrary, and the compact Lipschitz estimate
follows from its C² regularity on the open positive half-line. -/
theorem proposition_4_10_positive_source (hk : 0 < K) (hl : 0 ≤ l)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hmax : ∀ V Z : ℝ → ℝ, Radial m p (S K) f V Z → V 0 ≤ U 0) :
    ∃ α : ℝ, IsGreatest {x : ℝ | 0 ≤ x ∧
      l + (p-1) * x^p - (m:ℝ)*K*x^(p-1) = 0} α ∧
      Tendsto (fun t => |deriv U t| / U t) atTop (𝓝 α) ∧
      Tendsto (fun r => |deriv U r| ^ p / (U 0 - U r)) (𝓝[>] 0)
        (𝓝 (p * f (U 0) / (((m:ℝ)+1)*(p-1)))) ∧
      IsLeast {B : ℝ | ∀ t > 0, |deriv U t| / U t ≤ B}
        (sSup ((fun t => |deriv U t| / U t) '' Ioi (0:ℝ))) := by
  have hg : Radial m p (S K) (extend_source f) U Y :=
    congr_source h (fun _ hx => (extend_source_pos hx).symm)
  obtain ⟨hgc,hgm⟩ := extend_source_data h.hp h.fc h.fpos h.fmono hlim
  have hgl : SourceLip (extend_source f) := by
    intro a b ha hab
    obtain ⟨C,hC,hL⟩ := sourceLip_of_c2 hf a b ha hab
    refine ⟨C,hC,?_⟩
    intro x hx y hy
    rw [extend_source_pos (ha.trans_le hx.1),extend_source_pos (ha.trans_le hy.1)]
    exact hL x hx y hy
  have hglim : Tendsto (fun s => extend_source f s / s^(p-1)) (𝓝[>] 0) (𝓝 l) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [extend_source_pos (show 0 < s from hs)]
  have hconcl := proposition_4_10_radial hg hk hl hgc hgm hgl hglim hle
    (fun V Z hV => hmax V Z (congr_source hV (fun _ hx => extend_source_pos hx)))
  rw [extend_source_pos (h.pos 0 le_rfl)] at hconcl
  exact hconcl

end
end PLaplace.Hyperbolic
