module

public import PLaplaceComparison.LargeInitial
public import PLaplaceComparison.PositiveSource
public import PLaplaceComparison.Proposition410

@[expose] public section


/-!
# Large initial values

The height-dependent minimum tends to infinity precisely when every
prescribed bound holds at all points below the given height, eventually
in the central value. This formulation includes the first zero.
-/
namespace PLaplace
open Set Filter Topology Existence

theorem InitialBranch.change_source {m : ℕ} {p : ℝ} {S f g U Y : ℝ → ℝ}
    (h : InitialBranch m p S f U Y) (hc : ContinuousOn g (Ioi 0))
    (he : ∀ t > 0, g t = f t) : InitialBranch m p S g U Y := by
  refine ⟨h.hm,h.hp,h.initial,h.nonneg,h.pole,h.cu,h.cy,h.du,?_,?_,?_,hc⟩
  · intro r hr hu
    rw [he _ (hu _ (right_mem_Icc.mpr hr.le))]
    exact h.flux _ hr hu
  · intro s hs
    rw [he s hs]
    exact h.fpos _ hs
  intro s hs t ht hst
  rw [he s hs,he t ht]
  exact h.fmono hs ht hst

namespace Manuscript

/-- Lemma 3.5. In the second case the ratio inequality with exponent L
is the monotonicity of s^(-L) f(s) for the limiting source. -/
theorem lemma_3_5 {m : ℕ} {p σ L K : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p) (hs : 0 ≤ σ) (hf : ∀ t > 0, 0 < f t)
    (hmon : MonotoneOn f (Ioi 0))
    (ha : (ContDiffOn ℝ 2 f (Ioi 0) ∧ (∀ t > σ, t * deriv f t ≤ L * f t) ∧
      Tendsto (Scale.H f p) atTop atTop) ∨
      (K = 0 ∧ σ = 0 ∧ ContinuousOn f (Ioi 0) ∧ SourceLip f ∧
        ∀ x > 0, ∀ y ≥ x, f y / f x ≤ (y/x)^L))
    (hsub : p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)
    (a : ℝ) (_ha : 0 < a) (M : ℝ) :
    ∃ B > 0, ∀ b ≥ B, ∀ k ∈ Icc 0 K,
      (∃ U Y, InitialBranch m p (weight k) f U Y ∧ U 0 = b) ∧
      ∀ U Y, InitialBranch m p (weight k) f U Y → U 0 = b →
        ∃ R > 0, U R = 0 ∧ (∀ t ∈ Ico 0 R, 0 < U t) ∧
          ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t := by
  have input : ContinuousOn f (Ioi 0) ∧ SourceLip f ∧
      (∀ x > σ, ∀ y ≥ x, f y / f x ≤ (y/x)^L) ∧
      (Tendsto (Scale.H f p) atTop atTop ∨ K = 0) := by
    rcases ha with ⟨hc,hd,ht⟩|⟨hk,hz,hc,hl,hsc⟩
    · refine ⟨hc.continuousOn,Hyperbolic.sourceLip_of_c2 hc,?_,Or.inl ht⟩
      exact dilation_of_derivative hs hf (fun _ hx =>
        (hc.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioi.mem_nhds (hs.trans_lt hx))) hd
    exact ⟨hc,hl,by rwa [hz],Or.inr hk⟩
  obtain ⟨hc,hl,hsc,hh⟩ := input
  obtain ⟨g,hg,hgm,he,hint⟩ := positive_extension hf hmon hc
  have hgp (x : ℝ) (hx : 0 < x) : 0 < g x := by rw [he _ hx]; exact hf _ hx
  have hH (x : ℝ) (hx : 0 < x) : Scale.H g p x = Scale.H f p x := by
    unfold Scale.H
    rw [he _ hx]
  have hg' : TailControl g σ (max L 0) := by
    refine ⟨hs,le_max_right _ _,hg,hgp,hgm,sourceLip_congr he hl,?_⟩
    intro x hx y hy
    have hx' := hs.trans_lt hx
    rw [he _ (hx'.trans_le hy),he _ hx']
    exact (hsc x hx y hy).trans
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hx').mpr hy) (le_max_left _ _))
  have hsub' (hn : p < (m:ℝ)+1) : Subcritical g p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ := by
    obtain ⟨hpo,β,A,hβ,hβ',hA,hr⟩ := hsub hn
    refine ⟨?_,β,A,hβ,hβ',hA,?_⟩
    · intro s ht
      rw [he _ (hs.trans_lt ht),hint _ (hs.trans_lt ht)]
      exact hpo _ ht
    intro s t hx hy
    rw [hH _ (hs.trans_lt hx),hH _ ((hs.trans_lt hx).trans_le hy)]
    exact hr s t hx hy
  have ht : Tendsto (Scale.H g p) atTop atTop ∨ K = 0 := hh.imp_left (fun h =>
    h.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun x hx => (hH x hx).symm)))
  obtain ⟨B,hB,hall⟩ := eventually_fast hm hp hg' hsub' ht a M
  refine ⟨B,hB,?_⟩
  intro b hb k hk
  constructor
  · let d := Problem.ofData k b g hm hp hk.1 (hB.trans_le hb) hg hgp hgm
    exact ⟨d.U,d.Y,d.branch.change_source hc (fun t ht' => (he t ht').symm),d.initial⟩
  intro U Y h h0
  exact hall b hb k hk U Y (h.change_source (hg.mono Ioi_subset_Ici_self) he) h0

end Manuscript
end PLaplace
