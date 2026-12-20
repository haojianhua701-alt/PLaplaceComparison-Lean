module

public import GapPositive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}


/-- The first of the three growth regimes of Theorem 1.3. -/
def PolynomialRange (m : ℕ) (p : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
    (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)

theorem fast_polynomial (hm : 0 < m) (hp : 1 < p) (hk : 0 < k)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0)) (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : PolynomialRange m p f) : Fast m p k f := by
  obtain ⟨σ,L,hs,hd,hsu⟩ := hg
  intro a ha M
  obtain ⟨D,_,hD⟩ := Manuscript.lemma_3_5 (K := k) (L := L) hm hp hs hpos hfm
    (Or.inl ⟨hf,hd,ht⟩) hsu a ha M
  refine ⟨D,?_⟩
  intro U Y h hb R hR hz h₁ t ht' hts
  have h' : InitialBranch m p (weight k) f U Y := by
    rw [weight_hyperbolic hk]
    exact h
  obtain ⟨T,hT,hz',h₂,hspeed⟩ := (hD _ hb k ⟨hk.le,le_rfl⟩).2 U Y h' rfl
  have hr : R ≤ T := le_of_not_gt fun he => (h₁ T ⟨hT.le,he⟩).ne' hz'
  exact hspeed _ ⟨ht'.1,ht'.2.trans hr⟩ hts

variable {d : ℝ}

theorem power_H {s : ℝ} (hs : 0 < s) (p d : ℝ) :
    Scale.H (fun t => t ^ (p-1+d)) p s = s^d := by
  unfold Scale.H
  rw [← Real.rpow_sub hs,show p-1+d-(p-1)=d by ring]

theorem power_tail (hp : 1 < p) (hd : 0 < d)
    (hsub : p < (m:ℝ)+1 → d < ((m:ℝ)+1)*p/((m:ℝ)+1-p)-p) :
    PolynomialRange m p (fun s => s^(p-1+d)) := by
  refine ⟨0,p-1+d,le_rfl,?_,?_⟩
  · intro s hs
    rw [(Real.hasDerivAt_rpow_const (p := p-1+d) (Or.inl hs.ne')).deriv,
      Real.rpow_sub_one hs.ne']
    exact le_of_eq (by field_simp)
  · intro hn
    let q := ((m:ℝ)+1)*p/((m:ℝ)+1-p)
    refine ⟨?_,d,1,hd,hsub hn,le_rfl,?_⟩
    · intro s hs
      have hpd : 0 < p+d := by linarith
      have hq : p+d ≤ q := by unfold q; linarith [hsub hn]
      change s*s^(p-1+d) ≤ q * ∫ x in (0:ℝ)..s, x^(p-1+d)
      rw [integral_rpow (Or.inl (by linarith : -1 < p-1+d)),
        show p-1+d+1=p+d by ring,Real.zero_rpow hpd.ne',sub_zero,
        mul_comm s,← Real.rpow_add_one hs.ne',show p-1+d+1=p+d by ring,
        ← mul_div_assoc,le_div_iff₀ hpd,mul_comm _ (p+d)]
      exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hs.le _)
    · intro s t hs hst
      have ht := hs.trans_le hst
      rw [power_H ht,power_H hs,one_mul,Real.div_rpow ht.le hs.le]

theorem power_data (hp : 1 < p) (hd : 0 < d) :
    let g : ℝ → ℝ := fun s => s ^ (p-1+d)
    ContDiffOn ℝ 2 g (Ioi 0) ∧ (∀ s > 0, 0 < g s) ∧ MonotoneOn g (Ioi 0) ∧
    Tendsto (Scale.H g p) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (Scale.H g p) atTop atTop := by
  have hz : Tendsto (fun s : ℝ => s ^ d) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ => s ^ d) 0 :=
      continuousAt_id.rpow_const (Or.inr hd.le)
    simpa only [Real.zero_rpow hd.ne'] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  refine ⟨?_,fun _ hs => Real.rpow_pos_of_pos hs _,?_,?_,?_⟩
  · intro s hs
    exact (contDiffAt_id.rpow_const_of_ne (show s ≠ 0 from ne_of_gt hs)).contDiffWithinAt
  · intro s hs t _ hst
    exact Real.rpow_le_rpow (le_of_lt hs) hst (by linarith)
  · exact hz.congr' ((eventually_mem_nhdsWithin).mono fun _ hs => (power_H hs p d).symm)
  · exact (tendsto_rpow_atTop hd).congr'
      ((eventually_gt_atTop (0:ℝ)).mono fun _ hs => (power_H hs p d).symm)

end PLaplace.Phase.Slide
end
