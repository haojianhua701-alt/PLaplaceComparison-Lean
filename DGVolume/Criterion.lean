module

public import CriterionTests
public import CriterionSource
public import CriticalProfile

@[expose] public section

/-! # The necessity direction in Theorem 1.2

The two violations are witnessed by a single positive C¹ weak solution
on a Euclidean ball. The source need not have been defined continuously
at the origin. The differential growth bound is not needed here.
-/
noncomputable section
namespace PLaplace.Euclidean
open Set Metric MeasureTheory CriticalBubble InitialBranch InnerProductSpace
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {p C R : ℝ} {f g U Y : ℝ → ℝ}

theorem branch_congr (h : InitialBranch (n-1) p id g U Y) (he : EqOn f g (Ioi 0)) :
    InitialBranch (n-1) p id f U Y := by
  refine ⟨h.hm,h.hp,h.initial,h.nonneg,h.pole,h.cu,h.cy,h.du,?_,?_,?_,h.fc.congr he⟩
  · intro r hr hu
    rw [he (hu r (right_mem_Icc.mpr hr.le))]
    exact h.flux r hr hu
  · intro s hs
    rw [he hs]
    exact h.fpos _ hs
  · intro x hx y hy hxy
    rw [he hx,he hy]
    exact h.fmono hx hy hxy

variable (μ : Measure E) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ E = n)

include hdim

theorem criterion_counterexample (hp : 1 < p) (hn : p < (n:ℝ))
    (hc : ContDiffOn ℝ 2 f (Ioi 0)) (hf : ∀ s > 0, 0 < f s)
    (hm : MonotoneOn f (Ioi 0))
    (hg : ∀ s > 0, s * f s ≤ ((n:ℝ)*p/((n:ℝ)-p)) * (∫ t in (0:ℝ)..s, f t))
    (hng : ¬ Scale.DilationGap (fun s => ∫ t in (0:ℝ)..s, f t) ((n:ℝ)*p/((n:ℝ)-p)))
    (C : ℝ) :
    ∃ R > 0, ∃ U : ℝ → ℝ, BallSolution μ p f (2*R) (fun x : E => U ‖x‖) ∧
      C/R < Scale.H f p (U 0) ^ (1/p) ∧
      ∃ x ∈ ball (0:E) R, C/R < ‖grad (fun z => Real.log (U ‖z‖)) x‖ := by
  have hn1 : 1 < n := by exact_mod_cast hp.trans hn
  have hq : 1 < (n:ℝ)*p/((n:ℝ)-p) := by
    rw [lt_div_iff₀ (sub_pos.mpr hn)]
    nlinarith [show (0:ℝ) < n by linarith]
  obtain ⟨g,he,hgc,hgm,hl,hpr⟩ := criterion_source hc hf hm hg
  obtain ⟨T,hT,hCT,b,hb,e,hek,heb,hef,hpos,hc'⟩ :=
    select_normalized hq hgc hgm hpr hng (power_sourceLip _) (profile_branch hp hn)
      (profile_zero n 1 1 hp) (fun _ hr => profile_pos hp hn zero_lt_one zero_lt_one hr) C
  obtain ⟨U,Y,h,R,hR,hU,h0,r,hr,hb'⟩ := unscale_test hp (by omega : 0 < n-1)
    hgc hgm hpr.pos hl hT hCT hb e hek heb hef hpos hc'
  have h' := branch_congr h he
  have hn' : Module.finrank ℝ E = n-1+1 := by omega
  refine ⟨R,hR,U,ball_solution μ hn' h' hR hU,?_,?_⟩
  · rw [Scale.H,he h.initial,div_lt_iff₀ hR,mul_comm]
    exact h0
  have : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  let x := r • (‖v‖⁻¹ • v)
  have hx : ‖x‖ = r := by
    unfold x
    rw [norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg hr.1.le,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),mul_one]
  refine ⟨x,mem_ball_zero_iff.mpr (hx.trans_lt hr.2),?_⟩
  have hu := hU r ⟨hr.1.le,by linarith [hr.2]⟩
  have hd := h.radial_fderiv hR hU (x := x) (mem_ball_zero_iff.mpr (by rw [hx]; linarith [hr.2]))
  have ht : ‖innerSL ℝ (field Y x)‖ = ‖field Y x‖ := (toDual ℝ E).norm_map _
  rw [norm_grad,(hd.log (by rw [hx];exact hu.ne')).fderiv,norm_smul,ht,h.field_norm,
      hx,norm_inv,Real.norm_of_nonneg hu.le,mul_comm,← div_eq_mul_inv, div_lt_div_iff₀ hR hu]
  rwa [mul_comm (Y r)]

/-- Either part (i) or part (ii), even restricted to radial tests, implies
the uniform strict dilation inequality (iv). -/
theorem theorem_1_2_necessity (hp : 1 < p) (hn : p < (n:ℝ))
    (hc : ContDiffOn ℝ 2 f (Ioi 0)) (hf : ∀ s > 0, 0 < f s)
    (hm : MonotoneOn f (Ioi 0))
    (hg : ∀ s > 0, s * f s ≤ ((n:ℝ)*p/((n:ℝ)-p)) * (∫ t in (0:ℝ)..s, f t))
    (hest : ∀ R > 0, ∀ U : ℝ → ℝ, BallSolution μ p f (2*R) (fun x : E => U ‖x‖) →
      (∀ x ∈ ball (0:E) R, ‖grad (fun z => Real.log (U ‖z‖)) x‖ ≤ C/R) ∨
      Scale.H f p (U 0) ^ (1/p) ≤ C/R) :
    ∃ τ θ : ℝ, 1 < τ ∧ 0 < θ ∧ θ < 1 ∧ ∀ s > 0, (∫ t in (0:ℝ)..(τ*s), f t) ≤
      θ * τ ^ ((n:ℝ)*p/((n:ℝ)-p)) * ∫ t in (0:ℝ)..s, f t := by
  by_contra hng
  obtain ⟨R,hR,U,hu,h0,x,hx,hx'⟩ := criterion_counterexample μ hdim hp hn hc hf hm hg hng C
  exact (hest R hR U hu).elim (fun h => hx'.not_ge (h x hx)) h0.not_ge

end PLaplace.Euclidean
end
