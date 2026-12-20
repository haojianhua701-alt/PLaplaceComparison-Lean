module

public import NormalizedLimit
public import PerturbWindow
public import FlatExclusion
public import LocalControl

/-! # The uniform source bound on a manifold ball -/

@[expose] public section
noncomputable section
namespace PLaplace.Selection
open Set Filter Topology Metric PLaplace.Existence PLaplace.Continuation PLaplace.Phase.Slide

universe u

variable {m : ℕ} {p χ C a b L β A₀ : ℝ}

structure Sample (m : ℕ) (p χ C a b L A₀ β : ℝ) where
  X : Type u
  [metric : MetricSpace X]
  K : ℝ
  R : ℝ
  D : ℝ
  σ : ℝ
  u : X → ℝ
  G : X → ℝ
  f : ℝ → ℝ
  Ω : Set X
  y : X
  data : ManifoldData m p χ C a b K u G f Ω
  growth : TailControl f σ L
  smooth : ContDiffOn ℝ 1 f (Ioi 0)
  rad : 0 < R
  ric : 0 ≤ K
  low : 0 ≤ D
  sub : closedBall y R ⊆ Ω
  src : ∀ s ∈ Ioc 0 σ, factor f p s ≤ D
  ratio : ∀ s > σ, ∀ t ≥ s, Scale.H f p t / Scale.H f p s ≤ A₀*(t/s)^β
  pohoz : p < (m:ℝ)+1 → ∀ s > σ,
    s*f s ≤ (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x)

set_option maxHeartbeats 2300000 in
theorem no_bad_sequence (hm : 0 < m) (hp : 1 < p) (hχ : 1 < χ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hA₀ : 1 ≤ A₀)
    (hβ' : p < (m:ℝ)+1 → β < ((m:ℝ)+1)*p/((m:ℝ)+1-p)-p)
    (hforms : BallForms.{u} m p)
    (s : ℕ → Sample.{u} m p χ C a b L A₀ β)
    (hfail : Tendsto (fun j => radius (s j).R (s j).K (s j).D *
      factor (s j).f p ((s j).u (s j).y)) atTop atTop) : False := by
  let X (i : ℕ) := (s i).X
  let _ : ∀ i, MetricSpace (X i) := fun i => (s i).metric
  let ρ (i : ℕ) := radius (s i).R (s i).K (s i).D
  have hr (i : ℕ) : 0 < ρ i ∧ ρ i ≤ (s i).R / 8 ∧ ρ i * ((s i).K + (s i).D) ≤ 1/8 :=
    radius_bounds (s i).rad (s i).ric (s i).low
  have hdom (i : ℕ) : closedBall (s i).y (3*ρ i) ⊆ (s i).Ω :=
    (closedBall_subset_closedBall (by linarith [(hr i).1,(hr i).2.1] : 3*ρ i ≤ (s i).R)).trans
      (s i).sub
  obtain ⟨x,ℓ,A,hA,hpick,_,_,hκ,_,hcenter,_,_,hB,ψ,hψ,hσ,hball,g,hc,hmon,hl,_,hg,hg'⟩ :=
    compact_selection (Y := X) (U := fun i => (s i).u) (W := fun i => (s i).G)
      (κ := fun i => (s i).K) (F := fun i => (s i).f) (O := fun i => (s i).Ω)
      (τ := fun i => (s i).σ) (D := fun i => (s i).D) (ρ := ρ) (y₀ := fun i => (s i).y)
      hm hp hχ hC ha hb (fun i => (s i).data) (fun i => (s i).growth)
      (fun i => (hr i).1) (fun i => (s i).ric) (fun i => (s i).low)
      (fun i => (hr i).2.2.trans (by norm_num)) hdom (fun i => (s i).src)
      hβ hA₀ (fun i => (s i).ratio) hfail
  let F (j : ℕ) := (s (ψ j)).f
  let H (j : ℕ) := (s (ψ j)).u (x (ψ j))
  let μ (j : ℕ) := factor (F j) p (H j)
  let κ (j : ℕ) := (s (ψ j)).K
  let Z (j : ℕ) := X (ψ j)
  let o : ∀ j, Z j := fun j => x (ψ j)
  let V : ∀ j, Z j → ℝ × ℝ := fun j => scaledPair (fun i => (s i).u)
    (fun i => (s i).G) x (fun i => factor (s i).f p ((s i).u (x i))) (ψ j)
  have ht (j : ℕ) : TailControl (F j) (s (ψ j)).σ L := (s _).growth
  have hH (j : ℕ) : 0 < H j := (hpick _).val
  have hμ (j : ℕ) : 0 < μ j := factor_pos (hH j) (ht j).hp
  have hlim (y : ℝ) (hy : 0 < y) :
      Tendsto (fun j => normalized (F j) (H j) y) atTop (𝓝 (g y)) :=
    hg'.tendsto_at hy
  have hscale := limit_growth ht hH hσ hg hlim
  have hsub (hpn : p < (m:ℝ)+1) :
      Subcritical g p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) 0 := by
    exact limit_subcritical ht hH hσ hg hlim hβ (hβ' hpn) hA₀
      (fun i => (s (ψ i)).pohoz hpn)
      (fun i y z hy hz => (s (ψ i)).ratio y hy z hz)
  obtain ⟨d,hd,hf,hk,c,hc',hi,hs⟩ := subcritical_window hm hp hc hg hmon hl hscale hsub one_pos A
  let D (j : ℕ) := Problem.ofData d.k 1 (normalized (F j) (H j))
    hm hp hk.le one_pos (normalized_cont (hH j) (ht j).hc) (normalized_pos (hH j) (ht j).hp)
      (normalized_mono (hH j) ((ht j).hp _ (hH j)) (ht j).hm)
  have hconv : Problem.Converges D d := by
    refine ⟨tendsto_const_nhds,?_,?_⟩
    · rw [hd]
      exact tendsto_const_nhds
    intro y hy
    rw [hf]
    exact hlim _ hy
  have hsm (j : ℕ) : ContDiffOn ℝ 1 (F j) (Ioi 0) := (s _).smooth
  refine exclude_flat (X := Z) (o := o) (μ := μ) (κ := κ) (V := V) (C := A) (c := c)
    ?_ hconv (by rw [hf]; exact hl) (normalize_c1 hH hsm)
    (bound_derivatives ht hH hσ hsm) hk (fun _ => rfl) hμ (fun i => (s (ψ i)).ric)
    (hκ.comp hψ.tendsto_atTop) ?_ ?_ ?_ ?_ ?_ hforms
  · rw [hd]
    exact hball
  · rw [hd]
    exact hc'
  · rw [hd]
    exact hi
  · rw [hd,Real.one_rpow,mul_one]
    exact hs
  · rw [hd]
    exact (tendsto_const_nhds (x := (1:ℝ))).congr'
      (Eventually.of_forall fun i => (hcenter (ψ i)).symm)
  intro r hr'
  obtain ⟨N,hN⟩ := hB r hr'
  exact ⟨N,hψ.tendsto_atTop.eventually hN⟩

/-- The radius and sample can vary simultaneously. The only comparison
data are tests on single balls and their local coordinate realizations. -/
theorem proposition_3_10 (hm : 0 < m) (hp : 1 < p) (hχ : 1 < χ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hA₀ : 1 ≤ A₀) (L : ℝ)
    (hβ' : p < (m:ℝ)+1 → β < ((m:ℝ)+1)*p/((m:ℝ)+1-p)-p)
    (hforms : BallForms.{u} m p) :
    ∃ Q > 0, CenterControl.{u} m p χ C a b L A₀ β Q := by
  let P := Sample.{u} m p χ C a b L A₀ β
  let W (i : P) := factor i.f p (i.u i.y)
  suffices ∃ Q > 0, ∀ i : P, W i ≤ Q * (i.R⁻¹+i.K+i.D) by
    obtain ⟨Q,hQ,hctrl⟩ := this
    refine ⟨Q,hQ,?_⟩
    intro X hX K R D σ u G f Ω y h ht hd hr hk hD hsub hlo hratio hpo
    exact hctrl ⟨X,K,R,D,σ,u,G,f,Ω,y,h,ht,hd,hr,hk,hD,hsub,hlo,hratio,hpo⟩
  by_contra hn
  obtain ⟨s,hs⟩ := failure_sequence (fun i : P => i.R) (fun i => i.K)
    (fun i => i.D) W (fun i => i.rad) (fun i => i.ric) (fun i => i.low) hn
  exact no_bad_sequence hm hp hχ hC ha hb hβ hA₀ hβ' hforms s hs

end PLaplace.Selection
end
