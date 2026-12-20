module

public import AllSlopes

@[expose] public section

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}

/-- Realization in the scalar optimization in Theorem 1.7. The variable
y is the squared speed relative to the maximal profile, at a fixed
positive model radius. No hypothesis on which slopes occur is used. -/
theorem radial_extrema (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p) 
    (he : ∀ s > 0, 0 < elasticity f p s)
    (hem : AntitoneOn (elasticity f p) (Ioi 0))
    (hp' : 2 < p) {V Z : ℝ → ℝ} (g : Radial m p (S K) f V Z)
    (hV : V 0 = sSup (admissible m p f K)) {t a : ℝ} (ht' : 0 < t) (ha : 0 < a) (b : ℝ) :
    let X := slopes m p K f (V t) ∩ Ioi 0
    let w := fun u : X => ((u:ℝ) / Z t)^2
    Set.range w = Ioc 0 1 ∧
    IsLeast (Set.range (fun u => Conformal.sphere p a b (w u)))
      (Conformal.sphere p a b (Conformal.minimizer p a b)) ∧
    ((∀ u, 0 ≤ Conformal.sphere p a b (w u)) ↔ 2 * b ≤ p * a) ∧
    ¬ BddBelow (Set.range (fun u => Conformal.ball p a b (w u))) := by
  let X := slopes m p K f (V t) ∩ Ioi 0
  let w := fun u : X => ((u:ℝ) / Z t)^2
  have hZ := speed_pos g hK ht'
  have hs := (lemma_5_2 hm hp hK hf hpos hfm hlim hle hO ht hg he hem).2.2
    _ _ g hV (V t) ⟨g.pos _ ht'.le,((decreasing g hK).antitoneOn le_rfl ht'.le ht'.le).trans_eq hV⟩
  rw [speed_value g hK ht'.le] at hs
  have hw (x : X) : 0 < w x ∧ w x ≤ 1 := by
    have hx := x.property.1
    rw [hs] at hx
    have hl' := div_pos (show 0 < (x:ℝ) from x.property.2) hZ
    exact ⟨pow_pos hl' _,pow_le_one₀ hl'.le ((div_le_one hZ).mpr hx.2)⟩
  have hreal (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) : ∃ x, w x = y ∧ (0:ℝ) = 0 := by
    have hmul := mul_pos (Real.sqrt_pos.mpr hy) hZ
    have hle : Real.sqrt y * Z t ≤ Z t := mul_le_of_le_one_left hZ.le
      (Real.sqrt_le_one.mpr hy')
    have hx : Real.sqrt y * Z t ∈ X := by
      unfold X
      rw [hs]
      exact ⟨⟨hmul.le,hle⟩,hmul⟩
    refine ⟨⟨_,hx⟩,?_,rfl⟩
    dsimp only [w]
    rw [mul_div_cancel_right₀ _ hZ.ne',Real.sq_sqrt hy.le]
  have h₁ := Conformal.attained_hemisphere_bound (b := b) hp' ha w (fun _ => 0)
    hw (fun _ => le_rfl) hreal
  have h₂ := Conformal.attained_ball_unbounded (b := b) hp' ha w (fun _ => 0) hreal
  simp only [zero_add] at h₁ h₂
  refine ⟨?_,h₁.1,h₁.2,h₂⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact hw x
  intro y hy
  obtain ⟨x,hx,_⟩ := hreal y hy.1 hy.2
  exact ⟨x,hx⟩

end PLaplace.Manuscript
end
