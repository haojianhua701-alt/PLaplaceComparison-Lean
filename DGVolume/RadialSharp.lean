module

public import RadialContact
public import RadialOrder

@[expose] public section

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {l d : ℝ}


/-- Restriction of the sharp comparison and rigidity to the entire
positive radial class. At a zero-speed point this includes equality at
the pole. The two-point estimate is stated for ordered radii. -/
theorem radial_sharp (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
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
      (m:ℝ)+1 < p) :
    let b := sSup (admissible m p f K)
    ∃ V Z, Radial m p (S K) f V Z ∧ V 0 = b ∧
      StrictAntiOn V (Ici 0) ∧ Tendsto V atTop (𝓝 0) ∧
      ∀ U Y, Radial m p (S K) f U Y →
        (∀ r ≥ 0, U r ≤ b ∧ Y r ≤ Slide.speed V Z (U r)) ∧
        (∀ x ≥ 0, ∀ y ≥ x, 0 ≤ radius V (U y) - radius V (U x) ∧
          radius V (U y) - radius V (U x) ≤ y - x) ∧
        (∀ r ≥ 0, U r = b ↔ r = 0 ∧ EqOn U V (Ici 0)) ∧
        (∀ r ≥ 0, Y r = Slide.speed V Z (U r) ↔
          EqOn U V (Ici 0) ∧ EqOn Y Z (Ici 0)) := by
  obtain ⟨hmax,hcmp⟩ := radial_order hm hp hK hf hpos hfm hlim hle hO ht hg
  obtain ⟨V,Z,g,hV⟩ := hmax.1
  rw [weight_hyperbolic hK] at g
  refine ⟨V,Z,g,hV,decreasing g hK,tendsto_zero g hK,?_⟩
  intro U Y h
  have hq := hcmp _ _ g hV _ _ h
  have h0 := (hq 0 le_rfl).1
  have hs (t : ℝ) (ht : 0 ≤ t) : Y t ≤ Z (radius V (U t)) := by
    have hu := (hq _ ht).2
    rwa [Slide.speed,ite_eq_right (h.pos _ ht).ne'] at hu
  have hl := sourceLip_of_c2 hf
  refine ⟨fun r hr => ⟨(hq _ hr).1.trans_eq hV,(hq _ hr).2⟩,?_,?_,?_⟩
  · exact fun _ hx _ hy => radius_distance h g hK h0 hs hx hy
  · intro r hr
    constructor
    · intro he
      have hr' : r = 0 := by
        rcases hr.eq_or_lt with hr'|hr'
        · exact hr'.symm
        exact (((decreasing h hK le_rfl hr hr').trans_le h0).ne (he.trans hV.symm)).elim
      subst r
      exact ⟨rfl,(radial_uniqueness h g hK hl (he.trans hV.symm)).1⟩
    rintro ⟨rfl,hu⟩
    exact (hu (show (0:ℝ) ∈ Ici 0 from le_rfl)).trans hV
  intro r hr
  constructor
  · intro he
    rw [Slide.speed,ite_eq_right (h.pos _ hr).ne'] at he
    exact radial_uniqueness h g hK hl (contact_initial h g hK h0 hs hr he)
  rintro ⟨hu,hy⟩
  rw [hu hr,hy hr,speed_value g hK hr]

end PLaplace.Manuscript
end
