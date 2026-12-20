module

public import RadialOrder

@[expose] public section

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {l d : ℝ}

/-- The optimal constants in Corollary 1.1 and Proposition 4.10 when
the competitors run through all entire positive radial solutions at K.
The maximal solution and the two sharp coefficients are obtained from
the data. We use the continuous speed, including its value at the pole. -/
theorem radial_constants (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hl : 0 ≤ l) (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p) :
    let b := sSup (admissible m p f K)
    let c := p / (((m:ℝ)+1)*(p-1))
    ∃ V Z, Radial m p (S K) f V Z ∧ V 0 = b ∧
    IsLeast {a : ℝ | ∀ U Y, Radial m p (S K) f U Y →
      ∀ r ≥ 0, Y r ^ p ≤ a * (∫ s in U r..b, f s)} c ∧
    (∀ U Y, Radial m p (S K) f U Y → ∀ r ≥ 0,
      (Y r ^ p = c * (∫ s in U r..b, f s) ↔ U 0 = b ∧ r = 0)) ∧
    IsLeast {a : ℝ | ∀ U Y, Radial m p (S K) f U Y →
      ∀ r > 0, Y r / U r ≤ a} (sSup ((fun t => |deriv V t| / V t) '' Ioi (0:ℝ))) := by
  obtain ⟨V,Z,g,h0,_,_,_,_,hlog⟩ :=
    extremal_limits hm hp hK hf hpos hfm hlim hl hle hO ht hg
  have hcmp := (radial_order hm hp hK hf hpos hfm hlim hle hO ht hg).2 V Z g h0
  let c := p / (((m:ℝ)+1)*(p-1))
  have haux (U Y : ℝ → ℝ) (h : Radial m p (S K) f U Y) (r : ℝ) (hr : 0 ≤ r) :
      Y r ^ p ≤ c * (∫ s in U r..V 0, f s) ∧
      (Y r ^ p = c * (∫ s in U r..V 0, f s) ↔ U 0 = V 0 ∧ r = 0) := by
    obtain ⟨hu,hY⟩ := hcmp _ _ h _ hr
    have hs := phase_integral g hK (s := U r) ⟨h.pos _ hr,hu⟩
    rw [Slide.speed,ite_eq_right (h.pos _ hr).ne'] at hY
    have hp' := zero_lt_one.trans hp
    have he : Y r ^ p ≤ P V Z p (U r) := Real.rpow_le_rpow (h.nonneg _ hr) hY hp'.le
    refine ⟨he.trans hs.1,?_⟩
    constructor
    · intro hEq
      have hx := hs.2.mp (hs.1.antisymm (hEq.ge.trans he))
      have ht : r = 0 := by
        by_contra hne
        exact ((decreasing h hK le_rfl hr (lt_of_le_of_ne hr (Ne.symm hne))).trans_le
          (hcmp _ _ h 0 le_rfl).1).ne hx
      exact ⟨ht ▸ hx,ht⟩
    rintro ⟨he',rfl⟩
    rw [h.pole,Real.zero_rpow hp'.ne',he',intervalIntegral.integral_same,mul_zero]
  refine ⟨V,Z,g,h0,⟨?_,?_⟩,?_,⟨?_,?_⟩⟩
  · intro U Y h r hr
    rw [← h0]
    exact (haux _ _ h _ hr).1
  · intro a ha
    apply (optimal_integral_coefficient g hK).2
    intro r hr
    rw [abs_deriv_eq g hr,h0]
    exact ha _ _ g _ hr.le
  · intro U Y h r hr
    rw [← h0]
    exact (haux _ _ h _ hr).2
  · intro U Y h r hr
    obtain ⟨_,hY⟩ := hcmp _ _ h _ hr.le
    have hlt := (decreasing h hK le_rfl hr.le hr).trans_le (hcmp _ _ h _ le_rfl).1
    have ht := radius_pos ⟨h.pos _ hr.le,hlt⟩ g.cu (tendsto_zero g hK)
    have he := (radius_right ⟨h.pos _ hr.le,hlt.le⟩ g.cu (tendsto_zero g hK)).2
    have hl' := hlog.1 _ ht
    rw [abs_deriv_eq g ht,he] at hl'
    rw [Slide.speed,ite_eq_right (h.pos r hr.le).ne'] at hY
    exact (div_le_div_of_nonneg_right hY (h.pos r hr.le).le).trans hl'
  intro a ha
  apply hlog.2
  intro t ht'
  rw [abs_deriv_eq g ht']
  exact ha _ _ g _ ht'

end PLaplace.Manuscript
end
