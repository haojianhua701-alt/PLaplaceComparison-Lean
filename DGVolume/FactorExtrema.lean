module

public import FactorWarped
public import RadialSharp

@[expose] public section

/-! # Normal comparison and equality in the entire radial class -/

noncomputable section
namespace PLaplace.Warped
open Set Filter Topology Function Flux Hyperbolic Phase Conformal Normal.LocalData

variable {m : ℕ} {p K r t : ℝ} {U Y V Z f ω : ℝ → ℝ}

def criterion (m : ℕ) (p K : ℝ) (ω : ℝ → ℝ) (t : ℝ) :=
  radial ((m:ℝ)+1) p (((m:ℝ)+1-1)*(C K t/S K t)) (deriv ω t) (deriv (deriv ω) t)

def defect (m : ℕ) (p K : ℝ) (V U ω : ℝ → ℝ) (t r : ℝ) :=
  Real.exp (2*ω t)*normal m p K (ω ∘ (radius V ∘ U)) r - (-(((m:ℝ)+1+p-2)/2*K^2))

/-- The radial differential inequality is necessary, as is seen by
computing the transformed metric for the extremal solution itself. -/
theorem model_criterion (hn : 2 < (m:ℝ)+1) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (ht : 0 < t) (hω : ContDiffAt ℝ 2 ω t) :
    defect m p K V V ω t t = -criterion m p K ω t := by
  rw [defect,normal_profile hn g g hk ht ht rfl hω,div_self (speed_pos g hk ht).ne',
    one_pow,Conformal.change,gap_one,mul_zero,sub_zero,mul_one]
  rfl

def comparisons (m : ℕ) (p K : ℝ) (f V Z U Y : ℝ → ℝ) (r t : ℝ) : Prop :=
  let κ := ((m:ℝ)+1+p-2)/2*K^2
  let w := (Y r / Z t)^2
  let B := source p V f t
  let same := EqOn U V (Ici 0) ∧ EqOn Y Z (Ici 0)
  let A := fun ω => normal m p K (ω ∘ (radius V ∘ U)) r
  (∀ ω, ContDiffOn ℝ 2 ω (Ioi 0) →
    (∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x)) →
    (∀ x > 0, criterion m p K ω x ≤ 0) →
      let D := -deriv ω t * B * gap p w
      0 ≤ D ∧ D ≤ defect m p K V U ω t r ∧
      (defect m p K V U ω t r = 0 ↔ same ∧ criterion m p K ω t = 0)) ∧
  (2 < p →
    let R := (1 / C K t)^2
    let a := K^2*S K t / C K t * B
    let b := κ * (1+R)
    sphere p a b (minimizer p a b) ≤ R*(A (hemisphereLog K)-κ) ∧
    (2*b ≤ p*a → κ ≤ A (hemisphereLog K) ∧ (A (hemisphereLog K) = κ ↔ same))) ∧
  (p ≤ 2 → ∀ T > t,
    -κ ≤ A (ballLog K T) ∧ (A (ballLog K T) = -κ ↔ same))

private theorem comparisons_of_speed (hn : 2 < (m:ℝ)+1)
    (h : Radial m p (S K) f U Y) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (hr : 0 < r) (ht : 0 < t) (hu : U r = V t)
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hs : Y r ≤ Z t)
    (he : Y r = Z t ↔ EqOn U V (Ici 0) ∧ EqOn Y Z (Ici 0)) :
    comparisons m p K f V Z U Y r t := by
  obtain ⟨_,_,hB,hB'⟩ := profile_coefficients g hk ht hf
  have hp : 0 < p := zero_lt_one.trans h.hp
  have hZ := speed_pos g hk ht
  have hq := div_pos (speed_pos h hk hr) hZ
  have hq' := (div_le_one hZ).mpr hs
  have hw := sq_pos_of_pos hq
  have hw' : (Y r / Z t)^2 ≤ 1 := by nlinarith only [hq,hq']
  have he' : (Y r / Z t)^2 = 1 ↔ EqOn U V (Ici 0) ∧ EqOn Y Z (Ici 0) := by
    rw [← he,← div_eq_one_iff_eq hZ.ne']
    constructor
    · intro hsq
      nlinarith only [hq,hsq]
    · intro heq
      rw [heq,one_pow]
  let κ := ((m:ℝ)+1+p-2)/2*K^2
  refine ⟨?_,?_,?_⟩
  · intro ω hω hdiv hc
    have hd := factor_negative (n := (m:ℝ)+1) hk h.hp ht hω hc hdiv
    have hid := normal_profile hn h g hk hr ht hu (hω.contDiffAt (Ioi_mem_nhds ht))
    have h₀ := hc t ht
    unfold criterion at h₀
    obtain ⟨h₁,h₂⟩ := normal_comparison hp hw hw' hB hd h₀
    refine ⟨h₁,h₂.trans_eq hid.symm,?_⟩
    rw [defect,hid,normal_equality hp hw hw' hB hd h₀,he']
    rfl
  · intro hp' R a b
    obtain ⟨hd,hk',hR,hω,hρ,h₁,h₂⟩ := hemisphere_derivatives hk ht
    have hr' : 0 < R := (Real.exp_pos _).trans_eq hρ
    have hid := normal_profile hn h g hk hr ht hu hω
    rw [hρ,h₁,h₂] at hid
    obtain ⟨hlo,heq⟩ := hemisphere_bound hp' hd hB hw hw' hk' hR
      (show 0 ≤ -κ + κ by simp) hid
    refine ⟨hlo,?_⟩
    intro hth
    have hmin : minimizer p a b = 1 := ite_eq_left hth
    rw [hmin,sphere_one] at hlo heq
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hlo hr'),?_⟩
    rw [mul_eq_zero,or_iff_right hr'.ne',sub_eq_zero,he',and_iff_right rfl] at heq
    exact heq
  · intro hp' T hT
    obtain ⟨hd,hR,hω,hρ,h₁,h₂⟩ := ball_derivatives hk ht hT
    have hr' := (Real.exp_pos _).trans_eq hρ
    have hid := normal_profile hn h g hk hr ht hu hω
    rw [hρ,h₁,h₂] at hid
    obtain ⟨hlo,heq⟩ := hyperbolic_ball_bound hn hp hp'
      (div_pos (c_pos K _) (s_pos hk ht)) hd hB hB' hw hw' hR hid
    rw [neg_add_cancel] at hlo heq
    refine ⟨neg_le_iff_add_nonneg.mpr (nonneg_of_mul_nonneg_right hlo hr'),?_⟩
    rw [mul_eq_zero,or_iff_right hr'.ne',he',← eq_neg_iff_add_eq_zero] at heq
    exact heq

end PLaplace.Warped
end

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Filter Topology Flux Hyperbolic Existence Conformal Warped Normal.LocalData
variable {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}

/-- The normal order criterion of Theorem 1.6 and both curvature
comparisons of Theorem 1.7 for every positive entire radial solution.
Profile saturation, including its equality case, follows from the
source hypotheses. No monotonicity of the elasticity is used. -/
theorem radial_normal_criterion (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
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
    (hn : 2 < (m:ℝ)+1) :
    ∃ V Z, Radial m p (S K) f V Z ∧ V 0 = sSup (admissible m p f K) ∧
      (∀ U Y, Radial m p (S K) f U Y → ∀ r > 0, ∀ t > 0, U r = V t →
        comparisons m p K f V Z U Y r t) ∧
      (∀ ω, ContDiffOn ℝ 2 ω (Ioi 0) →
        (∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x)) →
        ((∀ x > 0, criterion m p K ω x ≤ 0) ↔
          ∀ U Y, Radial m p (S K) f U Y → ∀ r > 0, ∀ t > 0, U r = V t →
            0 ≤ defect m p K V U ω t r)) := by
  obtain ⟨V,Z,g,hV,_,_,H⟩ := radial_sharp hm hp hK hf hpos hfm hlim hle hO ht hg
  have hcomp : ∀ U Y, Radial m p (S K) f U Y → ∀ r > 0, ∀ t > 0, U r = V t →
      comparisons m p K f V Z U Y r t := by
    intro U Y h r hr t ht' hu
    have hle' := ((H U Y h).1 r hr.le).2
    have he := (H U Y h).2.2.2 r hr.le
    rw [hu,speed_value g hK ht'.le] at hle' he
    exact Warped.comparisons_of_speed hn h g hK hr ht' hu (hf.of_le (by norm_num)) hle' he
  refine ⟨V,Z,g,hV,hcomp,?_⟩
  intro ω hω hdiv
  constructor
  · intro hc U Y h r hr t ht' hu
    obtain ⟨h₁,h₂,_⟩ := (hcomp U Y h r hr t ht' hu).1 ω hω hdiv hc
    exact h₁.trans h₂
  · intro hc t ht'
    have h₁ := hc V Z g t ht' t ht' rfl
    rw [model_criterion hn g hK ht' (hω.contDiffAt (Ioi_mem_nhds ht')),neg_nonneg] at h₁
    exact h₁

end PLaplace.Manuscript
end
