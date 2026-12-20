module

public import ConformalComparison
public import RadialExtrema

@[expose] public section

/-! # Intermediate Schouten curvature of radial conformal metrics

The area radius is exp(ψ) S and the arclength derivative is exp(-ψ) d/dr.
We evaluate the radial and tangential sectional curvatures of this warped
product before using the radial equation for the inverse profile.
-/

noncomputable section
namespace PLaplace.Warped
open Set Filter Topology Function Flux Hyperbolic Phase Conformal Normal.LocalData
variable {m : ℕ} {p K r t : ℝ} {U Y V Z f ψ ω : ℝ → ℝ}

def along (ψ B : ℝ → ℝ) (r : ℝ) := Real.exp (-(ψ r)) * deriv B r

def areaRadius (K : ℝ) (ψ : ℝ → ℝ) (r : ℝ) := Real.exp (ψ r) * S K r

def radialSec (K : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :=
  -along ψ (along ψ (areaRadius K ψ)) r / areaRadius K ψ r

def tangentSec (K : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :=
  (1 - (along ψ (areaRadius K ψ) r)^2) / (areaRadius K ψ r)^2

/-- The radial Ricci eigenvalue is m times the radial sectional
curvature. The scalar curvature counts all ordered orthonormal pairs. -/
def normal (m : ℕ) (p K : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :=
  let n := (m:ℝ)+1
  let Ric := (m:ℝ) * radialSec K ψ r
  let R := 2 * Ric + (m:ℝ) * (m-1:ℝ) * tangentSec K ψ r
  ((p-2)*Ric+(n-p)/(2*(n-1))*R)/(n-2)

theorem normal_eq (hm : 2 < (m:ℝ)+1) (p K : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    normal m p K ψ r = (p-1)*radialSec K ψ r + ((m:ℝ)+1-p)/2*tangentSec K ψ r := by
  have hm₁ : 0 < (m:ℝ)+1-1 := by linarith
  have hm₂ : 0 < (m:ℝ)+1-2 := by linarith
  dsimp only [normal]
  field_simp [hm₁.ne',hm₂.ne']
  ring

theorem radius_speed (hk : 0 < K) (hψ : DifferentiableAt ℝ ψ r) :
    along ψ (areaRadius K ψ) r = deriv ψ r * S K r + C K r := by
  have hd : HasDerivAt (areaRadius K ψ)
      (Real.exp (ψ r) * deriv ψ r * S K r + Real.exp (ψ r) * C K r) r :=
    hψ.hasDerivAt.exp.mul (s_deriv hk r)
  rw [along,hd.deriv,Real.exp_neg]
  field_simp

theorem sections (hk : 0 < K) (hr : 0 < r)
    (hψ : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ ψ x)
    (hd : DifferentiableAt ℝ (deriv ψ) r) :
    Real.exp (2*ψ r)*radialSec K ψ r =
        -K^2 - deriv (deriv ψ) r - C K r / S K r * deriv ψ r ∧
    Real.exp (2*ψ r)*tangentSec K ψ r =
        -K^2 - 2*(C K r / S K r)*deriv ψ r - (deriv ψ r)^2 := by
  have hs := s_pos hk hr
  have he : along ψ (areaRadius K ψ) =ᶠ[𝓝 r] fun x => deriv ψ x * S K x + C K x := by
    filter_upwards [hψ] with x hx
    exact radius_speed hk hx
  have hdd := ((hd.hasDerivAt.mul (s_deriv hk r)).add (c_deriv hk r)).congr_of_eventuallyEq he
  have hid : (C K r)^2 - K^2 * (S K r)^2 = 1 := by
    unfold C S
    rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hk.ne')]
    exact Real.cosh_sq_sub_sinh_sq _
  constructor
  · rw [radialSec,along,hdd.deriv,areaRadius,two_mul,Real.exp_add,Real.exp_neg]
    field_simp
    ring
  · rw [tangentSec,he.self_of_nhds,areaRadius,two_mul,Real.exp_add]
    field_simp
    linear_combination -hid

theorem normal_law (hm : 2 < (m:ℝ)+1) (p : ℝ) (hk : 0 < K) (hr : 0 < r)
    (hψ : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ ψ x)
    (hd : DifferentiableAt ℝ (deriv ψ) r) :
    Real.exp (2*ψ r)*normal m p K ψ r - (-(((m:ℝ)+1+p-2)/2*K^2)) =
      -radial ((m:ℝ)+1) p ((m:ℝ)*(C K r / S K r)) (deriv ψ r) (deriv (deriv ψ) r) := by
  obtain ⟨h₁,h₂⟩ := sections hk hr hψ hd
  rw [normal_eq hm,radial]
  linear_combination (p-1)*h₁ + ((m:ℝ)+1-p)/2*h₂

private theorem inverse_radius (g : Radial m p (S K) f V Z) (hk : 0 < K)
    (ht : 0 < t) : radius V (V t) = t := by
  have hs : V t ∈ Ioo 0 (V 0) :=
    ⟨g.pos _ ht.le,decreasing g hk le_rfl ht.le ht⟩
  obtain ⟨h₁,h₂⟩ := Green.radius_spec g hk hs
  exact (decreasing g hk).injOn h₁.le ht.le h₂

theorem inverse_speed (h : Radial m p (S K) f U Y) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (hr : 0 < r) (ht : 0 < t) (hu : U r = V t) :
    ∀ᶠ x in 𝓝 r, HasDerivAt (radius V ∘ U) (Y x / Z ((radius V ∘ U) x)) x := by
  have hs : U r ∈ Ioo 0 (V 0) :=
    ⟨h.pos _ hr.le,hu.trans_lt (decreasing g hk le_rfl ht.le ht)⟩
  filter_upwards [lt_mem_nhds hr,(h.du _ hr).continuousAt.eventually
    (isOpen_Ioo.mem_nhds hs)] with x hx hx'
  refine ((Green.radius_derivative g hk hx').comp x (h.du _ hx)).congr_deriv ?_
  rw [comp_apply,inv_neg,neg_mul_neg,div_eq_mul_inv,mul_comm]

/-- The second derivative of the inverse radius is computed from
the two radial fluxes, without a comparison between the speeds. -/
theorem inverse_acceleration (h : Radial m p (S K) f U Y) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (hr : 0 < r) (ht : 0 < t) (hu : U r = V t) :
    let v := radius V ∘ U
    let z := Y r / Z t
    HasDerivAt (deriv v)
      ((source p V f t * gap p (z^2) + (m:ℝ)*(C K t / S K t)*z^2 -
        (m:ℝ)*(C K r / S K r)*z)/(p-1)) r := by
  intro v z
  have hy := speed_pos h hk hr
  have hz := speed_pos g hk ht
  have hy' := Real.rpow_pos_of_pos hy (p-1)
  have hz' := Real.rpow_pos_of_pos hz (p-1)
  have hp := sub_pos.mpr h.hp
  have hv : v r = t := by rw [show v r = radius V (U r) from rfl,hu,inverse_radius g hk ht]
  have hv₁ := inverse_speed h g hk hr ht hu
  have hv₂ : HasDerivAt v z r := by
    have ht' : HasDerivAt v (Y r / Z (v r)) r := hv₁.self_of_nhds
    rw [hv] at ht'
    exact ht'
  have he : deriv v =ᶠ[𝓝 r] fun x => Y x / Z (v x) :=
    hv₁.mono fun _ hx => hx.deriv
  have hd := (speed_deriv h hk hr).div ((speed_deriv g hk ht).comp_of_eq r hv₂ hv.symm)
    (show (Z ∘ v) r ≠ 0 by rw [comp_apply,hv]; exact hz.ne')
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq he
  have hw : (z^2)^(1-p/2) = z/(Y r^(p-1)/Z t^(p-1)) := by
    have hpos : 0 < z := div_pos hy hz
    rw [← Real.rpow_two,← Real.rpow_mul hpos.le,
      show 2*(1-p/2)=1-(p-1) by ring,Real.rpow_sub hpos,Real.rpow_one]
    unfold z
    rw [Real.div_rpow hy.le hz.le]
  rw [comp_apply,hv,hu,source,abs_deriv_eq g ht,gap,hw]
  unfold z
  field_simp
  ring

theorem normal_profile (hm : 2 < (m:ℝ)+1)
    (h : Radial m p (S K) f U Y) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (hr : 0 < r) (ht : 0 < t) (hu : U r = V t)
    (hω : ContDiffAt ℝ 2 ω t) :
    Real.exp (2*ω t)*normal m p K (ω ∘ (radius V ∘ U)) r - (-(((m:ℝ)+1+p-2)/2*K^2)) =
      Conformal.change ((m:ℝ)+1) p (((m:ℝ)+1-1)*(C K t / S K t))
        (deriv ω t) (deriv (deriv ω) t) (source p V f t) ((Y r / Z t)^2) := by
  let v := radius V ∘ U
  have hv : v r = t := by rw [show v r = radius V (U r) from rfl,hu,inverse_radius g hk ht]
  have h₁ := inverse_speed h g hk hr ht hu
  have h₂ := inverse_acceleration h g hk hr ht hu
  have h₃ : HasDerivAt v (Y r / Z t) r := by
    have hd : HasDerivAt v (Y r / Z (v r)) r := h₁.self_of_nhds
    rw [hv] at hd
    exact hd
  have hω' : ContDiffAt ℝ 1 (deriv ω) t := Normal.part_regularAt (n := 1) hω 1
  have hωv : ContDiffAt ℝ 2 ω (v r) := by rw [hv]; exact hω
  have he : ∀ᶠ x in 𝓝 r, HasDerivAt (ω ∘ v) (deriv ω (v x) * deriv v x) x := by
    filter_upwards [h₁,h₃.continuousAt.eventually (hωv.eventually (by simp))] with x hx hx'
    exact ((hx'.differentiableAt (by norm_num)).hasDerivAt).comp x hx.differentiableAt.hasDerivAt
  have hd := (((hω'.differentiableAt (by norm_num)).hasDerivAt.comp_of_eq r h₃ hv.symm).mul
    h₂).congr_of_eventuallyEq (he.mono fun _ hx => hx.deriv)
  have hc := normal_law hm p hk hr (he.mono fun _ hx => hx.differentiableAt)
    hd.differentiableAt
  rw [comp_apply,hv,he.self_of_nhds.deriv,hd.deriv,comp_apply,hv,h₃.deriv] at hc
  rw [hc]
  unfold Conformal.change radial
  have hp := sub_pos.mpr h.hp
  field_simp
  ring

end PLaplace.Warped
end

/-! # Exact sets of normal curvature values on the hyperbolic radial family -/
noncomputable section
namespace PLaplace.Warped
open Set Filter Topology Function Flux Hyperbolic Phase Phase.Slide Conformal Normal.LocalData
variable {m : ℕ} {p K t T : ℝ} {U Y V Z f ω : ℝ → ℝ}

/-- Actual curvature values at a fixed positive height. The center of
the radial comparison solution is excluded, since it is not regular. -/
def values (m : ℕ) (p K : ℝ) (f V : ℝ → ℝ) (t : ℝ) (ω : ℝ → ℝ) : Set ℝ :=
  {A | ∃ U Y, Radial m p (S K) f U Y ∧ ∃ r > 0, U r = V t ∧
    normal m p K (ω ∘ (radius V ∘ U)) r = A}

private theorem image_values (hk : 0 < K)
    (L F : ℝ → ℝ)
    (hL : ∀ U Y, Radial m p (S K) f U Y → ∀ r > 0, U r = V t →
      L (normal m p K (ω ∘ (radius V ∘ U)) r) = F (Y r)) :
    L '' values m p K f V t ω =
    Set.range (fun u : ↥(slopes m p K f (V t) ∩ Ioi 0) => F u) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨U,Y,h,r,hr,hu,rfl⟩,rfl⟩
    exact ⟨⟨Y r,⟨U,Y,h,r,hr.le,hu,rfl⟩,speed_pos h hk hr⟩,(hL U Y h r hr hu).symm⟩
  · rintro _ ⟨⟨y,hy,hy'⟩,rfl⟩
    obtain ⟨U,Y,h,r,hr,hu,rfl⟩ := hy
    have hpos : 0 < r := hr.lt_of_ne (by
      intro he
      subst r
      exact (show 0 < Y 0 from hy').ne h.pole.symm)
    exact ⟨_,⟨U,Y,h,r,hpos,hu,rfl⟩,hL U Y h r hpos hu⟩

theorem hemisphere_values (hm : 2 < (m:ℝ)+1) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (ht : 0 < t) :
    let κ := ((m:ℝ)+1+p-2)/2*K^2
    let R := (1 / C K t)^2
    let a := K^2*S K t / C K t * source p V f t
    let b := κ * (1+R)
    (fun A => R*(A-κ)) '' values m p K f V t (hemisphereLog K) =
      Set.range (fun u : ↥(slopes m p K f (V t) ∩ Ioi 0) =>
        sphere p a b (((u:ℝ) / Z t)^2)) := by
  intro κ R a b
  refine image_values hk _ (fun y => sphere p a b ((y/Z t)^2)) ?_
  intro U Y h r hr hu
  obtain ⟨_,hq,hR,hω,hρ,h₁,h₂⟩ := hemisphere_derivatives hk ht
  have hc := normal_profile hm h g hk hr ht hu hω
  rw [hρ,h₁,h₂] at hc
  simpa only [neg_add_cancel,zero_add] using hemisphere_identity hq hR hc

theorem ball_values (hm : 2 < (m:ℝ)+1) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (ht : 0 < t) (hT : t < T) :
    let κ := ((m:ℝ)+1+p-2)/2*K^2
    let R := (Real.sinh (K*T) / (C K T - C K t))^2
    let d := K^2*S K t / (C K T - C K t)
    let a := d * source p V f t
    let b := ((m:ℝ)+1+p-2)/2 * (2*(C K t/S K t)*d+d^2)
    (fun A => R*(A+κ)) '' values m p K f V t (ballLog K T) =
      Set.range (fun u : ↥(slopes m p K f (V t) ∩ Ioi 0) =>
        ball p a b (((u:ℝ) / Z t)^2)) := by
  intro κ R d a b
  refine image_values hk _ (fun y => ball p a b ((y/Z t)^2)) ?_
  intro U Y h r hr hu
  obtain ⟨_,hR,hω,hρ,h₁,h₂⟩ := ball_derivatives hk ht hT
  have hc := normal_profile hm h g hk hr ht hu hω
  rw [hρ,h₁,h₂] at hc
  simpa only [neg_add_cancel,sub_zero] using ball_identity hR hc

private theorem affine_least {X : Type*} {G : X → ℝ} {D : Set ℝ} {κ R y : ℝ}
    (hR : 0 < R) (he : (fun A => R*(A-κ)) '' D = Set.range G)
    (hm : IsLeast (Set.range G) y) :
    IsLeast D (κ + y/R) ∧ ((∀ A ∈ D, κ ≤ A) ↔ ∀ x, 0 ≤ G x) := by
  rw [← he] at hm
  constructor
  · constructor
    · obtain ⟨A,hA,hx⟩ := hm.1
      rw [← hx,mul_div_cancel_left₀ _ hR.ne',show κ + (A-κ) = A by ring]
      exact hA
    · intro A hA
      have hl : y ≤ R * (A - κ) := hm.2 ⟨A,hA,rfl⟩
      rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hR,mul_comm]
      exact hl
  · constructor
    · intro h x
      have hx := Set.mem_range_self (f := G) x
      rw [← he] at hx
      obtain ⟨A,hA,heq⟩ := hx
      rw [← heq]
      exact mul_nonneg hR.le (sub_nonneg.mpr (h _ hA))
    · intro h A hA
      have hx : R*(A-κ) ∈ Set.range G := he ▸ Set.mem_image_of_mem (fun A => R*(A-κ)) hA
      obtain ⟨x,hx⟩ := hx
      have hn := h x
      rw [hx] at hn
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hR)

private theorem affine_unbounded {X : Type*} {G : X → ℝ} {D : Set ℝ} {κ R : ℝ}
    (hR : 0 < R) (he : (fun A => R*(A+κ)) '' D = Set.range G)
    (hm : ¬ BddBelow (Set.range G)) : ¬ BddBelow D := by
  rw [← he] at hm
  rintro ⟨L,hL⟩
  apply hm
  refine ⟨R*(L+κ),?_⟩
  rintro _ ⟨A,hA,rfl⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (hL hA) le_rfl) hR.le

end PLaplace.Warped
end

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Filter Topology Flux Hyperbolic Existence Conformal Warped Normal.LocalData
variable {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}

/-- Sharpness on the entire radial family in Theorem 1.7. Both endpoint
claims concern normal curvatures computed from the warped metric. The
maximal comparison profile and the realizing solutions are obtained from
the source assumptions. -/
theorem radial_curvature_extrema (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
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
    (hp' : 2 < p) (hn : 2 < (m:ℝ)+1) :
    ∃ V Z, Radial m p (S K) f V Z ∧ V 0 = sSup (admissible m p f K) ∧
      ∀ t > 0,
        let κ := ((m:ℝ)+1+p-2)/2*K^2
        let R := (1 / C K t)^2
        let a := K^2*S K t / C K t * source p V f t
        let b := κ * (1+R)
        let D := values m p K f V t (hemisphereLog K)
        IsLeast D (κ + sphere p a b (minimizer p a b)/R) ∧
        ((∀ A ∈ D, κ ≤ A) ↔ 2*b ≤ p*a) ∧
        ∀ T > t, ¬ BddBelow (values m p K f V t (ballLog K T)) := by
  have hmax := (lemma_5_2 hm hp hK hf hpos hfm hlim hle hO ht hg he hem).1
  obtain ⟨V,Z,g,hV⟩ := hmax.1
  rw [weight_hyperbolic hK] at g
  refine ⟨V,Z,g,hV,?_⟩
  intro t ht' κ R a b D
  obtain ⟨_,_,hB,_⟩ := profile_coefficients g hK ht' (hf.of_le (by norm_num))
  obtain ⟨hd,_,_,_,hρ,_⟩ := hemisphere_derivatives hK ht'
  have hR : 0 < R := (Real.exp_pos _).trans_eq hρ
  have ha : 0 < a := mul_pos hd hB
  obtain ⟨_,hmn,hiff,_⟩ := radial_extrema hm hp hK hf hpos hfm hlim hle hO ht hg he hem
    hp' g hV ht' ha b
  obtain ⟨h₁,h₂⟩ := Warped.affine_least hR (hemisphere_values hn g hK ht') hmn
  refine ⟨h₁,h₂.trans hiff,?_⟩
  intro T hT
  obtain ⟨hd',_,_,hρ',_⟩ := ball_derivatives hK ht' hT
  have hr' := (Real.exp_pos _).trans_eq hρ'
  let d := K^2*S K t / (C K T - C K t)
  have hball := (radial_extrema hm hp hK hf hpos hfm hlim hle hO ht hg he hem
    hp' g hV ht' (mul_pos hd' hB) (((m:ℝ)+1+p-2)/2 * (2*(C K t/S K t)*d+d^2))).2.2.2
  exact Warped.affine_unbounded hr' (ball_values hn g hK ht' hT) hball

end PLaplace.Manuscript
end
