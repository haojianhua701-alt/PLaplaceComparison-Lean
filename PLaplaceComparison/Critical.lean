module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Critical growth, Lemma 4.11 and Theorem 1.5

A scalar alternative to the limit-set argument. In logarithmic time,
E = X^p, A = r^n J(V), B = r^n V f(V), Z = (Y/X)^(p-1).
P is the radial Pohozaev function and m = p*. Its two balance laws imply
that a positive value of P would force a bounded function to grow at
least linearly. The radial estimates leading to the bounds on E, Z, P
are inputs. No classification theorem for manifolds is assumed here.
-/

namespace PLaplace.Critical
open Set

/-- A bounded differentiable real function cannot have a fixed positive
lower bound on its derivative along a half-line. -/
theorem no_positive_drift {W W' : ℝ → ℝ} {a L c : ℝ}
    (hD : ∀ t, HasDerivAt W (W' t) t) (hL : ∀ t, W t ≤ L)
    (hc : 0 < c) (h : ∀ t ≥ a, c ≤ W' t) : False := by
  let b := a + ((L - W a) / c + 1)
  have hab : a < b := lt_add_of_pos_right _ (by
    have := div_nonneg (sub_nonneg.mpr (hL a)) hc.le
    linarith)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope W W' hab
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => hD x)
  have hb := (le_div_iff₀ (sub_pos.mpr hab)).mp ((h t ht.1.le).trans_eq he)
  have heq : c * (b - a) = L - W a + c := by
    unfold b
    field_simp
    ring
  linarith [hL b]

/-- Cancellation between the Pohozaev law and the radial flux equation. -/
theorem cancel_source {α p m A B P P' E Z' : ℝ}
    (hp : P' = α * (m*A - B)) (hz : E * Z' = p*P + B - p*A) :
    α * E * Z' + P' = α * (p*P + (m-p)*A) := by
  rw [mul_assoc, hz, hp]
  ring

/-- The bounded trajectories of the radial system have identically zero
Pohozaev function. The only derivatives used are those of P and Z. -/
theorem pohozaev_vanishes {P P' Z Z' E A B : ℝ → ℝ} {α p m C D L : ℝ}
    (ha : 0 < α) (hp : 0 < p) (hm : p ≤ m)
    (hc : 0 < C) (hd : 0 < D)
    (he : ∀ t, 0 < E t ∧ E t ≤ D) (hz : ∀ t, Z t ≤ L)
    (hb : ∀ t, 0 ≤ P t ∧ P t ≤ C * E t)
    (hA : ∀ t, 0 ≤ A t) (hB : ∀ t, B t ≤ m*A t)
    (hP : ∀ t, HasDerivAt P (P' t) t)
    (hZ : ∀ t, HasDerivAt Z (Z' t) t)
    (hpo : ∀ t, P' t = α * (m*A t - B t))
    (hfl : ∀ t, E t * Z' t = p*P t + B t - p*A t) :
    ∀ t, P t = 0 := by
  have hn (t : ℝ) : 0 ≤ P' t := (hpo t).symm ▸ mul_nonneg ha.le (sub_nonneg.mpr (hB t))
  have hmono : Monotone P := monotone_of_deriv_nonneg
    (fun t => (hP t).differentiableAt) (fun t => (hP t).deriv.symm ▸ hn t)
  intro a
  by_contra hne
  have hpa := lt_of_le_of_ne (hb a).1 (Ne.symm hne)
  let W := fun t => α * P a * Z t + C * P t
  let W' := fun t => α * P a * Z' t + C * P' t
  have hwd (t : ℝ) : HasDerivAt W (W' t) t :=
    ((hZ t).const_mul _).add ((hP t).const_mul _)
  have hw (t : ℝ) : W t ≤ α * P a * L + C * (C * D) :=
    add_le_add (mul_le_mul_of_nonneg_left (hz t) (mul_pos ha hpa).le)
      (mul_le_mul_of_nonneg_left
       ((hb t).2.trans (mul_le_mul_of_nonneg_left (he t).2 hc.le)) hc.le)
  have hnum : 0 < P a * α * (p * P a) := by positivity
  apply no_positive_drift (a := a) hwd hw (div_pos hnum hd)
  intro t ht
  have h₁ := mul_le_mul_of_nonneg_right ((hmono ht).trans (hb t).2) (hn t)
  have h₂ : p * P a ≤ p * P t + (m-p)*A t :=
    le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hmono ht) hp.le)
      (mul_nonneg (sub_nonneg.mpr hm) (hA t))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_pos hpa ha).le
  have h₄ := congrArg (fun x : ℝ => P a * x) (cancel_source (hpo t) (hfl t))
  have he' : P a * α * (p * P a) ≤ W' t * E t := by
    unfold W'

    linarith only [h₁, h₃, h₄]
  exact (div_le_div_of_nonneg_left hnum.le (he t).1 (he t).2).trans
    ((div_le_iff₀ (he t).1).mpr he')

/-- The Pohozaev defect vanishes at every height visited by the trajectory. -/
theorem defect_on_range {P u weight J f : ℝ → ℝ} {m b : ℝ}
    (h0 : ∀ t, P t = 0)
    (hd : ∀ t, HasDerivAt P (weight t * (m * J (u t) - u t * f (u t))) t)
    (hw : ∀ t, 0 < weight t)
    (hu : ∀ s ∈ Ioo 0 b, ∃ t, u t = s) :
    ∀ s ∈ Ioo 0 b, s * f s = m * J s := by
  intro s hs
  obtain ⟨t, rfl⟩ := hu s hs
  have ht : HasDerivAt P 0 t := by
    rw [show P = fun _ => 0 from funext h0]
    exact hasDerivAt_const _ _
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((hd t).unique ht)).resolve_left (hw t).ne')).symm

/-- Identification of the source from the vanishing Pohozaev defect,
including the endpoint if the defect is known there by continuity. -/
theorem critical_power {J f : ℝ → ℝ} {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hJ : 0 < J b)
    (hder : ∀ s > 0, HasDerivAt J (f s) s)
    (he : ∀ s ∈ Ioc 0 b, s * f s = m * J s) :
    ∃ c > 0, ∀ s ∈ Ioc 0 b, f s = c * s ^ (m-1) := by
  let F := fun x : ℝ => J x / x ^ m
  have hd (s : ℝ) (hs : s ∈ Ioc 0 b) : HasDerivAt F 0 s := by
    have hpos := hs.1
    have H := (hder s hpos).div (Real.hasDerivAt_rpow_const (p := m) (Or.inl hpos.ne'))
      (Real.rpow_pos_of_pos hpos m).ne'
    have hh : f s * s ^ m - J s * (m * s ^ (m-1)) = 0 := by
      rw [Real.rpow_sub_one hpos.ne']
      field_simp
      nlinarith only [congrArg (fun t : ℝ => t * s ^ m) (he s hs)]
    rw [hh, zero_div] at H
    exact H
  refine ⟨m * F b, mul_pos hm (div_pos hJ (Real.rpow_pos_of_pos hb _)), ?_⟩
  intro s hs
  have hFs : F b = F s := by
    rcases hs.2.eq_or_lt with h | h
    · rw [h]
    have sub : Icc s b ⊆ Ioc 0 b := fun _ hx => ⟨hs.1.trans_le hx.1, hx.2⟩
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h
      (fun x hx => (hd x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (sub (Ioo_subset_Icc_self hx)))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right (sub_pos.mpr h).ne')
  rw [hFs, Real.rpow_sub_one hs.1.ne']
  unfold F
  have hsn := hs.1.ne'
  have hpow := (Real.rpow_pos_of_pos hs.1 m).ne'
  field_simp
  linarith only [he s hs]

/-- Combine the two radial balance laws, boundedness and the range of V
to recover f on the whole interval of positive heights. The functions
J and f may be continuously extended to the negative half-line in any way. -/
theorem source_of_bounded_trajectory
    {P P' Z Z' E weight V J f : ℝ → ℝ} {α p m C D L b : ℝ}
    (ha : 0 < α) (hp : 0 < p) (hm : p ≤ m) (hheight : 0 < b)
    (hc : 0 < C) (hd : 0 < D)
    (he : ∀ t, 0 < E t ∧ E t ≤ D) (hz : ∀ t, Z t ≤ L)
    (hb : ∀ t, 0 ≤ P t ∧ P t ≤ C * E t)
    (hw : ∀ t, 0 < weight t) (hpos : ∀ t, 0 < V t)
    (hrange : ∀ s ∈ Ioo 0 b, ∃ t, V t = s)
    (hJ : ∀ s > 0, 0 < J s) (hj : Continuous J) (hf : Continuous f)
    (hder : ∀ s > 0, HasDerivAt J (f s) s)
    (hineq : ∀ t, V t * f (V t) ≤ m * J (V t))
    (hP : ∀ t, HasDerivAt P (P' t) t)
    (hZ : ∀ t, HasDerivAt Z (Z' t) t)
    (hpo : ∀ t, P' t = α * weight t * (m * J (V t) - V t * f (V t)))
    (hfl : ∀ t, E t * Z' t = p * P t + weight t * (V t * f (V t)) -
      p * (weight t * J (V t))) :
    ∃ c > 0, ∀ s ∈ Ioc 0 b, f s = c * s ^ (m-1) := by
  have h0 : ∀ t, P t = 0 := by
    apply pohozaev_vanishes (A := fun t => weight t * J (V t))
      (B := fun t => weight t * (V t * f (V t))) ha hp hm hc hd he hz hb
      (fun t => (mul_pos (hw t) (hJ _ (hpos t))).le) _ hP hZ _ hfl
    · intro t

      rw [mul_left_comm m]
      exact mul_le_mul_of_nonneg_left (hineq t) (hw t).le
    · intro t
      rw [hpo]
      ring
  have hz' : ∀ s ∈ Ioo 0 b, s * f s = m * J s :=
    defect_on_range (weight := fun t => α * weight t) h0
      (fun t => by rw [← hpo]; exact hP t) (fun t => mul_pos ha (hw t)) hrange
  have hcl : IsClosed {s : ℝ | s * f s = m * J s} :=
    isClosed_eq (continuous_id.mul hf) (continuous_const.mul hj)
  have hsub : closure (Ioo 0 b) ⊆ {s : ℝ | s * f s = m * J s} :=
    closure_minimal (fun s hs => hz' s hs) hcl
  rw [closure_Ioo hheight.ne] at hsub
  exact critical_power (hp.trans_le hm) hheight (hJ _ hheight) hder
    (fun _ hs => hsub (Ioc_subset_Icc_self hs))

end PLaplace.Critical
