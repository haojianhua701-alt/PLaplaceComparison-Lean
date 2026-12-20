module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Hyperbolic flux comparison

We specify integrals by their derivatives and values at zero.
In Lemma 4.9 the integer m is n - 1, g = f ∘ U, and the flux Z at radius r
is S(r)^m |U'(r)|^(p-1). Using primitives avoids any differentiability
assumption on the speed at the pole.
-/

namespace PLaplace.Flux

open Set
noncomputable section

def S (K x : ℝ) := Real.sinh (K*x) / K
def C (K x : ℝ) := Real.cosh (K*x)

theorem s_pos {K x : ℝ} (hk : 0 < K) (hx : 0 < x) : 0 < S K x :=
  div_pos (Real.sinh_pos_iff.mpr (mul_pos hk hx)) hk

theorem c_pos (K x : ℝ) : 0 < C K x := Real.cosh_pos _

theorem s_deriv {K : ℝ} (hk : 0 < K) (x : ℝ) :
    HasDerivAt (S K) (C K x) x := by
  have a := (((hasDerivAt_id' x).const_mul K).sinh).div_const K
  simpa [S, C, mul_div_cancel_right₀ _ hk.ne'] using! a

theorem c_deriv {K : ℝ} (hk : 0 < K) (x : ℝ) :
    HasDerivAt (C K) (K^2 * S K x) x := by
  have a := ((hasDerivAt_id' x).const_mul K).cosh
  refine a.congr_deriv ?_
  unfold S
  field_simp

/-- Strict comparison of the hyperbolic volume primitive with its endpoint
expression. This is the derivative computation inside Lemma 4.9. -/
theorem volume_strict {K r : ℝ} (hk : 0 < K) (hr : 0 < r) (m : ℕ)
    {V : ℝ → ℝ} (hv : V 0 = 0)
    (hd : ∀ x ∈ Icc (0 : ℝ) r, HasDerivAt V (S K x ^ m) x) :
    S K r ^ (m+1) < ((m : ℝ) + 1) * C K r * V r := by
  let D := fun x : ℝ => ((m : ℝ) + 1) * V x - S K x ^ (m+1) / C K x
  have hmono : StrictMonoOn D (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (((hd x hx).const_mul ((m : ℝ) + 1)).fun_sub
        (((s_deriv hk x).fun_pow (m+1)).fun_div (c_deriv hk x) (c_pos K x).ne')).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Icc] at hx
    have hs := s_pos hk hx.1
    have hc := c_pos K x
    have a := ((hd x (Ioo_subset_Icc_self hx)).const_mul ((m : ℝ) + 1)).fun_sub
      (((s_deriv hk x).fun_pow (m+1)).fun_div (c_deriv hk x) hc.ne')
    unfold D
    rw [a.deriv]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
    nlinarith only [show 0 < S K x ^ (m+1) * (K^2 * S K x) by positivity]
  have h := hmono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
  have h0 : D 0 = 0 := by simp [D, hv, S]
  rw [h0] at h
  have h' := (div_lt_iff₀ (c_pos K r)).mp (sub_pos.mp h)
  linarith

/-- Hyperbolic radial comparison from the primitive forms of the two integrals.
The second right-hand side equals n K / tanh(K r). -/
theorem lemma_4_9 {K r : ℝ} (hk : 0 < K) (hr : 0 < r) (m : ℕ)
    {g V Z : ℝ → ℝ} {y : ℝ}
    (hg : 0 < g r) (hanti : AntitoneOn g (Icc 0 r))
    (hv : V 0 = 0) (hz : Z 0 = 0)
    (hd : ∀ x ∈ Icc (0 : ℝ) r, HasDerivAt V (S K x ^ m) x)
    (hzd : ∀ x ∈ Icc (0 : ℝ) r, HasDerivAt Z (S K x ^ m * g x) x)
    (hflux : Z r = S K r ^ m * y) :
    0 < y ∧ g r / y ≤ S K r ^ m / V r ∧
      S K r ^ m / V r < ((m : ℝ) + 1) * C K r / S K r := by
  have hs := s_pos hk hr
  have hc := c_pos K r
  have hvol := volume_strict hk hr m hv hd
  have hV : 0 < V r := pos_of_mul_pos_right ((by positivity : 0 < S K r ^ (m+1)).trans hvol)
    (by positivity)
  let D := fun x : ℝ => Z x - V x * g r
  have hD (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r) :
      HasDerivAt D (S K x ^ m * g x - S K x ^ m * g r) x :=
    (hzd x hx).sub ((hd x hx).mul_const _)
  have hmono : MonotoneOn D (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hh := interior_subset hx
    rw [interior_Icc] at hx
    rw [(hD x hh).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (hanti hh (right_mem_Icc.mpr hr.le) hx.2.le) (pow_nonneg (s_pos hk hx.1).le m))
  have h := hmono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  simp only [D, hv, hz, zero_mul, sub_zero, hflux, sub_nonneg] at h
  have hy : 0 < y := pos_of_mul_pos_right ((mul_pos hV hg).trans_le h) (by positivity)
  refine ⟨hy, (div_le_div_iff₀ hy hV).mpr ?_, (div_lt_div_iff₀ hV hs).mpr ?_⟩
  · rwa [mul_comm (g r)]
  · rw [← pow_succ]
    exact hvol

/-- The strict factor 1/n in Corollary 1.1, before integration. -/
theorem radial_derivative_lt {n y B f q : ℝ} (hn : 1 < n) (hy : 0 < y)
    (hflux : f / y < n * B) (hode : q = f - (n-1) * B * y) :
    q < f / n := by
  have hn0 : 0 < n := by linarith
  have h := (div_lt_iff₀ hy).mp hflux
  apply (lt_div_iff₀ hn0).mpr
  rw [hode]
  nlinarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr hn)]

end
end PLaplace.Flux
