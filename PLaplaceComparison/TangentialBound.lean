module

public import PLaplaceComparison.InverseAlgebra
public import PLaplaceComparison.ContactError

@[expose] public section


/-!
# Tangential trace estimate near contact

The squared norm of the tangential Hessian controls its trace.
Linearizing this trace bound at h preserves the uniform estimate
as the squared gradient approaches one.
-/
namespace PLaplace.Normal
open Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem tangential_support (M : ι → ι → ℝ) (h : ℝ) :
    2*h/(Fintype.card ι:ℝ)*Bochner.tr M - h^2/(Fintype.card ι:ℝ) ≤ Bochner.energy M := by
  classical
  have hm : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq := div_nonneg (sq_nonneg (Bochner.tr M - h)) hm.le
  have htr := Bochner.trace_bound M
  simp only [div_eq_mul_inv] at hsq htr ⊢
  linarith only [hsq,htr]

theorem contact_lower (p D : ℝ) (hp : 1 < p) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w a h h' B B' K k ric : ℝ) (S : ℝ) (M : ι → ι → ℝ),
      w ∈ Icc (1/2:ℝ) (3/2) → |h| ≤ D → |h'| ≤ D → |B| ≤ D → |B'| ≤ D → |K| ≤ D →
      0 ≤ S → -(Fintype.card ι:ℝ)*K^2*w ≤ ric →
      Bochner.tr M = h*w+B*(w^(1-p/2)-w)-(p-1)*a →
      h'+h^2/(Fintype.card ι:ℝ)=(Fintype.card ι:ℝ)*k^2 →
      (p-1)*a^2 + p*S + Bochner.energy M + ric +
        (h'*w^2+B'*(w^(2-p/2)-w^2)+p*(h-B)*w*a) ≥
      (Fintype.card ι:ℝ)*(k^2-K^2)-C*(|w-1|+|a|) := by
  have hm : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨C,hC,he⟩ := contact_error p (Fintype.card ι:ℝ) hp hm D hD
  refine ⟨C,hC,?_⟩
  intro w a h h' B B' K k ric S M hw hh hd hb hbd hk hS hr htr hq
  have hE := he w a h h' B B' K hw hh hd hb hbd hk
  have hM := tangential_support M h
  rw [htr] at hM
  have h1 := mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg a)
  have h2 := mul_nonneg (zero_lt_one.trans hp).le hS
  linarith only [h1,h2,hM,hE,hr,hq]

end PLaplace.Normal
