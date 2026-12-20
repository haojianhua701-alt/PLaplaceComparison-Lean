module

public import PLaplaceComparison.MaximumJet

@[expose] public section


/-!
# The trace decomposition at a regular contact

The two prescribed scalar values describe the tangential trace
and the gradient derivative of the p-Laplacian. The local maximum
supplies both the vanishing normal row and the sign of the operator.
-/

namespace PLaplace.Normal.LocalData
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contact_split (d : LocalData ι E) [Nonempty ι] [DecidableEq ι] {p h h' : ℝ}
    (hp : 1 < p) (hm : IsLocalMax d.W d.x) (hw : d.W d.x = 1)
    (ht : Bochner.tr (fun i j : ι => d.chart.H (some i) (some j)) =
      h - (p-1)*d.chart.H none none)
    (hd : d.c * deriv (d.pLaplacian p) 0 = h') (K : ℝ) :
    d.Lp p 1 ≤ 0 ∧
    d.Lp p 1/2 =
      Bochner.energy (Bochner.shift (fun i j : ι => d.chart.H (some i) (some j))
        (h / Fintype.card ι)) +
      d.c^2 * ric00 d.chart.B + (Fintype.card ι:ℝ)*K^2 +
      (h' + h^2/Fintype.card ι - (Fintype.card ι:ℝ)*K^2) := by
  obtain ⟨hz,hle⟩ := d.maximum_jet hp hm
  refine ⟨hle,?_⟩
  have he := (d.lemma_2_1 p hp).2.2 1 zero_lt_one
  simp only [hw,Real.one_rpow,hz,hd,zero_pow (by decide : 2 ≠ 0),mul_zero,
    Finset.sum_const_zero,zero_add,mul_one,one_mul] at he
  rw [hz none,mul_zero,sub_zero] at ht
  rw [he,Bochner.trace_split,ht]
  ring

end PLaplace.Normal.LocalData
