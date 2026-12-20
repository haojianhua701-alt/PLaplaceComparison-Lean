module

public import PLaplaceComparison.InverseComparison
public import PLaplaceComparison.TangentialBound
public import PLaplaceComparison.RadialRate

@[expose] public section


/-! # The uniform lower bound in the contact band, Lemma 3.2 -/
namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)
open Set Existence

theorem normal_entry (hw : 1/2 ≤ d.W d.x) :
    |d.chart.H none none| ≤ Real.sqrt (∑ i, (part (d.e i) d.W d.x)^2) := by
  have h : 1 ≤ (2*d.c)^2 := by rw [d.W_value] at hw; nlinarith
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    _ ≤ (2*d.c)^2 * (d.chart.H none none)^2 := le_mul_of_one_le_left (sq_nonneg _) h
    _ = (part (d.e none) d.W d.x)^2 := by rw [d.part_W,← mul_pow]
    _ ≤ _ := Finset.single_le_sum (f := fun i => (part (d.e i) d.W d.x)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ none)

theorem lemma_3_2 [Nonempty ι] (p D : ℝ) (hp : 1 < p) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : LocalData ι E) (k K : ℝ) (U f : ℝ → ℝ),
      0 ≤ K → K ≤ k → K ≤ D → 0 < d.V d.x →
      ContDiffAt ℝ 3 U (d.V d.x) → deriv U (d.V d.x) < 0 →
      ContDiffAt ℝ 1 f (U (d.V d.x)) →
      (∀ᶠ y in 𝓝 d.x, -d.pOp p (U ∘ d.V) y = f (U (d.V y))) →
      (∀ᶠ t in 𝓝 (d.V d.x), HasDerivAt
        (fun s => weight k s ^ Fintype.card ι * |deriv U s| ^ (p-1))
        (weight k t ^ Fintype.card ι * f (U t)) t) →
      d.W d.x ∈ Icc (1/2:ℝ) (3/2) →
      |rate p U f (d.V d.x)| ≤ D → |deriv (rate p U f) (d.V d.x)| ≤ D →
      |source p U f (d.V d.x)| ≤ D → |deriv (source p U f) (d.V d.x)| ≤ D →
      -(Fintype.card ι:ℝ)*K^2 ≤ ric00 d.chart.B →
      (1/2:ℝ)*(d.W d.x)^(1-p/2)*d.Lp p 1 ≥
        (Fintype.card ι:ℝ)*(k^2-K^2) -
        C*(|d.W d.x-1|+Real.sqrt (∑ i, (part (d.e i) d.W d.x)^2)) := by
  obtain ⟨C,hC,h⟩ := contact_lower (ι:=ι) p D hp hD
  refine ⟨C,hC,?_⟩
  intro d k K U f hK hk hkd hr hu ha hf he hrad hw hh hd hb hbd hric
  have hq := radial_rate (m:=Fintype.card ι) Fintype.card_pos (hK.trans hk) hr hu ha hrad
  have htr := d.tangential_trace _ _ _ (d.inverse_value_at hu ha he)
  have hri : -(Fintype.card ι:ℝ)*K^2*d.W d.x ≤ d.c^2*ric00 d.chart.B := by
    rw [← d.W_value, mul_comm (d.W d.x)]
    exact mul_le_mul_of_nonneg_right hric d.w_pos.le
  have hl := h (d.W d.x) (d.chart.H none none) _ _ _ _ K k _
    (∑ i : ι, d.chart.H none (some i)^2) _ hw hh hd hb hbd
    (by rwa [abs_of_nonneg hK]) (Finset.sum_nonneg fun i _ => sq_nonneg _) hri htr hq
  have hbch := (d.lemma_2_1 p hp).2.2 1 zero_lt_one
  rw [d.inverse_first hu ha hf he] at hbch
  have hlin : d.Lp p 1/(2*1*d.W d.x^(1+p/2-2)) =
      (1/2:ℝ)*d.W d.x^(1-p/2)*d.Lp p 1 := by
    rw [show 1+p/2-2 = -(1-p/2) by ring, Real.rpow_neg d.w_pos.le]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring
  rw [hlin,show 2*(1:ℝ)-1=1 by norm_num,show 2*1+p-2=p by ring,mul_one] at hbch
  rw [hbch]
  refine le_trans ?_ hl
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl (d.normal_entry hw.1)) hC) _

end
end PLaplace.Normal.LocalData
