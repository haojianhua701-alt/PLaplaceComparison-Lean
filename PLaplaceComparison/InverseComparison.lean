module

public import PLaplaceComparison.ProfilePullback
public import PLaplaceComparison.InverseAlgebra
public import PLaplaceComparison.InverseDrift
public import PLaplaceComparison.ContactPoint

@[expose] public section


/-! # The inverse comparison and the equality at a contact, Lemma 3.1 -/

namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)

variable {p : ℝ} {U f : ℝ → ℝ}
variable (hu : ContDiffAt ℝ 3 U (d.V d.x)) (ha : deriv U (d.V d.x) < 0)
  (hf : ContDiffAt ℝ 1 f (U (d.V d.x)))
  (he : ∀ᶠ y in 𝓝 d.x, -d.pOp p (U ∘ d.V) y = f (U (d.V y)))

include hu ha he in
theorem inverse_value_at :
    d.pLaplacian p 0 = rate p U f (d.V d.x) * (d.W d.x)^(p/2) +
      source p U f (d.V d.x) * (1-(d.W d.x)^(p/2)) := by
  have hu₂ : ContDiffAt ℝ 2 U (d.V d.x) :=
    hu.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (show (2:ℕ) ≤ 3 by decide)))
  simpa only [zero_smul,add_zero] using (d.inverse_axis hu₂ ha he).self_of_nhds

include hu ha hf he in
theorem inverse_first :
    (d.W d.x)^(1-p/2)*(d.c * deriv (d.pLaplacian p) 0) =
      deriv (rate p U f) (d.V d.x) * (d.W d.x)^2 +
      deriv (source p U f) (d.V d.x) * ((d.W d.x)^(2-p/2)-(d.W d.x)^2) +
      p*(rate p U f (d.V d.x)-source p U f (d.V d.x)) * d.W d.x * d.chart.H none none := by
  have hu₂ : ContDiffAt ℝ 2 U (d.V d.x) :=
    hu.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (show (2:ℕ) ≤ 3 by decide)))
  obtain ⟨hb,hh⟩ := smooth_rate p hu ha hf
  refine inverse_drift d.w_pos d.W_value.symm d.line_V ?_ d.hasDeriv_W
    ?_ ?_ ?_ ?_ (d.inverse_axis hu₂ ha he)
  · simp
  · simp
  · simpa using (hh.differentiableAt (by norm_num)).hasDerivAt
  · simp
  · simpa using (hb.differentiableAt (by norm_num)).hasDerivAt

include hu ha hf he in
theorem lemma_3_1 [Nonempty ι] [DecidableEq ι] (hp : 1 < p) :
    d.pOp p d.V d.x = rate p U f (d.V d.x) * (d.W d.x)^(p/2) +
      source p U f (d.V d.x) * (1-(d.W d.x)^(p/2)) ∧
    (IsLocalMax d.W d.x → d.W d.x = 1 → ∀ K : ℝ,
      d.Lp p 1 ≤ 0 ∧
      d.Lp p 1/2 =
        Bochner.energy (Bochner.shift (fun i j : ι => d.chart.H (some i) (some j))
          (rate p U f (d.V d.x) / Fintype.card ι)) +
        d.c^2 * ric00 d.chart.B + (Fintype.card ι:ℝ)*K^2 +
        (deriv (rate p U f) (d.V d.x) + (rate p U f (d.V d.x))^2 / Fintype.card ι -
          (Fintype.card ι:ℝ)*K^2)) := by
  have h0 := d.inverse_value_at hu ha he
  constructor
  · rw [← d.pOp_axis] at h0
    simpa only [zero_smul,add_zero] using h0
  intro hm hw K
  have ht := d.tangential_trace _ _ _ h0
  have hd := d.inverse_first hu ha hf he
  have hz := (d.maximum_jet hp hm).1 none
  apply d.contact_split hp hm hw _ _ K
  · simpa [hw] using ht
  · simpa [hw,hz] using hd

end
end PLaplace.Normal.LocalData
