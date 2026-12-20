module

public import PLaplaceComparison.WeakChart
public import PLaplaceComparison.LogCorrection
public import PLaplaceComparison.ContactBand

@[expose] public section


/-! # Three computations for the weak equation on a regular coordinate patch

The PDE input in each theorem is an integral identity for the original
unknown u. The normal coordinate description and differentiability of the
local representative are explicit. No interior regularity result for a
merely C¹ solution is asserted here.
-/

namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)
open Set MeasureTheory Measure Existence
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {O : Set E}

theorem weak_lemma_2_3 {p a : ℝ} {f : ℝ → ℝ} (hp : 1 < p)
    (hf : ∀ s ∈ uIcc a (d.V d.x), ContDiffAt ℝ 1 f (expNeg s))
    (hO : O ∈ 𝓝 d.x) (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (expNeg ∘ d.V) f O) :
    d.divLinear p (d.corrected p a f) =
      d.W d.x ^ (p-2) * (weightedEnergy p d.chart.H + d.c^2*ric00 d.chart.B) +
      p*(p-1)*d.W d.x ^ (p/2-1)*(d.c * part (d.e none) (d.corrected p a f) d.x) +
      source p expNeg f (d.V d.x)*d.W d.x ^ (p/2) - source p expNeg f (d.V d.x)^2 :=
  d.lemma_2_3 hp hf (d.weak_comp hO hsy (exp_smooth _) (exp_deriv_neg _)
    (hf _ right_mem_uIcc) he)

theorem weak_lemma_3_1 [Nonempty ι] [DecidableEq ι] {p : ℝ} {U f : ℝ → ℝ}
    (hu : ContDiffAt ℝ 3 U (d.V d.x)) (ha : deriv U (d.V d.x) < 0)
    (hf : ContDiffAt ℝ 1 f (U (d.V d.x)))
    (hO : O ∈ 𝓝 d.x) (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (U ∘ d.V) f O) (hp : 1 < p) :
    d.pOp p d.V d.x = rate p U f (d.V d.x) * (d.W d.x)^(p/2) +
      source p U f (d.V d.x) * (1-(d.W d.x)^(p/2)) ∧
    (IsLocalMax d.W d.x → d.W d.x = 1 → ∀ K : ℝ,
      d.Lp p 1 ≤ 0 ∧
      d.Lp p 1/2 =
        Bochner.energy (Bochner.shift (fun i j : ι => d.chart.H (some i) (some j))
          (rate p U f (d.V d.x) / Fintype.card ι)) +
        d.c^2 * ric00 d.chart.B + (Fintype.card ι:ℝ)*K^2 +
        (deriv (rate p U f) (d.V d.x) + (rate p U f (d.V d.x))^2 / Fintype.card ι -
          (Fintype.card ι:ℝ)*K^2)) :=
  d.lemma_3_1 hu ha hf (d.weak_comp hO hsy hu ha hf he) hp

theorem weak_lemma_3_2 [Nonempty ι] (p D : ℝ) (hp : 1 < p) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : LocalData ι E) (k K : ℝ) (U f : ℝ → ℝ) (O : Set E),
      0 ≤ K → K ≤ k → K ≤ D → 0 < d.V d.x →
      ContDiffAt ℝ 3 U (d.V d.x) → deriv U (d.V d.x) < 0 →
      ContDiffAt ℝ 1 f (U (d.V d.x)) →
      O ∈ 𝓝 d.x → (∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y) →
      d.WeakOn μ p (U ∘ d.V) f O →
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
  obtain ⟨C,hC,h⟩ := lemma_3_2 (ι:=ι) (E:=E) p D hp hD
  refine ⟨C,hC,?_⟩
  intro d k K U f O hK hk hkd hr hu ha hf hO hsy he
  exact h d k K U f hK hk hkd hr hu ha hf (d.weak_comp hO hsy hu ha hf he)

end
end PLaplace.Normal.LocalData
