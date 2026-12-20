module

public import PLaplaceComparison.Picone
public import PLaplaceComparison.Weights
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# The exponential test in Proposition 4.1

The growth exponent D need not be attained. This allows polynomial volume
growth when D = 0. On a chart the radius need only be locally Lipschitz
in the coordinate norm. Its differential is measured using the same field
as the weak equation. The geometric inputs are kept explicit.
-/

namespace PLaplace.Spectral
open Filter Set MeasureTheory Measure Picone
open scoped Topology NNReal

noncomputable section

section Growth

variable {X : Type*} [MeasurableSpace X]

/-- Upper exponential growth at every exponent strictly larger than D. -/
def VolumeGrowth (μ : Measure X) (r : X → ℝ) (D : ℝ) : Prop :=
  ∀ b : ℝ, D < b → ∃ C : ℝ, ∀ n : ℕ,
    μ.real {x | r x ≤ (n : ℝ) + 1} ≤ C * Real.exp (b * n)

variable [TopologicalSpace X] [T2Space X] [BorelSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {r : X → ℝ} {D a : ℝ}

/-- Sum over closed unit annuli. No null-boundary assumption is required. -/
theorem integrable_exp (hr : Continuous r) (hr₀ : ∀ x, 0 ≤ r x)
    (hc : ∀ R : ℝ, IsCompact {x | r x ≤ R})
    (hv : VolumeGrowth μ r D) (hD : 0 ≤ D) (ha : D < a) :
    Integrable (fun x => Real.exp (-a * r x)) μ := by
  obtain ⟨b, hb, hba⟩ := exists_between ha
  obtain ⟨C, hC⟩ := hv b hb
  let S (n : ℕ) := {x | r x ≤ (n : ℝ) + 1} ∩ {x | (n : ℝ) ≤ r x}
  have hS (n : ℕ) : IsCompact (S n) :=
    (hc _).inter_right (isClosed_le continuous_const hr)
  have hcover : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊r x⌋₊, (Nat.lt_floor_add_one (r x)).le, Nat.floor_le (hr₀ x)⟩
  have hf : Continuous (fun x => Real.exp (-a * r x)) :=
    (continuous_const.mul hr).rexp
  have hsum : Summable (fun n : ℕ => C * Real.exp (b - a) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (sub_neg.mpr hba))).mul_left C
  rw [← integrableOn_univ, ← hcover]
  apply integrableOn_iUnion_of_summable_integral_norm
    (fun n => hf.continuousOn.integrableOn_compact (hS n))
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
    (fun n => ?_) hsum
  have hvol : μ.real (S n) ≤ C * Real.exp (b * n) :=
    (measureReal_mono inter_subset_left (hc ((n : ℝ) + 1)).measure_lt_top.ne).trans (hC n)
  calc
    (∫ x in S n, ‖Real.exp (-a * r x)‖ ∂μ)
        ≤ ‖∫ x in S n, ‖Real.exp (-a * r x)‖ ∂μ‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ Real.exp (-a * n) * μ.real (S n) := by
      apply norm_setIntegral_le_of_norm_le_const (hS n).measure_lt_top
      intro x hx
      rw [norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hx.2 (neg_nonpos.mpr (hD.trans ha.le)))
    _ ≤ Real.exp (-a * n) * (C * Real.exp (b * n)) :=
      mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le
    _ = C * Real.exp (b - a) ^ n := by
      rw [mul_left_comm, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      ring

end Growth

/-- Subtract the height at radius n before taking the positive part.
This avoids differentiating a second factor on a transition annulus. -/
def cutoff {X : Type*} (r : X → ℝ) (γ : ℝ) (n : ℕ) (x : X) : ℝ :=
  max (Real.exp (-γ * r x) - Real.exp (-γ * n)) 0

section Cutoff

variable {X : Type*} {r : X → ℝ} {γ p : ℝ}

theorem cutoff_nonneg (r : X → ℝ) (γ : ℝ) (n : ℕ) (x : X) :
    0 ≤ cutoff r γ n x := le_max_right _ _

theorem cutoff_le (r : X → ℝ) (γ : ℝ) (n : ℕ) (x : X) :
    cutoff r γ n x ≤ Real.exp (-γ * r x) :=
  max_le (sub_le_self _ (Real.exp_pos _).le) (Real.exp_pos _).le

theorem cutoff_limit (r : X → ℝ) (hγ : 0 < γ) (x : X) :
    Tendsto (fun n => cutoff r γ n x) atTop (𝓝 (Real.exp (-γ * r x))) := by
  have he : Tendsto (fun n : ℕ => Real.exp (-γ * n)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
  simpa only [cutoff, sub_zero, max_eq_left (Real.exp_pos _).le] using
    ((tendsto_const_nhds (x := Real.exp (-γ * r x))).sub he).max
      (tendsto_const_nhds (x := (0 : ℝ)))

theorem cutoff_compact [TopologicalSpace X] [T2Space X]
    (hc : ∀ R : ℝ, IsCompact {x | r x ≤ R}) (hγ : 0 < γ) (n : ℕ) :
    HasCompactSupport (cutoff r γ n) := by
  apply HasCompactSupport.intro (hc n)
  intro x hx
  have hl : (n : ℝ) ≤ r x := le_of_not_ge hx
  exact max_eq_right (sub_nonpos.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hγ.le))))

theorem cutoff_local [PseudoMetricSpace X] (hr : LocallyLipschitz r) (γ : ℝ) (n : ℕ) :
    LocallyLipschitz (cutoff r γ n) := by
  have hd : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-γ * t) - Real.exp (-γ * n)) :=
    (contDiff_const.mul contDiff_id).exp.sub contDiff_const
  exact (hd.locallyLipschitz.comp hr).max_const 0

theorem cutoff_mass_limit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hr : Continuous r) (hp : 0 < p) (hγ : 0 < γ)
    (hi : Integrable (fun x => Real.exp (-(γ * p) * r x)) μ) :
    Tendsto (fun n => ∫ x, cutoff r γ n x ^ p ∂μ) atTop
      (𝓝 (∫ x, Real.exp (-(γ * p) * r x) ∂μ)) := by
  have he (x : X) : Real.exp (-(γ * p) * r x) = Real.exp (-γ * r x) ^ p := by
    rw [← Real.exp_mul]
    congr 1
    ring
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · intro n
    have hn : Continuous (cutoff r γ n) :=
      (((continuous_const.mul hr).rexp.sub continuous_const).max continuous_const)
    exact (hn.rpow_const (fun _ => Or.inr hp.le)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (cutoff_nonneg _ _ _ _) _), he]
    exact Real.rpow_le_rpow (cutoff_nonneg _ _ _ _) (cutoff_le _ _ _ _) hp.le
  · refine Eventually.of_forall fun x => ?_
    rw [he]
    exact (cutoff_limit r hγ x).rpow_const (Or.inr hp.le)

end Cutoff

section Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {r : E → ℝ} {γ : ℝ}

/-- The chart need not have a uniform global comparison between coordinate
and Riemannian distances. Compactness suffices for the truncated tests. -/
theorem cutoff_lipschitz [FiniteDimensional ℝ E]
    (hr : LocallyLipschitz r) (hr₀ : ∀ x, 0 ≤ r x)
    (hc : ∀ R : ℝ, IsCompact {x | r x ≤ R}) (hγ : 0 < γ) (n : ℕ) :
    ∃ L, LipschitzWith L (cutoff r γ n) := by
  let η := cutoff r γ n
  obtain ⟨R, hR⟩ := (cutoff_compact hc hγ n).isCompact.isBounded.subset_closedBall 0
  have hR' (x : E) (hx : η x ≠ 0) : dist x 0 ≤ R :=
    Metric.mem_closedBall.mp (hR (subset_closure (show x ∈ Function.support η from hx)))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) (R + 1)) (cutoff_local hr γ n).locallyLipschitzOn
  have hη (x : E) : η x ≤ 1 := (cutoff_le _ _ _ _).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (hr₀ x)))
  let K : ℝ≥0 := max L 1
  have hKL : (L : ℝ) ≤ (K : ℝ) := NNReal.coe_le_coe.mpr (le_max_left _ _)
  have hK : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (show (1 : ℝ≥0) ≤ K from le_max_right _ _)
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (η x) (η y) ≤ (K : ℝ) * dist x y
  by_cases hd : 1 ≤ dist x y
  · have h1 : dist (η x) (η y) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      have hx : 0 ≤ η x := cutoff_nonneg _ _ _ _
      have hy : 0 ≤ η y := cutoff_nonneg _ _ _ _
      constructor <;> linarith only [hx, hy, hη x, hη y]
    exact h1.trans (one_le_mul_of_one_le_of_one_le hK hd)
  by_cases hz : η x = 0 ∧ η y = 0
  · rw [hz.1, hz.2, dist_self]
    exact mul_nonneg K.2 dist_nonneg
  have hxy : dist x 0 ≤ R + 1 ∧ dist y 0 ≤ R + 1 := by
    by_cases hx : η x = 0
    · have hy := hR' y (fun h => hz ⟨hx, h⟩)
      constructor <;> linarith only [dist_triangle x y 0, lt_of_not_ge hd, hy]
    · have hx' := hR' x hx
      have ht := dist_triangle y x 0
      rw [dist_comm y x] at ht
      constructor <;> linarith only [ht, lt_of_not_ge hd, hx']
  exact (hL.dist_le_mul x (Metric.mem_closedBall.mpr hxy.1)
    y (Metric.mem_closedBall.mpr hxy.2)).trans (mul_le_mul_of_nonneg_right hKL dist_nonneg)

/-- At a zero, the differential vanishes by the minimum principle. On the
positive set differentiability of the cutoff implies that of the radius
by taking a logarithm. Thus no differentiability of r on its cut locus
is postulated. -/
theorem cutoff_grad (A : E → (E →L[ℝ] ℝ) →L[ℝ] F)
    (hr : Continuous r) (hγ : 0 < γ) (n : ℕ) (x : E)
    (hx : ‖grad A r x‖ ≤ 1) :
    ‖grad A (cutoff r γ n) x‖ ≤ γ * Real.exp (-γ * r x) := by
  have hb := mul_nonneg hγ.le (Real.exp_pos (-γ * r x)).le
  by_cases hz : cutoff r γ n x = 0
  · have hm : IsLocalMin (cutoff r γ n) x :=
      Eventually.of_forall fun y => hz.le.trans (cutoff_nonneg _ _ _ _)
    rw [grad, hm.fderiv_eq_zero, map_zero, norm_zero]
    exact hb
  by_cases hd : DifferentiableAt ℝ (cutoff r γ n) x
  · have he : cutoff r γ n =ᶠ[𝓝 x]
        (fun y => Real.exp (-γ * r y) - Real.exp (-γ * n)) := by
      have hp : 0 < Real.exp (-γ * r x) - Real.exp (-γ * n) :=
        lt_of_not_ge fun h => hz (max_eq_right h)
      have hf : Continuous (fun y => Real.exp (-γ * r y) - Real.exp (-γ * n)) :=
        (continuous_const.mul hr).rexp.sub continuous_const
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with y hy
      exact max_eq_left (le_of_lt hy)
    have hd' : DifferentiableAt ℝ r x := by
      have hpos : cutoff r γ n x + Real.exp (-γ * n) ≠ 0 :=
        (add_pos_of_nonneg_of_pos (cutoff_nonneg _ _ _ _) (Real.exp_pos _)).ne'
      apply (((hd.add_const _).log hpos).const_mul (-γ)⁻¹).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      change r y = (-γ)⁻¹ * Real.log (cutoff r γ n y + Real.exp (-γ * n))
      rw [hy, sub_add_cancel, Real.log_exp, inv_mul_cancel_left₀ (neg_ne_zero.mpr hγ.ne')]
    have hder := (((hd'.hasFDerivAt.const_mul (-γ)).exp.sub_const
      (Real.exp (-γ * n))).congr_of_eventuallyEq he).fderiv
    unfold grad at hx ⊢
    rw [hder, map_smul, map_smul, norm_smul, norm_smul, norm_neg,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hγ.le]
    calc
      _ ≤ Real.exp (-γ * r x) * (γ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hγ.le) (Real.exp_pos _).le
      _ = _ := by rw [mul_one, mul_comm]
  · rw [grad, fderiv_zero_of_not_differentiableAt hd, map_zero, norm_zero]
    exact hb

end Chart

section Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ ν : Measure E} [IsLocallyFiniteMeasure μ] [ν.IsAddHaarMeasure]
  {A : E → (E →L[ℝ] ℝ) →L[ℝ] F} {r u : E → ℝ} {f : ℝ → ℝ} {p D Λ : ℝ}

/-- Pass from the weak equation to the p-energy inequality for all
nonnegative compactly supported Lipschitz functions. -/
theorem picone_lower_bound (hμ : μ ≪ ν) (hA : Continuous A) (hp : 1 < p)
    (hf : ContinuousOn f (Ioi 0)) (hu : ∀ x, 0 < u x) (hu' : ContDiff ℝ 1 u)
    (hw : Weak μ A p u f) (hl : ∀ s : ℝ, 0 < s → Λ ≤ f s / s ^ (p - 1))
    {η : E → ℝ} {L : ℝ≥0} (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) :
    Λ * (∫ x, η x ^ p ∂μ) ≤ ∫ x, ‖grad A η x‖ ^ p ∂μ := by
  have hp' := zero_lt_one.trans hp
  have hpow : Continuous (fun x => η x ^ p) :=
    hη.continuous.rpow_const (fun _ => Or.inr hp'.le)
  have hc' : HasCompactSupport (fun x => η x ^ p) := by
    apply hc.mono
    intro x hx h0
    apply hx
    exact (congrArg (fun t : ℝ => t ^ p) h0).trans (Real.zero_rpow hp'.ne')
  have hH : Continuous (fun x => f (u x) / u x ^ (p - 1)) :=
    (hf.comp_continuous hu'.continuous hu).div
      (hu'.continuous.rpow_const (fun x => Or.inl (hu x).ne'))
      (fun x => (Real.rpow_pos_of_pos (hu x) _).ne')
  have hI : Integrable (fun x => f (u x) / u x ^ (p - 1) * η x ^ p) μ :=
    (hH.mul hpow).integrable_of_hasCompactSupport hc'.mul_left
  rw [← integral_const_mul]
  refine le_trans ?_ (weak_lemma_2_5 hμ hA hp hu hu' hw hη ht hc)
  apply integral_mono ((hpow.integrable_of_hasCompactSupport hc').const_mul Λ) hI
  exact fun x => mul_le_mul_of_nonneg_right (hl _ (hu x)) (Real.rpow_nonneg (ht x) _)

/-- Upper bound for every p-energy lower bound, at an arbitrary upper
volume exponent. No existence or extremality of an eigenfunction is used. -/
theorem bound_of_energy [NeZero μ] (hA : Continuous A) (hp : 1 < p)
    (hr : LocallyLipschitz r) (hr₀ : ∀ x, 0 ≤ r x)
    (hc : ∀ R : ℝ, IsCompact {x | r x ≤ R})
    (hg : ∀ᵐ x ∂μ, ‖grad A r x‖ ≤ 1)
    (hv : VolumeGrowth μ r D) (hD : 0 ≤ D)
    (henergy : ∀ {η : E → ℝ} {L : ℝ≥0}, LipschitzWith L η → (∀ x, 0 ≤ η x) →
      HasCompactSupport η →
      Λ * (∫ x, η x ^ p ∂μ) ≤ ∫ x, ‖grad A η x‖ ^ p ∂μ) :
    Λ ≤ (D / p) ^ p := by
  have hp' := zero_lt_one.trans hp
  have hcont : Continuous (fun γ : ℝ => γ ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp'.le)
  have hlim : Tendsto (fun γ : ℝ => γ ^ p) (𝓝[>] (D / p)) (𝓝 ((D / p) ^ p)) :=
    (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ' : 0 < γ := (div_nonneg hD hp'.le).trans_lt hγ
  have hi := integrable_exp hr.continuous hr₀ hc hv hD ((div_lt_iff₀ hp').mp hγ)
  have hpos : 0 < ∫ x, Real.exp (-(γ * p) * r x) ∂μ := integral_exp_pos hi
  apply (mul_le_mul_iff_left₀ hpos).mp
  apply le_of_tendsto ((cutoff_mass_limit hr.continuous hp' hγ' hi).const_mul Λ)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨L, hL⟩ := cutoff_lipschitz hr hr₀ hc hγ' n
  have ht := cutoff_compact hc hγ' n
  refine (henergy hL (cutoff_nonneg _ _ _) ht).trans ?_
  rw [← integral_const_mul]
  have hI : Integrable (fun x => ‖grad A (cutoff r γ n) x‖ ^ p) μ :=
    energy_integrable μ A hA hL ht hp
  apply integral_mono_ae hI (hi.const_mul (γ ^ p))
  filter_upwards [hg] with x hx
  calc
    ‖grad A (cutoff r γ n) x‖ ^ p
        ≤ (γ * Real.exp (-γ * r x)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (cutoff_grad A hr.continuous hγ' n x hx) hp'.le
    _ = γ ^ p * Real.exp (-(γ * p) * r x) := by
      rw [Real.mul_rpow hγ'.le (Real.exp_pos _).le, ← Real.exp_mul,
        show -γ * r x * p = -(γ * p) * r x by ring]

/-- Analytic part of Proposition 4.1 on a global coordinate domain.
For the curvature comparison the geometric input is D = (n - 1) K. -/
theorem spectral_upper_bound [NeZero μ] (hμ : μ ≪ ν) (hA : Continuous A)
    (hp : 1 < p) (hf : ContinuousOn f (Ioi 0)) (hf₀ : ∀ s : ℝ, 0 < s → 0 < f s)
    (hu : ∀ x, 0 < u x) (hu' : ContDiff ℝ 1 u) (hw : Weak μ A p u f)
    (hr : LocallyLipschitz r) (hr₀ : ∀ x, 0 ≤ r x)
    (hc : ∀ R : ℝ, IsCompact {x | r x ≤ R})
    (hg : ∀ᵐ x ∂μ, ‖grad A r x‖ ≤ 1)
    (hv : VolumeGrowth μ r D) (hD : 0 ≤ D) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤ (D / p) ^ p := by
  have hb : BddBelow ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (div_pos (hf₀ s hs) (Real.rpow_pos_of_pos hs _)).le
  refine bound_of_energy hA hp hr hr₀ hc hg hv hD ?_
  intro η L hη ht ht'
  exact picone_lower_bound hμ hA hp hf hu hu' hw
    (fun s hs => csInf_le hb ⟨s, hs, rfl⟩) hη ht ht'

end Spectrum

section Model
open Existence

variable {K R : ℝ}

/-- An upper bound for the model radius uniform down to zero curvature. -/
theorem weight_le_exp (hK : 0 ≤ K) (R : ℝ) :
    weight K R ≤ R * Real.exp (K * R) := by
  rcases hK.eq_or_lt with hz | hp
  · simp [← hz]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2 * (K * R)))
    (Real.exp_pos (K * R)).le
  rw [← Real.exp_add, show K * R + -2 * (K * R) = -(K * R) by ring] at ht
  rw [weight_hyperbolic hp, Flux.S, div_le_iff₀ hp, Real.sinh_eq]
  linarith only [ht]

/-- In dimension m+1 the model ball has at most a polynomial factor
in addition to its exponential rate mK. -/
theorem model_ball_le (m : ℕ) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    (∫ t in (0 : ℝ)..R, weight K t ^ m) ≤ R ^ (m + 1) * Real.exp ((m : ℝ) * K * R) := by
  have hm := (weight_strictMono K hK).monotone
  calc
    _ ≤ ∫ _t in (0 : ℝ)..R, (R * Real.exp (K * R)) ^ m := by
      apply intervalIntegral.integral_mono_on hR
        (((weight_cont K).pow m).intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      have h₀ : 0 ≤ weight K t := by simpa only [weight_zero] using hm ht.1
      exact pow_le_pow_left₀ h₀ ((hm ht.2).trans (weight_le_exp hK R)) m
    _ = _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_pow,
        ← Real.exp_nat_mul, ← mul_assoc (m : ℝ) K R, pow_succ]
      ring

/-- Absorb any fixed polynomial factor by increasing the exponent. -/
theorem volumeGrowth_of_polynomial {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : X → ℝ} {m : ℕ} {c D : ℝ} (hc : 0 ≤ c)
    (hv : ∀ R : ℝ, 1 ≤ R → μ.real {x | r x ≤ R} ≤
      c * (R ^ (m + 1) * Real.exp (D * R))) : VolumeGrowth μ r D := by
  intro b hb
  let δ := (b - D) / ((m : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hb) (by positivity)
  have he : ((m + 1 : ℕ) : ℝ) * δ = b - D := by
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)
  refine ⟨c * (δ⁻¹) ^ (m + 1) * Real.exp b, ?_⟩
  intro n
  let R := (n : ℝ) + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpow : R ^ (m + 1) ≤ (δ⁻¹ * Real.exp (δ * R)) ^ (m + 1) := by
    apply pow_le_pow_left₀ (zero_le_one.trans hR)
    rw [le_inv_mul_iff₀ hδ]
    linarith only [Real.add_one_le_exp (δ * R)]
  calc
    _ ≤ c * (R ^ (m + 1) * Real.exp (D * R)) := hv R hR
    _ ≤ c * ((δ⁻¹ * Real.exp (δ * R)) ^ (m + 1) * Real.exp (D * R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hc
    _ = _ := by
      have harg : ((m + 1 : ℕ) : ℝ) * (δ * R) + D * R = b + b * n := by
        rw [← mul_assoc, he]
        unfold R
        ring
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc ((δ⁻¹) ^ (m + 1)), ← Real.exp_add,
        harg, Real.exp_add]
      ring

/-- The volume-comparison inequality alone gives the growth assumption,
including Euclidean polynomial growth when K = 0. -/
theorem volumeGrowth_of_model {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : X → ℝ} {m : ℕ} {c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hv : ∀ R : ℝ, 0 < R → μ.real {x | r x ≤ R} ≤
      c * ∫ t in (0 : ℝ)..R, weight K t ^ m) :
    VolumeGrowth μ r ((m : ℝ) * K) := by
  apply volumeGrowth_of_polynomial (m := m) hc
  intro R hR
  have hR' := zero_lt_one.trans_le hR
  exact (hv R hR').trans (mul_le_mul_of_nonneg_left (model_ball_le m hK hR'.le) hc)

/-- Proposition 4.1 in the chart formulation, with the model-ball
comparison as geometric input. Here m is the dimension minus one. -/
theorem spectral_of_model {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ ν : Measure E} [IsLocallyFiniteMeasure μ] [ν.IsAddHaarMeasure] [NeZero μ]
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] F} {r u : E → ℝ} {f : ℝ → ℝ}
    {m : ℕ} {p c : ℝ} (hμ : μ ≪ ν) (hA : Continuous A)
    (hp : 1 < p) (hf : ContinuousOn f (Ioi 0)) (hf₀ : ∀ s : ℝ, 0 < s → 0 < f s)
    (hu : ∀ x, 0 < u x) (hu' : ContDiff ℝ 1 u) (hw : Weak μ A p u f)
    (hr : LocallyLipschitz r) (hr₀ : ∀ x, 0 ≤ r x)
    (hcomp : ∀ R : ℝ, IsCompact {x | r x ≤ R})
    (hg : ∀ᵐ x ∂μ, ‖grad A r x‖ ≤ 1)
    (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hv : ∀ R : ℝ, 0 < R → μ.real {x | r x ≤ R} ≤
      c * ∫ t in (0 : ℝ)..R, weight K t ^ m) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤ ((m : ℝ) * K / p) ^ p :=
  spectral_upper_bound hμ hA hp hf hf₀ hu hu' hw hr hr₀ hcomp hg
    (volumeGrowth_of_model hK hc hv) (mul_nonneg (Nat.cast_nonneg _) hK)

end Model

section Euclidean
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The ordinary Euclidean gradient, using the Riesz identification. -/
def euclideanFrame (_x : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem euclidean_growth (o : E) : VolumeGrowth μ (dist · o) 0 := by
  apply volumeGrowth_of_polynomial (m := Module.finrank ℝ E)
    (c := μ.real (ball 0 1)) measureReal_nonneg
  intro R hR
  change μ.real (closedBall o R) ≤ _
  rw [μ.addHaar_real_closedBall o (zero_le_one.trans hR), zero_mul, Real.exp_zero,
    mul_one, pow_succ, mul_comm (R ^ Module.finrank ℝ E) (μ.real _)]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hR) _) hR) measureReal_nonneg

/-- On a Euclidean space no distance, differential or growth hypothesis
remains. In particular a positive source bounded below by a positive
multiple of u^(p-1) cannot admit a positive entire solution. -/
theorem euclidean_spectral {p : ℝ} {f : ℝ → ℝ} {u : E → ℝ}
    (hp : 1 < p) (hf : ContinuousOn f (Ioi 0)) (hf₀ : ∀ s : ℝ, 0 < s → 0 < f s)
    (hu : ∀ x, 0 < u x) (hu' : ContDiff ℝ 1 u) (hw : Weak μ euclideanFrame p u f) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) = 0 := by
  have hd := LipschitzWith.dist_left (0 : E)
  have hg : ∀ᵐ x ∂μ, ‖grad euclideanFrame (dist · (0 : E)) x‖ ≤ 1 := by
    refine Eventually.of_forall fun x => ?_
    change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (dist · (0 : E)) x)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hd
  have ha : Continuous (euclideanFrame (E := E)) := continuous_const
  have hs := spectral_upper_bound (ν := μ) (Measure.AbsolutelyContinuous.refl μ)
    ha hp hf hf₀ hu hu' hw hd.locallyLipschitz (fun _ => dist_nonneg)
    (fun R => isCompact_closedBall (0 : E) R) hg (euclidean_growth 0) le_rfl
  rw [zero_div, Real.zero_rpow (zero_lt_one.trans hp).ne'] at hs
  refine le_antisymm hs (le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_)
  rintro _ ⟨s, hs', rfl⟩
  exact (div_pos (hf₀ s hs') (Real.rpow_pos_of_pos hs' _)).le

end Euclidean

end
end PLaplace.Spectral
