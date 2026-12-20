module

public import SmallDensity
public import LocalDropGlobal
public import ConstantBarrier
public import BarrierScale
public import BallSpheres

/-! # From the conditional logarithmic estimate to density oscillation -/

@[expose] public section
noncomputable section
namespace PLaplace.SmallDensity
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology Function
open PLaplace.VolumeTransfer PLaplace.Dirichlet.Drop.Superlevel PLaplace.Normal.LocalData
open scoped Manifold ContDiff ENNReal NNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {u : M → ℝ} {K p R χ C a b B q : ℝ} {f : ℝ → ℝ} {o x : M}

variable (I) in
def Frames (p χ C a b K : ℝ) (x : M) (r : ℝ) (u : M → ℝ) (f : ℝ → ℝ) : Prop :=
  let F := fun y => ‖mgradient I u y‖ / u y
  let v := fun y => -Real.log (u y)
  ∀ z : M, 0 < F z → K ≤ F z → closedBall z (F z)⁻¹ ⊆ ball x (2*r) →
    (∀ y ∈ closedBall z (F z)⁻¹, F y ≤ 2*F z) →
    (∀ y ∈ closedBall z (F z)⁻¹,
      1/(3*p) < correction p F v (source p expNeg f) z y → F z / 12 < F y) →
    AtScale (Fin (Module.finrank ℝ E - 1)) p χ C a b K F v f z

variable (I M) in
def Conditional (p χ C a b B : ℝ) : Prop :=
  ∀ (x : M) {r K D : ℝ}, 0 < r → 0 ≤ K → 0 ≤ D →
    ∀ u f, ContMDiffOn I 𝓘(ℝ) 1 u (ball x (2*r)) →
    (∀ z ∈ ball x (2*r), 0 < u z) →
    (∀ z ∈ ball x (2*r), |Scale.H f p (u z)| ≤ D^p) →
    Frames I p χ C a b K x r u f →
    ∀ y ∈ ball x r, ‖mgradient I u y‖ / u y ≤ B*(r⁻¹+K+D) ∧
      |Real.log (u y) - Real.log (u x)| ≤ r * (B*(r⁻¹+K+D))

variable (I M) in
theorem conditional (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    ∃ B > 0, Conditional I M p χ C a b B := by
  obtain ⟨B,hB,he⟩ := logarithmic_manifold (I := I) (M := M) hp ha hb hχ hC
  refine ⟨B,hB,?_⟩
  intro x r K D hr hk hD u f hu hpos hH hF y hy
  have h := he x hr hk hD u f hu hpos hH hF
  refine ⟨h _ hy,?_⟩
  let s := (dist y x + r)/2
  have hs : 0 < s := by unfold s; positivity
  have hsr : s < r := by unfold s; linarith only [mem_ball.mp hy]
  have hsub : closedBall x s ⊆ ball x (2*r) := closedBall_subset_ball (by linarith)
  have hv (z : M) (hz : z ∈ closedBall x s) :
      MDifferentiableAt I 𝓘(ℝ) (Real.log ∘ u) z ∧
        ‖mgradient I (Real.log ∘ u) z‖ ≤ B*(r⁻¹+K+D) := by
    have hd := (hu.contMDiffAt (isOpen_ball.mem_nhds (hsub hz))).mdifferentiableAt one_ne_zero
    have hz' := hpos z (hsub hz)
    have hl := Real.hasDerivAt_log hz'.ne'
    refine ⟨hl.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp z hd,?_⟩
    rw [mgradient_comp_hasDerivAt hl hd,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos hz',inv_mul_eq_div]
    exact h _ (closedBall_subset_ball hsr hz)
  have hys : y ∈ closedBall x s :=
    mem_closedBall.mpr (by unfold s; linarith only [mem_ball.mp hy])
  exact (gradient_distance_ball hs (fun z hz => (hv z hz).1)
    (fun z hz => (hv z hz).2) y hys).trans (mul_le_mul_of_nonneg_right hsr.le (by positivity))

theorem scaled_bound {w : ℝ} (hw : 0 < w) (hB : 0 < B)
    (_hR : 0 < R) (hk : 0 ≤ K) (hkr : K*R ≤ 1) (hr : 1/w < 4*R) :
    1/w * (B*((1/w)⁻¹+K+2*w)) ≤ 7*B := by
  have h := mul_le_mul_of_nonneg_left hr.le hk
  rw [one_div,inv_inv]
  rw [one_div] at h
  have hh : w⁻¹ * w = 1 := inv_mul_cancel₀ hw.ne'
  have hq : w⁻¹ * (w+K+2*w) ≤ 7 := by linarith only [h,hkr,hh]
  linarith only [mul_le_mul_of_nonneg_left hq hB.le]

theorem power_H {s : ℝ} (hs : 0 < s) (p q : ℝ) :
    |Scale.H (fun t => t ^ (p*(1+q)-1)) p s| = (s^q)^p := by
  unfold Scale.H
  rw [← Real.rpow_sub hs,← Real.rpow_mul hs.le,
    show p*(1+q)-1-(p-1) = q*p by ring,abs_of_pos (Real.rpow_pos_of_pos hs _)]

theorem exp_H {s A : ℝ} (hs : 1 ≤ A-s) (hp : 1 < p) :
    |Scale.H (fun t => -Real.exp (A-t)) p (A-s)| ≤ Real.exp (s/p) ^ p := by
  dsimp only [Scale.H]
  have hp' := zero_lt_one.trans hp
  rw [sub_sub_cancel,abs_div,abs_neg,abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _),← Real.exp_mul,
    div_mul_cancel₀ _ hp'.ne']
  exact div_le_self (Real.exp_pos _).le (Real.one_le_rpow hs (sub_nonneg.mpr hp.le))

theorem exp_shift {s t : ℝ} (hp : 1 < p)
    (h : Real.exp (t/p) ≤ 2*Real.exp (s/p)) :
    1 ≤ 1+s+p*Real.log 2-t := by
  have hp' := zero_lt_one.trans hp
  have hh := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,
    div_le_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne'] at hh
  linarith only [hh]

variable {w : M → ℝ}

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem power_oscillation (h : Conditional I M p χ C a b B)
    (hB : 0 < B) (hp : 1 < p) (hq : 0 < q) (hR : 0 < R)
    (hk : 0 ≤ K) (hkr : K*R ≤ 1)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hpos : ∀ z ∈ ball o (2*R), 0 < u z)
    (hw : w = fun z => (u z)^q)
    (hr : 1/w x < 4*R) (hsub : ball x (2/w x) ⊆ ball o (2*R))
    (hbound : ∀ z ∈ ball x (2/w x), w z ≤ 2*w x)
    (hf : Frames I p χ C a b K x (1/w x) u (fun s => s ^ (p*(1+q)-1)))
    (hx : x ∈ ball o (7*R/4)) :
    ∀ y ∈ ball x (1/w x), Real.log (w x) - Real.log (w y) ≤ q*(7*B) := by
  have hx' := hpos x (ball_subset_ball (by linarith : 7*R/4 ≤ 2*R) hx)
  have hm : 0 < w x := by rw [hw]; exact Real.rpow_pos_of_pos hx' _
  have he : 2*(1/w x) = 2/w x := by ring
  rw [← he] at hsub hbound
  have hH (z : M) (hz : z ∈ ball x (2*(1/w x))) :
      |Scale.H (fun s => s ^ (p*(1+q)-1)) p (u z)| ≤ (2*w x)^p := by
    rw [power_H (hpos z (hsub hz))]
    have hh := hbound z hz
    rw [hw] at hh ⊢
    exact Real.rpow_le_rpow (Real.rpow_pos_of_pos (hpos _ (hsub hz)) _).le hh
      (zero_lt_one.trans hp).le
  intro y hy
  have hxy := (h x (by positivity : 0 < 1/w x) hk (by positivity : 0 ≤ 2*w x)
    u _ (hu.mono hsub) (fun _ hz => hpos _ (hsub hz)) hH hf y hy).2
  have hy' := hpos y (hsub (ball_subset_ball (by linarith [one_div_pos.mpr hm]) hy))
  have hl := hxy.trans (scaled_bound hm hB hR hk hkr hr)
  rw [hw,Real.log_rpow hx',Real.log_rpow hy',← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hq.le
  rw [← neg_sub]
  exact (neg_le_abs _).trans hl

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem exponential_oscillation (h : Conditional I M p χ C a b B)
    (hB : 0 < B) (hp : 1 < p) (hR : 0 < R)
    (hk : 0 ≤ K) (hkr : K*R ≤ 1)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hw : w = fun z => Real.exp (u z/p))
    (hr : 1/w x < 4*R) (hsub : ball x (2/w x) ⊆ ball o (2*R))
    (hbound : ∀ z ∈ ball x (2/w x), w z ≤ 2*w x)
    (hf : let A := 1+u x+p*Real.log 2
          Frames I p χ C a b K x (1/w x) (fun z => A-u z) (fun s => -Real.exp (A-s))) :
    ∀ y ∈ ball x (1/w x), Real.log (w x) - Real.log (w y) ≤
      Real.exp (7*B) * (1+p*Real.log 2) / p := by
  let A := 1+u x+p*Real.log 2
  let V := fun z => A-u z
  have hm : 0 < w x := by rw [hw]; exact Real.exp_pos _
  have he : 2*(1/w x) = 2/w x := by ring
  rw [← he] at hsub hbound
  have hv (z : M) (hz : z ∈ ball x (2*(1/w x))) : 1 ≤ V z := by
    have hh := hbound z hz
    rw [hw] at hh
    exact exp_shift hp hh
  have hV : ContMDiffOn I 𝓘(ℝ) 1 V (ball x (2*(1/w x))) :=
    contMDiffOn_const.sub (hu.mono hsub)
  have hH (z : M) (hz : z ∈ ball x (2*(1/w x))) :
      |Scale.H (fun s => -Real.exp (A-s)) p (V z)| ≤ (2*w x)^p := by
    refine (exp_H (s := u z) (A := A) (hv z hz) hp).trans ?_
    have hh := hbound z hz
    rw [hw] at hh ⊢
    exact Real.rpow_le_rpow (Real.exp_pos _).le hh (zero_lt_one.trans hp).le
  have hpos (z : M) (hz : z ∈ ball x (2*(1/w x))) := zero_lt_one.trans_le (hv z hz)
  intro y hy
  have hxy := (h x (by positivity : 0 < 1/w x) hk (by positivity : 0 ≤ 2*w x)
    V _ hV hpos hH hf y hy).2
  have hl := (le_abs_self _).trans (hxy.trans (scaled_bound hm hB hR hk hkr hr))
  have hx' := hpos x (mem_ball_self (by positivity))
  have hy' := hpos y (ball_subset_ball (by linarith [one_div_pos.mpr hm]) hy)
  have he' := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hl)
  rw [Real.exp_add,Real.exp_log hx',Real.exp_log hy'] at he'
  rw [hw,Real.log_exp,Real.log_exp,← sub_div]
  apply div_le_div_of_nonneg_right _ (zero_lt_one.trans hp).le
  unfold V A at he'
  linarith only [he',mul_nonneg (zero_lt_one.trans hp).le
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem final_bound (h : Conditional I M p χ C a b B)
    (hB : 0 < B) (hR : 0 < R) (hk : 0 ≤ K) (hkr : K*R ≤ 1)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hpos : ∀ z ∈ ball o (2*R), 0 < u z)
    {D : ℝ} (hD : 0 < D)
    (hH : ∀ z ∈ ball o (3*R/2), |Scale.H f p (u z)| ≤ (D/R)^p)
    (hf : ∀ z ∈ ball o R, Frames I p χ C a b K z (R/4) u f) :
    ∀ y ∈ ball o R, ‖mgradient I u y‖ / u y ≤ B*(5+D)/R := by
  intro y hy
  have hi : ball y (2*(R/4)) ⊆ ball o (3*R/2) := by
    intro z hz
    exact mem_ball.mpr (by linarith only [mem_ball.mp hz,mem_ball.mp hy,dist_triangle z y o])
  have hj := hi.trans (ball_subset_ball (by linarith : 3*R/2 ≤ 2*R))
  have hr : 0 < R/4 := by positivity
  have he := (h y hr hk (by positivity : 0 ≤ D/R) u f (hu.mono hj)
    (fun _ hz => hpos _ (hj hz)) (fun _ hz => hH _ (hi hz)) (hf y hy)
    y (mem_ball_self hr)).1
  refine he.trans ?_
  rw [le_div_iff₀ hR,mul_assoc,add_mul,add_mul,div_mul_cancel₀ _ hR.ne',
    show (R/4)⁻¹ * R = 4 by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith only [hkr]) hB.le

open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

local instance oscBorel : MeasurableSpace M := borel M
local instance oscIsBorel : BorelSpace M := ⟨rfl⟩

variable [ConnectedSpace M]

/-- The extra radius condition used to absorb K comes from the selected
point itself. The lower volume bound is supplied by Bishop--Gromov. -/
theorem density_at_scale {L : ℝ} (hn : 0 < Module.finrank ℝ E)
    (hR : 0 < R) (hk : 0 ≤ K) (hkr : K*R ≤ 1)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hw : ∀ z ∈ ball o (2*R), 0 < w z) (hc : ContinuousOn w (ball o (2*R)))
    (hi : IntegrableOn (fun z => w z ^ Module.finrank ℝ E) (ball o (2*R)) (dV I M))
    (hlocal : ∀ x ∈ ball o (7*R/4), 1/w x < 4*R → ball x (2/w x) ⊆ ball o (2*R) →
      (∀ y ∈ ball x (2/w x), w y ≤ 2*w x) →
      ∀ y ∈ ball x (1/w x), Real.log (w x) - Real.log (w y) ≤ L)
    (hsmall : R^(Module.finrank ℝ E) / (dV I M).real (ball o (2*R)) *
      (∫ y in ball o (2*R), w y ^ (Module.finrank ℝ E) ∂dV I M) ≤
      Real.exp (-L)^(Module.finrank ℝ E) / (2*ratio (Module.finrank ℝ E))) :
    ∀ y ∈ ball o (3*R/2), w y ≤ 16/R := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  have : (dV I M).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (bundleMetric I M)
  rcases select hR hw hc with h|⟨x,hx,hp,ht,hsub,hbound⟩
  · exact h
  have hpos : 0 < (dV I M).real (ball o (2*R)) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨o,mem_ball_self (by positivity)⟩).ne'
      measure_ball_lt_top.ne
  have hsize : ball x (1/w x) ⊆ ball o (2*R) :=
    (ball_subset_ball (div_le_div_of_nonneg_right (by norm_num) hp.le)).trans hsub
  have hm := mass_on_ball (Real.exp_pos (-L)) hw hi hsize hp
    (fun y hy => log_lower hp (hw y (hsize hy)) (hlocal x hx ht hsub hbound y hy))
  let n := Module.finrank ℝ E
  have hb : (dV I M).real (ball o (2*R)) ≤
      ratio n * (R/(1/w x))^n * (dV I M).real (ball x (1/w x)) :=
    volume_ratio hn hR hk hkr hRic x hx _ (by positivity) ht
  have hD := ratio_pos hn
  rw [div_div_eq_mul_div,div_one,mul_pow] at hb
  rw [mul_pow] at hm
  have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.exp_pos (-L)).le n)
  have hq := mul_le_mul_of_nonneg_left hm (mul_pos hD (pow_pos hR n)).le
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hpos (by positivity)] at hsmall
  exfalso
  unfold n at *
  linarith only [hh,hq,hsmall,mul_pos (pow_pos (Real.exp_pos (-L)) (Module.finrank ℝ E)) hpos]

/-- For q = p/(n-p), the exponent p*(1+q)-1 is precisely p*-1. -/
theorem power_estimate (h : Conditional I M p χ C a b B)
    (hn : 0 < Module.finrank ℝ E) (hB : 0 < B) (hp : 1 < p) (hq : 0 < q)
    (hR : 0 < R) (hk : 0 ≤ K) (hkr : K*R ≤ 1)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hpos : ∀ z ∈ ball o (2*R), 0 < u z)
    (hf : ∀ x : M, ∀ r > 0, ball x (2*r) ⊆ ball o (2*R) →
      Frames I p χ C a b K x r u (fun s => s ^ (p*(1+q)-1)))
    (hi : IntegrableOn (fun z => ((u z)^q) ^ Module.finrank ℝ E) (ball o (2*R)) (dV I M))
    (hsmall : R^(Module.finrank ℝ E) / (dV I M).real (ball o (2*R)) *
      (∫ y in ball o (2*R), ((u y)^q) ^ (Module.finrank ℝ E) ∂dV I M) ≤
      Real.exp (-(q*(7*B)))^(Module.finrank ℝ E) / (2*ratio (Module.finrank ℝ E))) :
    ∀ y ∈ ball o R, ‖mgradient I u y‖ / u y + (u y)^q ≤ (B*(5+16)+16)/R := by
  let w := fun y => (u y)^q
  have hw (z : M) (hz : z ∈ ball o (2*R)) : 0 < w z := Real.rpow_pos_of_pos (hpos _ hz) _
  have hc : ContinuousOn w (ball o (2*R)) :=
    hu.continuousOn.rpow_const (fun _ _ => Or.inr hq.le)
  have hm : ∀ z ∈ ball o (3*R/2), w z ≤ 16/R := by
    refine density_at_scale hn hR hk hkr hRic hw hc hi ?_ hsmall
    intro x hx hr hs hbound
    have hx' := hw _ (ball_subset_ball (by linarith : 7*R/4 ≤ 2*R) hx)
    refine power_oscillation h hB hp hq hR hk hkr hu hpos rfl hr hs hbound ?_ hx
    exact hf x _ (by positivity) (by rw [show 2*(1/w x) = 2/w x by ring]; exact hs)
  have hh (z : M) (hz : z ∈ ball o (3*R/2)) :
      |Scale.H (fun s => s ^ (p*(1+q)-1)) p (u z)| ≤ (16/R)^p := by
    have hz' := ball_subset_ball (by linarith : 3*R/2 ≤ 2*R) hz
    rw [power_H (hpos z hz')]
    exact Real.rpow_le_rpow (hw _ hz').le (hm _ hz) (zero_lt_one.trans hp).le
  have hj (z : M) (hz : z ∈ ball o R) : ball z (2*(R/4)) ⊆ ball o (2*R) := by
    intro t ht
    exact mem_ball.mpr (by linarith only [hR,mem_ball.mp ht,mem_ball.mp hz,dist_triangle t z o])
  intro y hy
  have hg := final_bound h hB hR hk hkr hu hpos (by norm_num : (0:ℝ)<16) hh
    (fun z hz => hf z _ (by positivity) (hj z hz)) y hy
  rw [add_div]
  exact add_le_add hg (hm _ (ball_subset_ball (by linarith : R ≤ 3*R/2) hy))

/-- This part also applies to sign-changing solutions. The logarithmic
estimate is applied to the reflected positive function on the selected ball. -/
theorem exponential_density (h : Conditional I M p χ C a b B)
    (hn : 0 < Module.finrank ℝ E) (hB : 0 < B) (hp : 1 < p)
    (hR : 0 < R) (hk : 0 ≤ K) (hkr : K*R ≤ 1)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hf : ∀ x ∈ ball o (7*R/4),
      let r := 1 / Real.exp (u x/p)
      let A := 1 + u x + p * Real.log 2
      ball x (2*r) ⊆ ball o (2*R) →
      (∀ z ∈ ball x (2*r), Real.exp (u z/p) ≤ 2*Real.exp (u x/p)) →
      Frames I p χ C a b K x r (fun z => A-u z) (fun s => -Real.exp (A-s)))
    (hi : IntegrableOn (fun z => Real.exp (u z/p) ^ Module.finrank ℝ E)
      (ball o (2*R)) (dV I M))
    (hsmall : R^(Module.finrank ℝ E) / (dV I M).real (ball o (2*R)) *
      (∫ y in ball o (2*R), Real.exp (u y/p) ^ (Module.finrank ℝ E) ∂dV I M) ≤
      Real.exp (-(Real.exp (7*B) * (1+p*Real.log 2) / p))^(Module.finrank ℝ E) /
        (2*ratio (Module.finrank ℝ E))) :
    ∀ y ∈ ball o (3*R/2), Real.exp (u y/p) ≤ 16/R := by
  have hc : ContinuousOn (fun y => Real.exp (u y/p)) (ball o (2*R)) :=
    Real.continuous_exp.comp_continuousOn (hu.continuousOn.div_const p)
  refine density_at_scale hn hR hk hkr hRic (fun _ _ => Real.exp_pos _) hc hi ?_ hsmall
  intro x hx hr hs hbound
  apply exponential_oscillation h hB hp hR hk hkr hu rfl hr hs hbound
  have he : 2*(1/Real.exp (u x/p)) = 2/Real.exp (u x/p) := by ring
  exact hf x hx (by rw [he]; exact hs) (by rw [he]; exact hbound)

open PLaplace.Existence PLaplace.WeakRay PLaplace.Continuation

variable (I M) in
/-- The lower barrier for a positive exponential solution. The constant
is fixed at radius one quarter before R, K and the solution are chosen. -/
theorem exponential_lower (hn : 2 ≤ Module.finrank ℝ E) (hp : 1 < p) :
    ∃ W > 0, ∀ {o : M} {R K : ℝ} {u : M → ℝ}, 0 < R → 0 ≤ K → K*R ≤ 1 →
      BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))) →
      ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)) →
      (∀ z ∈ ball o (2*R), 0 < u z) →
      SmoothWeakOn I (dV I M) (ball o (2*R)) p u Real.exp →
      ∀ x ∈ ball o (3*R/2), W*R^p ≤ (u x)^(p-1) := by
  have hm : 0 < Module.finrank ℝ E - 1 := by omega
  obtain ⟨T,hT,hb⟩ := constant_barrier_lower hm hp (by norm_num : (0:ℝ) < 1/2)
  refine ⟨T^(p-1),by positivity,?_⟩
  intro o R K u hR hk hkr hRic hu hpos hw x hx
  have hr : 0 < R/4 := by positivity
  have hsub : ball x (2*(R/4)) ⊆ ball o (2*R) := by
    intro z hz
    exact mem_ball.mpr (by linarith only [mem_ball.mp hz,mem_ball.mp hx,dist_triangle z x o])
  have hsub' : closedBall x (R/4) ⊆ ball o (2*R) :=
    (closedBall_subset_ball (by linarith : R/4 < 2*(R/4))).trans hsub
  have hric : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball x (R/4))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))) :=
    fun z hz => hRic z (ball_subset_ball (by linarith : 2*R ≤ 6*R) (hsub' (ball_subset_closedBall hz)))
  have hs : (sphere x (R/4)).Nonempty := by
    obtain ⟨z,hz⟩ := ball_sphere_nonempty o hR hu hw (fun _ _ => Real.exp_pos _)
      (by positivity : 0 < 7*R/4) (by linarith)
    have hc : Continuous (fun y : M => dist y x) := continuous_id.dist continuous_const
    have hd : R/4 ≤ dist z x := by
      linarith only [mem_sphere.mp hz,mem_ball.mp hx,dist_triangle z x o]
    obtain ⟨y,hy⟩ := intermediate_value_univ x z hc
      (show R/4 ∈ Icc (dist x x) (dist z x) from ⟨by simpa only [dist_self] using hr.le,hd⟩)
    exact ⟨y,mem_sphere.mpr hy⟩
  have hi : 0 ≤ sInf (u '' sphere x (R/4)) := by
    apply le_csInf (hs.image u)
    rintro _ ⟨z,hz,rfl⟩
    exact (hpos _ (hsub' (sphere_subset_closedBall hz))).le
  have hl := lemma_2_6_smooth x hn hp hk hr hric
    (h := fun _ => 1) continuousOn_const (fun _ _ => zero_le_one)
    isOpen_ball hsub' hu hw (fun _ _ => Real.exp_pos _)
    (fun z hz => Real.one_le_exp_iff.mpr (hpos z (hsub' (ball_subset_closedBall hz))).le) hs
  rw [← barrier_eq_double_integral] at hl
  have h1 := hb (K/R⁻¹) (by positivity) (by rw [div_inv_eq_mul]; linarith) (R^p) (by positivity)
  have he := barrier_scale (Module.finrank ℝ E - 1) (f := fun _ => R^p) hp hk
    (by norm_num : (0:ℝ) < (1/2)/2) (inv_pos.mpr hR) (fun _ _ => (Real.rpow_pos_of_pos hR p).le)
  rw [he,show (1/2)/2/R⁻¹ = R/4 by rw [div_inv_eq_mul]; ring] at h1
  simp only [Real.inv_rpow hR.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hR p).ne'] at h1
  have h2 := h1.trans (hl.trans (sub_le_self _ hi))
  have hpow := Real.rpow_pos_of_pos hR p
  have h3 := Real.rpow_le_rpow (by positivity) h2 (sub_pos.mpr hp).le
  rw [Real.mul_rpow hT.le (Real.rpow_pos_of_pos hpow (1/(p-1))).le,one_div,
    Real.rpow_inv_rpow hpow.le (sub_pos.mpr hp).ne'] at h3
  exact h3

theorem exp_positive_H {s W : ℝ} (hs : 0 < s) (hp : 1 < p)
    (hw : 0 < W) (hR : 0 < R) (h1 : W*R^p ≤ s^(p-1))
    (h2 : Real.exp (s/p) ≤ 16/R) :
    |Scale.H Real.exp p s| ≤ (((16:ℝ)^p + Real.exp 1/W)^(p⁻¹)/R)^p := by
  have hp' := zero_lt_one.trans hp
  have hq := Real.rpow_pos_of_pos hs (p-1)
  have hd : 0 < (16:ℝ)^p + Real.exp 1/W := by positivity
  unfold Scale.H
  rw [abs_of_pos (div_pos (Real.exp_pos _) hq),Real.div_rpow (Real.rpow_pos_of_pos hd _).le hR.le,
    Real.rpow_inv_rpow hd.le hp'.ne',add_div]
  rcases le_total s 1 with hl|hl
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [div_div]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hl) (by positivity) h1
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (div_le_self (Real.exp_pos _).le (Real.one_le_rpow hl (sub_nonneg.mpr hp.le))).trans ?_
    have he := Real.rpow_le_rpow (Real.exp_pos _).le h2 hp'.le
    rw [← Real.exp_mul,div_mul_cancel₀ _ hp'.ne',Real.div_rpow (by norm_num : (0:ℝ) ≤ 16) hR.le] at he
    exact he

/-- In the exponential case positivity gives a second comparison,
this time from below. Together the two comparisons control H. -/
theorem exponential_estimate (h : Conditional I M p χ C a b B)
    (hn : 2 ≤ Module.finrank ℝ E) (hB : 0 < B) (hp : 1 < p) :
    ∃ Z > 0, ∀ {o : M} {R K : ℝ} {u : M → ℝ}, 0 < R → 0 ≤ K → K*R ≤ 1 →
      BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))) →
      ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)) →
      (∀ z ∈ ball o (2*R), 0 < u z) →
      SmoothWeakOn I (dV I M) (ball o (2*R)) p u Real.exp →
      (∀ z ∈ ball o R, Frames I p χ C a b K z (R/4) u Real.exp) →
      (∀ x ∈ ball o (7*R/4),
        let r := 1 / Real.exp (u x/p)
        let A := 1 + u x + p * Real.log 2
        ball x (2*r) ⊆ ball o (2*R) →
        (∀ z ∈ ball x (2*r), Real.exp (u z/p) ≤ 2*Real.exp (u x/p)) →
        Frames I p χ C a b K x r (fun z => A-u z) (fun s => -Real.exp (A-s))) →
      IntegrableOn (fun z => Real.exp (u z/p) ^ Module.finrank ℝ E)
        (ball o (2*R)) (dV I M) →
      R^(Module.finrank ℝ E) / (dV I M).real (ball o (2*R)) *
        (∫ y in ball o (2*R), Real.exp (u y/p) ^ (Module.finrank ℝ E) ∂dV I M) ≤
        Real.exp (-(Real.exp (7*B) * (1+p*Real.log 2) / p))^(Module.finrank ℝ E) /
          (2*ratio (Module.finrank ℝ E)) →
      ∀ y ∈ ball o R, ‖mgradient I u y‖ / u y + Real.exp (u y/p) ≤ Z/R := by
  obtain ⟨W,hW,hlo⟩ := exponential_lower I M hn hp
  let D := ((16:ℝ)^p + Real.exp 1/W)^(p⁻¹)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨B*(5+D)+16,by positivity,?_⟩
  intro o R K u hR hk hkr hRic hu hpos hw hf hf' hi hsmall
  have hupp := exponential_density h (by omega) hB hp hR hk hkr hRic hu hf' hi hsmall
  have hl := hlo hR hk hkr hRic hu hpos hw
  have hh (z : M) (hz : z ∈ ball o (3*R/2)) :
      |Scale.H Real.exp p (u z)| ≤ (D/R)^p :=
    exp_positive_H (hpos _ (ball_subset_ball (by linarith : 3*R/2 ≤ 2*R) hz)) hp hW hR
      (hl _ hz) (hupp _ hz)
  intro y hy
  have hg := final_bound h hB hR hk hkr hu hpos hD hh hf y hy
  rw [add_div]
  exact add_le_add hg (hupp _ (ball_subset_ball (by linarith : R ≤ 3*R/2) hy))

variable (I M) in
/-- The critical power with the conditional estimate discharged. The
remaining local hypotheses concern the realization of AtScale. -/
theorem proposition_2_7_power (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hpn : p < (Module.finrank ℝ E : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    let n := Module.finrank ℝ E
    let q := p / ((n:ℝ)-p)
    ∃ ε > 0, ∃ Z > 0, ∀ {o : M} {R K : ℝ} {u : M → ℝ}, 0 < R → 0 ≤ K → K*R ≤ 1 →
      BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
        (((n - 1 : ℕ) : ℝ) * (-(K^2))) →
      ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)) →
      (∀ z ∈ ball o (2*R), 0 < u z) →
      (∀ x : M, ∀ r > 0, ball x (2*r) ⊆ ball o (2*R) →
        Frames I p χ C a b K x r u (fun s => s ^ ((n:ℝ)*p/((n:ℝ)-p)-1))) →
      IntegrableOn (fun z => ((u z)^q)^n) (ball o (2*R)) (dV I M) →
      R^n / (dV I M).real (ball o (2*R)) *
        (∫ y in ball o (2*R), ((u y)^q)^n ∂dV I M) ≤ ε →
      ∀ y ∈ ball o R, ‖mgradient I u y‖ / u y + (u y)^q ≤ Z/R := by
  intro n q
  obtain ⟨B,hB,h⟩ := conditional I M hp ha hb hχ hC
  have hn' : 0 < n := by unfold n; omega
  have hD := ratio_pos hn'
  have hq : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hpn)
  refine ⟨Real.exp (-(q*(7*B)))^n / (2*ratio n),by positivity,B*(5+16)+16,by positivity,?_⟩
  intro o R K u hR hk hkr hRic hu hpos hf hi hs
  have he : (n:ℝ)*p/((n:ℝ)-p)-1 = p*(1+q)-1 := by
    have hd : (n:ℝ)-p ≠ 0 := (sub_pos.mpr hpn).ne'
    unfold q
    field_simp
    ring
  rw [he] at hf
  exact power_estimate h hn' hB hp hq hR hk hkr hRic hu hpos hf hi hs

variable (I M) in
/-- One threshold works for the real-valued density estimate as well
as the full logarithmic gradient estimate for positive solutions. -/
theorem proposition_2_7_exponential (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) :
    let n := Module.finrank ℝ E
    ∃ ε > 0, ∃ Z > 0, ∀ {o : M} {R K : ℝ} {u : M → ℝ}, 0 < R → 0 ≤ K → K*R ≤ 1 →
      BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
        (((n - 1 : ℕ) : ℝ) * (-(K^2))) →
      ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)) →
      SmoothWeakOn I (dV I M) (ball o (2*R)) p u Real.exp →
      (∀ x ∈ ball o (7*R/4),
        let r := 1 / Real.exp (u x/p)
        let A := 1 + u x + p * Real.log 2
        ball x (2*r) ⊆ ball o (2*R) →
        (∀ z ∈ ball x (2*r), Real.exp (u z/p) ≤ 2*Real.exp (u x/p)) →
        Frames I p χ C a b K x r (fun z => A-u z) (fun s => -Real.exp (A-s))) →
      IntegrableOn (fun z => Real.exp (u z/p) ^ n) (ball o (2*R)) (dV I M) →
      R^n / (dV I M).real (ball o (2*R)) *
        (∫ y in ball o (2*R), Real.exp (u y/p)^n ∂dV I M) ≤ ε →
      (∀ y ∈ ball o (3*R/2), Real.exp (u y/p) ≤ 16/R) ∧
      ((∀ z ∈ ball o (2*R), 0 < u z) →
        (∀ z ∈ ball o R, Frames I p χ C a b K z (R/4) u Real.exp) →
        ∀ y ∈ ball o R, ‖mgradient I u y‖ / u y + Real.exp (u y/p) ≤ Z/R) := by
  intro n
  obtain ⟨B,hB,h⟩ := conditional I M hp ha hb hχ hC
  obtain ⟨Z,hZ,hz⟩ := exponential_estimate h hn hB hp
  have hn' : 0 < n := by unfold n; omega
  have hD := ratio_pos hn'
  refine ⟨Real.exp (-(Real.exp (7*B) * (1+p*Real.log 2) / p))^n / (2*ratio n),
    by positivity,Z,hZ,?_⟩
  intro o R K u hR hk hkr hRic hu hw hf hi hs
  exact ⟨exponential_density h hn' hB hp hR hk hkr hRic hu hf hi hs,
    fun hpos hg => hz hR hk hkr hRic hu hpos hw hg hf hi hs⟩

end PLaplace.SmallDensity
end
