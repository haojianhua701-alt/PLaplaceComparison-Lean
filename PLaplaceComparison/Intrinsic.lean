module

public import PLaplaceComparison.Picone
public import TauCeti.Geometry.Manifold.Riemannian.Rademacher
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

@[expose] public section

/-! # Picone's inequality on a Riemannian manifold

The weak equation is tested against functions that are locally Lipschitz in
charts and have compact support in the open domain. The volume and gradient
are the Riemannian ones. The extended integral formulation avoids relying
on the convention that the Bochner integral of a nonintegrable function is zero.
-/

noncomputable section
namespace PLaplace.Intrinsic

open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {u η : M → ℝ} {p : ℝ} {f : ℝ → ℝ} {Ω : Set M} {L : ℝ≥0}

variable (I) in
/-- Local Lipschitz regularity in smooth parametrizations, including inverse
coordinate charts. Only the germ at points of the domain is tested. -/
def Test (Ω : Set M) (φ : M → ℝ) : Prop :=
  HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    ∀ (g : E → M) (z : E), g z ∈ Ω → ContMDiffAt 𝓘(ℝ,E) I 1 g z →
      ∃ C : ℝ≥0, ∃ t ∈ 𝓝 z, LipschitzOnWith C (φ ∘ g) t

variable (I) in
def Weak (Ω : Set M) (p : ℝ) (u : M → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ φ : M → ℝ, Test I Ω φ →
    let μ := (TauCeti.riemannianVolume I M).restrict Ω
    let flux := fun x => ‖mgradient I u x‖ ^ (p-2) *
      ⟪mgradient I u x, mgradient I φ x⟫_ℝ
    Integrable flux μ ∧ Integrable (fun x => f (u x) * φ x) μ ∧
      (∫ x, flux x ∂μ) = ∫ x, f (u x) * φ x ∂μ

def testFn (p : ℝ) (u η : M → ℝ) (x : M) := η x ^ p * u x ^ (1-p)

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem test_mem (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hη : LipschitzWith L η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    Test I Ω (testFn p u η) := by
  have hsub : Function.support (testFn p u η) ⊆ Function.support η := by
    intro x hx
    change η x ≠ 0
    intro hz
    exact hx (by rw [testFn, hz, Real.zero_rpow (zero_lt_one.trans hp).ne', zero_mul])
  refine ⟨hc.mono hsub, (closure_mono hsub).trans hs, ?_⟩
  intro g z hz hg
  obtain ⟨r,hr,C,hC⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hg
  have hηg : LipschitzOnWith (L*C) (η ∘ g) (Metric.ball z r) :=
    hη.comp_lipschitzOnWith hC
  have hu' : ContDiffAt ℝ 1 (u ∘ g) z :=
    contMDiffAt_iff_contDiffAt.mp ((hd.contMDiffAt (hΩ.mem_nhds hz)).comp z hg)
  have hu'' : ContDiffAt ℝ 1 (fun x => u (g x) ^ (1-p)) z :=
    hu'.rpow_const_of_ne (hu _ hz).ne'
  obtain ⟨B,s,hs',hB⟩ := hu''.exists_lipschitzOnWith
  have hpow : ContDiff ℝ 1 (fun y : ℝ => y^p) :=
    ContDiff.rpow_const_of_le (m := 1) contDiff_id (by simpa using hp.le)
  have hmul : ContDiff ℝ 1 (fun y : ℝ × ℝ => y.1 * y.2) :=
    contDiff_fst.mul contDiff_snd
  have hh : LocallyLipschitz (fun y : ℝ × ℝ => y.1 ^ p * y.2) :=
    hmul.locallyLipschitz.comp ((hpow.comp contDiff_fst).prodMk contDiff_snd).locallyLipschitz
  let G := fun x => (η (g x), u (g x) ^ (1-p))
  have hG : LipschitzOnWith (max (L*C) B) G (Metric.ball z r ∩ s) :=
    (hηg.mono inter_subset_left).prodMk (hB.mono inter_subset_right)
  have ht := inter_mem (Metric.ball_mem_nhds z hr) hs'
  obtain ⟨K,T,hT,hK⟩ := hh (G z)
  have hcont : ContinuousAt G z := (hG.continuousOn.continuousAt ht)
  refine ⟨K * max (L*C) B,_,inter_mem ht (hcont.preimage_mem_nhds hT),?_⟩
  exact hK.comp (hG.mono inter_subset_left) fun _ h => h.2

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem grad_test {x : M} (hp : 1 < p) (hu : 0 < u x)
    (du : MDifferentiableAt I 𝓘(ℝ) u x) (dη : MDifferentiableAt I 𝓘(ℝ) η x) :
    mgradient I (testFn p u η) x =
      (p * η x ^ (p-1) * u x ^ (1-p)) • mgradient I η x +
      (η x ^ p * ((1-p) * u x ^ (-p))) • mgradient I u x := by
  let a := fun t : ℝ => t ^ p
  let b := fun t : ℝ => t ^ (1-p)
  have da : HasDerivAt a (p * η x ^ (p-1)) (η x) :=
    Real.hasDerivAt_rpow_const (Or.inr hp.le)
  have db : HasDerivAt b ((1-p) * u x ^ (-p)) (u x) := by
    rw [← show 1-p-1 = -p by ring]
    exact Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hA := da.differentiableAt.comp_mdifferentiableAt dη
  have hB := db.differentiableAt.comp_mdifferentiableAt du
  have hprod : mgradient I (testFn p u η) x =
      a (η x) • mgradient I (b ∘ u) x + b (u x) • mgradient I (a ∘ η) x := by
    change mgradient I ((a ∘ η) * (b ∘ u)) x = _
    apply ext_inner_right ℝ
    intro v
    rw [inner_mgradient, mvfderiv_mul hA hB]
    simp only [inner_add_left, real_inner_smul_left, inner_mgradient]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  rw [hprod, mgradient_comp_hasDerivAt db du, mgradient_comp_hasDerivAt da dη,
    smul_smul, smul_smul, add_comm, mul_comm (b (u x))]

theorem picone_pairing (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : Weak I Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    let μ := (TauCeti.riemannianVolume I M).restrict Ω
    let H := fun x => f (u x) / u x ^ (p-1) * η x ^ p
    Integrable H μ ∧ ∃ F : M → ℝ, Integrable F μ ∧
      (∫ x, H x ∂μ) = (∫ x, F x ∂μ) ∧
      (∀ᵐ x ∂μ, F x ≤ ‖mgradient I η x‖ ^ p) := by
  let μ := (TauCeti.riemannianVolume I M).restrict Ω
  have he : (fun x => f (u x) / u x ^ (p-1) * η x ^ p) =ᵐ[μ]
      fun x => f (u x) * testFn p u η x := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [testFn, show 1-p = -(p-1) by ring, Real.rpow_neg (hu _ hx).le, div_eq_mul_inv]
    ring
  obtain ⟨hF,hG,hEq⟩ := hw _ (test_mem hp hΩ hu hd hη hc hs)
  refine ⟨hG.congr he.symm, _, hF, (integral_congr_ae he).trans hEq.symm, ?_⟩
  have hdiff : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ) η x :=
    ae_restrict_of_ae (hη.ae_mdifferentiableAt (I := I))
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hdiff] with x hx hηx
  have dhu := (hd.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt (by norm_num)
  rw [grad_test hp (hu _ hx) dhu hηx]
  exact Picone.picone_bound p (u x) (η x) hp (hu x hx) (ht x)
    (mgradient I u x) (mgradient I η x)

/-- Picone's inequality for nonnegative integrals, on an arbitrary open set. -/
theorem picone (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hf : ∀ x ∈ Ω, 0 ≤ f (u x))
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : Weak I Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    let μ := (TauCeti.riemannianVolume I M).restrict Ω
    (∫⁻ x, ENNReal.ofReal (f (u x) / u x ^ (p-1) * η x ^ p) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖mgradient I η x‖ ^ p) ∂μ := by
  let μ := (TauCeti.riemannianVolume I M).restrict Ω
  obtain ⟨hH,F,hF,hEq,hBound⟩ := picone_pairing hp hΩ hu hd hw hη ht hc hs
  have hpos : 0 ≤ᵐ[μ] fun x => f (u x) / u x ^ (p-1) * η x ^ p := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact mul_nonneg (div_nonneg (hf _ hx) (Real.rpow_nonneg (hu _ hx).le _))
      (Real.rpow_nonneg (ht _) _)
  have hmax : Integrable (fun x => max (F x) 0) μ := hF.pos_part
  have hmax0 : 0 ≤ᵐ[μ] fun x => max (F x) 0 :=
    Eventually.of_forall fun _ => le_max_right _ _
  refine le_trans ?_ (lintegral_mono_ae (f := fun x => ENNReal.ofReal (max (F x) 0)) ?_)
  · rw [← ofReal_integral_eq_lintegral_ofReal hH hpos, hEq,
      ← ofReal_integral_eq_lintegral_ofReal hmax hmax0]
    exact ENNReal.ofReal_le_ofReal (integral_mono hF hmax fun _ => le_max_left _ _)
  filter_upwards [hBound] with x hx
  exact ENNReal.ofReal_le_ofReal (max_le hx (Real.rpow_nonneg (norm_nonneg _) _))

/-- Signed source version when the energy is given by a Bochner integral. -/
theorem picone_real (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : Weak I Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω)
    (hi : IntegrableOn (fun x => ‖mgradient I η x‖ ^ p) Ω (TauCeti.riemannianVolume I M)) :
    (∫ x in Ω, f (u x) / u x ^ (p-1) * η x ^ p ∂TauCeti.riemannianVolume I M) ≤
      ∫ x in Ω, ‖mgradient I η x‖ ^ p ∂TauCeti.riemannianVolume I M := by
  obtain ⟨_,F,hF,hEq,hBound⟩ := picone_pairing hp hΩ hu hd hw hη ht hc hs
  exact hEq.trans_le (integral_mono_ae hF hi hBound)

omit [IsRiemannianManifold I M] in
/-- A replacement of the source above a prescribed height leaves the
original weak equation unchanged, including all its integrability clauses. -/
theorem Weak.change_source {g : ℝ → ℝ} {B : ℝ} (hw : Weak I Ω p u f)
    (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, u x ∈ Ioc 0 B) (he : EqOn g f (Ioc 0 B)) :
    Weak I Ω p u g := by
  intro φ hφ
  obtain ⟨h₁,h₂,h₃⟩ := hw φ hφ
  have e : (fun x => f (u x) * φ x) =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω]
      fun x => g (u x) * φ x := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [he (hu x hx)]
  exact ⟨h₁, h₂.congr e, h₃.trans (integral_congr_ae e)⟩

end PLaplace.Intrinsic
end
