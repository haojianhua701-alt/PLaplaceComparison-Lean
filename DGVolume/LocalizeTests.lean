module

public import VolumeSpectral

@[expose] public section

/-!
# Localization of weak tests

We cover the compact support by finitely many small balls and split a
test into two terms at each stage. The first term is supported in a
prescribed neighborhood. The second vanishes near every point of the
small ball. The induction applies to any additive property of tests.
-/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter Topology Metric PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal

section Metric

variable {M : Type*} [MetricSpace M]

private theorem local_cutoff (x : M) {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∃ χ : M → ℝ, LocallyLipschitz χ ∧ tsupport χ ⊆ s ∧
      ∀ y ∈ ball x r, χ y = 1 := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  let r := ε / 4
  have hr : 0 < r := div_pos hε (by norm_num)
  let L : ℝ → ℝ := fun t => 2 - t / r
  let χ : M → ℝ := fun y => min (max (L (dist y x)) 0) 1
  have hL : ContDiff ℝ 1 L := contDiff_const.sub (contDiff_id.div_const r)
  have hχ : LocallyLipschitz χ :=
    ((hL.locallyLipschitz.comp (LipschitzWith.dist_left x).locallyLipschitz).max_const 0).min_const 1
  refine ⟨r,hr,χ,hχ,?_,?_⟩
  · have hsub : Function.support χ ⊆ closedBall x (2*r) := by
      intro y hy
      by_contra hn
      have hd : 2*r < dist y x := lt_of_not_ge (mt mem_closedBall.mpr hn)
      have hle : L (dist y x) ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hr).mpr hd.le)
      apply hy
      simp only [χ,max_eq_right hle,min_eq_left zero_le_one]
    have hlt : 2*r < ε := by unfold r; linarith
    exact (closure_minimal hsub isClosed_closedBall).trans ((closedBall_subset_ball hlt).trans he)
  intro y hy
  have h1 : dist y x / r ≤ 1 := (div_le_one hr).mpr (mem_ball.mp hy).le
  have h2 : 1 ≤ L (dist y x) := by unfold L; linarith
  exact min_eq_right (h2.trans (le_max_left _ _))

private theorem mul_support_left (f g : M → ℝ) : tsupport (f*g) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  exact fun h0 => hx (by rw [Pi.mul_apply,show f x = 0 from h0,zero_mul])

private theorem mul_support_right (f g : M → ℝ) : tsupport (f*g) ⊆ tsupport g := by
  rw [mul_comm]
  exact mul_support_left _ _

end Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {φ χ : M → ℝ} {Ω : Set M}

/-- A locally Lipschitz factor preserves compact support and local
Lipschitz regularity in every smooth parametrization. -/
theorem test_mul_locallyLipschitz (hφ : Test I Ω φ) (hχ : LocallyLipschitz χ) :
    Test I Ω (χ * φ) := by
  have hsub := mul_support_right χ φ
  have hc : IsCompact (tsupport φ) := hφ.1
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans hφ.2.1,?_⟩
  intro g z hz hg
  obtain ⟨L,s,hs,hL⟩ := hφ.2.2 g z hz hg
  obtain ⟨r,hr,K,hK⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hg
  obtain ⟨C,T,hT,hC⟩ := hχ (g z)
  let t := ball z r ∩ g ⁻¹' T
  have ht : t ∈ 𝓝 z :=
    inter_mem (ball_mem_nhds z hr) (hg.continuousAt.preimage_mem_nhds hT)
  have hχg : LipschitzOnWith (C*K) (χ ∘ g) t :=
    hC.comp (hK.mono inter_subset_left) fun _ hx => hx.2
  let G := fun x => (χ (g x),φ (g x))
  have hG : LipschitzOnWith (max (C*K) L) G (t ∩ s) :=
    (hχg.mono inter_subset_left).prodMk (hL.mono inter_subset_right)
  have hm : ContDiff ℝ 1 (fun y : ℝ × ℝ => y.1 * y.2) := contDiff_fst.mul contDiff_snd
  obtain ⟨B,V,hV,hB⟩ := hm.locallyLipschitz (G z)
  have hts := inter_mem ht hs
  have hcont := hG.continuousOn.continuousAt hts
  refine ⟨B * max (C*K) L,_,inter_mem hts (hcont.preimage_mem_nhds hV),?_⟩
  exact hB.comp (hG.mono inter_subset_left) (fun _ hx => hx.2)

/-- To prove an additive property for every test, it suffices to check
tests supported in one member of an arbitrary neighborhood cover. -/
theorem test_localize (hφ : Test I Ω φ) (U : M → Set M)
    (hU : ∀ x ∈ Ω, U x ∈ 𝓝 x) (P : (M → ℝ) → Prop)
    (hzero : P 0)
    (hadd : ∀ α β : M → ℝ, Test I Ω α → Test I Ω β → P α → P β → P (α + β))
    (hloc : ∀ x ∈ Ω, ∀ α : M → ℝ, Test I Ω α → tsupport α ⊆ U x → P α) :
    P φ := by
  classical
  choose r hr χ hχ hs h1 using fun x : Ω => local_cutoff x.val (hU x.val x.property)
  let V (x : Ω) := ball x.val (r x)
  have hcov : tsupport φ ⊆ ⋃ i : Ω, V i := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hφ.2.1 hy⟩,mem_ball_self (hr _)⟩
  have hc : IsCompact (tsupport φ) := hφ.1
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover V (fun _ => isOpen_ball) hcov
  have step (S : Finset Ω) (ψ : M → ℝ) (hψ : Test I Ω ψ)
      (hS : tsupport ψ ⊆ ⋃ i ∈ S, V i) : P ψ := by
    induction S using Finset.induction_on generalizing ψ with
    | empty =>
      have hz : ψ = 0 := by
        funext y
        by_contra hy
        have hm : y ∈ tsupport ψ :=
          subset_closure (show y ∈ Function.support ψ from hy)
        have h := hS hm
        simp at h
      rw [hz]
      exact hzero
    | @insert i S _ ih =>
      let α := χ i * ψ
      let β := (1 - χ i) * ψ
      have hα : Test I Ω α := test_mul_locallyLipschitz hψ (hχ i)
      have hsub : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
      have hβ : Test I Ω β :=
        test_mul_locallyLipschitz hψ (hsub.locallyLipschitz.comp (hχ i))
      have ha : P α := hloc i.val i.property α hα ((mul_support_left _ _).trans (hs i))
      have hb : P β := by
        apply ih β hβ
        intro y hy
        have hn : y ∉ V i := by
          intro hiy
          apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
          filter_upwards [isOpen_ball.mem_nhds hiy] with z hz
          simp only [β,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,h1 i z hz,sub_self,
            zero_mul,Pi.zero_apply]
        have hy' : y ∈ tsupport ψ := mul_support_right (1 - χ i) ψ hy
        obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hy')
        obtain ⟨hj',hyj⟩ := mem_iUnion.mp hj
        rcases Finset.mem_insert.mp hj' with he | he
        · subst j
          exact (hn hyj).elim
        exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨he,hyj⟩⟩
      have he : α + β = ψ := by
        funext y
        simp only [α,β,Pi.add_apply,Pi.mul_apply,Pi.one_apply,Pi.sub_apply]
        ring
      exact he ▸ hadd α β hα hβ ha hb
  exact step t φ hφ ht

end PLaplace.VolumeTransfer
