module

public import ContinuationPatch
public import ContinuationRegular
public import ContinuationShift
public import RadialOrder

/-!
# Comparison on the whole manifold from the local weak equations

The two geometric inputs in this file are the local realizations of the
normalized Dirichlet spaces and the integral ball comparison. The latter is
proved from the Ricci bound and the weak equation in ContactBall.
-/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide
open PLaplace.Hyperbolic PLaplace.WeakRay PLaplace.Manuscript PLaplace.Phase
open Bundle Manifold TauCeti.Manifold Metric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {u : M → ℝ} {m : ℕ} {p a b C K : ℝ} {d : Problem m p}

def pair (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (u : M → ℝ) (x : M) :=
  (u x, ‖mgradient I u x‖)

def Charts (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (m : ℕ) (p K a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ q : Problem m p, q.f = f → K < q.k → ∀ t > a, t ∈ crossingHeights q →
    ∃ l > 0, ∃ v > 0, ∃ χ > 1, ∃ H > 0, ∃ r > 0,
      ∀ x, Nonempty (ModelBall (pair I u) x q t K χ H l v r)

theorem strict_branch [Nonempty M] (hu : MDifferentiable I 𝓘(ℝ) u)
    (hK : 0 ≤ K) (hk : K < d.k) (hf : ContDiffOn ℝ 1 d.f (Ioi 0))
    (hlip : SourceLip d.f) (ha : 0 < a) (hC : 0 ≤ C)
    (hv : ∀ x, u x ∈ Ioc 0 a ∧ ‖mgradient I u x‖ ≤ C * u x ^ (1/p))
    (hchart : Charts I u m p K a d.f)
    (hmax : IsGreatest (admissible m p d.f d.k) (sSup (admissible m p d.f d.k)))
    (hfast : Fast m p d.k d.f)
    (hb : a < b) (hbig : sSup (admissible m p d.f d.k) < b) :
    let q := changeHeight d b
    let v := invFunOn q.U (Icc 0 (firstZero d b)) ∘ u
    hits q (firstZero d b) ∧ (∀ x, ‖mgradient I u x‖ ≤ q.speedAt (firstZero d b) (u x)) ∧
    ∀ x y, |v x - v y| ≤ dist x y := by
  have hcross (t : ℝ) (ht : b ≤ t) : t ∈ crossingHeights d :=
    ⟨(ha.trans hb).trans_le ht,fun h => (hbig.trans_le ht).not_ge (hmax.2 h)⟩
  obtain ⟨B,hB⟩ := hfast a ha (C*a^(1/p))
  let c := max b B
  have hbc : b ≤ c := le_max_left _ _
  have hcp := (ha.trans hb).trans_le hbc
  have hs (s : ℝ) (hs : s ∈ Icc 0 a) : C*a^(1/p) < atLevel d c s := by
    let e := changeHeight d c
    have he : e.U 0 = c := e.initial.trans (value_at hcp)
    have hh := hits_of_crossing d (hcross _ hbc)
    have hw : InitialBranch m p (Flux.S d.k) d.f e.U e.Y := by
      rw [← weight_hyperbolic (hK.trans_lt hk)]
      exact e.branch
    have hi : s ∈ Icc 0 (e.U 0) := by rw [he]; exact ⟨hs.1,hs.2.trans (hb.le.trans hbc)⟩
    obtain ⟨ht,het,_⟩ := hh.inverse_data hi
    exact hB _ _ hw ((le_max_right _ _).trans_eq he.symm)
      _ hh.1 hh.2.1 hh.2.2 _ ht (het.trans_le hs.2)
  obtain ⟨δ,hδ,hstrict⟩ := strict_fixed (V := pair I u) hK hk hf hlip ha hC
    (fun x => ⟨(hv x).1,norm_nonneg _,(hv x).2⟩) hb hbc
    (fun _ ht => hcross _ ht.1) hs
    (fun _ ht => hchart d rfl hk _ (hb.trans_le ht.1) (hcross _ ht.1))
  let q := changeHeight d b
  let v := invFunOn q.U (Icc 0 (firstZero d b)) ∘ u
  have hh := hits_of_crossing d (hcross _ le_rfl)
  have hi (x : M) : u x ∈ Ioo 0 q.b := by
    rw [show q.b = b from value_at (ha.trans hb)]
    exact ⟨(hv x).1.1,(hv x).1.2.trans_lt hb⟩
  have hle (x : M) : ‖mgradient I u x‖ / q.speedAt (firstZero d b) (u x) ≤ 1 := by
    have he : (‖mgradient I u x‖ / q.speedAt (firstZero d b) (u x))^2 ≤ 1-δ := hstrict x
    nlinarith
  refine ⟨hh,fun x => (div_le_one (speed_positive hh ⟨(hi x).1.le,(hi x).2⟩)).mp (hle x),?_⟩
  apply Segment.distance_of_gradient (I := I) (v := v)
  · exact fun x => (gradient_finite hh (hu x) (hi x)).1
  intro x
  exact (gradient_finite hh (hu x) (hi x)).2.trans_le (hle x)


/-- The comparison of central heights uses a translated minorant with a
strict integral gap. A maximum of u need not be attained. -/
theorem height_strict [Nonempty M] (hu : MDifferentiable I 𝓘(ℝ) u)
    (hK : 0 < K) (hk : K < d.k) (hf : ContDiffOn ℝ 1 d.f (Ioi 0))
    (hlip : SourceLip d.f) (hC : 0 ≤ C)
    (hv : ∀ x, u x ∈ Ioc 0 d.b ∧ ‖mgradient I u x‖ ≤ C * u x ^ (1/p))
    (hsup : sSup (range u) = d.b)
    (hchart : Charts I u m p K d.b d.f)
    (hmax : IsGreatest (admissible m p d.f d.k) (sSup (admissible m p d.f d.k)))
    (hfast : Fast m p d.k d.f)
    (hball : Segment.BallComparison m p K d.f u)
    (hsph : ∀ x : M, ∀ r > 0, (sphere x r).Nonempty) :
    d.b ≤ sSup (admissible m p d.f d.k) := by
  by_contra! hlt
  have hh := hits_of_greatest hlt hmax
  obtain ⟨b,_,hb,hlim⟩ := exists_seq_strictAnti_tendsto' (lt_add_one d.b)
  let D := fun i => changeHeight d (b i)
  have he (i : ℕ) : (D i).b = b i := value_at (d.data.hb.trans (hb i).1)
  have hd : Problem.Converges D d :=
    ⟨tendsto_const_nhds,hlim.congr' (Eventually.of_forall fun i => (he i).symm),
      fun _ _ => tendsto_const_nhds⟩
  have hstrict (i : ℕ) := strict_branch hu hK.le hk hf hlip d.data.hb hC hv hchart
    hmax hfast (hb i).1 (hlt.trans (hb i).1)
  have hu' (i : ℕ) (x : M) : u x ∈ Ioo 0 (D i).b :=
    ⟨(hv x).1.1,(hv x).1.2.trans_lt ((hb i).1.trans_eq (he i).symm)⟩
  have hbd : BddAbove (range u) := ⟨d.b,by rintro _ ⟨x,rfl⟩; exact (hv x).1.2⟩
  obtain ⟨z,_,ht,hz⟩ := exists_seq_tendsto_sSup (range_nonempty u) hbd
  rw [hsup] at ht
  choose x hx using hz
  have hzi (i : ℕ) : z i ∈ Ioo 0 (D i).b := hx i ▸ hu' i (x i)
  let r := endTime d / 2
  have hr : r ∈ Ioo 0 (endTime d) := ⟨half_pos hh.1,half_lt_self hh.1⟩
  obtain ⟨i,hg⟩ := (shifted_gap hd hlip hh
    (ρ := fun i => firstZero d (b i)) (fun i => (hstrict i).1)
    hzi ht hK.le hk (κ := fun _ => K) (fun _ => hK.le) tendsto_const_nhds hr).exists
  rw [← hx i] at hg
  exact hg.2.not_ge (translated_drop (I := I) (d := D i) (hstrict i).1 hK hball
    hu.continuous (hu' i) (hstrict i).2.2 (x i) hr.1 (hsph _ _ hr.1) hg.1)

/-- Select crossing heights tending to the *constructed* largest height.
The proof uses only upper semicontinuity of the admissible supremum. -/
theorem approaching {B : ℝ → ℝ} (hsc : ∀ ε > 0, ∀ᶠ k in 𝓝[Ici K] K, B k < B K + ε) :
    ∃ k b : ℕ → ℝ, Tendsto k atTop (𝓝 K) ∧ Tendsto b atTop (𝓝 (B K)) ∧
      ∀ i, K < k i ∧ B K < b i ∧ B (k i) < b i := by
  obtain ⟨k,_,hk,hlim⟩ := exists_seq_strictAnti_tendsto' (lt_add_one K)
  have ht : Tendsto k atTop (𝓝[Ici K] K) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun n => (hk n).1.le⟩
  let b := fun i => max (B K) (B (k i)) + (k i - K)
  have hb : Tendsto b atTop (𝓝 (B K)) := by
    have ha : Tendsto (fun i => max (B K) (B (k i))) atTop (𝓝 (B K)) := by
      refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
        hx.trans_le (le_max_left _ _),?_⟩
      intro x hx
      filter_upwards [ht.eventually (hsc _ (sub_pos.mpr hx))] with i hi
      exact max_lt hx (by linarith)
    simpa only [sub_self,add_zero] using ha.add (hlim.sub (tendsto_const_nhds (x := K)))
  refine ⟨k,b,hlim,hb,?_⟩
  intro i
  have hh := lt_add_of_pos_right (max (B K) (B (k i))) (sub_pos.mpr (hk i).1)
  exact ⟨(hk i).1,(le_max_left _ _).trans_lt hh,(le_max_right _ _).trans_lt hh⟩

/-- The comparison of Theorem 1.3 for a bounded solution in the local
Dirichlet framework. The maximal radial model, its admissibility, the
height bound, both limiting inverses and the gradient bound are conclusions. -/
theorem sharp_from_charts [Nonempty M] {f : ℝ → ℝ} {l : ℝ}
    (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hc : ContinuousOn f (Ici 0)) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hfm : MonotoneOn f (Ici 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p)
    (hu : MDifferentiable I 𝓘(ℝ) u) (hu0 : ∀ x, 0 < u x)
    (hbd : BddAbove (range u)) (hC : 0 ≤ C)
    (hgrad : ∀ x, ‖mgradient I u x‖ ≤ C * u x ^ (1/p))
    (hchart : Charts I u m p K (sSup (range u)) f)
    (hball : Segment.BallComparison m p K f u)
    (hsph : ∀ x : M, ∀ r > 0, (sphere x r).Nonempty) :
    let B := sSup (admissible m p f K)
    IsGreatest (admissible m p f K) B ∧
    ∃ q : Problem m p, q.f = f ∧ q.k = K ∧ q.b = B ∧ (∀ r ≥ 0, 0 < q.U r) ∧
      (∀ x, u x ≤ B ∧ ‖mgradient I u x‖ ≤ q.Y (radius q.U (u x))) ∧
      ∀ x y, |radius q.U (u x) - radius q.U (u y)| ≤ dist x y := by
  let a := sSup (range u)
  let B := fun k => sSup (admissible m p f k)
  have haux (x : M) : u x ≤ a := le_csSup hbd (mem_range_self x)
  have ha : 0 < a := (hu0 (Classical.arbitrary M)).trans_le (haux _)
  have hv (x : M) : u x ∈ Ioc 0 a ∧ ‖mgradient I u x‖ ≤ C * u x ^ (1/p) :=
    ⟨⟨hu0 x,haux x⟩,hgrad x⟩
  have hmon := hfm.mono Ioi_subset_Ici_self
  have hmain := lemma_4_2 hm hp hK hf hpos hmon hlim hle hO ht hg
  have hmax (k : ℝ) (hk : K ≤ k) := (hmain k hk).2.1
  have hfast (k : ℝ) (hk : K < k) : Fast m p k f := by
    have hk' := hK.trans hk
    rcases hg with h|⟨he,α,hα,hg'⟩|h
    · exact fast_polynomial hm hp hk' hf hpos hmon ht h
    · exact fun a _ M => critical_fast hm hk' he ht hα hg' hf hpos a M
    exact fun a _ M => super_fast hk' h ht a M
  have hf' := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hlip := sourceLip_of_c2 hf
  obtain ⟨k,b,hk,hb,hi⟩ := approaching (B := B) (hmain K le_rfl).2.2
  let P := fun i => Problem.ofData (k i) a f hm hp (hK.trans (hi i).1).le ha hc hpos hfm
  have hh (i : ℕ) : a ≤ B (k i) :=
    height_strict (d := P i) hu hK (hi i).1 hf' hlip hC hv rfl hchart
      (hmax _ (hi i).1.le) (hfast _ (hi i).1) hball hsph
  have hab (i : ℕ) : a < b i := (hh i).trans_lt (hi i).2.2
  have hab' : a ≤ B K := ge_of_tendsto hb (Eventually.of_forall fun i => (hab i).le)
  have htop := hmax K le_rfl
  let q := Problem.ofData K (B K) f hm hp hK.le (ha.trans_le hab') hc hpos hfm
  have hq : ∀ r ≥ 0, 0 < q.U r := admissible_profile (d := q) hlip htop.1
  refine ⟨htop,q,rfl,rfl,rfl,hq,?_⟩
  let D := fun i => changeHeight (P i) (b i)
  have he (i : ℕ) : (D i).b = b i := value_at (ha.trans (hab i))
  have hd : Problem.Converges D q :=
    ⟨hk,hb.congr' (Eventually.of_forall fun i => (he i).symm),fun _ _ => tendsto_const_nhds⟩
  have hs (i : ℕ) := strict_branch (d := P i) hu hK.le (hi i).1 hf' hlip ha hC hv hchart
    (hmax _ (hi i).1.le) (hfast _ (hi i).1) (hab i) (hi i).2.2
  have hcvg (x : M) := to_entire hd hlip hq (ρ := fun i => firstZero (P i) (b i))
    (fun i => (hs i).1) (s := u x) ⟨hu0 x,(haux x).trans hab'⟩
    (fun i => ⟨hu0 x,(haux x).trans_lt ((hab i).trans_eq (he i).symm)⟩)
  constructor
  · intro x
    exact ⟨(haux x).trans hab',ge_of_tendsto (hcvg x).2 (Eventually.of_forall fun i =>
      (hs i).2.1 x)⟩
  intro x y
  exact le_of_tendsto (((hcvg x).1.sub (hcvg y).1).abs) (Eventually.of_forall fun i =>
    (hs i).2.2 x y)

end PLaplace.Continuation
end
