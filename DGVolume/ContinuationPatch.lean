module

public import ContinuationEnvelope
public import ContinuationBand
public import LocalDropBound

/-!
# The strict comparison on fixed data in regular coordinates

The local data below are integral identities and chart identifications.
In particular no differential lower bound, maximum exclusion, shooting
continuity or bound on the inverse gradient is part of the data.
-/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology MeasureTheory Measure
open PLaplace.Existence PLaplace.Phase.Slide PLaplace.Normal PLaplace.Normal.LocalData
open PLaplace.Dirichlet.Drop PLaplace.Dirichlet.Drop.Superlevel

abbrev Coordinates (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

variable {X : Type*} {m : ℕ} {p a C b c K R : ℝ} {d : Problem m p}

/-- A normalized ball with the chart expression for the original weak equation.
The linearized operator and its gradient are measured in units of r² and r.
The parameter K is the Ricci bound of the underlying manifold. -/
structure ModelBall (V : X → ℝ × ℝ) (x : X) (d : Problem m p) (t K χ H l u r : ℝ) where
  Y : Type
  [metric : MetricSpace Y]
  [meas : MeasurableSpace Y]
  [borel : BorelSpace Y]
  μ : Measure Y
  [prob : IsProbabilityMeasure μ]
  E : Type
  [addE : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℝ E]
  F : Type
  [addF : NormedAddCommGroup F]
  [innerF : InnerProductSpace ℝ F]
  [completeF : CompleteSpace F]
  A : Space μ E F
  S : Set F
  o : Y
  φ : Y → X
  center : φ o = x
  ball : Ball A S o χ H l u r
  L : Y → ℝ
  D : Y → E
  g : Y → ℝ
  calculus : Patch A S (fun y => ratio d t (V (φ y))) L D (1/2)
  charts : ∀ᵐ y ∂μ, ratio d t (V (φ y)) ∈ Icc (1/2:ℝ) (3/2) →
    let q := changeHeight d t
    ∃ (e : LocalData (Fin m) (Coordinates m)) (O : Set (Coordinates m)),
      O ∈ 𝓝 e.x ∧ (∀ᶠ z in 𝓝 e.x, ∀ i j, e.G i j z = e.G j i z) ∧
      e.WeakOn volume p (q.U ∘ e.V) q.f O ∧
      e.V e.x = invFunOn q.U (Icc 0 (firstZero d t)) (V (φ y)).1 ∧
      e.W e.x = ratio d t (V (φ y)) ∧
      L y = r^2 * e.Lp p 1 ∧
      g y = Real.sqrt (∑ i, (part (e.e i) e.W e.x)^2) ∧
      l * (r^2 * g y ^ 2) ≤ ‖D y‖ ^ 2 ∧
      -(m:ℝ) * K^2 ≤ ric00 e.chart.B

/-- Uniform exclusion of almost-contact. Each point may have its own ball,
volume measure, Sobolev space and adapted coordinates. -/
theorem strict_at_centers {V : X → ℝ × ℝ} {t χ H l u r : ℝ}
    (hK : 0 ≤ K) (hk : K < d.k) (hf : ContDiffOn ℝ 1 d.f (Ioi 0))
    (hat : a < t) (ht : t ∈ crossingHeights d)
    (hv : ∀ x, (V x).1 ∈ Ioc 0 a ∧ (V x).2 ∈ Icc 0 (C*(V x).1^(1/p)))
    (hl : 0 < l) (hu : 0 < u) (hχ : 1 < χ) (hH : 0 < H) (hr : 0 < r)
    (hballs : ∀ x, Nonempty (ModelBall V x d t K χ H l u r)) :
    ∃ ε > 0, (∀ y, ratio d t (V y) ≤ 1+ε) → ∀ x, ratio d t (V x) < 1-ε := by
  let q := changeHeight d t
  have hrq : hits q (firstZero d t) := hits_of_crossing d ht
  have ha : a < q.b := hat.trans_eq (value_at ht.1).symm
  have hkq : 0 < q.k := hK.trans_lt hk
  obtain ⟨M,hM,hcoef⟩ := band_coefficients hrq ha hkq hf C
  have hm : 0 < m := d.data.dim
  let : NeZero m := ⟨hm.ne'⟩
  have hM0 := hkq.le.trans hM
  obtain ⟨B,hB,hboch⟩ := weak_lemma_3_2 (ι := Fin m) (E := Coordinates m)
    (μ := volume) p M d.data.hp hM0
  have hgap : 0 < (m:ℝ) * (q.k^2-K^2) :=
    mul_pos (Nat.cast_pos.mpr hm) (by have hh : K < q.k := hk; nlinarith)
  obtain ⟨ε,hε,hex⟩ := contact hl hu hχ hH hr hgap p hB
  refine ⟨ε,hε,?_⟩
  intro hupper x
  obtain ⟨J⟩ := hballs x
  let _ := J.metric
  let _ := J.meas
  let _ := J.borel
  let _ := J.prob
  let _ := J.addE
  let _ := J.innerE
  let _ := J.addF
  let _ := J.innerF
  let _ := J.completeF
  have hbound := hex J.ball J.calculus J.g
  have hh : ratio d t (V (J.φ J.o)) < 1-ε := by
    refine hbound ?_ (fun y => hupper _)
    filter_upwards [J.charts] with y hy
    intro hw
    obtain ⟨e,O,hO,hsym,hweak,hev,hew,heL,heg,hlo,hric⟩ := hy hw
    obtain ⟨h₁,h₂⟩ := hv (J.φ y)
    have hband := active hrq ha h₁ h₂ hw.1
    have hi := band_interior hrq ha hband
    obtain ⟨hz,he,_⟩ := inverse_regular hrq hi
    rw [← hev] at he hz
    obtain ⟨hreg,hneg,hflux⟩ := finite_regular hrq hkq hf hz
    have hf' : ContDiffAt ℝ 1 q.f (q.U (e.V e.x)) := by
      rw [he]
      exact hf.contDiffAt (Ioi_mem_nhds h₁.1)
    have hc := hcoef _ hband
    rw [← hev] at hc
    let A := rate p q.U q.f (e.V e.x)
    let A' := deriv (rate p q.U q.f) (e.V e.x)
    let F := source p q.U q.f (e.V e.x)
    let F' := deriv (source p q.U q.f) (e.V e.x)
    change |A| + |A'| + |F| + |F'| ≤ M at hc
    have hcost : |A| ≤ M ∧ |A'| ≤ M ∧ |F| ≤ M ∧ |F'| ≤ M := by
      constructor
      · linarith [abs_nonneg A',abs_nonneg F,abs_nonneg F']
      refine ⟨?_,?_,?_⟩ <;> linarith [abs_nonneg A,abs_nonneg A',abs_nonneg F,abs_nonneg F']
    have h0 := hboch e q.k K q.U q.f O hK hk.le (hk.le.trans hM) hz.1 hreg hneg hf'
      hO hsym hweak (by simpa only [Fintype.card_fin] using hflux)
      (hew.symm ▸ hw) hcost.1 hcost.2.1 hcost.2.2.1 hcost.2.2.2
      (by simpa only [Fintype.card_fin] using hric)
    rw [Fintype.card_fin,hew,← heg] at h0
    refine ⟨heg.symm ▸ Real.sqrt_nonneg _,hlo,?_⟩
    rw [heL]
    exact (mul_le_mul_of_nonneg_left h0 (sq_nonneg r)).trans_eq (by ring)
  rwa [J.center] at hh

/-- With the original integral identities on the regular patches, the bound
is strict uniformly over all points of the fixed domain. -/
theorem strict_fixed [Nonempty X] {V : X → ℝ × ℝ}
    (hK : 0 ≤ K) (hk : K < d.k) (hf : ContDiffOn ℝ 1 d.f (Ioi 0))
    (hlip : SourceLip d.f) (ha : 0 < a) (hC : 0 ≤ C)
    (hv : ∀ x, (V x).1 ∈ Ioc 0 a ∧ (V x).2 ∈ Icc 0 (C*(V x).1^(1/p)))
    (hb : a < b) (hbc : b ≤ c) (hi : Icc b c ⊆ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 a, C * a ^ (1/p) < atLevel d c s)
    (hballs : ∀ t ∈ Icc b c, ∃ l > 0, ∃ u > 0, ∃ χ > 1, ∃ H > 0, ∃ r > 0,
      ∀ x, Nonempty (ModelBall V x d t K χ H l u r)) :
    ∃ δ > 0, ∀ x, ratio d b (V x) ≤ 1-δ := by
  let A : (j : ℕ) → ℕ → Set X := fun _ _ => univ
  let F : (j : ℕ) → X → ℝ × ℝ := fun _ => V
  have h : Bounds (X := fun _ => X) A F a p C := by
    refine ⟨ha,d.data.hp,hC,fun _ _ => univ_nonempty,?_⟩
    intro _ e he
    exact Eventually.of_forall fun _ x _ => ⟨⟨(hv x).1.1,(hv x).1.2.trans
      (le_add_of_nonneg_right he.le)⟩,(hv x).2⟩
  have hd : Problem.Converges (fun _ => d) d :=
    ⟨tendsto_const_nhds,tendsto_const_nhds,fun _ _ => tendsto_const_nhds⟩
  rcases h.first_contact hd hlip hb hbc hi hs with hlt | ⟨t,ht,hnear⟩
  · rw [h.Q_eq hd hlip hb (hi (left_mem_Icc.mpr hbc))] at hlt
    obtain ⟨z,_,he,hmax⟩ := h.maximum hlip hb (hi (left_mem_Icc.mpr hbc))
    refine ⟨1-envelope A F d b,sub_pos.mpr hlt,?_⟩
    intro x
    rw [sub_sub_cancel,he]
    have hx : V x ∈ traces A F :=
      ⟨0,id,strictMono_id,fun _ => x,fun _ => mem_univ _,tendsto_const_nhds⟩
    exact hmax _ (subset_closure hx)
  obtain ⟨l,hl,u,hu,χ,hχ,H,hH,r,hr,J⟩ := hballs t ht
  obtain ⟨ε,hε,hgap⟩ := strict_at_centers hK hk hf (hb.trans_le ht.1) (hi ht)
    hv hl hu hχ hH hr J
  obtain ⟨_,hfreq⟩ := hnear ε hε
  obtain ⟨_,⟨x,_,hx⟩,hy⟩ := hfreq.exists
  exact (hx.not_ge (hgap (fun y => (hy y (mem_univ _)).le) x).le).elim

end PLaplace.Continuation
end
