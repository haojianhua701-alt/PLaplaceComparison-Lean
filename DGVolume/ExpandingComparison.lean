module

public import ContinuationUniform
public import ContinuationPatch

/-! # Expanding balls with varying sources and curvature parameters -/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology MeasureTheory Measure
open PLaplace.Existence PLaplace.Phase.Slide PLaplace.Normal PLaplace.Normal.LocalData
open PLaplace.Dirichlet.Drop PLaplace.Dirichlet.Drop.Superlevel

variable {m : ℕ} {p a b c C K : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

/-- Uniform version of the exclusion test before the radius and the
point of almost contact are selected. -/
theorem uniform_drop {χ H l u r M gap : ℝ} (hm : 0 < m) (hp : 1 < p)
    (hM0 : 0 ≤ M) (hgap : 0 < gap)
    (hl : 0 < l) (hu : 0 < u) (hχ : 1 < χ) (hH : 0 < H) (hr : 0 < r) :
    ∃ ε > 0, ∀ {X : Type*} {V : X → ℝ × ℝ} {d : Problem m p} {t K a C : ℝ},
      0 ≤ K → K < d.k → d.k ≤ M → gap ≤ (m:ℝ) * (d.k^2-K^2) →
      ContDiffOn ℝ 1 d.f (Ioi 0) →
      hits (changeHeight d t) (firstZero d t) → a < (changeHeight d t).b →
      (∀ s ∈ band (changeHeight d t) (firstZero d t) a C,
        size p (changeHeight d t).U d.f
          (invFunOn (changeHeight d t).U (Icc 0 (firstZero d t)) s) ≤ M) →
      (∀ x, (V x).1 ∈ Ioc 0 a ∧ (V x).2 ∈ Icc 0 (C*(V x).1^(1/p))) →
      (∀ y, ratio d t (V y) ≤ 1+ε) →
      ∀ x, Nonempty (ModelBall V x d t K χ H l u r) → ratio d t (V x) < 1-ε := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨B,hB,hboch⟩ := weak_lemma_3_2 (ι := Fin m) (E := Coordinates m)
    (μ := volume) p M hp hM0
  obtain ⟨ε,hε,hex⟩ := contact hl hu hχ hH hr hgap p hB
  refine ⟨ε,hε,?_⟩
  intro X V d t K a C hK hk hM hgap' hf hrq ha hcoef hv hupper x hballs
  let q := changeHeight d t
  have hkq : 0 < q.k := hK.trans_lt hk
  obtain ⟨J⟩ := hballs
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
    have hcomp := (sub_le_sub hgap' le_rfl).trans h0
    exact (mul_le_mul_of_nonneg_left hcomp (sq_nonneg r)).trans_eq (by ring)
  rwa [J.center] at hh

variable {X : ℕ → Type*} {B : (j : ℕ) → ℕ → Set (X j)}
    {V : (j : ℕ) → X j → ℝ × ℝ} {κ : ℕ → ℝ}

def ExpandingCharts (B : (j : ℕ) → ℕ → Set (X j)) (V : (j : ℕ) → X j → ℝ × ℝ)
    (D : ℕ → Problem m p) (κ : ℕ → ℝ) (b c : ℝ) : Prop :=
  ∀ t ∈ Icc b c, ∃ l > 0, ∃ u > 0, ∃ χ > 1, ∃ H > 0, ∃ r > 0,
    ∀ N, ∀ᶠ j in atTop, ∀ x : B j (N+10), x.val ∈ B j N →
      Nonempty (ModelBall (fun y : B j (N+10) => V j y.val) x (D j) t (κ j) χ H l u r)

/-- Derivation of the strict iterated supremum, including the uniform
contact-band estimates, from the weak chart and ball data. -/
theorem expanding_comparison (h : Bounds B V a p C)
    (hsub : ∀ j N, B j N ⊆ B j (N+10))
    (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hf : ∀ n, ContDiffOn ℝ 1 (D n).f (Ioi 0)) (hslope : slopes D)
    (hK : 0 ≤ K) (hk : K < d.k) (he : ∀ n, (D n).k = d.k)
    (hκ : ∀ n, 0 ≤ κ n) (htop : Tendsto κ atTop (𝓝 K))
    (hb : a < b) (hbc : b ≤ c) (hi : Icc b c ⊆ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 a, C * a ^ (1/p) < atLevel d c s)
    (hj : ExpandingCharts B V D κ b c) : Q B V D b < 1 := by
  rcases h.first_contact hd hl hb hbc hi hs with hlt | ⟨t,ht,hnear⟩
  · exact hlt
  have hat := hb.trans_le ht.1
  obtain ⟨A,hA,hAt⟩ := exists_between hat
  let q := changeHeight d t
  let P (j : ℕ) := changeHeight (D j) t
  have hd' : Problem.Converges P q := by
    refine ⟨hd.k,?_,hd.f⟩
    change Tendsto (fun j => (changeHeight (D j) t).b) atTop (𝓝 (changeHeight d t).b)
    simp only [value_at (d := d) (hi ht).1]
    exact (tendsto_const_nhds (x := t)).congr' (Eventually.of_forall
      fun j => (value_at (d := D j) (hi ht).1).symm)
  have ha : A < q.b := hAt.trans_eq (value_at (hi ht).1).symm
  have hkp (n : ℕ) : 0 < (P n).k := (hK.trans_lt hk).trans_eq (he n).symm
  obtain ⟨L,hL⟩ := uniform_size hd' hl (hits_of_crossing d (hi ht)) hkp hf hslope ha C
  obtain ⟨l,hl',u,hu,χ,hχ,H,hH,r,hr,hballs⟩ := hj _ ht
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr d.data.dim
  let M := max d.k L
  have hM : 0 ≤ M := (hK.trans hk.le).trans (le_max_left _ _)
  let gap := (m:ℝ)*(d.k^2-K^2)/2
  have hgp : 0 < (m:ℝ)*(d.k^2-K^2) := mul_pos hm (by nlinarith)
  have hg : ∀ᶠ j in atTop, gap < (m:ℝ)*(d.k^2-κ j^2) :=
    ((tendsto_const_nhds (x := (m:ℝ))).mul
      ((tendsto_const_nhds (x := d.k^2)).sub (htop.pow 2))).eventually
        (lt_mem_nhds (half_lt_self hgp))
  obtain ⟨ε,hε,hex⟩ := uniform_drop d.data.dim h.hp hM (half_pos hgp) hl' hu hχ hH hr
  obtain ⟨N,hfreq⟩ := hnear ε hε
  have hv := h.local_bound (N+10) (A-a) (sub_pos.mpr hA)
  rw [show a+(A-a) = A by ring] at hv
  obtain ⟨j,⟨⟨x,hx,hgt⟩,hsup⟩,hc,hg',hk',hvv,hj'⟩ :=
    (hfreq.and_eventually (hL.and (hg.and ((htop.eventually (gt_mem_nhds hk)).and
      (hv.and (hballs N)))))).exists
  have hupp : ∀ y : B j (N+10), ratio (D j) t (V j y.val) ≤ 1+ε :=
    fun y => (hsup y.val y.property).le
  have hlt := hex (V := fun y : B j (N+10) => V j y.val) (d := D j)
    (t := t) (a := A) (C := C) (hκ j) (hk'.trans_eq (he j).symm)
    ((he j).le.trans (le_max_left _ _)) (by rw [he j]; exact hg'.le)
    (hf j) hc.1 hc.2.1 (fun s hmem => (hc.2.2 s hmem).trans (le_max_right _ _))
    (fun y => hvv y.val y.property) hupp ⟨x,hsub _ _ hx⟩ (hj' _ hx)
  exact (hgt.not_ge hlt.le).elim

end PLaplace.Continuation
end
