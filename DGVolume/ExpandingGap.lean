module

public import ExpandingComparison
public import ContinuationShift

/-! # Selection of a translated profile on an expanding sequence of balls -/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide PLaplace.WeakRay

variable {m : ℕ} {p b c C K R : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

variable {X : ℕ → Type*} {B : (j : ℕ) → ℕ → Set (X j)}
    {V : (j : ℕ) → X j → ℝ × ℝ} {κ : ℕ → ℝ}

/-- Every finite-zero limit would force a strict violation of the ball
integral at one of the original centers. Only finitely large (fixed) balls
are used after the level sequence has been chosen. -/
theorem diagonal_gap (h : Bounds B V d.b p C)
    (hsub : ∀ j N, B j N ⊆ B j (N+10))
    (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hf : ∀ n, ContDiffOn ℝ 1 (D n).f (Ioi 0)) (hslope : slopes D)
    (hK : 0 ≤ K) (hk : K < d.k) (he : ∀ n, (D n).k = d.k)
    (hκ : ∀ n, 0 ≤ κ n) (htop : Tendsto κ atTop (𝓝 K))
    (hbc : d.b < c) (hi : Ioc d.b c ⊆ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 d.b, C * d.b ^ (1/p) < atLevel d c s)
    (hj : ∀ b ∈ Ioc d.b c, ExpandingCharts B V D κ b c)
    {o : ∀ j, X j} (hz : Tendsto (fun j => (V j (o j)).1) atTop (𝓝 d.b))
    (hR : hits d R) {r : ℝ} (hr : r ∈ Ioo 0 R)
    (N : ℕ) (J : ℕ) (ho : ∀ j ≥ J, o j ∈ B j N) :
    ∃ j ≥ J, ∃ t ∈ Ioc d.b c,
      let q := changeHeight (D j) t
      let ρ := firstZero (D j) t
      let τ := invFunOn q.U (Icc 0 ρ) (V j (o j)).1
      hits q ρ ∧ (∀ x ∈ B j N, (V j x).1 ∈ Ioo 0 q.b ∧ ratio (D j) t (V j x) < 1) ∧
        τ+r < ρ ∧ (V j (o j)).1 - q.U (τ+r) <
          barrier m p (κ j) (fun s => q.f (q.U (τ+s))) r := by
  obtain ⟨b,_,hb,hlim⟩ := exists_seq_strictAnti_tendsto' hbc
  have good (i : ℕ) : ∀ᶠ j in atTop, J ≤ j ∧ i ≤ j ∧
      hits (changeHeight (D j) (b i)) (firstZero (D j) (b i)) ∧
      ∀ x ∈ B j N, (V j x).1 ∈ Ioo 0 (changeHeight (D j) (b i)).b ∧
        ratio (D j) (b i) (V j x) < 1 := by
    have hbi : b i ∈ Ioc d.b c := ⟨(hb i).1,(hb i).2.le⟩
    have hbt : 0 < b i := h.ha.trans hbi.1
    have hc := expanding_comparison h hsub hd hl hf hslope hK hk he hκ htop hbi.1 hbi.2
      (fun x hx => hi ⟨hbi.1.trans_le hx.1,hx.2⟩) hs (hj _ hbi)
    rw [h.Q_eq hd hl hbi.1 (hi hbi)] at hc
    have hq := h.eventually_upper hd hl hbi.1 (hi hbi) hc N
    have hconv : Problem.Converges (fun j => changeHeight (D j) (b i))
        (changeHeight d (b i)) := by
      refine ⟨hd.k,?_,hd.f⟩
      rw [value_at hbt]
      exact (tendsto_const_nhds (x := b i)).congr'
        (Eventually.of_forall fun j => (value_at (d := D j) hbt).symm)
    obtain ⟨h₁,h₂,h₃⟩ := hits_of_crossing d (hi hbi)
    obtain ⟨ρ,_,hρ⟩ := hconv.crossing hl h₁ h₂ h₃
    obtain ⟨e,he₁,he₂⟩ := exists_between hbi.1
    have hval := h.local_bound N (e-d.b) (sub_pos.mpr he₁)
    rw [show d.b+(e-d.b) = e by ring] at hval
    filter_upwards [eventually_ge_atTop J,eventually_ge_atTop i,hρ,hval,hq] with j jJ ji hρ' hv hw
    have hh : hits (changeHeight (D j) (b i)) (ρ j) := hρ'
    refine ⟨jJ,ji,?_,fun x hx => ⟨?_,hw x hx⟩⟩
    · rw [show firstZero (D j) (b i) = ρ j from hh.eq]
      exact hh
    rw [value_at hbt]
    exact ⟨(hv x hx).1.1,(hv x hx).1.2.trans_lt he₂⟩
  choose φ hφ using fun i => (good i).exists
  have hφlim : Tendsto φ atTop atTop := tendsto_atTop_mono (fun i => (hφ i).2.1) tendsto_id
  let P (i : ℕ) := changeHeight (D (φ i)) (b i)
  have hp : Problem.Converges P d :=
    ⟨hd.k.comp hφlim,hlim.congr' (Eventually.of_forall fun i =>
      (value_at (d := D (φ i)) (h.ha.trans (hb i).1)).symm),
      fun x hx => (hd.f x hx).comp hφlim⟩
  have hcen (i : ℕ) : (V (φ i) (o (φ i))).1 ∈ Ioo 0 (P i).b :=
    ((hφ i).2.2.2 _ (ho _ (hφ i).1)).1
  obtain ⟨i,hh⟩ := (shifted_gap hp hl hR (ρ := fun i => firstZero (D (φ i)) (b i))
    (fun i => (hφ i).2.2.1) hcen (hz.comp hφlim) hK hk
    (κ := fun i => κ (φ i)) (fun i => hκ _) (htop.comp hφlim) hr).exists
  exact ⟨φ i,(hφ i).1,b i,⟨(hb i).1,(hb i).2.le⟩,(hφ i).2.2.1,(hφ i).2.2.2,hh⟩

end PLaplace.Continuation
end
