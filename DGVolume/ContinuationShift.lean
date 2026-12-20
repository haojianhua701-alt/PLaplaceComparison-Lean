module

public import ContinuationSpeed
public import StrictBarrier

@[expose] public section

noncomputable section
namespace PLaplace.Continuation
open PLaplace.WeakRay Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide

variable {m : ℕ} {p b s a R : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

/-! # Exclusion by translated radial minorants

Instead of passing twice to the limit in a vertical perturbation of U,
translate each approximating radial profile by its own inverse radius.
The sources and the Ricci lower parameters are allowed to vary.
-/

variable {K : ℝ} {ρ κ z : ℕ → ℝ}

theorem shift_to_zero (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (h : hits d R) (hz : ∀ n, hits (D n) (ρ n))
    (hi : ∀ n, z n ∈ Ioo 0 (D n).b) (ht : Tendsto z atTop (𝓝 d.b)) :
    Tendsto ρ atTop (𝓝 R) ∧
    Tendsto (fun n => invFunOn (D n).U (Icc 0 (ρ n)) (z n)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hs⟩ := hd.crossing hl h.1 h.2.1 h.2.2
  have hr : Tendsto ρ atTop (𝓝 R) := hσ.congr' (hs.mono fun n hn =>
    hits.unique (d := D n) hn (hz n))
  refine ⟨hr,?_⟩
  have hu := hd.heights hl h.1 h.2.2
  rw [← d.initial] at ht
  have hh := inverse_converges d.branch (fun i => (D i).branch) d.data.hc d.data.hs
    (fun i => (D i).data.hc) (fun i => (D i).data.hs) h.2.2
    (fun _ hx => hu.mono (Icc_subset_Icc_right hx.2.le)) hr
    (Eventually.of_forall hz) h.1 h.2.1 (right_mem_Icc.mpr d.branch.initial.le)
    (Eventually.of_forall fun i => by rw [(D i).initial]; exact Ioo_subset_Icc_self (hi i)) ht
  obtain ⟨hx,he,_⟩ := h.inverse_data (right_mem_Icc.mpr d.branch.initial.le)
  have h0 := (strict_decrease d.branch d.data.hc d.data.hs h.2.2).injOn hx
    (left_mem_Icc.mpr h.1.le) he
  rwa [h0] at hh

theorem shifted_gap (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (h : hits d R) (hz : ∀ n, hits (D n) (ρ n))
    (hi : ∀ n, z n ∈ Ioo 0 (D n).b) (ht : Tendsto z atTop (𝓝 d.b))
    (hK : 0 ≤ K) (hk : K < d.k) (hκ : ∀ n, 0 ≤ κ n) (hlim : Tendsto κ atTop (𝓝 K))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ∀ᶠ n in atTop,
      let τ := invFunOn (D n).U (Icc 0 (ρ n)) (z n)
      τ + r < ρ n ∧ z n - (D n).U (τ+r) <
        barrier m p (κ n) (fun y => (D n).f ((D n).U (τ+y))) r := by
  let τ (n : ℕ) := invFunOn (D n).U (Icc 0 (ρ n)) (z n)
  obtain ⟨hρ,hτ⟩ := shift_to_zero hd hl h hz hi ht
  have hτ0 (n : ℕ) : 0 ≤ τ n := (inverse_on_branch (D n).cont (hz n).1 (hz n).2.1
    (show z n ∈ Icc 0 ((D n).U 0) by rw [(D n).initial]; exact Ioo_subset_Icc_self (hi n))).1.1
  have hsum (y : ℝ) : Tendsto (fun n => τ n + y) atTop (𝓝 y) := by
    simpa only [zero_add] using hτ.add (tendsto_const_nhds (x := y))
  have hgood := (hsum r).eventually_lt hρ hr.2
  have hU (y : ℝ) (hy : y ∈ Icc 0 r) :
      Tendsto (fun n => (D n).U (τ n+y)) atTop (𝓝 (d.U y)) := by
    have hyR : y ∈ Icc 0 R := ⟨hy.1,hy.2.trans hr.2.le⟩
    apply (hd.heights hl h.1 h.2.2).tendsto_comp
      ((d.cont.mono Icc_subset_Ici_self) _ hyR)
    exact tendsto_nhdsWithin_iff.mpr ⟨hsum y,
      ((hsum y).eventually (gt_mem_nhds (hy.2.trans_lt hr.2))).mono fun i hi' =>
        ⟨add_nonneg (hτ0 i) hy.1,hi'.le⟩⟩
  let F := fun n y => (D n).f ((D n).U (τ n+y))
  obtain ⟨B,hB⟩ := (source_limit (F := fun n => (D n).f) d.data.hf
    (fun n => (D n).data.hfm) hd.f d.data.hb hd.b).bddAbove_range
  have hts : Tendsto (fun n => barrier m p (κ n) (F n) r) atTop
      (𝓝 (barrier m p K (d.f ∘ d.U) r)) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hgood
    have hm (j : ℕ) (y : ℝ) (hy : y ∈ Icc 0 r) :
        τ (j+N) + y ∈ Ico 0 (ρ (j+N)) :=
      ⟨add_nonneg (hτ0 _) hy.1,(add_le_add le_rfl hy.2).trans_lt
        (hN (j+N) (Nat.le_add_left _ _))⟩
    have hr' := right_mem_Icc.mpr hr.1.le
    apply (tendsto_add_atTop_iff_nat N).mp
    apply barrier_moving_limit (B := B) (κ := fun j => κ (j+N))
      (H := fun j => F (j+N)) (r := fun _ => r) m d.data.hp hK hr' (fun _ => hr')
      tendsto_const_nhds (fun _ => hκ _) (hlim.comp (tendsto_add_atTop_nat N))
    · intro j
      exact (D (j+N)).data.hf.comp ((D (j+N)).cont.comp
        (continuousOn_const.add continuousOn_id) (fun _ hy => (hm j _ hy).1))
        (fun _ hy => ((hz _).2.2 _ (hm j _ hy)).le)
    · intro j y hy
      have hp := (hz _).2.2 _ (hm j y hy)
      have hmono := (strict_decrease (D (j+N)).branch (D (j+N)).data.hc
        (D (j+N)).data.hs (hz _).2.2).antitoneOn
      have hle := hmono (left_mem_Icc.mpr (hz _).1.le)
        (Ico_subset_Icc_self (hm j y hy)) (hm j y hy).1
      rw [(D (j+N)).initial] at hle
      exact ⟨((D (j+N)).data.hfpos _ hp).le,((D (j+N)).data.hfm hp.le (D (j+N)).data.hb.le hle).trans
        (hB ⟨j+N,rfl⟩)⟩
    intro y hy
    exact (source_limit (F := fun n => (D n).f) d.data.hf (fun n => (D n).data.hfm)
      hd.f (h.2.2 _ ⟨hy.1,hy.2.trans hr.2⟩) (hU y (Ico_subset_Icc_self hy))).comp
        (tendsto_add_atTop_nat N)
  have hstrict := barrier_branch_strict d.branch hK hk hr.1
    (fun _ hy => h.2.2 _ ⟨hy.1,hy.2.trans_lt hr.2⟩)
  rw [d.initial] at hstrict
  exact hgood.and ((ht.sub (hU _ (right_mem_Icc.mpr hr.1.le))).eventually_lt hts hstrict)

end PLaplace.Continuation
end
