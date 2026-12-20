module

public import PLaplaceApplications

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {d : Problem m p} {a : ℝ} {F : ℝ → ℝ}

def changeHeight (d : Problem m p) (b : ℝ) : Problem m p :=
  Problem.ofData d.k (if 0 < b then b else d.b) d.f d.data.dim d.data.hp d.hk
    (by split; assumption; exact d.data.hb) d.data.hf d.data.hfpos d.data.hfm

theorem value_at {b : ℝ} (hb : 0 < b) : (changeHeight d b).b = b :=
  ite_eq_left hb

theorem data_limit {b : ℝ} (hb : 0 < b) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 b)) :
    Problem.Converges (fun n => changeHeight d (x n)) (changeHeight d b) := by
  refine ⟨tendsto_const_nhds,?_,fun _ _ => tendsto_const_nhds⟩
  rw [value_at hb]
  apply hx.congr'
  filter_upwards [hx.eventually (lt_mem_nhds hb)] with n hn
  exact (value_at (d := d) hn).symm

def hits (d : Problem m p) (r : ℝ) :=
  0 < r ∧ d.U r = 0 ∧ ∀ t ∈ Ico 0 r, 0 < d.U t

theorem hits.unique {T : ℝ} (h : hits d R) (h' : hits d T) : R = T := by
  rcases lt_trichotomy R T with ht|ht|ht
  · exact ((h'.2.2 _ ⟨h.1.le,ht⟩).ne' h.2.1).elim
  · exact ht
  exact ((h.2.2 _ ⟨h'.1.le,ht⟩).ne' h'.2.1).elim

def endTime (d : Problem m p) := Classical.epsilon (hits d)

theorem hits.eq (h : hits d R) : endTime d = R :=
  hits.unique (Classical.epsilon_spec (show ∃ r, hits d r from ⟨R,h⟩)) h

theorem hits_of_greatest {B : ℝ} (hb : B < d.b)
    (hmax : IsGreatest (admissible m p d.f d.k) B) : hits d (endTime d) := by
  rcases d.alternative with ha | ⟨r,hr,hz,hp,_⟩
  · exact (hb.not_ge (hmax.2 ⟨d.U,d.Y,d.branch.entire ha.1,d.initial⟩)).elim
  have h : hits d r := ⟨hr,hz,hp⟩
  rwa [h.eq]

def gap (F : ℝ → ℝ) (a : ℝ) (d : Problem m p) :=
  sInf ((fun s => d.speedAt (endTime d) s - F s) '' Icc 0 a)

theorem minimum_gap (h : hits d R) (ha : 0 ≤ a) (hab : a < d.b)
    (hc : ContinuousOn F (Icc 0 a)) :
    (∃ s ∈ Icc 0 a, gap F a d = d.speedAt R s - F s) ∧
    ∀ s ∈ Icc 0 a, gap F a d ≤ d.speedAt R s - F s := by
  have he : ContinuousOn (d.speedAt R) (Icc 0 a) := (Problem.speedAt_continuous h.1 h.2.1 h.2.2).mono
    (Icc_subset_Icc_right hab.le)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.mpr ha⟩ (he.sub hc)
  have hl : IsLeast ((fun s => d.speedAt R s - F s) '' Icc 0 a)
      (d.speedAt R s - F s) := by
    refine ⟨mem_image_of_mem _ hs,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmin hz
  unfold gap
  rw [h.eq,hl.csInf_eq]
  exact ⟨⟨s,hs,rfl⟩,fun _ hz => hmin hz⟩

theorem gap_limit (h : hits d R) (hl : SourceLip d.f) (ha : 0 ≤ a) (hab : a < d.b)
    (hc : ContinuousOn F (Icc 0 a))
    {D : ℕ → Problem m p} (hd : Problem.Converges D d) :
    Tendsto (fun i => gap F a (D i)) atTop (𝓝 (gap F a d)) := by
  obtain ⟨ρ,_,hρ,_,hlim,_⟩ := hd.finite_stability hl h.1 h.2.1 h.2.2
  obtain ⟨⟨s,hs,hmin⟩,hle⟩ := minimum_gap h ha hab hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hρ,hd.b.eventually (lt_mem_nhds hab),
    (Metric.tendstoUniformlyOn_iff.mp (hlim a hab) ε hε)] with i hRi hbi hi
  obtain ⟨⟨t,ht,htmin⟩,htle⟩ :=
    minimum_gap (show hits (D i) (ρ i) from hRi) ha hbi hc
  have hs' := hi s hs
  have ht' := hi t ht
  rw [Real.dist_eq,abs_lt] at hs' ht' ⊢
  constructor
  · linarith [hle t ht]
  · linarith [htle s hs]

theorem gap_cont (hl : SourceLip d.f) (ha : 0 ≤ a) (hc : ContinuousOn F (Icc 0 a))
    {B : ℝ} (hg : IsGreatest (admissible m p d.f d.k) B) :
    ContinuousOn (fun b => gap F a (changeHeight d b)) (Ioi (max a B)) := by
  intro b hb
  obtain ⟨h1,h2⟩ := max_lt_iff.mp (show max a B < b from hb)
  have he := value_at (d := d) (ha.trans_lt h1)
  have h := hits_of_greatest (d := changeHeight d b) (h2.trans_eq he.symm) hg
  apply ContinuousAt.continuousWithinAt
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  exact gap_limit h hl ha (h1.trans_eq he.symm) hc (data_limit (ha.trans_lt h1) hx)

end PLaplace.Phase.Slide
end
