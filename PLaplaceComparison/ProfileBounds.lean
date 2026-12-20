module

public import PLaplaceComparison.Problem
public import PLaplaceComparison.SourceLimit
public import PLaplaceComparison.MovingSpeed

@[expose] public section


/-! Uniform estimates and passage to the limit in the two radial integrals. -/
namespace PLaplace.Problem.Converges
open Set Filter Topology PLaplace.Existence

variable {m : ℕ} {p : ℝ} {D : ℕ → Problem m p} {d : Problem m p}
variable (h : Converges D d)
include h

theorem source_bound :
    ∃ B ≥ 0, ∀ n, ∀ t, clip (D n).b (D n).f t ∈ Icc 0 B := by
  have ht := source_limit (F := fun n => (D n).f) d.data.hf
    (fun n => (D n).data.hfm) h.f d.data.hb h.b
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  have hh (n : ℕ) (t : ℝ) := clip_bounds (D n).data.hb (D n).data.hf
    (D n).data.hfpos (D n).data.hfm t
  exact ⟨B,((D 0).data.hfpos _ (D 0).data.hb).le.trans (hB ⟨0,rfl⟩),
    fun n t => ⟨(hh n t).1,(hh n t).2.trans (hB ⟨n,rfl⟩)⟩⟩

theorem uniform_speed (T : ℝ) (ht : 0 < T) :
    ∃ L ≥ 0, ∀ n, ∀ t ∈ Icc 0 T, |(D n).Y t| ≤ L := by
  obtain ⟨B,hB,hg⟩ := h.source_bound
  refine ⟨(T*B)^((p-1)⁻¹),by positivity,?_⟩
  intro n t hm
  have a := (D n).data
  exact speed_bound a.hp a.hc a.hs a.hm (clip_cont a.hb a.hf) (hg n) m (D n).cont t hm

theorem equilip (T : ℝ) (ht : 0 < T) :
    ∃ L ≥ 0, ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |(D n).U s - (D n).U t| ≤ L * |s-t| := by
  obtain ⟨L,hL,hl⟩ := h.uniform_speed T ht
  refine ⟨L,hL,?_⟩
  intro n s hs t ht'
  rw [(D n).fixed s hs.1, (D n).fixed t ht'.1]
  exact height_lip (D n).branch.cy (D n).b (hl n) s hs t ht'

theorem bounded (t : ℝ) (ht : 0 ≤ t) : ∃ C : ℝ, ∀ n, |(D n).U t| ≤ C := by
  obtain ⟨B,hB⟩ := h.b.abs.bddAbove_range
  obtain ⟨L,_,hl⟩ := h.equilip (t+1) (by linarith)
  refine ⟨L*|t| + B,fun n => ?_⟩
  have hi := hl n t ⟨ht,by linarith⟩ 0 ⟨le_rfl,by linarith⟩
  rw [(D n).initial,sub_zero] at hi
  have hb : |(D n).b| ≤ B := hB ⟨n,rfl⟩
  linarith only [hi,hb,abs_sub_abs_le_abs_sub ((D n).U t) ((D n).b)]

theorem moving_limit {V : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ t ∈ Ico 0 r, 0 < V t)
    (hu : ∀ t ∈ Ico 0 r, Tendsto (fun n => (D n).U t) atTop (𝓝 (V t)))
    {x : ℕ → ℝ} (hx : ∀ᶠ n in atTop, 0 ≤ x n) (hxlim : Tendsto x atTop (𝓝 r)) :
    Tendsto (fun n => (D n).Y (x n)) atTop
      (𝓝 (velocity m p d.b (weight d.k) d.f V r)) := by
  obtain ⟨B,_,hB⟩ := h.source_bound
  obtain ⟨T,hT⟩ := hxlim.bddAbove_range
  have hrt : r ≤ T := le_of_tendsto hxlim (Eventually.of_forall fun n => hT ⟨n,rfl⟩)
  let z (n : ℕ) := max (x n) 0
  have hz : z =ᶠ[atTop] x := hx.mono (fun _ hn => max_eq_left hn)
  have hzlim := hxlim.congr' hz.symm
  have hzT (n : ℕ) : z n ∈ Icc 0 T :=
    ⟨le_max_right _ _,max_le (hT ⟨n,rfl⟩) (hr.trans hrt)⟩
  have hh : Tendsto (fun n => (D n).Y (z n)) atTop
      (𝓝 (velocity m p d.b (weight d.k) d.f V r)) := by
    apply moving_speed (m := m) (W := fun n => weight (D n).k)
      (G := fun n => clip (D n).b (D n).f ∘ (D n).U) (g := clip d.b d.f ∘ V)
      (S := weight d.k) (B := B) d.data.hp ⟨hr,hrt⟩ hzT hzlim
      (fun n => (D n).data.hc) (fun n => (D n).data.hs)
      (fun n => (D n).data.hm) (fun n => (D n).data.hz)
      d.data.hs (fun _ _ => weight_tendsto h.k tendsto_const_nhds)
      (weight_tendsto h.k hzlim)
    · exact fun n => (clip_cont (D n).data.hb (D n).data.hf).comp_continuousOn (D n).cont
    · exact fun n t _ => hB n ((D n).U t)
    intro t ht
    exact clip_limit (F := fun n => (D n).f) d.data.hf (fun n => (D n).data.hfm)
      h.f d.data.hb h.b (hv t ht) (hu t ht)
  apply hh.congr'
  filter_upwards [hz] with n hn
  rw [hn]

theorem limit_branch {V : ℝ → ℝ} (hc : ContinuousOn V (Ici 0))
    (hu : ∀ t ≥ 0, Tendsto (fun n => (D n).U t) atTop (𝓝 (V t))) :
    V 0 = d.b ∧ InitialBranch m p (weight d.k) d.f V (velocity m p d.b (weight d.k) d.f V) := by
  have h0 : V 0 = d.b := tendsto_nhds_unique (hu 0 le_rfl) (by
    simp only [Problem.initial]; exact h.b)
  refine ⟨h0,d.data.branch hc h0 ?_⟩
  intro t ht hp
  obtain ⟨L,_,hl⟩ := h.uniform_speed (t+1) (by linarith)
  have hi : Tendsto (fun n => ∫ x in (0:ℝ)..t, (D n).Y (max x 0)) atTop
      (𝓝 (∫ x in (0:ℝ)..t, velocity m p d.b (weight d.k) d.f V (max x 0))) := by
    apply bounded_integral_limit (A := L) ht
    · exact fun n => ((D n).branch.cy.comp_continuous (continuous_id.max continuous_const)
        (fun x => le_max_right x 0)).continuousOn
    · intro n x hx
      rw [max_eq_left hx.1]
      exact hl n x ⟨hx.1,hx.2.trans (by linarith)⟩
    intro x hx
    rw [max_eq_left hx.1]
    exact h.moving_limit hx.1 (fun y hy => hp y ⟨hy.1,hy.2.le.trans hx.2⟩)
      (fun _ hy => hu _ hy.1) (Eventually.of_forall (fun _ => hx.1)) tendsto_const_nhds
  apply tendsto_nhds_unique (hu t ht)
  exact (h.b.sub hi).congr' (Eventually.of_forall (fun n => ((D n).fixed t ht).symm))

end PLaplace.Problem.Converges
