module

public import PLaplaceComparison.CompactBranch

@[expose] public section


/-!
# Convergence on compact intervals of positive height

The compactness statement is used only on subsequences. Agreement of
each cluster profile with the given branch up to R then suffices to
identify the uniform limit on [0,R].
-/

namespace PLaplace.Existence
open Set Filter Topology

theorem profile_convergence (u : ℕ → ℝ → ℝ) (U : ℝ → ℝ) {R : ℝ} (hr : 0 < R)
    (hb : ∀ t ≥ 0, ∃ C : ℝ, ∀ n, |u n t| ≤ C)
    (hl : ∀ T > 0, ∃ L ≥ 0, ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |u n s-u n t| ≤ L * |s-t|)
    (huniq : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ V : ℝ → ℝ, ContinuousOn V (Ici 0) →
      (∀ t ≥ 0, Tendsto (fun n => u (φ n) t) atTop (𝓝 (V t))) → EqOn V U (Icc 0 R)) :
    TendstoUniformlyOn u U atTop (Icc 0 R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hb' (t : ℝ) (ht : 0 ≤ t) : ∃ C : ℝ, ∀ n, |u (φ n) t| ≤ C := by
    obtain ⟨C,hC⟩ := hb t ht
    exact ⟨C,fun n => hC (φ n)⟩
  have hl' (T : ℝ) (ht : 0 < T) :
      ∃ L ≥ 0, ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |u (φ n) s-u (φ n) t| ≤ L * |s-t| := by
    obtain ⟨L,hL,hL'⟩ := hl T ht
    exact ⟨L,hL,fun n => hL' (φ n)⟩
  obtain ⟨ψ,hψ,V,hc,hu⟩ := compact_profiles (u ∘ φ) hb' hl'
  have heq : EqOn V U (Icc 0 R) := by
    apply huniq (φ ∘ ψ) (hφ.comp hψ) V hc
    intro t ht
    exact (hu (t+1) (by linarith)).tendsto_at ⟨ht,by linarith⟩
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (hu R hr) ε he).exists
  apply hbad (ψ n)
  intro x hx
  rw [← heq hx]
  exact hn x hx

theorem uniform_of_moving {R : ℝ} {v : ℕ → ℝ → ℝ} {V : ℝ → ℝ}
    (hc : ContinuousOn V (Icc 0 R))
    (hm : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t ∈ Icc 0 R, ∀ x : ℕ → ℝ,
      (∀ n, x n ∈ Icc 0 R) → Tendsto x atTop (𝓝 t) →
      Tendsto (fun n => v (φ n) (x n)) atTop (𝓝 (V t))) :
    TendstoUniformlyOn v V atTop (Icc 0 R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose x hx hx' using hbad
  obtain ⟨t,ht,ψ,hψ,htend⟩ := isCompact_Icc.tendsto_subseq hx
  have htend' : Tendsto (x ∘ ψ) atTop (𝓝[Icc 0 R] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend,Eventually.of_forall (fun n => hx (ψ n))⟩
  have hv := (hc t ht).tendsto.comp htend'
  have hmov := hm (φ ∘ ψ) (hφ.comp hψ) t ht (x ∘ ψ) (fun n => hx (ψ n)) htend
  have hd := hv.dist hmov
  rw [dist_self] at hd
  obtain ⟨n,hn'⟩ := (hd.eventually (gt_mem_nhds he)).exists
  exact (not_lt_of_ge (hx' (ψ n))) hn'

end PLaplace.Existence
