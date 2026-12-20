module

public import PLaplaceComparison.Delay
public import PLaplaceComparison.CompactBranch

@[expose] public section


/-!
# Fixed points for a causal integral operator on the half-line

An explicit delay gives exact solutions of approximating equations.
The local modulus of continuity bounds the error after removing the delay.
No solution of the undelayed problem is assumed.
-/

namespace PLaplace.Existence
open Set Filter Topology

theorem volterra (T : (ℝ → ℝ) → ℝ → ℝ) (b : ℝ)
    (hc : ∀ U, ContinuousOn U (Ici 0) → ContinuousOn (T U) (Ici 0))
    (h0 : ∀ U, ContinuousOn U (Ici 0) → T U 0 = b)
    (hloc : ∀ U V, ContinuousOn U (Ici 0) → ContinuousOn V (Ici 0) →
      ∀ r ≥ 0, EqOn U V (Icc 0 r) → EqOn (T U) (T V) (Icc 0 r))
    (hlip : ∀ R > 0, ∃ L ≥ 0, ∀ U, ContinuousOn U (Ici 0) →
      ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |T U x - T U y| ≤ L * |x-y|)
    (hlim : ∀ u : ℕ → ℝ → ℝ, ∀ U : ℝ → ℝ,
      (∀ n, ContinuousOn (u n) (Ici 0)) → ContinuousOn U (Ici 0) →
      (∀ t ≥ 0, Tendsto (fun n => u n t) atTop (𝓝 (U t))) →
      ∀ t ≥ 0, Tendsto (fun n => T (u n) t) atTop (𝓝 (T U t))) :
    ∃ U, ContinuousOn U (Ici 0) ∧ U 0 = b ∧ ∀ t ≥ 0, U t = T U t := by
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hinit heq using fun n : ℕ => delayed_fixed_point T b (δ n) (hδ n) hc h0 hloc
  have he (R : ℝ) (hR : 0 < R) :
      ∃ L ≥ 0, ∀ n,
        (∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |u n x-u n y| ≤ L*|x-y|) ∧
        ∀ x ∈ Icc 0 R, |u n x-T (u n) x| ≤ L*δ n := by
    obtain ⟨L,hL,hl⟩ := hlip R hR
    exact ⟨L,hL,fun n => delay_lip (T := T) (hδ n) hL (heq n) (hl _ (hu n))⟩
  have hb (t : ℝ) (ht : 0 ≤ t) : ∃ C : ℝ, ∀ n, |u n t| ≤ C := by
    obtain ⟨L,_,hl⟩ := he (t+1) (by linarith)
    refine ⟨L*|t|+|b|,fun n => ?_⟩
    have hi := (hl n).1 t ⟨ht,by linarith⟩ 0 ⟨le_rfl,by linarith⟩
    rw [hinit,sub_zero] at hi
    linarith only [hi, abs_sub_abs_le_abs_sub (u n t) b]
  obtain ⟨φ,hφ,U,hcU,ht⟩ := compact_profiles u hb (fun R hR => by
    obtain ⟨L,hL,hl⟩ := he R hR
    exact ⟨L,hL,fun n => (hl n).1⟩)
  have hv (t : ℝ) (h : 0 ≤ t) : Tendsto (fun n => u (φ n) t) atTop (𝓝 (U t)) :=
    (ht (t+1) (by linarith)).tendsto_at ⟨h,by linarith⟩
  have hi : U 0 = b := tendsto_nhds_unique (hv 0 le_rfl)
    (by simp only [hinit]; exact tendsto_const_nhds)
  refine ⟨U,hcU,hi,?_⟩
  intro t ht'
  obtain ⟨L,_,hl⟩ := he (t+1) (by linarith)
  have hlt := hlim (fun n => u (φ n)) U (fun n => hu _) hcU hv t ht'
  have hdiff := ((hv t ht').sub hlt).abs
  have hzero : Tendsto (fun n => L*δ (φ n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x := L)).mul (hδ0.comp hφ.tendsto_atTop)
  have hle := le_of_tendsto_of_tendsto' hdiff hzero (fun n =>
    (hl (φ n)).2 t ⟨ht',by linarith⟩)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end PLaplace.Existence
