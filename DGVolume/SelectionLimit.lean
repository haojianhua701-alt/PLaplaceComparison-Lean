module

public import Selection
public import SelectionSource

/-!
# The selection alternative on a sequence of proper metric spaces

Unless the annulus lower bound degenerates along a bounded-scale
subsequence, the weighted maxima give expanding normalized balls.
The radius and both lower order parameters are allowed to vary.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Selection
open Filter Topology Set Metric Existence

variable {γ p β A L : ℝ} {R r K D l σ a b : ℕ → ℝ} {f : ℕ → ℝ → ℝ}

/-- A bounded subsequence of the selected scale forces failure of
every positive annulus lower factor along that subsequence. -/
theorem bounded_scale_consequence
    (hp : 1 < p) (hγ : 0 < γ) (hr : ∀ j, 0 < r j) (hl : ∀ j, 0 < l j)
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j ≤ b j)
    (hf : ∀ j, ∀ s > 0, 0 < f j s) (hm : ∀ j, MonotoneOn (f j) (Ioi 0))
    (hw : ∀ j, r j ^ (2*γ) * a j ≤ l j ^ (2*γ) * b j)
    (hfail : Tendsto (fun j => r j * factor (f j) p (a j)) atTop atTop)
    (hbad : ¬ Tendsto (fun j => l j * factor (f j) p (b j)) atTop atTop) :
    ∃ B > 0, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ j, l (ψ j) * factor (f (ψ j)) p (b (ψ j)) ≤ B) ∧
      ∀ c > 0, ∀ᶠ j in atTop,
        a (ψ j) < c * b (ψ j) * (l (ψ j) / r (ψ j)) ^ γ := by
  rw [Filter.tendsto_atTop] at hbad
  obtain ⟨B,hB⟩ := not_forall.mp hbad
  obtain ⟨ψ,hψ,hψ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hB)
  have hψB (j : ℕ) : l (ψ j) * factor (f (ψ j)) p (b (ψ j)) < B :=
    lt_of_not_ge (hψ' j)
  have hpos : 0 < B := (mul_pos (hl (ψ 0))
    (factor_pos ((ha _).trans_le (hab _)) (hf _))).trans (hψB 0)
  refine ⟨B,hpos,ψ,hψ,fun j => (hψB j).le,?_⟩
  intro c hc
  have hlim := (hfail.comp hψ.tendsto_atTop).const_mul_atTop
    (mul_pos (Real.rpow_pos_of_pos hc γ⁻¹) (sq_pos_of_pos hc))
  filter_upwards [hlim.eventually (eventually_ge_atTop B)] with j hj
  by_contra! he
  exact (hψB j).not_ge (hj.trans (scale_lower hp hγ (hr _) (hl _) (ha _) (hab _) hc
    (hf _) (hm _) (hw _) he))

/-- The rescaled curvature and the low-source bound tend to zero
whenever their products with the unused radius are uniformly bounded. -/
theorem small_parameter {μ C : ℕ → ℝ} (hl : ∀ j, 0 < l j) (hμ : ∀ j, 0 < μ j)
    (hc : ∀ j, 0 ≤ C j) (hb : ∀ j, l j * C j ≤ 1)
    (ht : Tendsto (fun j => l j * μ j) atTop atTop) :
    Tendsto (fun j => C j / μ j) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ht.const_div_atTop 1) (fun j => div_nonneg (hc j) (hμ j).le) ?_
  intro j
  rw [div_le_div_iff₀ (hμ j) (mul_pos (hl j) (hμ j)), ← mul_assoc, mul_comm (C j)]
  exact mul_le_mul_of_nonneg_right (hb j) (hμ j).le

theorem height_limit {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (γ : ℝ) :
    Tendsto (fun j => (1 - (T j)⁻¹) ^ (-(2*γ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun j => (T j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hT
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub h0).rpow_const (p := -(2*γ))
    (Or.inl (by norm_num))
  simpa only [sub_zero,Real.one_rpow] using h

variable {X : ℕ → Type*} [∀ j, MetricSpace (X j)] {y : ∀ j, X j} {u : ∀ j, X j → ℝ}

/-- A sequence of actual weighted maximum points and the two alternatives.
In the second case the rescaled metric ball is written as μ d ≤ T. -/
theorem select [∀ j, ProperSpace (X j)]
    (hp : 1 < p) (hγ : 0 < γ) (hr : ∀ j, 0 < r j)
    (hK : ∀ j, 0 ≤ K j) (hD : ∀ j, 0 ≤ D j) (hrb : ∀ j, r j * (K j + D j) ≤ 1)
    (hu : ∀ j, 0 < u j (y j)) (hc : ∀ j, ContinuousOn (u j) (closedBall (y j) (r j)))
    (hf : ∀ j, ∀ s > 0, 0 < f j s) (hm : ∀ j, MonotoneOn (f j) (Ioi 0))
    (hfail : Tendsto (fun j => r j * factor (f j) p (u j (y j))) atTop atTop) :
    ∃ x : ∀ j, X j, ∃ l : ℕ → ℝ, (∀ j, Pick (u j) γ (r j) (y j) (x j) (l j)) ∧
      let b := fun j => u j (x j)
      let μ := fun j => factor (f j) p (b j)
      let T := fun j => Real.sqrt (l j * μ j)
      (∃ B > 0, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ j, l (ψ j) * μ (ψ j) ≤ B) ∧
        ∀ c > 0, ∀ᶠ j in atTop,
          u (ψ j) (y (ψ j)) < c * b (ψ j) * (l (ψ j) / r (ψ j)) ^ γ) ∨
      (Tendsto (fun j => l j * μ j) atTop atTop ∧ Tendsto T atTop atTop ∧
        Tendsto (fun j => K j / μ j) atTop (𝓝 0) ∧
        Tendsto (fun j => D j / μ j) atTop (𝓝 0) ∧
        (∀ j, u j (x j) / b j = 1) ∧
        Tendsto (fun j => (1 - (T j)⁻¹) ^ (-(2*γ))) atTop (𝓝 1) ∧
        ∀ᶠ j in atTop, ∀ z : X j, μ j * dist z (x j) ≤ T j →
          z ∈ ball (y j) (r j) ∧ u j z / b j ≤ (1 - (T j)⁻¹) ^ (-(2*γ))) := by
  choose x l hx using fun j => exists_pick hγ (hr j) (hu j) (hc j)
  refine ⟨x,l,hx,?_⟩
  let b := fun j => u j (x j)
  let μ := fun j => factor (f j) p (b j)
  have hb (j : ℕ) : 0 < b j := (hx j).val
  have hμ (j : ℕ) : 0 < μ j := factor_pos (hb j) (hf j)
  have hl (j : ℕ) := (hx j).pos
  by_cases ht : Tendsto (fun j => l j * μ j) atTop atTop
  · right
    have hT : Tendsto (fun j => Real.sqrt (l j * μ j)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ht
    have hbound (j : ℕ) : l j * (K j + D j) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hx j).le_radius (add_nonneg (hK j) (hD j))).trans (hrb j)
    refine ⟨ht, hT, small_parameter hl hμ hK ?_ ht, small_parameter hl hμ hD ?_ ht,
      (fun j => div_self (hb j).ne'), height_limit hT γ, ?_⟩
    · exact fun j => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hD j)) (hl j).le).trans
        (hbound j)
    · exact fun j => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hK j)) (hl j).le).trans
        (hbound j)
    filter_upwards [hT.eventually (eventually_gt_atTop 1)] with j hj
    exact (hx j).normalized_ball hγ (hμ j) hj (Real.sq_sqrt (mul_pos (hl j) (hμ j)).le)
  left
  exact bounded_scale_consequence hp hγ hr hl hu (fun j => (hx j).height hγ) hf hm
    (fun j => (hx j).weighted) hfail ht

/-- The chosen heights eventually exceed the possibly moving threshold. -/
theorem above_threshold
    (hr : ∀ j, 0 < r j) (hb : ∀ j, 0 < b j)
    (hD : ∀ j, r j * D j ≤ 1)
    (hlo : ∀ j, ∀ s ∈ Ioc 0 (σ j), factor (f j) p s ≤ D j)
    (hlim : Tendsto (fun j => r j * factor (f j) p (b j)) atTop atTop) :
    ∀ᶠ j in atTop, σ j < b j := by
  filter_upwards [hlim.eventually (eventually_gt_atTop 1)] with j hj
  by_contra! he
  exact hj.not_ge ((mul_le_mul_of_nonneg_left (hlo j _ ⟨hb j,he⟩) (hr j).le).trans (hD j))

/-- Extraction for the rescaled sources of an expanding sequence. Only
the bounds in the local theorem and the scale limit are used. -/
theorem expanding_sources
    (hp : 1 < p) (hβ : 0 < β) (hA : 1 ≤ A)
    (hl : ∀ j, 0 < l j) (hb : ∀ j, 0 < b j)
    (hD : ∀ j, 0 ≤ D j) (hB : ∀ j, l j * D j ≤ 1)
    (h : ∀ j, TailControl (f j) (σ j) L)
    (hlo : ∀ j, ∀ s ∈ Ioc 0 (σ j), factor (f j) p s ≤ D j)
    (hg : ∀ j, ∀ s > σ j, s ≤ b j →
      Scale.H (f j) p (b j) / Scale.H (f j) p s ≤ A * (b j / s)^β)
    (hlim : Tendsto (fun j => l j * factor (f j) p (b j)) atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j => σ (ψ j) / b (ψ j)) atTop (𝓝 0) ∧
      ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ MonotoneOn g (Ici 0) ∧ SourceLip g ∧
        g 1 = 1 ∧ (∀ s > 0, 0 < g s) ∧
        TendstoLocallyUniformlyOn (fun j => normalized (f (ψ j)) (b (ψ j))) g atTop (Ioi 0) := by
  have hμ (j : ℕ) : 0 < factor (f j) p (b j) := factor_pos (hb j) (h j).hp
  have hsmall := small_parameter hl hμ hD hB hlim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (above_threshold hl hb hB hlo hlim)
  have hshift (j : ℕ) := hN (j+N) (Nat.le_add_left _ _)
  have hσ := threshold_limit (σ := fun j => σ (j+N)) (D := fun j => D (j+N))
    (f := fun j => f (j+N)) (b := fun j => b (j+N))
    hp hβ hA (fun j => h (j+N)) hshift (fun j => hD (j+N))
    (fun j => hlo (j+N)) (fun j => hg (j+N)) (hsmall.comp (tendsto_add_atTop_nat N))
  obtain ⟨φ,hφ,he⟩ := compact_normalized (f := fun j => f (j+N)) (σ := fun j => σ (j+N))
    (b := fun j => b (j+N)) (fun j => h (j+N)) hshift hσ
  exact ⟨fun j => φ j + N, (fun _ _ hj => Nat.add_lt_add_right (hφ hj) _),
    hσ.comp hφ.tendsto_atTop, he⟩

end PLaplace.Selection
