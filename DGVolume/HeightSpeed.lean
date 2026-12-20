module

public import ShootingGap
public import EntireSpeed

/-!
# Speed at a fixed positive height as the central value varies

Inverse radii are trapped by testing the convergent radial profiles at
two fixed radii. At the pole a nonnegative lower bound suffices.
Continuous dependence of the speed at moving radii then gives continuity
on the admissible set, without any interval assumption on that set.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology PLaplace.Flux PLaplace.Existence

variable {m : ℕ} {p s b : ℝ}

/-- The canonical solution with an admissible initial height is entire. -/
theorem changed_radial (d : Problem m p) (hl : SourceLip d.f)
    (hk : 0 < d.k) (hb : b ∈ admissible m p d.f d.k) :
    Radial m p (S d.k) d.f (changeHeight d b).U (changeHeight d b).Y ∧
      (changeHeight d b).U 0 = b := by
  have he := value_at (d := d) (admissible_pos hb)
  refine ⟨?_,(changeHeight d b).initial.trans he⟩
  rw [← weight_hyperbolic hk]
  exact (changeHeight d b).branch.entire
    (admissible_profile (d := changeHeight d b) hl (by rw [he]; exact hb))

private theorem inverse_at_height {u : ℕ → ℝ → ℝ} {U : ℝ → ℝ}
    (h : StrictAntiOn U (Ici 0)) (hr : 0 ≤ radius U s) (he : U (radius U s) = s)
    (hu : ∀ᶠ n in atTop, StrictAntiOn (u n) (Ici 0) ∧
        0 ≤ radius (u n) s ∧ u n (radius (u n) s) = s)
    (ht : ∀ x ≥ 0, Tendsto (fun n => u n x) atTop (𝓝 (U x))) :
    Tendsto (fun n => radius (u n) s) atTop (𝓝 (radius U s)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases hx' : x < 0
    · filter_upwards [hu] with n hn
      exact hx'.trans_le hn.2.1
    have h0 := le_of_not_gt hx'
    have hlt : s < U x := he.symm.trans_lt (h h0 hr hx)
    filter_upwards [hu,(ht x h0).eventually (lt_mem_nhds hlt)] with n hn hn'
    by_contra! hle
    have hge := hn.1.antitoneOn hn.2.1 h0 hle
    rw [hn.2.2] at hge
    exact hn'.not_ge hge
  · intro x hx
    have h0 := hr.trans hx.le
    have hlt : U x < s := (h hr h0 hx).trans_eq he
    filter_upwards [hu,(ht x h0).eventually (gt_mem_nhds hlt)] with n hn hn'
    by_contra! hle
    have hge := hn.1.antitoneOn h0 hn.2.1 hle
    rw [hn.2.2] at hge
    exact hn'.not_ge hge

/-- Continuity of the phase speed with the initial height, including the
endpoint where the fixed height is the central value. -/
theorem height_speed_cont (d : Problem m p) (hl : SourceLip d.f)
    (hk : 0 < d.k) (hs : 0 < s) :
    ContinuousOn (fun b => PLaplace.Phase.Slide.speed (changeHeight d b).U
      (changeHeight d b).Y s) (admissible m p d.f d.k ∩ Ici s) := by
  intro b hb
  let q := changeHeight d b
  obtain ⟨hq,hq0⟩ := changed_radial d hl hk hb.1
  have hi : s ∈ Ioc 0 (q.U 0) := ⟨hs,le_trans hb.2 hq0.ge⟩
  obtain ⟨hr,he⟩ := radius_right hi hq.cu (Hyperbolic.tendsto_zero hq hk)
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  obtain ⟨hxt,hxi⟩ := tendsto_nhdsWithin_iff.mp hx
  let D := fun n => changeHeight d (x n)
  have hd : Problem.Converges D q := data_limit (admissible_pos hb.1) hxt
  have hnear : ∀ᶠ n in atTop, StrictAntiOn (D n).U (Ici 0) ∧
      0 ≤ radius (D n).U s ∧ (D n).U (radius (D n).U s) = s := by
    filter_upwards [hxi] with n hn
    obtain ⟨hD,hD0⟩ := changed_radial d hl hk hn.1
    exact ⟨Hyperbolic.decreasing hD hk,
      radius_right ⟨hs,le_trans hn.2 hD0.ge⟩ hD.cu (Hyperbolic.tendsto_zero hD hk)⟩
  have ht (u : ℝ) (hu : 0 ≤ u) : Tendsto (fun n => (D n).U u) atTop (𝓝 (q.U u)) := by
    have hu' : 0 < u+1 := by linarith
    exact (hd.heights hl hu' (fun _ hy => hq.pos _ hy.1)).tendsto_at
      ⟨hu,le_add_of_nonneg_right zero_le_one⟩
  have ht' := inverse_at_height (Hyperbolic.decreasing hq hk) hr he hnear ht
  have hr' : 0 < radius q.U s + 1 := add_pos_of_nonneg_of_pos hr one_pos
  have hlim := hd.moving hl hr' (fun _ hy => hq.pos _ hy.1)
    ⟨hr,le_add_of_nonneg_right zero_le_one⟩ (hnear.mono fun _ hn => hn.2.1) ht'
  simp only [PLaplace.Phase.Slide.speed,ite_eq_right hs.ne',Function.comp_def]
  exact hlim

end PLaplace.Phase.Slide
end
