module

public import PLaplaceComparison.ExpObstacle
public import PLaplaceComparison.EuclideanCrossing

@[expose] public section


/-! The radial tests in Proposition 3.6 with existence of the testing solutions. -/
namespace PLaplace.Manuscript
open Set Existence

theorem radial_necessary {m : ℕ} {p C : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p) (hc : ContinuousOn f (Ici 0))
    (hmf : MonotoneOn f (Ici 0)) (hf : ∀ s > 0, 0 < f s)
    (hest : ∀ U Y, InitialBranch m p id f U Y → ∀ R > 0,
      (∀ t ∈ Icc 0 (2*R), 0 < U t) → R ^ p * Scale.H f p (U 0) ≤ C ^ p) :
    ∀ b > 0, b * f b / (∫ t in (0:ℝ)..b, f t) ≤ 3 ^ p * p * C ^ p / (p-1) := by
  intro b hb
  have d : Data m p b id f := ⟨hm,hp,hb,continuousOn_id,rfl,fun _ hr => hr,
    fun _ _ _ _ he => he,hc,hf,hmf⟩
  obtain ⟨U,Y,h0,h⟩ := d.exists_branch
  obtain ⟨hc',hJ⟩ := integral_from_zero hc
  have hi := h.center_obstruction (by simp) hc' hJ (hest U Y h)
  rwa [h0] at hi

theorem radial_exponential_test {m : ℕ} {p C : ℝ} (hm : 0 < m) (hp : 1 < p) (hC : 0 < C) :
    ∃ U Y, InitialBranch m p id Real.exp U Y ∧ HasDerivWithinAt U 0 (Ici 0) 0 ∧
      (∃ R > 0, (∀ t ∈ Icc 0 (2*R), 0 < U t) ∧
        ∃ r ∈ Ioo 0 R, C < R * |deriv (fun x => Real.log (U x)) r|) ∧
      ∃ T > 0, U T = 0 ∧ (∀ t ∈ Ico 0 T, 0 < U t) ∧ 0 < Y T ∧
        HasDerivWithinAt U (-Y T) (Iic T) T := by
  obtain ⟨B,hB,hb⟩ := InitialBranch.exp_log_obstruction m hp hC
  have d : Data m p (B+1) id Real.exp :=
    ⟨hm,hp,by positivity,continuousOn_id,rfl,fun _ hr => hr,fun _ _ _ _ he => he,
      Real.continuous_exp.continuousOn,fun _ _ => Real.exp_pos _,
      Real.exp_strictMono.monotone.monotoneOn _⟩
  obtain ⟨U,hu,h0,he⟩ := d.solve
  have h := d.branch hu h0 (fun t ht _ => he t ht)
  refine ⟨U,_,h,d.pole_derivative hu h0 he,hb h (by rw [h0]; linarith),?_⟩
  exact h.cross_of_positive_lower_bound zero_lt_one
    (fun s hs => by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hs.le)

end PLaplace.Manuscript
