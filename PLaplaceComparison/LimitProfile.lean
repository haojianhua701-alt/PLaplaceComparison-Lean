module

public import PLaplaceComparison.ProfileBounds
public import PLaplaceComparison.ProfileConvergence

@[expose] public section


/-!
# Continuous dependence on the central value, curvature parameter and source

The limiting profile can reach zero at the right endpoint. The pointwise
hypothesis on sources is imposed only at strictly positive heights.
-/
namespace PLaplace.Problem.Converges
open Set Filter Topology PLaplace.Existence

variable {m : ℕ} {p R : ℝ} {D : ℕ → Problem m p} {d : Problem m p}

theorem heights (h : Converges D d) (hL : SourceLip d.f) (hr : 0 < R)
    (hp : ∀ t ∈ Ico 0 R, 0 < d.U t) :
    TendstoUniformlyOn (fun n => (D n).U) d.U atTop (Icc 0 R) := by
  apply profile_convergence _ _ hr h.bounded h.equilip
  intro φ hφ V hc hv
  obtain ⟨h0,hv'⟩ := (h.subseq hφ).limit_branch hc hv
  exact (d.branch.unique_to_endpoint hv' d.data.hc d.data.hs hL
    (d.initial.trans h0.symm) hr hp).1.symm

theorem moving (h : Converges D d) (hL : SourceLip d.f) (hr : 0 < R)
    (hp : ∀ t ∈ Ico 0 R, 0 < d.U t) {t : ℝ} (ht : t ∈ Icc 0 R)
    {x : ℕ → ℝ} (hx : ∀ᶠ n in atTop, 0 ≤ x n) (hxlim : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun n => (D n).Y (x n)) atTop (𝓝 (d.Y t)) :=
  h.moving_limit (V := d.U) ht.1
    (fun y hy => hp y ⟨hy.1,hy.2.trans_le ht.2⟩)
    (fun _ hy => (h.heights hL hr hp).tendsto_at ⟨hy.1,hy.2.le.trans ht.2⟩) hx hxlim

theorem speeds (h : Converges D d) (hL : SourceLip d.f) (hr : 0 < R)
    (hp : ∀ t ∈ Ico 0 R, 0 < d.U t) :
    TendstoUniformlyOn (fun n => (D n).Y) d.Y atTop (Icc 0 R) := by
  apply uniform_of_moving (d.branch.cy.mono Icc_subset_Ici_self)
  intro φ hφ t ht x hx hl
  exact (h.subseq hφ).moving hL hr hp ht (Eventually.of_forall (fun n => (hx n).1)) hl

end PLaplace.Problem.Converges
