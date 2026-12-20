module

public import PLaplaceComparison.Stability
public import PLaplaceComparison.Signed

@[expose] public section


/-!
# Lemma 3.3

The input Problem consists of the dimension, p, the curvature parameter,
the central height and the source with their elementary hypotheses.
U, Y and the first zero are constructed from these data. Uniqueness
also holds against a competitor given by the signed divergence equation.
-/

namespace PLaplace.Manuscript
open Set Filter Topology Existence

theorem lemma_3_3 {m : ℕ} {p : ℝ} (d : Problem m p) (hl : SourceLip d.f) :
    d.U 0 = d.b ∧ HasDerivWithinAt d.U 0 (Ici 0) 0 ∧ d.Y 0 = 0 ∧
    ContinuousOn d.U (Ici 0) ∧ ContinuousOn d.Y (Ici 0) ∧
    (∀ r > 0, (∀ s ∈ Icc 0 r, 0 < d.U s) →
      0 < d.Y r ∧ HasDerivAt d.U (-d.Y r) r ∧
      HasDerivAt (fun t => weight d.k t ^ m * d.Y t ^ (p-1))
        (weight d.k r ^ m * d.f (d.U r)) r) ∧
    (∀ R > 0, (∀ t ∈ Ico 0 R, 0 < d.U t) →
      StrictAntiOn d.U (Icc 0 R) ∧
      ∀ V D, SignedBranch m p (weight d.k) d.f V D → V 0 = d.b →
        EqOn d.U V (Icc 0 R) ∧ EqOn d.Y (fun t => |D t|) (Icc 0 R)) ∧
    (((∀ r ≥ 0, 0 < d.U r) ∧ Tendsto d.U atTop (𝓝 0) ∧ StrictAntiOn d.U (Ici 0)) ∨
      ∃ R > 0, d.U R = 0 ∧ (∀ t ∈ Ico 0 R, 0 < d.U t) ∧ 0 < d.Y R ∧
      HasDerivWithinAt d.U (-d.Y R) (Iic R) R) ∧
    ∀ D : ℕ → Problem m p, Problem.Converges D d →
      ∀ R > 0, (∀ t ∈ Ico 0 R, 0 < d.U t) →
        TendstoUniformlyOn (fun n => (D n).U) d.U atTop (Icc 0 R) ∧
        TendstoUniformlyOn (fun n => (D n).Y) d.Y atTop (Icc 0 R) ∧
        (d.U R = 0 → ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 R) ∧
          (∀ᶠ n in atTop, 0 < ρ n ∧ (D n).U (ρ n) = 0 ∧
            ∀ t ∈ Ico 0 (ρ n), 0 < (D n).U t) ∧
          Tendsto (fun n => (D n).Y (ρ n)) atTop (𝓝 (d.Y R)) ∧
          (∀ a < d.b, TendstoUniformlyOn (fun n => (D n).speedAt (ρ n))
            (d.speedAt R) atTop (Icc 0 a)) ∧
          TendstoUniformlyOn (fun n t => (D n).speedAt (ρ n) ((D n).b*t))
            (fun t => d.speedAt R (d.b*t)) atTop (Icc 0 1)) := by
  have h := d.branch
  refine ⟨d.initial,d.pole_derivative,h.pole,d.cont,h.cy,?_,?_,d.alternative,?_⟩
  · intro r hr hu
    exact ⟨h.positive_speed d.data.hc d.data.hs hr (fun t ht => hu t ⟨ht.1,ht.2.le⟩),
      h.du r hr hu,h.flux r hr hu⟩
  · intro R hr hu
    constructor
    · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (d.cont.mono Icc_subset_Ici_self)
      rw [interior_Icc]
      intro r hmem
      have hu' (t : ℝ) (ht : t ∈ Icc 0 r) := hu t ⟨ht.1,ht.2.trans_lt hmem.2⟩
      rw [(h.du r hmem.1 hu').deriv]
      exact neg_neg_of_pos (h.positive_speed d.data.hc d.data.hs hmem.1
        (fun t ht => hu' t ⟨ht.1,ht.2.le⟩))
    intro V D hv hv0
    exact h.unique_to_endpoint (hv.branch d.data.hc d.data.hs) d.data.hc d.data.hs hl
      (d.initial.trans hv0.symm) hr hu
  intro D hD R hr hu
  exact ⟨hD.heights hl hr hu,hD.speeds hl hr hu,fun hz => hD.finite_stability hl hr hz hu⟩

end PLaplace.Manuscript
