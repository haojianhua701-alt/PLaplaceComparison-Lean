module

public import PLaplaceComparison.Branch
public import PLaplaceComparison.Endpoint
public import PLaplaceComparison.Weights
public import PLaplaceComparison.Hyperbolic
public import PLaplaceComparison.EuclideanCrossing

@[expose] public section


/-! Initial data and the constructed radial profile for each nonnegative curvature parameter. -/
namespace PLaplace
open Set Filter Topology Existence
noncomputable section

structure Problem (m : ℕ) (p : ℝ) where
  k : ℝ
  b : ℝ
  f : ℝ → ℝ
  hk : 0 ≤ k
  data : Data m p b (weight k) f

namespace Problem
variable {m : ℕ} {p : ℝ}

def ofData (k b : ℝ) (f : ℝ → ℝ) (hm : 0 < m) (hp : 1 < p)
    (hk : 0 ≤ k) (hb : 0 < b) (hf : ContinuousOn f (Ici 0))
    (hpos : ∀ s > 0, 0 < f s) (hfmon : MonotoneOn f (Ici 0)) : Problem m p :=
  ⟨k,b,f,hk,hm,hp,hb,(weight_cont k).continuousOn,weight_zero k,weight_pos k hk,
    weight_mono k hk,hf,hpos,hfmon⟩

def U (d : Problem m p) : ℝ → ℝ := d.data.solve.choose

def Y (d : Problem m p) : ℝ → ℝ := velocity m p d.b (weight d.k) d.f d.U

theorem cont (d : Problem m p) : ContinuousOn d.U (Ici 0) := d.data.solve.choose_spec.1
theorem initial (d : Problem m p) : d.U 0 = d.b := d.data.solve.choose_spec.2.1
theorem fixed (d : Problem m p) (t : ℝ) (ht : 0 ≤ t) :
    d.U t = trial m p d.b (weight d.k) (clip d.b d.f) d.U t :=
  d.data.solve.choose_spec.2.2 t ht

theorem branch (d : Problem m p) : InitialBranch m p (weight d.k) d.f d.U d.Y :=
  d.data.branch d.cont d.initial (fun t ht _ => d.fixed t ht)

theorem pole_derivative (d : Problem m p) : HasDerivWithinAt d.U 0 (Ici 0) 0 :=
  d.data.pole_derivative d.cont d.initial d.fixed

theorem alternative (d : Problem m p) :
    ((∀ r ≥ 0, 0 < d.U r) ∧ Tendsto d.U atTop (𝓝 0) ∧ StrictAntiOn d.U (Ici 0)) ∨
    ∃ R > 0, d.U R = 0 ∧ (∀ r ∈ Ico 0 R, 0 < d.U r) ∧
      0 < d.Y R ∧ HasDerivWithinAt d.U (-d.Y R) (Iic R) R := by
  rcases d.branch.alternative d.data.hc d.data.hs with h|h
  · left
    refine ⟨h.pos,?_⟩
    rcases d.hk.eq_or_lt with hz | hk
    · rw [← hz,weight_flat] at h
      exact ⟨h.euclidean_decay,h.euclidean_strict⟩
    rw [weight_hyperbolic hk] at h
    exact ⟨Hyperbolic.tendsto_zero h hk,Hyperbolic.decreasing h hk⟩
  exact Or.inr h

structure Converges (D : ℕ → Problem m p) (d : Problem m p) : Prop where
  k : Tendsto (fun n => (D n).k) atTop (𝓝 d.k)
  b : Tendsto (fun n => (D n).b) atTop (𝓝 d.b)
  f : ∀ x > 0, Tendsto (fun n => (D n).f x) atTop (𝓝 (d.f x))

theorem Converges.subseq {D : ℕ → Problem m p} {d : Problem m p}
    (h : Converges D d) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Converges (D ∘ φ) d :=
  ⟨h.k.comp hφ.tendsto_atTop,h.b.comp hφ.tendsto_atTop,
    fun _ hx => (h.f _ hx).comp hφ.tendsto_atTop⟩

end Problem
end
end PLaplace
