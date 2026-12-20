module

public import PLaplaceComparison.LimitProfile
public import PLaplaceComparison.InverseLimit
public import PLaplaceComparison.ProfileConvergence

@[expose] public section


/-!
# Stability of the first zero and the shooting speed

With R the first zero of a radial profile, the inverse is taken on
the closed interval [0,R]. The height s = 0 corresponds to that zero.
For varying central heights b, the normalized height bt also describes
both endpoints in a fixed parameter interval.
-/

namespace PLaplace.Problem
open Set Filter Topology Function Existence

variable {m : ℕ} {p R : ℝ} {D : ℕ → Problem m p} {d : Problem m p}

noncomputable def speedAt (d : Problem m p) (R s : ℝ) :=
  d.Y (invFunOn d.U (Icc 0 R) s)

theorem speedAt_continuous (hr : 0 < R) (hz : d.U R = 0)
    (hp : ∀ t ∈ Ico 0 R, 0 < d.U t) :
    ContinuousOn (d.speedAt R) (Icc 0 d.b) := by
  intro s hs
  apply tendsto_iff_seq_tendsto.mpr
  intro z hzl
  obtain ⟨hzt,hzi⟩ := tendsto_nhdsWithin_iff.mp hzl
  rw [← d.initial] at hs hzi
  have hu : ∀ t ∈ Ioo 0 R, TendstoUniformlyOn (fun _ : ℕ => d.U) d.U atTop (Icc 0 t) := by
    intro t _
    exact Metric.tendstoUniformlyOn_iff.mpr (fun _ he =>
      Eventually.of_forall (fun _ _ _ => by rwa [dist_self]))
  have hy (t : ℝ) (ht : t ∈ Icc 0 R) (x : ℕ → ℝ)
      (hxi : ∀ᶠ n in atTop, x n ∈ Icc 0 R) (hxl : Tendsto x atTop (𝓝 t)) :
      Tendsto (fun n => d.Y (x n)) atTop (𝓝 (d.Y t)) :=
    (d.branch.cy t ht.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxl,hxi.mono (fun _ hn => hn.1)⟩)
  exact speed_at_height_converges d.branch (fun _ => d.branch)
    d.data.hc d.data.hs (fun _ => d.data.hc) (fun _ => d.data.hs)
    hp hu (ρ := fun _ => R) tendsto_const_nhds
    (Eventually.of_forall (fun _ => ⟨hr,hz,hp⟩)) hr hz hy hs hzi hzt

theorem speedAt_endpoints (hr : 0 < R) (hz : d.U R = 0)
    (hp : ∀ t ∈ Ico 0 R, 0 < d.U t) :
    d.speedAt R 0 = d.Y R ∧ 0 < d.speedAt R 0 ∧ d.speedAt R d.b = 0 := by
  have hi := (strict_decrease d.branch d.data.hc d.data.hs hp).injOn
  obtain ⟨ha,he⟩ := inverse_on_branch d.cont hr hz (left_mem_Icc.mpr d.branch.initial.le)
  obtain ⟨hb,hf⟩ := inverse_on_branch d.cont hr hz (right_mem_Icc.mpr d.branch.initial.le)
  have h0 := hi ha (right_mem_Icc.mpr hr.le) (he.trans hz.symm)
  have h1 := hi hb (left_mem_Icc.mpr hr.le) hf
  unfold speedAt
  rw [← d.initial,h0,h1,d.branch.pole]
  exact ⟨rfl,d.branch.positive_speed d.data.hc d.data.hs hr hp,rfl⟩

namespace Converges

variable (h : Converges D d) (hL : SourceLip d.f)
    (hr : 0 < R) (hz : d.U R = 0) (hp : ∀ t ∈ Ico 0 R, 0 < d.U t)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 R))
    (hzρ : ∀ᶠ n in atTop, 0 < ρ n ∧ (D n).U (ρ n) = 0 ∧
      ∀ t ∈ Ico 0 (ρ n), 0 < (D n).U t)

include h hr hz hp in
private theorem crossing_of_intervals
    (hu : TendstoUniformlyOn (fun n => (D n).U) d.U atTop (Icc 0 R))
    (hy : TendstoUniformlyOn (fun n => (D n).Y) d.Y atTop (Icc 0 R)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 R) ∧
      ∀ᶠ n in atTop, 0 < ρ n ∧ (D n).U (ρ n) = 0 ∧
        ∀ t ∈ Ico 0 (ρ n), 0 < (D n).U t := by
  apply crossing_stable d.branch (fun n => (D n).branch)
    d.data.hc d.data.hs (fun n => (D n).data.hc) (fun n => (D n).data.hs)
    (fun n => (D n).data.hm) (fun t _ => weight_tendsto h.k tendsto_const_nhds) hr hz hp
  · exact fun _ ht => hu.mono (Icc_subset_Icc_right ht.2.le)
  exact fun _ ht => hy.tendsto_at (Ioo_subset_Icc_self ht)

include hr hz hp hρ hzρ in
private theorem speed_at_height_of_intervals
    (hu : TendstoUniformlyOn (fun n => (D n).U) d.U atTop (Icc 0 R))
    (hy : ∀ t ∈ Icc 0 R, ∀ x : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ x n) →
      Tendsto x atTop (𝓝 t) → Tendsto (fun n => (D n).Y (x n)) atTop (𝓝 (d.Y t)))
    {s : ℝ} (his : s ∈ Icc 0 d.b) {z : ℕ → ℝ}
    (hzi : ∀ᶠ n in atTop, z n ∈ Icc 0 (D n).b) (hzl : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun n => (D n).speedAt (ρ n) (z n)) atTop (𝓝 (d.speedAt R s)) := by
  apply speed_at_height_converges d.branch (fun n => (D n).branch)
    d.data.hc d.data.hs (fun n => (D n).data.hc) (fun n => (D n).data.hs) hp
    (fun _ ht => hu.mono (Icc_subset_Icc_right ht.2.le)) hρ hzρ hr hz
    (fun t ht x hxi => hy t ht x (hxi.mono (fun _ hn => hn.1))) _ _ hzl
  · rwa [d.initial]
  exact hzi.mono (fun n hn => by rwa [(D n).initial])

include h hL hr hz hp

theorem crossing :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 R) ∧
      ∀ᶠ n in atTop, 0 < ρ n ∧ (D n).U (ρ n) = 0 ∧
        ∀ t ∈ Ico 0 (ρ n), 0 < (D n).U t :=
  crossing_of_intervals h hr hz hp (h.heights hL hr hp) (h.speeds hL hr hp)

include hρ hzρ

theorem speed_at_height {s : ℝ} (his : s ∈ Icc 0 d.b) {z : ℕ → ℝ}
    (hzi : ∀ᶠ n in atTop, z n ∈ Icc 0 (D n).b) (hzl : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun n => (D n).speedAt (ρ n) (z n)) atTop (𝓝 (d.speedAt R s)) :=
  speed_at_height_of_intervals hr hz hp hρ hzρ (h.heights hL hr hp)
    (fun _ ht _ hx he => h.moving hL hr hp ht hx he) his hzi hzl

/-- Uniform convergence on any height interval [0,a] below the limiting center. -/
theorem uniform_speed_at_height {a : ℝ} (ha : a < d.b) :
    TendstoUniformlyOn (fun n => (D n).speedAt (ρ n)) (d.speedAt R) atTop (Icc 0 a) := by
  apply uniform_of_moving ((speedAt_continuous hr hz hp).mono (Icc_subset_Icc_right ha.le))
  intro φ hφ s hs z hzi hzl
  have hs' : s ∈ Icc 0 d.b := ⟨hs.1,hs.2.trans ha.le⟩
  have hzi' : ∀ᶠ n in atTop, z n ∈ Icc 0 (D (φ n)).b := by
    filter_upwards [(h.b.comp hφ.tendsto_atTop).eventually (lt_mem_nhds ha)] with n hn
    exact ⟨(hzi n).1,(hzi n).2.trans (le_of_lt hn)⟩
  exact (h.subseq hφ).speed_at_height hL hr hz hp (hρ.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hzρ) hs' hzi' hzl

/-- Using the fraction of central height as parameter includes the moving upper endpoint. -/
theorem uniform_normalized_speed :
    TendstoUniformlyOn (fun n t => (D n).speedAt (ρ n) ((D n).b*t))
      (fun t => d.speedAt R (d.b*t)) atTop (Icc 0 1) := by
  have hmem (e : Problem m p) {t : ℝ} (ht : t ∈ Icc 0 1) : e.b*t ∈ Icc 0 e.b :=
    ⟨mul_nonneg e.data.hb.le ht.1,mul_le_of_le_one_right e.data.hb.le ht.2⟩
  apply uniform_of_moving ((speedAt_continuous hr hz hp).comp
    (continuousOn_const.mul continuousOn_id) (fun _ ht => hmem d ht))
  intro φ hφ s hs z hzi hzl
  exact (h.subseq hφ).speed_at_height hL hr hz hp (hρ.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hzρ) (hmem d hs)
    (z := fun n => (D (φ n)).b*z n) (Eventually.of_forall (fun n => hmem _ (hzi n)))
    ((h.b.comp hφ.tendsto_atTop).mul hzl)

omit hρ hzρ in
theorem finite_stability :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 R) ∧
      (∀ᶠ n in atTop, 0 < ρ n ∧ (D n).U (ρ n) = 0 ∧
        ∀ t ∈ Ico 0 (ρ n), 0 < (D n).U t) ∧
      Tendsto (fun n => (D n).Y (ρ n)) atTop (𝓝 (d.Y R)) ∧
      (∀ a < d.b, TendstoUniformlyOn (fun n => (D n).speedAt (ρ n))
        (d.speedAt R) atTop (Icc 0 a)) ∧
      TendstoUniformlyOn (fun n t => (D n).speedAt (ρ n) ((D n).b*t))
        (fun t => d.speedAt R (d.b*t)) atTop (Icc 0 1) := by
  obtain ⟨τ,hτ,hzτ⟩ := h.crossing hL hr hz hp
  refine ⟨τ,hτ,hzτ,?_,fun _ ha => h.uniform_speed_at_height hL hr hz hp hτ hzτ ha,
    h.uniform_normalized_speed hL hr hz hp hτ hzτ⟩
  exact h.moving hL hr hp (right_mem_Icc.mpr hr.le) (hzτ.mono (fun _ hn => hn.1.le)) hτ

end Converges
end PLaplace.Problem
