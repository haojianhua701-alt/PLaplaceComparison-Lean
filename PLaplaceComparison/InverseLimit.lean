module

public import PLaplaceComparison.Crossing

@[expose] public section


/-! The inverse radius depends continuously on the data even at height zero.
Monotonicity on the positive interval and convergence at interior test radii
suffice. No regularity of the source at height zero is used here. -/

namespace PLaplace.Existence
open Set Filter Topology Function

variable {m : ℕ} {p R : ℝ} {S f U Y : ℝ → ℝ} {W g u y : ℕ → ℝ → ℝ}

theorem inverse_on_branch (hc : ContinuousOn U (Ici 0)) (hr : 0 < R)
    (hz : U R = 0) {s : ℝ} (hs : s ∈ Icc 0 (U 0)) :
    invFunOn U (Icc 0 R) s ∈ Icc 0 R ∧ U (invFunOn U (Icc 0 R) s) = s := by
  have hi : s ∈ Icc (U R) (U 0) := by rw [hz]; exact hs
  exact invFunOn_pos (intermediate_value_Icc' hr.le (hc.mono Icc_subset_Ici_self) hi)

variable (h : InitialBranch m p S f U Y) (hu : ∀ n, InitialBranch m p (W n) (g n) (u n) (y n))
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ t > 0, 0 < S t)
    (hw : ∀ n, ContinuousOn (W n) (Ici 0)) (hp : ∀ n, ∀ t > 0, 0 < W n t)
    (hpos : ∀ t ∈ Ico 0 R, 0 < U t)
    (hulim : ∀ t ∈ Ioo 0 R, TendstoUniformlyOn u U atTop (Icc 0 t))
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 R))
    (hzρ : ∀ᶠ n in atTop, 0 < ρ n ∧ u n (ρ n) = 0 ∧ ∀ t ∈ Ico 0 (ρ n), 0 < u n t)
include h hu hc hs hw hp hpos hulim hρ hzρ

theorem radius_converges {s : ℕ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 R)
    (hsi : ∀ᶠ n in atTop, s n ∈ Icc 0 (u n 0)) (hsl : Tendsto s atTop (𝓝 (U t))) :
    Tendsto (fun n => invFunOn (u n) (Icc 0 (ρ n)) (s n)) atTop (𝓝 t) := by
  have hmon := strict_decrease h hc hs hpos
  have hpt (x : ℝ) (hx : x ∈ Ioo 0 R) :
      Tendsto (fun n => u n x) atTop (𝓝 (U x)) :=
    (hulim _ hx).tendsto_at (right_mem_Icc.mpr hx.1.le)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha' : a < 0
    · filter_upwards [hsi,hzρ] with n hn hz
      exact ha'.trans_le (inverse_on_branch (hu n).cu hz.1 hz.2.1 hn).1.1
    obtain ⟨x,hax,hxt⟩ := exists_between ha
    have hx : x ∈ Ioo 0 R := ⟨(le_of_not_gt ha').trans_lt hax,hxt.trans_le ht.2⟩
    have hlt := hmon (Ioo_subset_Icc_self hx) ht hxt
    filter_upwards [hsi,hzρ,hρ.eventually (lt_mem_nhds hx.2),
      hsl.eventually_lt (hpt _ hx) hlt] with n hn hz hxn hsn
    obtain ⟨hi,he⟩ := inverse_on_branch (hu n).cu hz.1 hz.2.1 hn
    have hdec := strict_decrease (hu n) (hw n) (hp n) hz.2.2
    by_contra! hle
    have hle' := hdec hi ⟨hx.1.le,hxn.le⟩ (hle.trans_lt hax)
    rw [he] at hle'
    exact (not_lt_of_ge hsn.le) hle'
  intro b hb
  by_cases hb' : R < b
  · filter_upwards [hsi,hzρ,hρ.eventually (gt_mem_nhds hb')] with n hn hz hr
    exact (inverse_on_branch (hu n).cu hz.1 hz.2.1 hn).1.2.trans_lt hr
  obtain ⟨x,htx,hxb⟩ := exists_between hb
  have hx : x ∈ Ioo 0 R := ⟨ht.1.trans_lt htx,hxb.trans_le (le_of_not_gt hb')⟩
  have hlt := hmon ht (Ioo_subset_Icc_self hx) htx
  filter_upwards [hsi,hzρ,hρ.eventually (lt_mem_nhds hx.2),
    (hpt _ hx).eventually_lt hsl hlt] with n hn hz hxn hsn
  obtain ⟨hi,he⟩ := inverse_on_branch (hu n).cu hz.1 hz.2.1 hn
  have hdec := strict_decrease (hu n) (hw n) (hp n) hz.2.2
  by_contra! hle
  have hle' := hdec ⟨hx.1.le,hxn.le⟩ hi (hxb.trans_le hle)
  rw [he] at hle'
  exact (not_lt_of_ge hsn.le) hle'

theorem inverse_converges (hr : 0 < R) (hz : U R = 0)
    {s : ℝ} (his : s ∈ Icc 0 (U 0)) {z : ℕ → ℝ}
    (hzi : ∀ᶠ n in atTop, z n ∈ Icc 0 (u n 0)) (hzl : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun n => invFunOn (u n) (Icc 0 (ρ n)) (z n)) atTop
      (𝓝 (invFunOn U (Icc 0 R) s)) := by
  obtain ⟨hi,he⟩ := inverse_on_branch h.cu hr hz his
  apply radius_converges h hu hc hs hw hp hpos hulim hρ hzρ hi hzi
  rwa [he]

theorem speed_at_height_converges (hr : 0 < R) (hz : U R = 0)
    (hys : ∀ t ∈ Icc 0 R, ∀ x : ℕ → ℝ, (∀ᶠ n in atTop, x n ∈ Icc 0 (ρ n)) →
      Tendsto x atTop (𝓝 t) → Tendsto (fun n => y n (x n)) atTop (𝓝 (Y t)))
    {s : ℝ} (his : s ∈ Icc 0 (U 0)) {z : ℕ → ℝ}
    (hzi : ∀ᶠ n in atTop, z n ∈ Icc 0 (u n 0)) (hzl : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun n => y n (invFunOn (u n) (Icc 0 (ρ n)) (z n))) atTop
      (𝓝 (Y (invFunOn U (Icc 0 R) s))) := by
  have hrad := inverse_converges h hu hc hs hw hp hpos hulim hρ hzρ hr hz his hzi hzl
  refine hys _ (inverse_on_branch h.cu hr hz his).1 _ ?_ hrad
  filter_upwards [hzρ,hzi] with n hn hzn
  exact (inverse_on_branch (hu n).cu hn.1 hn.2.1 hzn).1

end PLaplace.Existence
