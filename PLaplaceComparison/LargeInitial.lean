module

public import PLaplaceComparison.SourceFamily
public import PLaplaceComparison.Inheritance
public import PLaplaceComparison.Rescale
public import PLaplaceComparison.ScaleLimits
public import PLaplaceComparison.ShootingLimit

@[expose] public section


/-!
# Large central heights and uniform escape of the low-level speeds

The contradiction argument uses a convergent subsequence of normalized
sources. Its limit solves the Euclidean problem at height one.
-/

namespace PLaplace.Existence
open Set Filter Topology
noncomputable section

variable {m : ℕ} {p σ L K a M : ℝ} {f : ℝ → ℝ}

def FastCrossing (m : ℕ) (p : ℝ) (f : ℝ → ℝ) (a M b k : ℝ) : Prop :=
  ∀ U Y, InitialBranch m p (weight k) f U Y → U 0 = b →
    ∃ R > 0, U R = 0 ∧ (∀ t ∈ Ico 0 R, 0 < U t) ∧
      ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t

theorem fast_subsequence (hm : 0 < m) (hp : 1 < p)
    (h : TailControl f σ L)
    (hsub : p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)
    {b k : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hk : ∀ n, k n ∈ Icc 0 K)
    (ha : Tendsto (Scale.H f p) atTop atTop ∨ ∀ n, k n = 0)
    (a M : ℝ) : ∃ n, FastCrossing m p f a M (b n) (k n) := by
  obtain ⟨φ,hφ,g,hc,hg,hl,hgpos,hlim⟩ := h.extract hb ht
  have ht' : Tendsto (fun n => b (φ n)) atTop atTop := ht.comp hφ.tendsto_atTop
  let d := Problem.ofData 0 1 g hm hp le_rfl zero_lt_one hc hgpos hg
  have h0 : InitialBranch m p id g d.U d.Y := by
    have hh : InitialBranch m p (weight 0) g d.U d.Y := d.branch
    rwa [weight_flat] at hh
  have hin (hn : p < (m:ℝ)+1) :=
    inherit_subcritical h.hc h.hp h.hm (fun n => hb (φ n)) ht' hgpos hlim (hsub hn)
  obtain ⟨R,hR,hz,hpos,_⟩ := h0.lemma_3_4 hc (fun hn => (hin hn).1) (fun hn => (hin hn).2)
  obtain ⟨hκ,hμ⟩ := scale_limits hp h.hp h.hm hb ht hk ha
  let D (n : ℕ) := Problem.ofData (k (φ n) / factor f p (b (φ n))) 1
    (normalized f (b (φ n))) hm hp
    (div_nonneg (hk _).1 (factor_pos (hb _) h.hp).le) zero_lt_one
    (normalized_cont (hb _) h.hc) (normalized_pos (hb _) h.hp)
    (normalized_mono (hb _) (h.hp _ (hb _)) h.hm)
  have hcD : Problem.Converges D d :=
    ⟨hκ.comp hφ.tendsto_atTop,tendsto_const_nhds,hlim⟩
  obtain ⟨c,hc',he⟩ := lower_speed hcD hl hR hz hpos (ht'.const_div_atTop a)
  obtain ⟨n,⟨r,hr,hzr,hpr,hcR⟩,hn⟩ :=
    (he.and ((hμ.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop (M/c)))).exists
  refine ⟨φ n,?_⟩
  intro U Y hU hU0
  obtain ⟨T,hT,hzT,hpT,hsT⟩ := restore_speed (a := a) hU hU0
    (factor_pos (p := p) (hb _) h.hp) (factor_pow hp (hb _) h.hp)
    (e := D n) rfl rfl rfl (normalized_lip (hb _) h.hp h.hl) hr hzr hpr hcR
  exact ⟨T,hT,hzT,hpT,fun t ht'' hut =>
    ((div_lt_iff₀ hc').mp hn).trans_le (hsT t ht'' hut)⟩

theorem eventually_fast (hm : 0 < m) (hp : 1 < p) (h : TailControl f σ L)
    (hsub : p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)
    (ha : Tendsto (Scale.H f p) atTop atTop ∨ K = 0)
    (a M : ℝ) :
    ∃ B > 0, ∀ b ≥ B, ∀ k ∈ Icc 0 K, FastCrossing m p f a M b k := by
  by_contra! hn
  choose b hb k hk hbad using fun n : ℕ => hn ((n:ℝ)+1) (by positivity)
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (hb n))
    tendsto_natCast_atTop_atTop
  have hb' (n : ℕ) : 0 < b n := lt_of_lt_of_le (by positivity) (hb n)
  have hk' : Tendsto (Scale.H f p) atTop atTop ∨ ∀ n, k n = 0 := by
    rcases ha with ha|ha
    · exact Or.inl ha
    exact Or.inr (fun n => le_antisymm ((hk n).2.trans ha.le) (hk n).1)
  obtain ⟨n,he⟩ := fast_subsequence hm hp h hsub hb' ht hk hk' a M
  exact hbad n he

end
end PLaplace.Existence
