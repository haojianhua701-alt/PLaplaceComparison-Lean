module

public import PLaplaceComparison.Stability
public import Mathlib.Topology.Order.IsLUB

@[expose] public section


/-!
# The largest central height

The graph of admissible pairs is closed at positive height. A finite first
zero of a limiting profile would persist along the approximating sequence.
Suprema are consequently attained when the admissible set is nonempty and
bounded. Local uniform upper bounds then give upper semicontinuity.
-/

namespace PLaplace.Existence
open Set Filter Topology

def admissible (m : ℕ) (p : ℝ) (f : ℝ → ℝ) (k : ℝ) : Set ℝ :=
  {b | ∃ U Y, Radial m p (weight k) f U Y ∧ U 0 = b}

variable {m : ℕ} {p K k b : ℝ} {f : ℝ → ℝ}

theorem admissible_pos (h : b ∈ admissible m p f k) : 0 < b := by
  obtain ⟨U,Y,hU,rfl⟩ := h
  exact hU.pos 0 le_rfl

theorem admissible_profile {d : Problem m p} (hl : SourceLip d.f)
    (hb : d.b ∈ admissible m p d.f d.k) : ∀ r ≥ 0, 0 < d.U r := by
  obtain ⟨U,Y,hU,h0⟩ := hb
  have hi : InitialBranch m p (weight d.k) d.f U Y :=
    ⟨hU.hm,hU.hp,hU.pos 0 le_rfl,hU.nonneg,hU.pole,hU.cu,hU.cy,
      fun r hr _ => hU.du r hr,fun r hr _ => hU.flux r hr,hU.fpos,hU.fmono,hU.fc⟩
  intro r hr
  have hR : 0 < r+1 := by linarith
  have he := (hi.unique_to_endpoint d.branch d.data.hc d.data.hs hl
    (h0.trans d.initial.symm) hR (fun t ht => hU.pos t ht.1)).1
  rw [← he (show r ∈ Icc 0 (r+1) from ⟨hr,by linarith⟩)]
  exact hU.pos r hr

variable (hm : 0 < m) (hp : 1 < p) (hk0 : 0 < K) (hf : ContinuousOn f (Ici 0))
    (hpos : ∀ s > 0, 0 < f s) (hfmon : MonotoneOn f (Ici 0)) (hl : SourceLip f)
include hm hp hf hpos hfmon hl

theorem admissible_limit (hk : 0 ≤ k) (hb : 0 < b)
    {κ β : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hβ : ∀ n, β n ∈ admissible m p f (κ n))
    (hκlim : Tendsto κ atTop (𝓝 k)) (hβlim : Tendsto β atTop (𝓝 b)) :
    b ∈ admissible m p f k := by
  let d := Problem.ofData k b f hm hp hk hb hf hpos hfmon
  let D (n : ℕ) := Problem.ofData (κ n) (β n) f hm hp (hκ n)
    (admissible_pos (hβ n)) hf hpos hfmon
  have hlim : Problem.Converges D d :=
    ⟨hκlim,hβlim,fun _ _ => tendsto_const_nhds⟩
  rcases d.alternative with ⟨hu,_⟩ | ⟨R,hr,hz,hu,_⟩
  · exact ⟨d.U,d.Y,d.branch.entire hu,d.initial⟩
  obtain ⟨ρ,_,hzero⟩ := hlim.crossing hl hr hz hu
  obtain ⟨n,hn,he,_⟩ := hzero.exists
  exact False.elim ((admissible_profile (d := D n) hl (hβ n) _ hn.le).ne' he)

theorem greatest_height (hk : 0 ≤ k) (hne : (admissible m p f k).Nonempty)
    (hbd : BddAbove (admissible m p f k)) :
    IsGreatest (admissible m p f k) (sSup (admissible m p f k)) := by
  obtain ⟨β,_,hlim,hβ⟩ := exists_seq_tendsto_sSup hne hbd
  have hs := (admissible_pos (hβ 0)).trans_le (le_csSup hbd (hβ 0))
  exact ⟨admissible_limit hm hp hf hpos hfmon hl hk hs (κ := fun _ => k)
    (fun _ => hk) hβ tendsto_const_nhds hlim,fun _ ht => le_csSup hbd ht⟩

include hk0 in
/-- The extremal height exists and is upper semicontinuous on the whole parameter ray. -/
theorem max_height
    (hne : ∀ k ≥ K, (admissible m p f k).Nonempty)
    (hbd : ∀ T ≥ K, ∃ B, ∀ k ∈ Icc K T, ∀ b ∈ admissible m p f k, b ≤ B) :
    ∀ k ≥ K, IsGreatest (admissible m p f k) (sSup (admissible m p f k)) ∧
      ∀ ε > 0, ∀ᶠ t in 𝓝[Ici K] k, sSup (admissible m p f t) < sSup (admissible m p f k) + ε := by
  have hk := hk0
  have hgreatest (t : ℝ) (ht : K ≤ t) :=
    greatest_height hm hp hf hpos hfmon hl (hk.le.trans ht) (hne t ht)
      (by
        obtain ⟨B,hB⟩ := hbd t ht
        exact ⟨B,fun _ hb => hB t ⟨ht,le_rfl⟩ _ hb⟩)
  intro k hK
  refine ⟨hgreatest k hK,?_⟩
  intro ε he
  have hK' : 0 ≤ k := hk.le.trans hK
  have hs := admissible_pos (hgreatest k hK).1
  have ht : k < k+1 := by linarith
  obtain ⟨B,hB⟩ := hbd (k+1) (hK.trans ht.le)
  by_contra hbad
  have hnear : ∀ᶠ t in 𝓝[Ici K] k, t ∈ Icc K (k+1) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
      with t h1 h2
    exact ⟨h1,le_of_lt h2⟩
  obtain ⟨κ,hκ,hbad'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hbad).and_eventually hnear)
  let β (n : ℕ) := sSup (admissible m p f (κ n))
  have hβ (n : ℕ) : β n ∈ admissible m p f (κ n) := (hgreatest _ (hbad' n).2.1).1
  have hb (n : ℕ) : β n ∈ Icc (sSup (admissible m p f k)+ε) B :=
    ⟨le_of_not_gt (hbad' n).1,hB _ (hbad' n).2 _ (hβ n)⟩
  obtain ⟨a,ha,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have ha' := admissible_limit hm hp hf hpos hfmon hl hK'
    ((add_pos hs he).trans_le ha.1) (κ := κ ∘ φ)
    (fun n => hk.le.trans (hbad' (φ n)).2.1) (fun n => hβ (φ n))
    ((hκ.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop) hlim
  exact (not_lt_of_ge ((hgreatest k hK).2 ha')) ((lt_add_of_pos_right _ he).trans_le ha.1)

end PLaplace.Existence
