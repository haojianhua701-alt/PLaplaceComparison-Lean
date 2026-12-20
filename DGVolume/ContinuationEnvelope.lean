module

public import ContinuationSpeed
public import ContinuationPairs

/-!
# The comparison envelope of Lemma 3.7

The compact set of limit pairs does not depend on the shooting parameter.
Its maximum agrees with the iterated supremum and limit superior in the
paper. The final statement extracts near maxima with a simultaneous
bound on the enlarged ball.
-/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide

variable {X : ℕ → Type*} {B : (j : ℕ) → ℕ → Set (X j)}
  {V : (j : ℕ) → X j → ℝ × ℝ} {a p C b c : ℝ} {m : ℕ}
  {d : Problem m p} {D : ℕ → Problem m p}

def ratio (d : Problem m p) (b : ℝ) (z : ℝ × ℝ) :=
  (z.2 / atLevel d b z.1)^2

def envelope (B : (j : ℕ) → ℕ → Set (X j)) (V : (j : ℕ) → X j → ℝ × ℝ)
    (d : Problem m p) (b : ℝ) :=
  sSup (ratio d b '' closure (traces B V))

def ballSup (B : (j : ℕ) → ℕ → Set (X j)) (V : (j : ℕ) → X j → ℝ × ℝ)
    (D : ℕ → Problem m p) (b : ℝ) (r j : ℕ) :=
  sSup ((fun x => ratio (D j) b (V j x)) '' B j r)

def Q (B : (j : ℕ) → ℕ → Set (X j)) (V : (j : ℕ) → X j → ℝ × ℝ)
    (D : ℕ → Problem m p) (b : ℝ) :=
  sSup (range fun r => limsup (ballSup B V D b r) atTop)

namespace Bounds
variable (h : Bounds B V a p C)
include h

theorem ratio_cont (hl : SourceLip d.f) {I : Set ℝ}
    (hi : ∀ t ∈ I, a < t ∧ t ∈ crossingHeights d) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => ratio d z.1 z.2)
      (I ×ˢ closure (traces B V)) := by
  have hx (z : ℝ × ℝ × ℝ) (hz : z ∈ I ×ˢ closure (traces B V)) :
      z.1 ∈ crossingHeights d ∧ z.2.1 ∈ Ico 0 z.1 :=
    ⟨(hi _ hz.1).2,(h.enclosure hz.2).1.1,
      (h.enclosure hz.2).1.2.trans_lt (hi _ hz.1).1⟩
  have hs := (level_continuous hl).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn hx
  exact (((continuous_snd.comp continuous_snd).continuousOn).div hs
    (fun z hz => (atLevel_positive (hx z hz).1 (hx z hz).2).ne')).pow 2

theorem ratio_fixed (hl : SourceLip d.f) (hb : a < b) (hc : b ∈ crossingHeights d) :
    ContinuousOn (ratio d b) (closure (traces B V)) := by
  have hi : ∀ t ∈ ({b} : Set ℝ), a < t ∧ t ∈ crossingHeights d := by
    rintro t rfl
    exact ⟨hb,hc⟩
  exact (h.ratio_cont hl hi).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨rfl,hz⟩)

theorem maximum (hl : SourceLip d.f) (hb : a < b) (hc : b ∈ crossingHeights d) :
    ∃ z ∈ closure (traces B V), envelope B V d b = ratio d b z ∧
      ∀ y ∈ closure (traces B V), ratio d b y ≤ ratio d b z :=
  h.compact.exists_sSup_image_eq_and_ge h.trace_nonempty.closure (h.ratio_fixed hl hb hc)

theorem continuous_envelope (hl : SourceLip d.f) {I : Set ℝ} (hI : IsCompact I)
    (hi : ∀ t ∈ I, a < t ∧ t ∈ crossingHeights d) :
    ContinuousOn (envelope B V d) I := by
  have hu := (hI.prod h.compact).uniformContinuousOn_of_continuous (h.ratio_cont hl hi)
  apply Metric.continuousOn_iff.mpr
  intro x hx ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy hxy
  have hh (z : ℝ × ℝ) (hz : z ∈ closure (traces B V)) :
      |ratio d y z - ratio d x z| < ε := by
    rw [← Real.dist_eq]
    exact hd (y,z) ⟨hy,hz⟩ (x,z) ⟨hx,hz⟩ (by simpa [Prod.dist_eq, max_lt_iff] using hxy)
  obtain ⟨z,hz,he,hz'⟩ := h.maximum hl (hi _ hx).1 (hi _ hx).2
  obtain ⟨w,hw,hf,hw'⟩ := h.maximum hl (hi _ hy).1 (hi _ hy).2
  rw [Real.dist_eq,hf,he,abs_lt]
  constructor
  · linarith [(abs_lt.mp (hh z hz)).1,hw' z hz]
  · linarith [(abs_lt.mp (hh w hw)).2,hz' w hw]

theorem moving_ratio (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hc : b ∈ crossingHeights d) {r : ℕ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : ∀ i, X (φ i)} (hx : ∀ i, x i ∈ B (φ i) r)
    {z : ℝ × ℝ} (ht : Tendsto (fun i => V (φ i) (x i)) atTop (𝓝 z)) :
    Tendsto (fun i => ratio (D (φ i)) b (V (φ i) (x i))) atTop (𝓝 (ratio d b z)) := by
  have hz : z ∈ traces B V := ⟨r,φ,hφ,x,hx,ht⟩
  have hzo := (h.enclosure (subset_closure hz)).1
  have hzi : z.1 ∈ Ico 0 b := ⟨hzo.1,hzo.2.trans_lt hb⟩
  have hp : ∀ᶠ i in atTop, 0 ≤ (V (φ i) (x i)).1 := by
    filter_upwards [hφ.tendsto_atTop.eventually (h.local_bound r 1 one_pos)] with i hi
    exact (hi _ (hx i)).1.1.le
  have hs := moving_level (hd.subseq hφ) hl hc tendsto_const_nhds hzi ht.fst_nhds hp
  exact (ht.snd_nhds.div hs (atLevel_positive hc hzi).ne').pow 2

theorem eventually_upper (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hc : b ∈ crossingHeights d) (he : envelope B V d b < c) (r : ℕ) :
    ∀ᶠ j in atTop, ∀ x ∈ B j r, ratio (D j) b (V j x) < c := by
  by_contra hn
  have hf : ∃ᶠ j in atTop, ∃ x ∈ B j r, c ≤ ratio (D j) b (V j x) := by
    apply (not_eventually.mp hn).mono
    intro j hj
    push Not at hj
    exact hj
  obtain ⟨z,hz,φ,hφ,x,hx,ht⟩ := h.compact_extract hf
  obtain ⟨w,_,heq,hm⟩ := h.maximum hl hb hc
  have hge := ge_of_tendsto (h.moving_ratio hd hl hb hc hφ (x := x)
    (fun i => (hx i).1) ht) (Eventually.of_forall fun i => (hx i).2)
  rw [heq] at he
  exact he.not_ge (hge.trans (hm _ (subset_closure hz)))

theorem frequent_lower (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hc : b ∈ crossingHeights d) (he : c < envelope B V d b) :
    ∃ r, ∃ᶠ j in atTop, ∃ x ∈ B j r, c < ratio (D j) b (V j x) := by
  obtain ⟨z,hz,heq,_⟩ := h.maximum hl hb hc
  rw [heq] at he
  obtain ⟨δ,hδ,hdist⟩ := Metric.continuousOn_iff.mp (h.ratio_fixed hl hb hc) z hz
    (ratio d b z - c) (sub_pos.mpr he)
  obtain ⟨w,hw,hclose⟩ := Metric.mem_closure_iff.mp hz δ hδ
  have hw' := hdist w (subset_closure hw) ((dist_comm w z).trans_lt hclose)
  rw [Real.dist_eq,abs_lt] at hw'
  have hlw : c < ratio d b w := by linarith [hw'.1]
  obtain ⟨r,φ,hφ,x,hx,ht⟩ := hw
  have hu := h.moving_ratio hd hl hb hc hφ hx ht
  refine ⟨r,frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨i,hi,hgt⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (hu.eventually (lt_mem_nhds hlw))).exists
  exact ⟨φ i,hi,x i,hx i,hgt⟩

theorem ball_bound (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hc : b ∈ crossingHeights d) (r : ℕ) :
    ∀ᶠ j in atTop, ballSup B V D b r j ≤ envelope B V d b + 1 ∧
      ∀ x ∈ B j r, ratio (D j) b (V j x) ≤ ballSup B V D b r j := by
  filter_upwards [h.eventually_upper hd hl hb hc (lt_add_one _) r] with j hj
  have hu : envelope B V d b + 1 ∈ upperBounds
      ((fun x => ratio (D j) b (V j x)) '' B j r) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hj x hx).le
  exact ⟨csSup_le ((h.center j r).image _) (fun _ hz => hu hz),
    fun _ hx => le_csSup ⟨_,hu⟩ (mem_image_of_mem _ hx)⟩

theorem limsup_bound (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hc : b ∈ crossingHeights d) (r : ℕ) :
    limsup (ballSup B V D b r) atTop ≤ envelope B V d b := by
  have hu := h.ball_bound hd hl hb hc r
  have he : ∀ᶠ j in atTop, 0 ≤ ballSup B V D b r j := by
    filter_upwards [hu] with j hj
    obtain ⟨x,hx⟩ := h.center j r
    exact (sq_nonneg _).trans (hj.2 _ hx)
  by_contra! hlt
  obtain ⟨t,ht,ht'⟩ := exists_between hlt
  apply ht'.not_ge
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ he)
  filter_upwards [h.eventually_upper hd hl hb hc ht r] with j hj
  apply csSup_le ((h.center j r).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact (hj _ hx).le

theorem Q_eq (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hc : b ∈ crossingHeights d) :
    Q B V D b = envelope B V d b := by
  have hu : envelope B V d b ∈ upperBounds
      (range fun r => limsup (ballSup B V D b r) atTop) := by
    rintro _ ⟨r,rfl⟩
    exact h.limsup_bound hd hl hb hc r
  apply le_antisymm (csSup_le (range_nonempty _) (fun _ hz => hu hz))
  by_contra! hn
  obtain ⟨t,ht,he⟩ := exists_between hn
  obtain ⟨r,hf⟩ := h.frequent_lower hd hl hb hc he
  have haux := h.ball_bound hd hl hb hc r
  have hfreq : ∃ᶠ j in atTop, t ≤ ballSup B V D b r j := by
    apply (hf.and_eventually haux).mono
    rintro j ⟨⟨x,hx,hg⟩,_,hj⟩
    exact hg.le.trans (hj _ hx)
  have hlb := le_limsup_of_frequently_le hfreq ⟨_,haux.mono (fun _ hj => hj.1)⟩
  exact ht.not_ge (hlb.trans (le_csSup ⟨_,hu⟩ (mem_range_self r)))

theorem start (hl : SourceLip d.f) (hb : a < b) (hc : b ∈ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 a, C * a ^ (1/p) < atLevel d b s) :
    envelope B V d b < 1 := by
  obtain ⟨z,hz,he,_⟩ := h.maximum hl hb hc
  obtain ⟨hu,hg⟩ := h.enclosure hz
  have hlt := hg.2.trans_lt (hs _ hu)
  have hp := hg.1.trans_lt hlt
  rw [he]
  have h₁ := div_nonneg hg.1 hp.le
  have h₂ := (div_lt_one hp).mpr hlt
  exact pow_lt_one₀ h₁ h₂ (by decide : (2:ℕ) ≠ 0)

theorem approximate_contact (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hc : b ∈ crossingHeights d) (he : envelope B V d b = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r, ∃ᶠ j in atTop, (∃ x ∈ B j r, 1 - ε < ratio (D j) b (V j x)) ∧
      ∀ y ∈ B j (r+10), ratio (D j) b (V j y) < 1+ε := by
  obtain ⟨r,hf⟩ := h.frequent_lower hd hl hb hc (show 1-ε < envelope B V d b by linarith)
  exact ⟨r,hf.and_eventually (h.eventually_upper hd hl hb hc (by linarith) (r+10))⟩

/-- Either strict comparison holds at the required initial height, or a single
height between it and the starting value generates near maxima at all scales. -/
theorem first_contact (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : a < b) (hbc : b ≤ c) (hi : Icc b c ⊆ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 a, C * a ^ (1/p) < atLevel d c s) :
    Q B V D b < 1 ∨
      ∃ t ∈ Icc b c, ∀ ε > 0, ∃ r, ∃ᶠ j in atTop,
        (∃ x ∈ B j r, 1 - ε < ratio (D j) t (V j x)) ∧
        ∀ y ∈ B j (r+10), ratio (D j) t (V j y) < 1+ε := by
  rw [h.Q_eq hd hl hb (hi (left_mem_Icc.mpr hbc))]
  by_cases hlt : envelope B V d b < 1
  · exact Or.inl hlt
  have hstart := h.start hl (hb.trans_le hbc) (hi (right_mem_Icc.mpr hbc)) hs
  have hu := h.continuous_envelope hl isCompact_Icc
    (I := Icc b c) (fun _ ht => ⟨hb.trans_le ht.1,hi ht⟩)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hbc hu
    (show (1:ℝ) ∈ Icc (envelope B V d c) (envelope B V d b) from ⟨hstart.le,le_of_not_gt hlt⟩)
  exact Or.inr ⟨t,ht,fun _ hε => h.approximate_contact hd hl (hb.trans_le ht.1) (hi ht) he hε⟩

end Bounds
end PLaplace.Continuation
end
