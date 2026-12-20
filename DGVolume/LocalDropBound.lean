module

public import LocalDropTest
public import PLaplaceCombined

/-! # Uniform exclusions at nearly maximizing points -/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop.Superlevel
open Set Filter Topology MeasureTheory

open scoped InnerProductSpace

variable {X E V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Z L : X → ℝ} {D : X → E} {S : Set V} {A : Space μ E V}
  {α τ σ c C a b r χ : ℝ}


/-- Structural inputs on a normalized ball, before the choice of the
test function or the scalar differential inequality. -/
structure Ball [MetricSpace X] (A : Space μ E V) (S : Set V) (x : X)
    (χ C a b r : ℝ) where
  G : V → X → ℝ
  vol : ∀ U : Set X, IsOpen U → x ∈ U → 0 < μ.real U
  sob : A.BallSobolev G r χ C
  lip : A.LipschitzTests G x r
  lo : ∀ v, ∀ᵐ y ∂μ, a * (r^2 * G v y ^ 2) ≤ ‖A.grad v y‖ ^ 2
  hi : ∀ v, ∀ᵐ y ∂μ, ‖A.grad v y‖ ^ 2 ≤ b * (r^2 * G v y ^ 2)
  dense : A.DenseTests S

private theorem sep {θ m : ℝ} (hθ : θ ∈ Ioc (0:ℝ) 1) (hα : 0 < α) (ht : τ < m) :
    ∃ ε > 0, (1-θ) * cut α τ (m+ε) < cut α τ (m-ε) := by
  have hc : Continuous (cut α τ) := by unfold cut; fun_prop
  have hp : 0 < cut α τ m := lt_max_of_lt_left
    (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht hα)))
  have he : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), (1-θ)*cut α τ (m+e) < cut α τ (m-e) := by
    have h1 : Continuous (fun e => (1-θ)*cut α τ (m+e)) := by fun_prop
    have h2 : Continuous (fun e => cut α τ (m-e)) := by fun_prop
    apply h1.continuousAt.eventually_lt h2.continuousAt
    simp only [add_zero,sub_zero]
    exact mul_lt_of_lt_one_left hp (sub_lt_self _ hθ.1)
  obtain ⟨e,he1,he2⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e from
    self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,he1,he2⟩

private theorem mono (hα : 0 < α) (τ : ℝ) : Monotone (cut α τ) := by
  intro x y h
  exact max_le_max (sub_le_sub (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h hα.le)) le_rfl) le_rfl

/-- The constants are uniform over balls. The raw source L is the
scaled divergence of Z and g is the unweighted gradient length. -/
theorem uniform {m : ℝ} (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C)
    (hr : 0 < r) (hc : 0 < c) (B : ℝ) (ht : τ < m) :
    ∃ ε > 0, ∀ {X E V : Type*} [MeasurableSpace X] [MetricSpace X]
      [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      {A : Space μ E V} {S : Set V} {x : X}, Ball A S x χ C a b r →
      ∀ {Z L : X → ℝ} {D : X → E} {σ : ℝ}, Patch A S Z L D σ → σ < τ →
      ∀ g : X → ℝ, (∀ᵐ y ∂μ, τ < Z y →
        r^2*(c-B*g y) ≤ L y ∧ a * (r^2*(g y)^2) ≤ ‖D y‖^2) →
      (∀ y, Z y ≤ m+ε) → Z x < m-ε := by
  obtain ⟨α,hα,habs⟩ := absorb ha hc hr B
  obtain ⟨θ,hθ,hdrop⟩ := Space.center_ball ha hb hχ hC
  obtain ⟨ε,hε,hsep⟩ := sep hθ hα ht
  refine ⟨ε,hε,?_⟩
  intro X E V _ _ _ μ _ _ _ _ _ _ A S x Q Z L D σ P hσ g hg hm
  have hL : ∀ᵐ y ∂μ, τ < Z y → 1 ≤ α * (L y + α * ‖D y‖^2) := by
    filter_upwards [hg] with y hy h
    exact habs _ _ _ (hy h).1 (hy h).2
  obtain ⟨hl,hi⟩ := localized P hα hσ
  have hup : ∀ t ∈ Set.range (W α τ Z), t ≤ cut α τ (m+ε) := by
    rintro _ ⟨y,rfl⟩
    exact mono hα τ (hm y)
  have hw : Continuous (W α τ Z) := by
    have hx := P.cont
    unfold W cut
    fun_prop
  have hW := hdrop A Q.G x r hr Q.vol Q.sob Q.lip Q.lo Q.hi S Q.dense
    _ _ hl hi (weak_exp P hα hσ hL) hw (fun _ => le_max_right _ _) ⟨_,hup⟩
  by_contra! h
  apply hsep.not_ge
  exact (mono hα τ h).trans (hW.trans (mul_le_mul_of_nonneg_left
    (csSup_le ⟨_, Set.mem_range_self x⟩ hup) (sub_nonneg.mpr hθ.2)))

private theorem band_bounds (p : ℝ) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ t ∈ Icc (1/2:ℝ) (3/2),
      (1/2:ℝ)*t^(1-p/2) ∈ Icc l u := by
  let d := fun t : ℝ => (1/2:ℝ)*t^(1-p/2)
  have hp (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) (3/2)) : 0 < t :=
    lt_of_lt_of_le (by norm_num) ht.1
  have hpos (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) (3/2)) : 0 < d t :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (hp t ht) _)
  have hc : ContinuousOn d (Icc (1/2:ℝ) (3/2)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (hp t ht).ne'))
  have hne : (Icc (1/2:ℝ) (3/2)).Nonempty := ⟨1,by norm_num⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨y,hy,hM⟩ := isCompact_Icc.exists_isMaxOn hne hc
  exact ⟨d x,d y,hpos _ hx,hpos _ hy,fun _ ht => ⟨hm ht,hM ht⟩⟩

private theorem scale {l u d g L B e : ℝ} (hl : 0 < l) (hu : 0 < u) (hd : d ∈ Icc l u)
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hc : 0 < c) (he : B*e ≤ c/2)
    (hL : r^2*(c-B*(e+g)) ≤ d*L) :
    r^2*(c/(2*u)-(B/l)*g) ≤ L := by
  have h1 : d*(c/(2*u)) ≤ c/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*u)]
    linarith only [mul_le_mul_of_nonneg_right hd.2 hc.le]
  have h2 : B ≤ d*(B/l) := by
    rw [← mul_div_assoc,le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right hd.1 hB]
  have h3 : d*(c/(2*u)-(B/l)*g) ≤ c-B*(e+g) := by
    linarith only [h1,he,mul_le_mul_of_nonneg_right h2 hg]
  apply le_of_mul_le_mul_left _ (hl.trans_le hd.1)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans hL

/-- The strict curvature gap in Lemma 3.2 prevents the near contact
used in the continuation argument of Lemma 3.7. Here c is a lower bound
for (n−1)(k²−K²) and B bounds the error coefficient. -/
theorem contact {B : ℝ} (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C)
    (hr : 0 < r) (hc : 0 < c) (p : ℝ) (hB : 0 ≤ B) :
    ∃ ε > 0, ∀ {X E V : Type*} [MeasurableSpace X] [MetricSpace X]
      [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      {A : Space μ E V} {S : Set V} {x : X}, Ball A S x χ C a b r →
      ∀ {Z L : X → ℝ} {D : X → E}, Patch A S Z L D (1/2) → ∀ g : X → ℝ,
      (∀ᵐ y ∂μ, Z y ∈ Icc (1/2:ℝ) (3/2) →
        0 ≤ g y ∧ a * (r^2 * (g y)^2) ≤ ‖D y‖^2 ∧
        r^2 * (c-B*(|Z y-1| + g y)) ≤ (1/2:ℝ)*(Z y)^(1-p/2) * L y) →
      (∀ y, Z y ≤ 1+ε) → Z x < 1-ε := by
  obtain ⟨l,u,hl,hu,hd⟩ := band_bounds p
  let δ := min (1/4) (c/(2*(B+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/4 := min_le_left _ _
  have hBδ : B*δ ≤ c/2 := by
    have hd' : δ ≤ c/(2*(B+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : 0 < 2*(B+1))] at hd'
    linarith
  obtain ⟨ε,hε,h⟩ := uniform ha hb hχ hC hr
    (show 0 < c/(2*u) by positivity) (B/l) (show 1-δ < 1 by linarith)
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro X E V _ _ _ μ _ _ _ _ _ _ A S x Q Z L D P g hL hm
  have hε' := min_le_right δ ε
  apply lt_of_lt_of_le _ (sub_le_sub_left hε' 1)
  refine h Q P (by linarith) g ?_ (fun y => (hm y).trans (by linarith))
  filter_upwards [hL] with y hy ht
  have hh := (hm y).trans (add_le_add_right (min_le_left δ ε) 1)
  have hband : Z y ∈ Icc (1/2:ℝ) (3/2) := ⟨by linarith,by linarith⟩
  obtain ⟨hg,hg',hraw⟩ := hy hband
  have he : |Z y-1| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨scale hl hu (hd _ hband) hg hB hc
    ((mul_le_mul_of_nonneg_left he hB).trans hBδ) hraw,hg'⟩

open PLaplace.Normal

variable {ι : Type*} [Fintype ι]

def weightedTrace (p : ℝ) (H : Option ι → Option ι → ℝ) : ℝ :=
  ∑ i, (if i.isNone then p-1 else 1) * H i i

/-- The corrected Bochner formula needs the full weighted trace,
including the p−1 multiple of the directional second derivative. -/
theorem traceZ {p w h : ℝ} (hp : 1 < p) (hw : 0 < w) (H : Option ι → Option ι → ℝ)
    (htr : w^(p/2-1)*weightedTrace p H = (p-1)*w^(p/2)+h) :
    ((p-1)*w^(p/2)+h)^2 / (Fintype.card (Option ι):ℝ) ≤ w^(p-2)*weightedEnergy p H := by
  classical
  let a := fun i : Option ι => if i.isNone then p-1 else 1
  have ha (i : Option ι) : 0 ≤ a i := by
    unfold a
    split
    · exact (sub_pos.mpr hp).le
    exact zero_le_one
  let M := fun i j => if i = j then a i * H i j else 0
  have ht : Bochner.tr M = weightedTrace p H := by simp [Bochner.tr,M,weightedTrace,a]
  have he : Bochner.energy M ≤ weightedEnergy p H := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    change (M i j)^2 ≤ a i * a j * H i j ^ 2
    by_cases hx : i = j
    · subst j
      rw [show M i i = a i * H i i by simp [M],mul_pow,pow_two (a i)]
    rw [show M i j = 0 by simp [M,hx],zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (ha i) (ha j)) (sq_nonneg _)
  have h0 := (Bochner.trace_bound M).trans he
  rw [ht] at h0
  rw [← htr,mul_pow,mul_div_assoc,← Real.rpow_mul_natCast hw.le,
    show (p/2-1)*((2:ℕ):ℝ) = p-2 by norm_num; ring]
  exact mul_le_mul_of_nonneg_left h0 (Real.rpow_nonneg hw.le _)

private theorem powers {p w : ℝ} (hp : 1 < p) (hw : 0 < w) (hu : w^(p/2) ≤ 2) :
    w^(p-1) ≤ 4 ∧ w^(p/2-1)*w^((1:ℝ)/2) ≤ 2 := by
  rw [← Real.rpow_add hw]
  rcases le_total w 1 with h|h
  · exact ⟨(Real.rpow_le_one hw.le h (by linarith)).trans (by norm_num),
      (Real.rpow_le_one hw.le h (by linarith)).trans (by norm_num)⟩
  refine ⟨(Real.rpow_le_rpow_of_exponent_le h (show p-1 ≤ p by linarith)).trans ?_,
    (Real.rpow_le_rpow_of_exponent_le h (by linarith : p/2-1+1/2 ≤ p/2)).trans hu⟩
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hw.le _) hu 2
  rw [← Real.rpow_mul_natCast hw.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h2
  exact h2.trans_eq (by norm_num)

private theorem log_lower {p w h n K g R d e δ : ℝ} (hp : 1 < p) (hn : 0 < n)
    (hw : 0 < w) (hy : w^(p/2) ∈ Icc (1/4:ℝ) 2)
    (hg : 0 ≤ g) (hD : |d| ≤ w^((1:ℝ)/2)*g)
    (hR : -n*K^2 ≤ R) (hK : K^2 ≤ δ) (hh : |h| ≤ δ)
    (ht : ((p-1)*w^(p/2)+h)^2 / n ≤ w^(p-2)*e)
    (hδ : δ ≤ 1) (hs : δ ≤ (p-1)/8)
    (hs' : (4*n+3)*δ ≤ ((p-1)/8)^2/n/2) :
    ((p-1)/8)^2/n/2-2*p*(p-1)*g ≤
      w^(p-2)*(e+w*R) + p*(p-1)*w^(p/2-1)*d + h*w^(p/2)-h^2 := by
  have hp' := sub_pos.mpr hp
  have hn' := zero_lt_one.trans hp
  have hd := (abs_nonneg h).trans hh
  obtain ⟨hW,hW'⟩ := powers hp hw hy.2
  have h0 : (p-1)/8 ≤ (p-1)*w^(p/2)+h := by
    linarith only [hs,(abs_le.mp hh).1,mul_le_mul_of_nonneg_left hy.1 hp'.le]
  have h1 := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h0 2) hn.le).trans ht
  have h2 : -(4*n*δ) ≤ w^(p-1)*R := by
    have hb : -n*δ ≤ R := (mul_le_mul_of_nonpos_left hK (neg_nonpos.mpr hn.le)).trans hR
    linarith only [mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hw.le (p-1)),
      mul_le_mul_of_nonneg_right hW (mul_nonneg hn.le hd)]
  have h3 : -(2*g) ≤ w^(p/2-1)*d := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hD).1
      (Real.rpow_nonneg hw.le (p/2-1)),mul_le_mul_of_nonneg_right hW' hg]
  have h4 : -(2*δ) ≤ h*w^(p/2) := by
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hh).1 (Real.rpow_nonneg hw.le (p/2)),
      mul_le_mul_of_nonneg_left hy.2 hd]
  have h5 : h^2 ≤ δ := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg h) hh 2).trans (by
      rw [pow_two]; exact mul_le_of_le_one_right hd hδ)
  rw [mul_add,← mul_assoc _ w,← Real.rpow_add_one hw.ne',
    show p-2+1=p-1 by ring]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (mul_nonneg hn'.le hp'.le),h4,h5,hs']

/-- In the normalized logarithmic blowup the pointwise formula from
Lemma 2.3, its trace, and the original Ricci and ellipticity bounds
exclude a normalized center. The radius can be fixed at 1/10. -/
theorem log_exclusion (ι : Type*) [Fintype ι] {p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hχ : 1 < χ) (hC : 0 < C) (hr : 0 < r) (hp : 1 < p) :
    let n := (Fintype.card (Option ι) : ℝ)
    ∃ δ > 0, ∀ {X E V : Type*} [MeasurableSpace X] [MetricSpace X]
      [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      {A : Space μ E V} {S : Set V} {x : X}, Ball A S x χ C a b r →
      ∀ {Z L : X → ℝ} {D : X → E}, Patch A S Z L D (1/(3*p)) →
      ∀ (w h g R d : X → ℝ) (H : X → Option ι → Option ι → ℝ) (K : ℝ),
      K^2 ≤ δ → (∀ y, w y ^ (p/2) ≤ 1+δ) →
      (∀ y, |Z y - w y ^ (p/2)/p| ≤ δ) →
      (∀ᵐ y ∂μ, 1/(2*p) < Z y →
        0 < w y ∧ |h y| ≤ δ ∧ 0 ≤ g y ∧ |d y| ≤ (w y)^((1:ℝ)/2)*g y ∧
        -n*K^2 ≤ R y ∧ a*(r^2*(g y)^2) ≤ ‖D y‖^2 ∧
        (w y)^(p/2-1)*weightedTrace p (H y) = (p-1)*(w y)^(p/2) + h y ∧
        L y = r^2*((w y)^(p-2)*(weightedEnergy p (H y) + w y*R y) +
          p*(p-1)*(w y)^(p/2-1)*d y + h y*(w y)^(p/2) - (h y)^2)) →
      Z x < 1/p := by
  intro n
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hp' := zero_lt_one.trans hp
  have hp1 := sub_pos.mpr hp
  let c := ((p-1)/8)^2/n/2
  have hc : 0 < c := by unfold c; positivity
  have ht : 1/(2*p) < 1/p := one_div_lt_one_div_of_lt hp' (by linarith)
  obtain ⟨ε,hε,hu⟩ := uniform ha hb hχ hC hr hc (2*p*(p-1)) ht
  let δ := min (min 1 ((p-1)/8)) (min (c/(4*n+3)) (min (1/(4*p)) (ε/2)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hbds : δ ≤ 1 ∧ δ ≤ (p-1)/8 ∧ δ ≤ c/(4*n+3) ∧ δ ≤ 1/(4*p) ∧ δ ≤ ε/2 := by
    have hall : δ ≤ min (min 1 ((p-1)/8)) (min (c/(4*n+3)) (min (1/(4*p)) (ε/2))) := le_rfl
    simp only [le_min_iff] at hall
    exact ⟨hall.1.1,hall.1.2,hall.2.1,hall.2.2⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := hbds
  have h6 := (le_div_iff₀' (by positivity : 0 < 4*n+3)).mp h3
  refine ⟨δ,hδ,?_⟩
  intro X E V _ _ _ μ _ _ _ _ _ _ A S x Q Z L D P w h g R d H K hK hw hZ hraw
  have hsup (y : X) : Z y ≤ 1/p + ε := by
    have hd := (div_le_div_of_nonneg_right (hw y) hp'.le)
    rw [add_div] at hd
    have hg := div_le_self hδ.le hp.le
    linarith only [hd,hg,h5,(abs_le.mp (hZ y)).2]
  have hs : 1/(3*p) < 1/(2*p) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine lt_trans (hu Q P hs g ?_ hsup) (sub_lt_self _ hε)
  filter_upwards [hraw] with y hy hactive
  obtain ⟨hw',hh,hg,hd,hR,hT,htr,hL⟩ := hy hactive
  have hy' : w y ^ (p/2) ∈ Icc (1/4:ℝ) 2 := by
    refine ⟨?_,(hw y).trans (by linarith)⟩
    have hhalf : 1/(2*p) = 1/(4*p)+ (1/4)/p := by ring
    apply (div_le_div_iff_of_pos_right hp').mp
    linarith only [hhalf,hactive,h4,(abs_le.mp (hZ y)).2]
  refine ⟨?_,hT⟩
  rw [hL]
  exact mul_le_mul_of_nonneg_left (log_lower hp hn hw' hy' hg hd hR hK hh
    (traceZ hp hw' (H y) htr) h1 h2 h6) (sq_nonneg _)

end PLaplace.Dirichlet.Drop.Superlevel
end
