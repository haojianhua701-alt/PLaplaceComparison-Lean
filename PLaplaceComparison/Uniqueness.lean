module

public import PLaplaceComparison.Dependence

@[expose] public section


/-!
# Uniqueness of radial solutions up to their first zero

The maximum of exp(-BLt)|U(t)-V(t)| on the common positive interval
occurs at zero. The weight works for all p > 1 and for any continuous
area factor that is positive away from the pole.
-/

namespace PLaplace.InitialBranch
open Set

variable {m : ℕ} {p R : ℝ} {S f U V Y Z : ℝ → ℝ}

theorem height_control (h : InitialBranch m p S f U Y) (k : InitialBranch m p S f V Z)
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ r > 0, 0 < S r)
    (hu : ∀ t ∈ Icc 0 R, 0 < U t) (hv : ∀ t ∈ Icc 0 R, 0 < V t)
    {L B : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B)
    (hY : ∀ t ∈ Icc 0 R, Y t ≤ B) (hZ : ∀ t ∈ Icc 0 R, Z t ≤ B)
    (hf : ∀ t ∈ Icc 0 R, f (U t) ≤ Real.exp (L*|U t - V t| * (p-1))*f (V t))
    (hg : ∀ t ∈ Icc 0 R, f (V t) ≤ Real.exp (L*|V t - U t| * (p-1))*f (U t))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |U r - V r| ≤ |U 0 - V 0| * Real.exp (B*L*r) := by
  have hcont : ContinuousOn (fun t => |U t - V t| / Real.exp (B*L*t)) (Icc 0 R) :=
    ((h.cu.sub k.cu).abs.div (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (fun x _ => (Real.exp_pos _).ne')).mono Icc_subset_Ici_self
  obtain ⟨s,hsm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r,hr⟩ hcont
  let A := |U s - V s| / Real.exp (B*L*s)
  have ha : 0 ≤ A := div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hA (t : ℝ) (ht : t ∈ Icc 0 R) : |U t - V t| ≤ A*Real.exp (B*L*t) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hmax ht)
  have h1 := h.barrier k hc hs hu hv hl hb ha hY hf hA hsm
  have h2 := k.barrier h hc hs hv hu hl hb ha hZ hg
    (fun t ht => by rw [abs_sub_comm]; exact hA t ht) hsm
  have he : A * Real.exp (B*L*s) = |U s - V s| := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  rw [he] at h1 h2
  have hle : A ≤ |U 0 - V 0| := by
    rcases le_total (V s) (U s) with hle' | hle'
    · rw [abs_of_nonneg (sub_nonneg.mpr hle')] at h2
      linarith only [h2,le_abs_self (U 0-V 0)]
    rw [abs_of_nonpos (sub_nonpos.mpr hle')] at h1
    linarith only [h1,neg_le_abs (U 0-V 0)]
  exact (hA r hr).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)

theorem exponential_ratio {a b C : ℝ} (hp : 1 < p) (ha : 0 < f a) (hC : 0 ≤ C)
    (hm : MonotoneOn f (Ioi 0)) (ha' : 0 < a)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C*|x-y|)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x ≤ Real.exp (C / (f a * (p-1)) * |x-y| * (p-1))*f y := by
  have hq := sub_pos.mpr hp
  have hfy := hm (show a ∈ Ioi 0 from ha') (ha'.trans_le hy.1) hy.1
  have ht := (le_abs_self (f x - f y)).trans (hf x hx y hy)
  let d := C / (f a * (p-1)) * |x-y| * (p-1)
  have hpos : 0 ≤ d := by unfold d; positivity
  have he : C*|x-y| = d*f a := by unfold d; field_simp
  change f x ≤ Real.exp d * f y
  rw [he] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hfy hpos,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp d) (ha.trans_le hfy).le]

theorem uniqueness (h : InitialBranch m p S f U Y) (k : InitialBranch m p S f V Z)
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ r > 0, 0 < S r)
    (hL : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C ≥ 0,
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C*|x-y|)
    (h0 : U 0 = V 0) (hu : ∀ t ∈ Icc 0 R, 0 < U t)
    (hv : ∀ t ∈ Icc 0 R, 0 < V t) :
    EqOn U V (Icc 0 R) ∧ EqOn Y Z (Icc 0 R) := by
  have H : EqOn U V (Icc 0 R) := by
    intro r hr
    let T := U '' Icc 0 R ∪ V '' Icc 0 R
    have ht : IsCompact T :=
      (isCompact_Icc.image_of_continuousOn (h.cu.mono Icc_subset_Ici_self)).union
        (isCompact_Icc.image_of_continuousOn (k.cu.mono Icc_subset_Ici_self))
    have hi : T.Nonempty := ⟨U r, Or.inl ⟨r,hr,rfl⟩⟩
    obtain ⟨a,ha,hmin⟩ := ht.exists_isMinOn hi continuousOn_id
    obtain ⟨b,hb,hmax⟩ := ht.exists_isMaxOn hi continuousOn_id
    have hpa : 0 < a := by
      rcases ha with ⟨t,ht',rfl⟩ | ⟨t,ht',rfl⟩
      · exact hu _ ht'
      exact hv _ ht'
    have hU (x : ℝ) (hx : x ∈ Icc 0 R) : U x ∈ Icc a b :=
      ⟨hmin (Or.inl ⟨x,hx,rfl⟩),hmax (Or.inl ⟨x,hx,rfl⟩)⟩
    have hV (x : ℝ) (hx : x ∈ Icc 0 R) : V x ∈ Icc a b :=
      ⟨hmin (Or.inr ⟨x,hx,rfl⟩),hmax (Or.inr ⟨x,hx,rfl⟩)⟩
    obtain ⟨C,hC,hf⟩ := hL a b hpa (hmin hb)
    have hfp := h.fpos _ hpa
    have het {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :=
      exponential_ratio h.hp hfp hC h.fmono hpa hf hx hy
    have hl : 0 ≤ C / (f a * (p-1)) :=
      div_nonneg hC (mul_nonneg hfp.le (sub_nonneg.mpr h.hp.le))
    obtain ⟨x,hx,hx'⟩ := isCompact_Icc.exists_isMaxOn ⟨r,hr⟩
      (h.cy.mono Icc_subset_Ici_self)
    obtain ⟨y,hy,hy'⟩ := isCompact_Icc.exists_isMaxOn ⟨r,hr⟩
      (k.cy.mono Icc_subset_Ici_self)
    have hB : 0 ≤ max (Y x) (Z y) := (h.nonneg _ hx.1).trans (le_max_left _ _)
    have hh := h.height_control k hc hs hu hv hl hB
      (fun t ht' => (hx' ht').trans (le_max_left _ _))
      (fun t ht' => (hy' ht').trans (le_max_right _ _))
      (fun t ht' => het (hU t ht') (hV t ht')) (fun t ht' => het (hV t ht') (hU t ht')) hr
    rw [h0, sub_self, abs_zero, zero_mul] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  refine ⟨H,?_⟩
  intro r hr
  have hi (x : ℝ) (hx : x ∈ Icc 0 r) : x ∈ Icc 0 R := ⟨hx.1,hx.2.trans hr.2⟩
  have h1 := h.speed_difference k hc hs (fun t ht => hu t (hi t ht))
    (fun t ht => hv t (hi t ht)) (d := 0) (fun t ht => by simp [H (hi t ht)]) hr.1
  have h2 := k.speed_difference h hc hs (fun t ht => hv t (hi t ht))
    (fun t ht => hu t (hi t ht)) (d := 0) (fun t ht => by simp [H (hi t ht)]) hr.1
  linarith only [h1,h2]

end PLaplace.InitialBranch
