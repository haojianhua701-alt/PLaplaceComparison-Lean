module

public import PLaplaceComparison.Radial

@[expose] public section


/-!
# A delayed integral equation on the half-line

A causal operator T with fixed initial value has iterates that stabilize on
successively longer compact intervals after evaluation is delayed by δ.
This construction does not require a contraction estimate for T.
-/

namespace PLaplace.Existence
open Set Filter Topology

theorem delayed_fixed_point (T : (ℝ → ℝ) → ℝ → ℝ) (b : ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ U, ContinuousOn U (Ici 0) → ContinuousOn (T U) (Ici 0))
    (h0 : ∀ U, ContinuousOn U (Ici 0) → T U 0 = b)
    (hloc : ∀ U V, ContinuousOn U (Ici 0) → ContinuousOn V (Ici 0) →
      ∀ r ≥ 0, EqOn U V (Icc 0 r) → EqOn (T U) (T V) (Icc 0 r)) :
    ∃ U, ContinuousOn U (Ici 0) ∧ U 0 = b ∧ ∀ t ≥ 0, U t = T U (max (t-δ) 0) := by
  let D (U : ℝ → ℝ) (t : ℝ) := T U (max (t-δ) 0)
  let v (n : ℕ) := D^[n] (fun _ => b)
  have vs (n : ℕ) : v (n+1) = D (v n) := Function.iterate_succ_apply' _ _ _
  have vc (n : ℕ) : ContinuousOn (v n) (Ici 0) := by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      rw [vs]
      have hd : Continuous (fun t : ℝ => max (t-δ) 0) :=
        (continuous_id.sub continuous_const).max continuous_const
      exact ((hc _ ih).comp_continuous hd (fun x => le_max_right (x-δ) 0)).continuousOn
  have v0 (n : ℕ) : v n 0 = b := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [vs]
      change T (v n) (max (0-δ) 0) = b
      rw [max_eq_right (sub_nonpos.mpr hδ.le)]
      exact h0 _ (vc n)
  have agree : ∀ n m : ℕ, n ≤ m → EqOn (v n) (v m) (Icc 0 ((n : ℝ)*δ)) := by
    intro n
    induction n with
    | zero =>
      intro m _ t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      rw [ht0,v0,v0]
    | succ n ih =>
      intro m hm
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero n hm)
      | succ m =>
        have hn : 0 ≤ (n:ℝ)*δ := by positivity
        have he := hloc _ _ (vc n) (vc m) _ hn (ih m (Nat.le_of_succ_le_succ hm))
        intro t ht
        rw [vs,vs]
        have ht' := ht.2
        rw [Nat.cast_succ,add_mul,one_mul] at ht'
        exact he (show max (t-δ) 0 ∈ Icc 0 ((n:ℝ)*δ) from
          ⟨le_max_right _ _,max_le (sub_le_iff_le_add.mpr ht') hn⟩)
  have hn (t : ℝ) : ∃ n : ℕ, t < (n:ℝ)*δ := by
    obtain ⟨n,h⟩ := exists_nat_gt (t/δ)
    exact ⟨n,(div_lt_iff₀ hδ).mp h⟩
  choose N hN using hn
  let U (t : ℝ) := v (N t) t
  have hu (n : ℕ) : EqOn U (v n) (Icc 0 ((n:ℝ)*δ)) := by
    intro t ht
    rcases le_total (N t) n with h | h
    · exact agree _ _ h (show t ∈ Icc 0 ((N t:ℝ)*δ) from ⟨ht.1,(hN _).le⟩)
    · exact (agree _ _ h ht).symm
  have cu : ContinuousOn U (Ici 0) := by
    intro t ht
    apply (vc (N t) t ht).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hN t))]
      with s hs hs'
    exact hu _ (show s ∈ Icc 0 ((N t:ℝ)*δ) from ⟨hs,le_of_lt hs'⟩)
  refine ⟨U,cu,v0 _,?_⟩
  intro t ht
  let n := N t
  have hn' : t < (n:ℝ)*δ := hN t
  have hn0 := ht.trans hn'.le
  have he := hloc _ _ cu (vc n) _ hn0 (hu n)
  have hm : max (t-δ) 0 ∈ Icc 0 ((n:ℝ)*δ) :=
    ⟨le_max_right _ _, max_le ((sub_le_self _ hδ.le).trans hn'.le) hn0⟩
  have ht' : t ∈ Icc 0 (((n+1:ℕ):ℝ)*δ) := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨ht,hn'.le.trans (le_add_of_nonneg_right hδ.le)⟩
  rw [hu _ ht',vs,he hm]

theorem delay_lip {T : (ℝ → ℝ) → ℝ → ℝ} {U : ℝ → ℝ} {δ R L : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hU : ∀ t ≥ 0, U t = T U (max (t-δ) 0))
    (hLip : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |T U x - T U y| ≤ L * |x-y|) :
    (∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |U x - U y| ≤ L * |x-y|) ∧
      ∀ x ∈ Icc 0 R, |U x - T U x| ≤ L * δ := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 R) : max (t-δ) 0 ∈ Icc 0 R :=
    ⟨le_max_right _ _,max_le ((sub_le_self _ hδ.le).trans ht.2) (ht.1.trans ht.2)⟩
  constructor
  · intro x hx y hy
    rw [hU x hx.1,hU y hy.1]
    apply (hLip _ (hm x hx) _ (hm y hy)).trans
    apply mul_le_mul_of_nonneg_left _ hL
    simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x-δ) (y-δ) 0
  intro x hx
  rw [hU x hx.1]
  apply (hLip _ (hm x hx) _ hx).trans
  apply mul_le_mul_of_nonneg_left _ hL
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (max_le (sub_le_self _ hδ.le) hx.1))]
  exact sub_le_comm.mp (le_max_left (x-δ) 0)

end PLaplace.Existence
