module

public import PLaplaceApplications

/-!
# Compactification of the data in Lemma 3.7

For each fixed radius the pair (height, gradient norm) has limits along
subsequences. Take the closure only after forming their union over the radii.
This order retains the two different quantifiers in the expanding-ball argument.
-/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology

variable {X : ℕ → Type*} {B : (j : ℕ) → ℕ → Set (X j)}
  {V : (j : ℕ) → X j → ℝ × ℝ} {a p C : ℝ}

structure Bounds (B : (j : ℕ) → ℕ → Set (X j)) (V : (j : ℕ) → X j → ℝ × ℝ)
    (a p C : ℝ) : Prop where
  ha : 0 < a
  hp : 1 < p
  hC : 0 ≤ C
  center : ∀ j r, (B j r).Nonempty
  local_bound : ∀ r, ∀ e > 0, ∀ᶠ j in atTop, ∀ x ∈ B j r,
    (V j x).1 ∈ Ioc 0 (a+e) ∧ (V j x).2 ∈ Icc 0 (C * (V j x).1 ^ (1/p))

def traces (B : (j : ℕ) → ℕ → Set (X j)) (V : (j : ℕ) → X j → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ (r : ℕ) (φ : ℕ → ℕ) (_ : StrictMono φ) (x : ∀ i, X (φ i)),
    (∀ i, x i ∈ B (φ i) r) ∧ Tendsto (fun i => V (φ i) (x i)) atTop (𝓝 z)}

namespace Bounds
variable (h : Bounds B V a p C)
include h

theorem compact_extract {r : ℕ} {P : (j : ℕ) → X j → Prop}
    (hf : ∃ᶠ j in atTop, ∃ x ∈ B j r, P j x) :
    ∃ z ∈ traces B V, ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (x : ∀ i, X (φ i)),
      (∀ i, x i ∈ B (φ i) r ∧ P (φ i) (x i)) ∧
      Tendsto (fun i => V (φ i) (x i)) atTop (𝓝 z) := by
  obtain ⟨φ,hφ,hall⟩ := extraction_of_frequently_atTop
    (hf.and_eventually (h.local_bound r 1 one_pos))
  choose x hx hxP using fun i => (hall i).1
  have hi : ∀ i, V (φ i) (x i) ∈
      Icc 0 (a+1) ×ˢ Icc 0 (C*(a+1)^(1/p)) := by
    intro i
    obtain ⟨⟨hp,hs⟩,hg,hu⟩ := (hall i).2 _ (hx i)
    exact ⟨⟨hp.le,hs⟩,hg,hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp.le hs (div_nonneg zero_le_one (zero_le_one.trans h.hp.le))) h.hC)⟩
  obtain ⟨z,_,ψ,hψ,hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hi
  let y : ∀ i, X ((φ ∘ ψ) i) := fun i => x (ψ i)
  exact ⟨z,⟨r,φ ∘ ψ,hφ.comp hψ,y,fun i => hx (ψ i),hlim⟩,
    φ ∘ ψ,hφ.comp hψ,y,fun i => ⟨hx (ψ i),hxP (ψ i)⟩,hlim⟩

theorem trace_nonempty : (traces B V).Nonempty := by
  obtain ⟨z,hz,_⟩ := h.compact_extract (r := 0) (P := fun _ _ => True)
    (Eventually.of_forall fun j => (h.center j 0).imp fun _ hx => ⟨hx,trivial⟩).frequently
  exact ⟨z,hz⟩

theorem enclosure :
    closure (traces B V) ⊆ Icc 0 a ×ˢ Icc 0 (C*a^(1/p)) := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  rintro z ⟨r,φ,hφ,x,hx,ht⟩
  have hlim (e : ℝ) (he : 0 < e) :
      z ∈ Icc 0 (a+e) ×ˢ Icc 0 (C*(a+e)^(1/p)) := by
    apply (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto ht
    filter_upwards [hφ.tendsto_atTop.eventually (h.local_bound r e he)] with i hi
    obtain ⟨⟨hp,hs⟩,hg,hu⟩ := hi _ (hx i)
    exact ⟨⟨hp.le,hs⟩,hg,hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp.le hs (div_nonneg zero_le_one (zero_le_one.trans h.hp.le))) h.hC)⟩
  have he : Tendsto (fun e : ℝ => a + e) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  refine ⟨⟨(hlim 1 one_pos).1.1,ge_of_tendsto he ?_⟩,(hlim 1 one_pos).2.1,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with e he'
    exact (hlim e he').1.2
  apply ge_of_tendsto ((tendsto_const_nhds (x := C)).mul (he.rpow_const (p := 1/p) (Or.inl h.ha.ne')))
  filter_upwards [self_mem_nhdsWithin] with e he'
  exact (hlim e he').2.2

theorem compact : IsCompact (closure (traces B V)) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure h.enclosure

end Bounds
end PLaplace.Continuation
end
