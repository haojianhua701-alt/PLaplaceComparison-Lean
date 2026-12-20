module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# The normal component of Ricci curvature in adapted coordinates

The distinguished direction is `none`.  In normal coordinates the metric
and its inverse both equal the identity at the base point. Their first
derivatives vanish. The matrix identity below gives the opposite signs
of the second derivatives. The array B stores those of the inverse metric.
-/

namespace PLaplace.Normal
open Filter Topology
noncomputable section

variable {ι : Type*}

/-- Differentiating the Christoffel symbol Γᵏᵢⱼ in the direction a at the origin. -/
def gammaD (B : Option ι → Option ι → Option ι → Option ι → ℝ)
    (a i j k : Option ι) : ℝ :=
  (-B a i j k - B a j i k + B a k i j) / 2

variable [Fintype ι]

def ric00 (B : Option ι → Option ι → Option ι → Option ι → ℝ) : ℝ :=
  ∑ i, (gammaD B i none none i - gammaD B none i none i)

def driftD (B : Option ι → Option ι → Option ι → Option ι → ℝ) : ℝ :=
  ∑ i, (B none i i none - B none none i i / 2)

theorem driftD_eq (B : Option ι → Option ι → Option ι → Option ι → ℝ) :
    driftD B = -(∑ i, gammaD B none i i none) := by
  unfold driftD
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold gammaD
  ring

theorem ricci_trace (B : Option ι → Option ι → Option ι → Option ι → ℝ)
    (hB : ∀ a b i j, B a b i j = B b a i j)
    (hs : ∀ a b i j, B a b i j = B a b j i) :
    (∑ i, B i i none none)/2 = ric00 B + driftD B := by
  unfold ric00 driftD
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold gammaD
  rw [hB i none none i, hs none i none i]
  ring

/-- Two coordinate parameters s and t record the a and b directions.
Starting with the inverse identity near the origin, differentiate first
in t and then in s. G is the metric and H its inverse. Only the first
derivatives of G are required to vanish. -/
theorem inverse_second [DecidableEq ι]
    (G H : ℝ → ℝ → ι → ι → ℝ) (Gt Ht : ℝ → ι → ι → ℝ) (A B : ι → ι → ℝ)
    (hinv : ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j,
      (∑ k, G s t i k * H s t k j) = if i = j then 1 else 0)
    (hG : ∀ i j, G 0 0 i j = if i = j then 1 else 0)
    (hH : ∀ i j, H 0 0 i j = if i = j then 1 else 0)
    (hGs : ∀ i j, HasDerivAt (fun s => G s 0 i j) 0 0)
    (hHs : ∀ i j, DifferentiableAt ℝ (fun s => H s 0 i j) 0)
    (hGt : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j, HasDerivAt (fun t => G s t i j) (Gt s i j) 0)
    (hHt : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j, HasDerivAt (fun t => H s t i j) (Ht s i j) 0)
    (hGt0 : ∀ i j, Gt 0 i j = 0)
    (hA : ∀ i j, HasDerivAt (fun s => Gt s i j) (A i j) 0)
    (hB : ∀ i j, HasDerivAt (fun s => Ht s i j) (B i j) 0)
    (i j : ι) : A i j = -B i j := by
  let F (s : ℝ) := ∑ k, (Gt s i k * H s 0 k j + G s 0 i k * Ht s k j)
  have ht : F =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hinv,hGt,hHt] with s hs hgs hhs
    have hd : HasDerivAt (fun t => ∑ k, G s t i k * H s t k j) (F s) 0 :=
      HasDerivAt.fun_sum (u := Finset.univ) (A := fun k t => G s t i k * H s t k j)
        (fun k _ => (hgs i k).mul (hhs k j))
    have he : (fun _ : ℝ => if i = j then (1:ℝ) else 0) =ᶠ[𝓝 0]
        (fun t => ∑ k, G s t i k * H s t k j) := hs.mono (fun t h => (h i j).symm)
    exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
  have hd (k : ι) :
      HasDerivAt (fun s => Gt s i k * H s 0 k j + G s 0 i k * Ht s k j)
        (A i k * H 0 0 k j + G 0 0 i k * B k j) 0 := by
    simpa only [hGt0,zero_mul,zero_add,add_zero] using!
      (((hA i k).mul (hHs k j).hasDerivAt).add ((hGs i k).mul (hB k j)))
  have hs : HasDerivAt F (∑ k, (A i k * H 0 0 k j + G 0 0 i k * B k j)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hd k)
  have he := (hs.congr_of_eventuallyEq ht.symm).unique (hasDerivAt_const _ _)
  apply eq_neg_of_add_eq_zero_left
  simpa [hG,hH,Finset.sum_add_distrib] using he

end
end PLaplace.Normal
