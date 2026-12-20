module

public import PLaplaceComparison.NormalOperator
public import PLaplaceComparison.NormalInverse
public import PLaplaceComparison.NormalCurves

@[expose] public section


/-!
# From a C³ scalar and a C² metric to normal coordinate data

The metric G and its inverse g are given on a coordinate domain at x.
The axes e are chosen normal at x and adapted to dV. Only local
regularity and the identities of this frame are used.
-/
namespace PLaplace.Normal
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure LocalData (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  e : Option ι → E
  V : E → ℝ
  G : Option ι → Option ι → E → ℝ
  g : Option ι → Option ι → E → ℝ
  c : ℝ
  hc : 0 < c
  hv : ContDiffAt ℝ 3 V x
  hG : ∀ i j, ContDiffAt ℝ 2 (G i j) x
  hg : ∀ i j, ContDiffAt ℝ 2 (g i j) x
  symm : ∀ i j, g i j = g j i
  inv : ∀ᶠ y in 𝓝 x, ∀ i j, (∑ k, G i k y * g k j y) = if i = j then 1 else 0
  hG0 : ∀ i j, G i j x = if i = j then 1 else 0
  dG : ∀ i j k, part (e i) (G j k) x = 0
  dv : ∀ i, part (e i) V x = if i = none then c else 0

namespace LocalData
variable (d : LocalData ι E)

theorem hg0 (i j : Option ι) : d.g i j d.x = if i = j then 1 else 0 :=
  inverse_value d.inv d.hG0 i j

theorem dg (i j k : Option ι) : part (d.e i) (d.g j k) d.x = 0 :=
  inverse_part_zero d.hG d.hg d.inv d.hG0 (d.e i) (d.dG i) j k

def W (y : E) :=
  ∑ i, ∑ j, d.g i j y * part (d.e i) d.V y * part (d.e j) d.V y

theorem W_value : d.W d.x = d.c^2 := by
  simp [W,d.hg0,d.dv,ite_mul,mul_ite,sq]

theorem dv_reg (i : Option ι) : ContDiffAt ℝ 2 (part (d.e i) d.V) d.x := by
  exact part_regularAt (n := 2) d.hv (d.e i)

theorem power_reg (l : ℝ) : ContDiffAt ℝ 2 (fun y => d.W y ^ l) d.x := by
  have h : ContDiffAt ℝ 2 d.W d.x := by
    unfold W
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((d.hg i j).mul (d.dv_reg i)).mul (d.dv_reg j)
  exact h.rpow_const_of_ne (by rw [d.W_value]; exact pow_ne_zero 2 d.hc.ne')

def chart : Chart ι where
  c := d.c
  H i j := part (d.e i) (part (d.e j) d.V) d.x
  T i j k := part (d.e i) (part (d.e j) (part (d.e k) d.V)) d.x
  B a b i j := part (d.e a) (part (d.e b) (d.g i j)) d.x
  g i j k t := d.g j k (d.x + t • d.e i)
  v i j t := part (d.e j) d.V (d.x + t • d.e i)
  u i j t := part (d.e i) (part (d.e j) d.V) (d.x + t • d.e none)
  A i j k t := part (d.e i) (d.G j k) (d.x + t • d.e none)
  off l i j t := part (d.e j) (fun y => d.W y ^ l) (d.x + t • d.e i)
  hc := d.hc
  hH i j := part_symmAt (d.hv.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (show (2 : ℕ) ≤ 3 by decide)))) (d.e i) (d.e j)
  ht i := part_thirdAt d.hv (d.e i) (d.e none)
  hB a b i j := part_symmAt (d.hg i j) (d.e a) (d.e b)
  hs a b i j := by rw [d.symm i j]
  reg i := by
    apply Eventually.and
    · exact eventually_all.mpr (fun j => eventually_all.mpr
        (fun k => (curve_twice (d.hg j k) (d.e i)).1))
    exact eventually_all.mpr (fun j => (curve_twice (d.dv_reg j) (d.e i)).1)
  hg i j k := by simp only [zero_smul,add_zero,d.hg0]
  dg i j k := by
    have h := (curve_twice (d.hg j k) (d.e i)).2.1
    rwa [d.dg i j k] at h
  ddg i j k := (curve_twice (d.hg j k) (d.e i)).2.2
  hv i j := by simp only [zero_smul,add_zero,d.dv]
  dv i j := (curve_twice (d.dv_reg j) (d.e i)).2.1
  ddv i j := (curve_twice (d.dv_reg j) (d.e i)).2.2
  hu i j := by simp only [zero_smul,add_zero]
  du i j := part_curveAt (part_regularAt (n := 1) (d.dv_reg j) (d.e i)) (d.e none)
  hA i j k := by simp only [zero_smul,add_zero,d.dG]
  dA i j k := by
    have h := part_curveAt (part_regularAt (n := 1) (d.hG j k) (d.e i)) (d.e none)
    rw [inverse_part d.hG d.hg d.inv d.hG0 d.hg0 (d.e none) (d.e i)
      (d.dG none) (d.dG i) j k] at h
    exact h
  doff l i j :=
    (part_curveAt (part_regularAt (n := 1) (d.power_reg l) (d.e j)) (d.e i)).differentiableAt

end LocalData
end
end PLaplace.Normal
