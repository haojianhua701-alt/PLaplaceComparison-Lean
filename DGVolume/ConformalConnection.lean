module

public import CoordinateRicci

@[expose] public section

/-! # The connection of a conformally rescaled coordinate metric

Both metrics use the same normal chart for the original metric. In this
chart only the original connection vanishes at the center. The transformed
connection has a nonzero quadratic contribution to Ricci curvature.
-/

noncomputable section
namespace PLaplace.Normal.LocalData

open Filter Topology
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : LocalData ι E) {u : E → ℝ}

def rescaled (u : E → ℝ) (i j : Option ι) (y : E) : ℝ :=
  Real.exp (2 * u y) * d.G i j y

def rescaledInv (u : E → ℝ) (i j : Option ι) (y : E) : ℝ :=
  Real.exp (-(2 * u y)) * d.g i j y

theorem rescaled_inverse (u : E → ℝ) :
    ∀ᶠ y in 𝓝 d.x, ∀ i j, (∑ k, d.rescaled u i k y * d.rescaledInv u k j y)
      = if i = j then 1 else 0 := by
  filter_upwards [d.inv] with y hy i j
  rw [← hy i j]
  apply Finset.sum_congr rfl
  intro k _
  rw [rescaled,rescaledInv,mul_mul_mul_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

def rescaledChristoffel (u : E → ℝ) (i j k : Option ι) (y : E) : ℝ :=
  ∑ l, d.rescaledInv u k l y * (part (d.e i) (d.rescaled u j l) y +
    part (d.e j) (d.rescaled u i l) y - part (d.e l) (d.rescaled u i j) y) / 2

def offset (u : E → ℝ) (i j k : Option ι) (y : E) : ℝ :=
  ∑ l, d.g k l y * (part (d.e i) u y * d.G j l y + part (d.e j) u y * d.G i l y -
    part (d.e l) u y * d.G i j y)

theorem rescaled_differential {y : E} (hu : ContDiffAt ℝ 2 u y)
    (hG : ∀ i j, ContDiffAt ℝ 2 (d.G i j) y) (a i j : Option ι) :
    part (d.e a) (d.rescaled u i j) y =
      Real.exp (2*u y) * (2*part (d.e a) u y * d.G i j y + part (d.e a) (d.G i j) y) := by
  have h := (part_curveAt ((hu.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))) (d.e a))
  have hd := ((h.const_mul 2).exp).mul
    (part_curveAt ((hG i j).of_le (by norm_num)) (d.e a))
  have hc : ContDiffAt ℝ 1 (d.rescaled u i j) y :=
    (((contDiffAt_const.mul hu).exp).mul (hG i j)).of_le (by norm_num)
  have he := (part_curveAt hc (d.e a)).unique hd
  simp only [zero_smul,add_zero] at he
  rw [he]
  ring

theorem connection_near (hu : ContDiffAt ℝ 2 u d.x) (i j k : Option ι) :
    d.rescaledChristoffel u i j k =ᶠ[𝓝 d.x] d.christoffel i j k + d.offset u i j k := by
  have hG : ∀ᶠ y in 𝓝 d.x, ∀ a b, ContDiffAt ℝ 2 (d.G a b) y :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (d.hG a b).eventually (by simp)
  filter_upwards [hu.eventually (by simp),hG] with y hy hG'
  rw [Pi.add_apply,rescaledChristoffel,christoffel,offset,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [rescaledInv,d.rescaled_differential hy hG',d.rescaled_differential hy hG',
    d.rescaled_differential hy hG',Real.exp_neg]
  field_simp
  ring

/-- The connection difference at the center, a linear function of the gradient. -/
def shift (s : Option ι → ℝ) (i j k : Option ι) : ℝ :=
  (if j = k then s i else 0) + (if i = k then s j else 0) -
    (if i = j then s k else 0)

theorem connection_value (hu : ContDiffAt ℝ 2 u d.x) (i j k : Option ι) :
    d.rescaledChristoffel u i j k d.x =
      shift (fun a => part (d.e a) u d.x) i j k := by
  rw [(d.connection_near hu i j k).self_of_nhds, Pi.add_apply, d.christoffel_zero,zero_add]
  simp [offset,d.hg0,d.hG0,shift,mul_ite,ite_mul]

theorem offset_deriv (hu : ContDiffAt ℝ 2 u d.x) (a i j k : Option ι) :
    HasDerivAt (fun t : ℝ => d.offset u i j k (d.x + t • d.e a))
      (shift (fun b => part (d.e a) (part (d.e b) u) d.x) i j k) 0 := by
  let s := fun b => part (d.e a) (part (d.e b) u) d.x
  have hd (v b c : Option ι) :
      HasDerivAt (fun t : ℝ => part (d.e v) u (d.x + t • d.e a) *
        d.G b c (d.x + t • d.e a)) (s v * d.G b c d.x) 0 := by
    have he := (part_curveAt (part_regularAt (n := 1) hu (d.e v)) (d.e a)).mul
      (part_curveAt ((d.hG b c).of_le (by norm_num)) (d.e a))
    simp only [d.dG,zero_smul,add_zero,mul_zero] at he
    exact he
  have hs : HasDerivAt (fun t : ℝ => d.offset u i j k (d.x + t • d.e a))
      (∑ l, d.g k l d.x * (s i * d.G j l d.x + s j * d.G i l d.x - s l * d.G i j d.x)) 0 := by
    unfold offset
    apply HasDerivAt.fun_sum
    intro l _
    have he := (part_curveAt ((d.hg k l).of_le (by norm_num)) (d.e a)).mul
      (((hd i j l).add (hd j i l)).sub (hd l i j))
    simp only [d.dg,zero_smul,add_zero,zero_mul,zero_add] at he
    exact he
  simpa [s,d.hg0,d.hG0,shift,mul_ite,ite_mul] using hs

theorem part_connection (hu : ContDiffAt ℝ 2 u d.x) (a i j k : Option ι) :
    part (d.e a) (d.rescaledChristoffel u i j k) d.x =
      part (d.e a) (d.christoffel i j k) d.x +
        shift (fun b => part (d.e a) (part (d.e b) u) d.x) i j k := by
  have hc : ContDiffAt ℝ 1 (d.offset u i j k) d.x := by
    unfold offset
    apply ContDiffAt.sum
    intro l _
    have hg (r s) := (d.hG r s).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
    have hp (r) := part_regularAt (n := 1) hu (d.e r)
    exact ((d.hg k l).of_le (by norm_num)).mul
      ((((hp i).mul (hg j l)).add ((hp j).mul (hg i l))).sub ((hp l).mul (hg i j)))
  have hh := (d.christoffel_regular i j k).add hc
  have he := d.connection_near hu i j k
  have hd := (part_curveAt (d.christoffel_regular i j k) (d.e a)).add
    (d.offset_deriv hu a i j k)
  change HasDerivAt (fun t : ℝ => (d.christoffel i j k + d.offset u i j k)
    (d.x + t • d.e a)) _ 0 at hd
  have eq := (part_curveAt hh (d.e a)).unique hd
  unfold part at *
  rwa [he.fderiv_eq]

end PLaplace.Normal.LocalData
end
