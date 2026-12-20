module

public import PLaplaceApplications
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# A quadratic change of coordinates with prescribed second derivative

The linear term is the identity. Symmetry of the prescribed bilinear
map identifies the two terms in the derivative of the quadratic part.
Analyticity also provides a smooth inverse on an open neighborhood.
-/

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (x : E) (A : E →L[ℝ] E →L[ℝ] E)

def normalMap (y : E) : E := y + (1 / 2 : ℝ) • A (y - x) (y - x)

@[simp] theorem normalMap_center : normalMap x A x = x := by
  simp [normalMap]

theorem normalMap_contDiff : ContDiff ℝ ω (normalMap x A) := by
  have h : ContDiff ℝ ω (fun y : E => y - x) := contDiff_id.sub contDiff_const
  exact contDiff_id.add (((A.contDiff.comp h).clm_apply h).const_smul (1 / 2 : ℝ))

theorem normalMap_hasFDerivAt (hs : ∀ v w : E, A v w = A w v) (y : E) :
    HasFDerivAt (normalMap x A) (ContinuousLinearMap.id ℝ E + A (y - x)) y := by
  have h : HasFDerivAt (fun z : E => z - x) (ContinuousLinearMap.id ℝ E) y :=
    hasFDerivAt_sub_const x
  have hA := (A.hasFDerivAt.comp y h).clm_apply h
  refine ((hasFDerivAt_id y).add (hA.const_smul (1 / 2 : ℝ))).congr_fderiv ?_
  ext w
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.id_apply,
    Function.comp_apply]
  rw [hs w (y-x),← two_smul ℝ,smul_smul]
  norm_num

@[simp] theorem normalMap_fderiv_center (hs : ∀ v w : E, A v w = A w v) :
    fderiv ℝ (normalMap x A) x = ContinuousLinearMap.id ℝ E := by
  rw [(normalMap_hasFDerivAt x A hs x).fderiv,sub_self,map_zero,add_zero]

theorem normalMap_second (hs : ∀ v w : E, A v w = A w v) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (normalMap x A) y w) x v = A v w := by
  have h : (fun y => fderiv ℝ (normalMap x A) y w) = fun y => w + A.flip w (y-x) := by
    funext y
    rw [(normalMap_hasFDerivAt x A hs y).fderiv,add_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply]
  have hd : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_sub_const x
  have hd' : HasFDerivAt (fun y => w + A.flip w (y-x))
      ((A.flip w).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((A.flip w).hasFDerivAt.comp x hd).const_add w
  rw [h,hd'.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply]

variable [FiniteDimensional ℝ E]

/-- A local diffeomorphism whose value and first two derivatives at x
are fixed. The forward function is smooth on all of E. -/
theorem exists_normal_chart (hs : ∀ v w : E, A v w = A w v) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ ContDiff ℝ ∞ e ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ e x = x ∧
      fderiv ℝ e x = ContinuousLinearMap.id ℝ E ∧
      ∀ v w : E, fderiv ℝ (fun y => fderiv ℝ e y w) x v = A v w := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let F := normalMap x A
  let L := ContinuousLinearEquiv.refl ℝ E
  have hd : HasFDerivAt F (L : E →L[ℝ] E) x := by
    have hd' := normalMap_hasFDerivAt x A hs x
    rw [sub_self,map_zero,add_zero] at hd'
    exact hd'
  have hc : ContDiffAt ℝ ω F x := (normalMap_contDiff x A).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let e := hc.toOpenPartialHomeomorph F hd hn
  have hsrc : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd hn
  have hi : ContDiffAt ℝ ω e.symm (F x) := hc.to_localInverse hd hn
  obtain ⟨U,hU,hcU⟩ := hi.contDiffOn (m := ∞) (by simp) (fun _ => rfl)
  let e' := (e.symm.restrOpen (interior U) isOpen_interior).symm
  have hx : x ∈ e'.source := ⟨hsrc,mem_interior_iff_mem_nhds.mpr hU⟩
  have hinv : ContDiffOn ℝ ∞ e'.symm e'.target := by
    change ContDiffOn ℝ ∞ e.symm (e.target ∩ interior U)
    exact hcU.mono (inter_subset_right.trans interior_subset)
  exact ⟨e',hx,(normalMap_contDiff x A).of_le (by simp),hinv,normalMap_center x A,
    normalMap_fderiv_center x A hs,normalMap_second x A hs⟩

/-- Function formulation on an open neighborhood of x. -/
theorem exists_normal_map (hs : ∀ v w : E, A v w = A w v) :
    ∃ Φ : E → E, ContDiff ℝ ∞ Φ ∧ Φ x = x ∧
      fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E ∧
      (∀ v w : E, fderiv ℝ (fun y => fderiv ℝ Φ y w) x v = A v w) ∧
      ∃ U ∈ 𝓝 x, InjOn Φ U ∧ IsOpen (Φ '' U) ∧ IsOpen U := by
  obtain ⟨e,hx,hc,_,he,hd,hdd⟩ := exists_normal_chart x A hs
  refine ⟨e,hc,he,hd,hdd,e.source,e.open_source.mem_nhds hx,e.injOn,?_,e.open_source⟩
  rw [e.image_source_eq_target]
  exact e.open_target

end PLaplace.Normal
