module

public import PLaplaceApplications

@[expose] public section

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

variable {x : E} {B : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem metric_deriv_symm (hb : ContDiffAt ℝ 2 B x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ v w : E, B y v w = B y w v) (u v w : E) :
    fderiv ℝ B x u v w = fderiv ℝ B x u w v := by
  have hd := (hb.differentiableAt (by norm_num)).hasFDerivAt
  have hh (a b : E) : fderiv ℝ (fun y => B y a b) x u = fderiv ℝ B x u a b := by
    rw [((hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) a x)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) b x)).fderiv]
    simp
  have he : (fun y => B y v w) =ᶠ[𝓝 x] (fun y => B y w v) :=
    hs.mono fun _ h => h v w
  rw [← hh v w,← hh w v,he.fderiv_eq]

def pull_metric (B : E → E →L[ℝ] E →L[ℝ] ℝ) (Φ : E → E) (v w y : E) :=
  B (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w)

theorem pull_metric_reg (hb : ContDiffAt ℝ 2 B x) {Φ : E → E}
    (h : ContDiff ℝ ∞ Φ) (hx : Φ x = x) (v w : E) :
    ContDiffAt ℝ 2 (pull_metric B Φ v w) x := by
  have hD : ContDiffAt ℝ 2 (fderiv ℝ Φ) x :=
    h.contDiffAt.fderiv_right (by simp)
  have hB : ContDiffAt ℝ 2 B (Φ x) := by rwa [hx]
  exact ((hB.comp x (h.contDiffAt.of_le (by simp))).clm_apply
    (hD.clm_apply contDiffAt_const)).clm_apply (hD.clm_apply contDiffAt_const)

theorem pull_metric_deriv (hb : ContDiffAt ℝ 2 B x) {Φ : E → E}
    (h : ContDiff ℝ ∞ Φ) (hx : Φ x = x) (h1 : fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E)
    {A : E →L[ℝ] E →L[ℝ] E}
    (h2 : ∀ v w, fderiv ℝ (fun y => fderiv ℝ Φ y w) x v = A v w)
    (u v w : E) :
    part u (pull_metric B Φ v w) x =
      B x v (A u w) + B x (A u v) w + fderiv ℝ B x u v w := by
  have hB : ContDiffAt ℝ 2 B (Φ x) := by rwa [hx]
  have hD : ContDiffAt ℝ 2 (fderiv ℝ Φ) x :=
    h.contDiffAt.fderiv_right (by simp)
  have hr (a : E) : DifferentiableAt ℝ (fun y => fderiv ℝ Φ y a) x :=
    (hD.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hcomp := (hB.differentiableAt (by norm_num)).hasFDerivAt.comp x
    (h.differentiable (by simp) x).hasFDerivAt
  unfold part pull_metric
  have he := ((hcomp.clm_apply (hr v).hasFDerivAt).clm_apply (hr w).hasFDerivAt).fderiv
  simp only [Function.comp_apply] at he
  rw [he]
  simp [hx,h1,h2,add_assoc]

end PLaplace.Normal
end
