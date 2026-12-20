module

public import PLaplaceComparison.ProfilePullback

@[expose] public section


/-!
# The logarithmic substitution on the gradient axis

For U(s) = exp(-s) the inverse comparison equation simplifies because
U''/U' = -1. The source on the right is f(U)/U^(p-1).
-/
namespace PLaplace.Normal.LocalData
open Filter Topology

noncomputable def expNeg (s : ℝ) := Real.exp (-s)

theorem exp_smooth (s : ℝ) : ContDiffAt ℝ 3 expNeg s :=
  contDiffAt_id.neg.exp

theorem exp_first : deriv expNeg = fun s => -expNeg s := by
  funext s
  simpa only [expNeg,mul_neg_one,neg_one_mul] using!
    ((hasDerivAt_id' s).neg.exp).deriv

theorem exp_second : deriv (deriv expNeg) = expNeg := by
  funext s
  rw [exp_first]
  change deriv (-expNeg) s = expNeg s
  rw [deriv.neg,exp_first]
  exact neg_neg _

theorem exp_deriv_neg (s : ℝ) : deriv expNeg s < 0 := by
  rw [exp_first]
  exact neg_neg_of_pos (Real.exp_pos _)

theorem exp_source (p : ℝ) (f : ℝ → ℝ) :
    source p expNeg f = fun t => f (Real.exp (-t)) / (Real.exp (-t))^(p-1) := by
  funext t
  rw [source,exp_first,abs_neg,abs_of_pos (show 0 < expNeg t from Real.exp_pos _)]
  rfl

theorem exp_rate (p : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    rate p expNeg f s = source p expNeg f s + (p-1) := by
  have h : 0 < expNeg s := Real.exp_pos _
  rw [rate,exp_second,exp_first]
  change source p expNeg f s - (p-1)*expNeg s/(-expNeg s) = _
  rw [div_neg_eq_neg_div,mul_div_cancel_right₀ _ h.ne',sub_neg_eq_add]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem log_axis (d : LocalData ι E) {p : ℝ} {f : ℝ → ℝ}
    (he : ∀ᶠ y in 𝓝 d.x, -d.pOp p (expNeg ∘ d.V) y = f (expNeg (d.V y))) :
    d.pLaplacian p =ᶠ[𝓝 (0:ℝ)] fun t =>
      (p-1)*(d.W (d.x+t • d.e none))^(p/2) +
      source p expNeg f (d.V (d.x+t • d.e none)) := by
  have hu : ContDiffAt ℝ 2 expNeg (d.V d.x) := contDiffAt_id.neg.exp
  filter_upwards [d.inverse_axis hu (exp_deriv_neg _) he] with t ht
  rw [ht,exp_rate]
  ring

end PLaplace.Normal.LocalData
