module

public import PLaplaceComparison.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-!
# Limits of the two radial scaling factors

At large central height b the scale of speeds is (b f(b))^(1/p).
Monotonicity and positivity of the source suffice for its divergence.
Only the scale of curvature needs the alternative hypothesis on H.
-/

namespace PLaplace.Existence
open Set Filter Topology

noncomputable def factor (f : ℝ → ℝ) (p b : ℝ) := (Scale.H f p b)^(p⁻¹)

theorem factor_pos {f : ℝ → ℝ} {p b : ℝ} (hb : 0 < b) (hf : ∀ x > 0, 0 < f x) :
    0 < factor f p b :=
  Real.rpow_pos_of_pos (div_pos (hf b hb) (Real.rpow_pos_of_pos hb _)) _

theorem factor_pow {f : ℝ → ℝ} {p b : ℝ} (hp : 1 < p) (hb : 0 < b)
    (hf : ∀ x > 0, 0 < f x) : (factor f p b)^p = Scale.H f p b :=
  Real.rpow_inv_rpow (div_pos (hf b hb) (Real.rpow_pos_of_pos hb _)).le
    (zero_lt_one.trans hp).ne'

theorem factor_mul {f : ℝ → ℝ} {p b : ℝ} (hp : 1 < p) (hb : 0 < b)
    (hf : ∀ x > 0, 0 < f x) : b*factor f p b = (b*f b)^(p⁻¹) := by
  have hq := zero_lt_one.trans hp
  have hf' := factor_pos (p := p) hb hf
  have hpow : (b*factor f p b)^p = b*f b := by
    rw [Real.mul_rpow hb.le hf'.le, factor_pow hp hb hf, Scale.H, Real.rpow_sub_one hb.ne']
    have hh := Real.rpow_pos_of_pos hb p
    field_simp
  rw [← hpow,Real.rpow_rpow_inv (mul_pos hb hf').le hq.ne']

theorem scale_limits {f : ℝ → ℝ} {p K : ℝ} {k b : ℕ → ℝ}
    (hp : 1 < p) (hf : ∀ x > 0, 0 < f x) (hm : MonotoneOn f (Ici 0))
    (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop) (hk : ∀ n, k n ∈ Icc 0 K)
    (ha : Tendsto (Scale.H f p) atTop atTop ∨ ∀ n, k n = 0) :
    Tendsto (fun n => k n / factor f p (b n)) atTop (𝓝 0) ∧
      Tendsto (fun n => b n * factor f p (b n)) atTop atTop := by
  have he := inv_pos.mpr (zero_lt_one.trans hp)
  constructor
  · rcases ha with hh | hz
    · have hd : Tendsto (fun n => factor f p (b n)) atTop atTop :=
        (tendsto_rpow_atTop he).comp (hh.comp ht)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hd.const_div_atTop K) (fun n => div_nonneg (hk n).1 (factor_pos (hb n) hf).le)
        (fun n => div_le_div_of_nonneg_right (hk n).2 (factor_pos (hb n) hf).le)
    simp only [hz,zero_div]
    exact tendsto_const_nhds
  have hbf : Tendsto (fun n => b n * f (b n)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (ht.atTop_mul_const (hf 1 zero_lt_one))
    filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ))] with n hn
    exact mul_le_mul_of_nonneg_left
      (hm (show (0:ℝ) ≤ 1 from zero_le_one) (hb n).le hn) (hb n).le
  exact ((tendsto_rpow_atTop he).comp hbf).congr'
    (Eventually.of_forall (fun n => (factor_mul hp (hb n) hf).symm))

end PLaplace.Existence
