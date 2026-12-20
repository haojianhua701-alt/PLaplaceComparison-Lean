module

public import PLaplaceComparison.PositiveSource
public import PLaplaceComparison.Signed
public import PLaplaceComparison.Phase

@[expose] public section


/-!
# Statements with the radial differential equation written out

The dimension is m+1, the central height is U 0, and D is the derivative
on the positive half-line with its continuous value at the pole.
These declarations require no solution structure or comparison input.
-/

namespace PLaplace.Manuscript
open Set Function Flux

variable {m : ℕ} {p K : ℝ} {f U D : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p)
    (hu : ∀ r ≥ 0, 0 < U r) (h0 : D 0 = 0)
    (hc : ContinuousOn U (Ici 0)) (hd : ContinuousOn D (Ici 0))
    (hdu : ∀ r > 0, HasDerivAt U (D r) r)
    (hf : ∀ s > 0, 0 < f s) (hmf : MonotoneOn f (Ioi 0))
include hm hp hu h0 hc hd hdu hf hmf

section Hyperbolic
variable (hk : 0 < K) (hcf : ContinuousOn f (Ioi 0))
    (hode : ∀ r > 0, HasDerivAt
      (fun t => S K t ^ m * (|D t| ^ (p-2) * (-D t))) (S K r ^ m * f (U r)) r)
include hk hcf hode

private theorem profile : Radial m p (S K) f U (fun r => |D r|) := by
  have h : SignedBranch m p (S K) f U D :=
    ⟨hm,hp,hu 0 le_rfl,h0,hc,hd,fun r hr _ => hdu r hr,
      fun r hr _ => hode r hr,hf,hmf,hcf⟩
  exact h.hyperbolic hk hu

theorem lemma_4_8 (hdf : ∀ s > 0, DifferentiableAt ℝ f s) :
    let P := fun s => |D (invFunOn U (Ici 0) s)| ^ p
    ContDiffOn ℝ 1 P (Ioc 0 (U 0)) ∧ P (U 0) = 0 ∧
      HasDerivWithinAt P (-(p / (((m:ℝ)+1)*(p-1))) * f (U 0)) (Iic (U 0)) (U 0) ∧
      ∀ s ∈ Ioo 0 (U 0), DifferentiableAt ℝ (deriv P) s ∧
        (m:ℝ)*P s*((p-1)/p * deriv (deriv P) s + deriv f s) +
          (m:ℝ)^2*K^2 * (P s)^(2-2/p) =
          ((p-1)/p * deriv P s + f s)*(((m:ℝ)+1)*(p-1)/p * deriv P s + f s) :=
  Phase.lemma_4_8 (profile hm hp hu h0 hc hd hdu hf hmf hk hcf hode) hk hdf

theorem lemma_4_9 {r : ℝ} (hr : 0 < r) :
    f (U r) / |deriv U r| ^ (p-1) ≤ S K r ^ m / (∫ t in (0:ℝ)..r, S K t ^ m) ∧
    S K r ^ m / (∫ t in (0:ℝ)..r, S K t ^ m) <
      ((m:ℝ)+1)*K / Real.tanh (K*r) :=
  Hyperbolic.lemma_4_9 (profile hm hp hu h0 hc hd hdu hf hmf hk hcf hode) hk hr

end Hyperbolic

theorem lemma_4_11 (hcf : ContinuousOn f (Ici 0))
    (hode : ∀ r > 0, HasDerivAt
      (fun t => t ^ m * (|D t| ^ (p-2) * (-D t))) (r ^ m * f (U r)) r)
    (hs : ∀ s ∈ Ioc 0 (U 0), s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x)) :
    ∃ c > 0, ∀ s ∈ Ioc 0 (U 0),
      f s = c * s ^ (((m:ℝ)+1)*p/((m:ℝ)+1-p)-1) := by
  have h : SignedBranch m p id f U D :=
    ⟨hm,hp,hu 0 le_rfl,h0,hc,hd,fun r hr _ => hdu r hr,
      fun r hr _ => hode r hr,hf,hmf,hcf.mono Ioi_subset_Ici_self⟩
  exact h.critical_source hu hcf hs

/-- Version used at critical growth. The value assigned to the source
at zero is arbitrary, since the profile is positive and changing one
endpoint does not affect the primitive. -/
theorem lemma_4_11_positive (hcf : ContinuousOn f (Ioi 0))
    (hode : ∀ r > 0, HasDerivAt
      (fun t => t ^ m * (|D t| ^ (p-2) * (-D t))) (r ^ m * f (U r)) r)
    (hs : ∀ s ∈ Ioc 0 (U 0), s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x)) :
    ∃ c > 0, ∀ s ∈ Ioc 0 (U 0),
      f s = c * s ^ (((m:ℝ)+1)*p/((m:ℝ)+1-p)-1) := by
  obtain ⟨g,hgc,hgm,he,hJ⟩ := Existence.positive_extension hf hmf hcf
  have hg : ∀ t > 0, 0 < g t := fun t ht => (he t ht).symm ▸ hf t ht
  have hode' : ∀ r > 0, HasDerivAt
      (fun t => t ^ m * (|D t| ^ (p-2) * (-D t))) (r ^ m * g (U r)) r := by
    intro r hr
    rw [he _ (hu r hr.le)]
    exact hode r hr
  have hs' : ∀ s ∈ Ioc 0 (U 0), s*g s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, g x) := by
    intro s h
    rw [he s h.1, hJ s h.1]
    exact hs s h
  obtain ⟨c,hc',hc''⟩ := lemma_4_11 hm hp hu h0 hc hd hdu hg
    (hgm.mono Ioi_subset_Ici_self) hgc hode' hs'
  exact ⟨c,hc',fun s h => (he s h.1).symm.trans (hc'' s h)⟩

end PLaplace.Manuscript
