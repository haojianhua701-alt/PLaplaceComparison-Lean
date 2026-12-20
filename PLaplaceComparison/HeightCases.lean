module

public import PLaplaceComparison.CriticalPrimitive
public import PLaplaceComparison.CriticalPohozaev
public import PLaplaceComparison.CriticalSlope
public import PLaplaceComparison.FixedRadius
public import PLaplaceComparison.SlopeBarrier
public import PLaplaceComparison.Extremal

@[expose] public section


/-!
# The remaining height bounds for Lemma 4.2

In the critical dimension the Pohozaev formula turns the bound for S Y
into a lower bound for its derivative relative to Y. Integrating only
to the first descent below a fixed large height controls the initial value.
-/

namespace PLaplace.Hyperbolic
open Set Filter Topology Flux Existence
variable {m : ℕ} {p K T α : ℝ} {f : ℝ → ℝ}

theorem super_height_bound (hk : 0 < K) (hp : (m:ℝ)+1 < p)
    (hH : Tendsto (Scale.H f p) atTop atTop) :
    ∀ T ≥ K, ∃ B, ∀ k ∈ Icc K T, ∀ b ∈ admissible m p f k, b ≤ B := by
  intro T hT
  have hp' : 1 < p := by linarith only [hp, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨D,hD,hd⟩ := bound_radius (m := m) hp' (hk.trans_le hT) hH
    (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  have hc : 0 ≤ (p-1)/(p-1-(m:ℝ)) :=
    div_nonneg (by linarith) (by linarith)
  refine ⟨D+(p-1)/(p-1-(m:ℝ))*D,?_⟩
  rintro k hkt b ⟨U,Y,h,rfl⟩
  have hk' := hk.trans_le hkt.1
  rw [weight_hyperbolic hk'] at h
  obtain ⟨hu,hy⟩ := hd h hk' hkt.2
  have he := (super_drop h hk' hp zero_lt_one).trans (mul_le_mul_of_nonneg_left hy hc)
  linarith only [hu,he]

theorem critical_height_bound (hm : 0 < m) (hk : 0 < K) (hp : p = (m:ℝ)+1)
    (hH : Tendsto (Scale.H f p) atTop atTop) (ha : 0 < α)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s) :
    ∀ T ≥ K, ∃ B, ∀ k ∈ Icc K T, ∀ b ∈ admissible m p f k, b ≤ B := by
  intro T hKT
  have hT := hk.trans_le hKT
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp' : 1 < p := by linarith
  have hpp := zero_lt_one.trans hp'
  obtain ⟨z,hz,hz'⟩ := exists_between
    (div_lt_div_of_pos_right (show (m:ℝ) < p by linarith) ha)
  let c := z/p
  have hc : 0 < c := div_pos ((div_pos hm' ha).trans hz) hpp
  have hca : c*α < 1 := by
    rw [show c*α = z*α/p by unfold c; ring]
    exact (div_lt_one hpp).mpr ((lt_div_iff₀ ha).mp hz')
  have hpc : p*c = z := mul_div_cancel₀ _ hpp.ne'
  obtain ⟨J,M,D,hM,hD,hj,hj'⟩ := critical_primitive ha hc hca hf hpos hg
  have hmp := div_pos hm' hpp
  have hcmp : p/α < p*c / ((m:ℝ)/p) := by
    rw [lt_div_iff₀ hmp,hpc,show p/α*((m:ℝ)/p)=(m:ℝ)/α by field_simp]
    exact hz
  obtain ⟨B,hB,hB'⟩ := exists_between hcmp
  let δ := (p*c-(m:ℝ)/p*B)/D
  have hδ : 0 < δ := div_pos (sub_pos.mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hmp).mp hB')) hD
  obtain ⟨r,hr,hi⟩ := small_slope_bound hm hp hT ha hB hg hf hpos
    (upper_force_critical hm hp hT hH)
  let R := min r 1
  have hR : 0 < R := lt_min hr zero_lt_one
  obtain ⟨A,_,hA⟩ := bound_radius (m := m) hp' hT hH
    (show R ∈ Ioc 0 1 from ⟨hR,min_le_right _ _⟩)
  let L := max M A + (m:ℝ)/δ*B
  refine ⟨max M L,?_⟩
  rintro k hkt b ⟨U,Y,h,rfl⟩
  have hk' := hk.trans_le hkt.1
  rw [weight_hyperbolic hk'] at h
  rcases le_or_gt (U 0) M with hlow|hhigh
  · exact hlow.trans (le_max_left _ _)
  have hd := decreasing h hk'
  have hdec : U R < U 0 := hd le_rfl hR.le hR
  have htar := max_lt hhigh hdec
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hR.le (h.cu.mono Icc_subset_Ici_self)
    (show max M (U R) ∈ Icc (U R) (U 0) from ⟨le_max_right _ _,htar.le⟩)
  have hsp : 0 < s := lt_of_le_of_ne hs.1 (by
    intro e; rw [← e] at he; exact htar.ne he.symm)
  have hsr := hs.2.trans (min_le_left r 1)
  have hbar (t : ℝ) (ht : t ∈ Ioo 0 s) :
      δ * Y t ^ m ≤ S k t * f (U t) := by
    have hu : M ≤ U t := (le_max_left M (U R)).trans
      (he ▸ (hd ht.1.le hsp.le ht.2).le : max M (U R) ≤ U t)
    have hb := hi h hk' hkt.2 t ⟨ht.1,ht.2.le.trans hsr⟩
    have hz0 := critical_pohozaev h hk' hp hj hc ht.1
      (fun x hx => (hj' x (hu.trans hx)).1)
    have hupper := mul_le_mul_of_nonneg_left (hj' _ hu).2 (s_pos hk' ht.1).le
    have hy := pow_nonneg (h.nonneg t ht.1.le) m
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hmp.le) hy
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    linarith only [hz0,hupper,hh]
  have hh := (critical_drop h hk' hp hδ hsp hbar).trans
    (mul_le_mul_of_nonneg_left (hi h hk' hkt.2 s ⟨hsp,hsr⟩) (div_pos hm' hδ).le)
  have htop : U s ≤ max M A := he.le.trans (max_le_max le_rfl (hA h hk' hkt.2).1)
  apply le_trans _ (le_max_right M L)
  unfold L
  linarith only [hh,htop]

end PLaplace.Hyperbolic
