module

public import HeightDerivative

@[expose] public section

/-! # Bounds on the terminal half of a finite branch -/

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology PLaplace.Existence PLaplace.Flux

variable {m : ℕ} {p b : ℝ}

/-- The speed stays uniformly away from zero near the reference
profile. The estimate is valid through the first zero, even when a
nearby profile has crossed earlier. -/
theorem terminal_bounds (d : Problem m p) (hl : SourceLip d.f)
    (hk : 0 < d.k) (hb : b ∈ crossingHeights d) :
    ∃ δ > 0, ∃ B > 0, ∃ D > 0, ∀ᶠ x in 𝓝 b,
      ∀ t ∈ Icc (firstZero d b / 2) (firstZero d b),
        δ ≤ (changeHeight d x).Y t ∧ (changeHeight d x).U t ≤ B ∧
          |(m:ℝ) * (C d.k t / S d.k t)| ≤ D := by
  let R := firstZero d b
  let Q := changeHeight d b
  obtain ⟨hR,_,hu⟩ := hits_of_crossing d hb
  have ha : 0 < R/2 := half_pos hR
  have hi : (Icc (R/2) R).Nonempty := ⟨R,right_mem_Icc.mpr (half_le_self hR.le)⟩
  have sub : Icc (R/2) R ⊆ Ici 0 := fun _ ht => ha.le.trans ht.1
  have hy : ContinuousOn Q.Y (Icc (R/2) R) := Q.branch.cy.mono sub
  have hv : ContinuousOn Q.U (Icc (R/2) R) := Q.branch.cu.mono sub
  let H (t : ℝ) := |(m:ℝ) * (C d.k t / S d.k t)|
  have hc : ContinuousOn H (Icc (R/2) R) := by
    intro t ht
    have hs := s_pos hk (ha.trans_le ht.1)
    exact (continuousAt_const.mul ((c_deriv hk t).continuousAt.div
      (s_deriv hk t).continuousAt hs.ne')).abs.continuousWithinAt
  obtain ⟨u,hu',hmin⟩ := isCompact_Icc.exists_isMinOn hi hy
  obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn hi hv
  obtain ⟨w,_,hH⟩ := isCompact_Icc.exists_isMaxOn hi hc
  have hpos : 0 < Q.Y u := Q.branch.positive_speed Q.data.hc Q.data.hs
    (ha.trans_le hu'.1) (fun _ ht => hu _ ⟨ht.1,ht.2.trans_le hu'.2⟩)
  let δ := Q.Y u / 2
  have hδ : 0 < δ := half_pos hpos
  have hH0 : 0 ≤ H w := abs_nonneg _
  refine ⟨δ,hδ,|Q.U v|+1,by positivity,H w+1,by positivity,?_⟩
  by_contra hbad
  obtain ⟨x,hx,hbad'⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  have hd := data_limit (d := d) hb.1 hx
  obtain ⟨n,h1,h2⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hd.heights hl hR hu) 1 one_pos).and
    (Metric.tendstoUniformlyOn_iff.mp (hd.speeds hl hR hu) δ hδ)).exists
  apply hbad' n
  intro t ht
  have ht' : t ∈ Icc 0 R := ⟨sub ht,ht.2⟩
  have hv' : |Q.U t - (changeHeight d (x n)).U t| < 1 := by
    simpa only [Real.dist_eq] using h1 t ht'
  have hy' : |Q.Y t - (changeHeight d (x n)).Y t| < δ := by
    simpa only [Real.dist_eq] using h2 t ht'
  have hlow : Q.Y u ≤ Q.Y t := hmin ht
  have hhigh : Q.U t ≤ |Q.U v| := (show Q.U t ≤ Q.U v from hmax ht).trans (le_abs_self _)
  refine ⟨?_,?_,(show H t ≤ H w from hH ht).trans (le_add_of_nonneg_right zero_le_one)⟩
  · unfold δ at *
    linarith only [hlow,(abs_lt.mp hy').2]
  linarith only [hhigh,(abs_lt.mp hv').1]

end PLaplace.Phase.Slide
