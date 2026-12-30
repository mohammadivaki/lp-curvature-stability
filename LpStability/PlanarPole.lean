import LpStability.PlanarLimit

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace Pointwise Topology

namespace LpStability.Planar

/-- The polar area is smallest at the Santaló point. -/
theorem santalo_bound_iff {K : ConvexBody (E 2)} {s : E 2} (hs : IsSantaloPoint K s) (ε : ℝ) :
    ProductBound K (1+ε)⁻¹ ↔
      Real.pi^2 / (1+ε) ≤ vol K * vol (polarBody (translate K (-s))
        (hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1)) := by
  have test (x : E 2) (hx : HasOriginInInterior (translate K x)) :
      (1+ε)⁻¹ ≤ Convex.polarVolumeProduct (translate K x : Set (E 2)) / vol (unitBall 2)^2 ↔
      Real.pi^2 / (1+ε) ≤ vol K * vol (polarBody (translate K x) hx) := by
    change (1+ε)⁻¹ ≤ vol (translate K x) * vol (polarBody (translate K x) hx) /
      vol (unitBall 2)^2 ↔ _
    rw [vol_translate,disk_area,le_div_iff₀ (sq_pos_of_pos Real.pi_pos),
      mul_comm (1+ε)⁻¹,← div_eq_mul_inv]
  constructor
  · intro h
    have h0 := hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1
    exact (test (-s) h0).mp (h (-s) h0)
  · intro h x hx
    obtain ⟨y,rfl⟩ : ∃ y : E 2, x = -y := ⟨-x,(neg_neg x).symm⟩
    apply (test (-y) hx).mpr
    obtain ⟨_,hmin⟩ := hs
    exact h.trans (mul_le_mul_of_nonneg_left
      (hmin y (mem_interior_of_hasOriginInInterior_translate_neg hx)) (vol_nonneg K))

end LpStability.Planar
