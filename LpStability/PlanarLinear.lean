import LpStability.PlanarEllipse

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

open ConvexBody
namespace LpStability.Planar

variable {K : ConvexBody (E 2)}

/-- A direct planar comparison. Matching the two half-ellipses costs at most
a further factor √R when the body need not be symmetric. -/
theorem planar_linear (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K) :
    BanachMazur K (unitBall 2) ≤ ratio (-2) K := by
  obtain ⟨m,M,hm,hmM,hR,hr⟩ := ratio_bounds le_rfl hK h0 (-2)
  obtain ⟨x,v,hg,hle,hv,hw⟩ := antipodal_pair hK h0
  have hh := ellipse_factor hK h0 hm hmM hR hg hle hv hw
  have hb := (ellipse_pair hK h0 hm hmM hR hg hle hv hw).1
  have hpos := (div_pos (hm.trans_le hmM) hm).le
  rw [hr]
  exact (hh.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hpos))).trans_eq
    (Real.sqrt_mul_self hpos)

end LpStability.Planar

