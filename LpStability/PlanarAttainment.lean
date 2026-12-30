import LpStability.PlanarAngle
import LpStability.ProductEstimates
import LpStability.AffineScale
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Attainment of the centro-affine curvature

We prove the normalized form of [3, Lemma 10] used on p. 13. Applying it
to the dilate of area π yields (3.10).
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Real
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

variable {K : ConvexBody (E 2)} {m M : ℝ}

theorem disk_area : vol (unitBall 2) = π := by
  change (volume (closedBall (0 : E 2) 1)).toReal = π
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal pi_pos.le]

private theorem centro_eq (K : ConvexBody (E 2)) (u : Sphere 2) :
    centroAffineCurvature K u = (density (-2) K u)⁻¹ := by
  norm_num [centroAffineCurvature]

/-- Andrews [3, Lemma 10] in the normalization of p. 13. -/
theorem andrews_lemma_10 (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hV : vol K = π) : ∃ u, centroAffineCurvature K u = 1 := by
  have := sphere_nonempty (show 2 ≤ 2 from le_rfl)
  have hc := density_cont le_rfl hK.isC2Plus h0 (-2)
  obtain ⟨x,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨y,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have h := area_bounds hK h0 (density_pos hK.isC2Plus h0 (-2) x) (hx.2 (mem_univ y))
    (fun u ↦ ⟨hx.2 (mem_univ u),hy.2 (mem_univ u)⟩)
  rw [hV,disk_area,div_self pi_pos.ne',sqrt_le_one,one_le_sqrt] at h
  have : PreconnectedSpace (Sphere 2) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp [E] : 1 < Module.finrank ℝ (E 2))) _ _)
  obtain ⟨u,hu⟩ := intermediate_value_univ x y hc h
  exact ⟨u,by rw [centro_eq,hu,inv_one]⟩

theorem normalized_centro (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (u : Sphere 2) :
    centroAffineCurvature (normalized K) u = (vol K / π)^2 * centroAffineCurvature K u := by
  have hs : scale K ^ 2 = π / vol K := (scale_pow le_rfl h0).trans (by rw [disk_area])
  rw [centro_eq,centro_eq,normalized_eq,density_smul le_rfl hK.isC2Plus h0 (scale_pos h0),
    show (1:ℝ) - -2 = ((3:ℕ) : ℝ) by norm_num,rpow_natCast,
    show scale K ^ 3 * scale K ^ (2 - 1 : ℕ) = (scale K ^ 2)^2 by ring,
    hs,mul_inv,← inv_pow,inv_div]

/-- The area-normalized curvature takes the value one. -/
theorem scaled_attainment (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K) :
    ∃ u, (vol K / π)^2 * centroAffineCurvature K u = 1 := by
  have hs : (normalized K).IsSmoothStrictlyConvex := smooth_smul hK (scale_pos h0)
  obtain ⟨u,hu⟩ := andrews_lemma_10 hs (normalized_origin h0) ((normalized_vol le_rfl h0).trans disk_area)
  exact ⟨u,(normalized_centro hK h0 u).symm.trans hu⟩

/-- Equation (3.10), with M bounding the centro-affine curvature from above. -/
theorem eq_3_10 (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hM : ∀ u, centroAffineCurvature K u ≤ M) :
    π / Real.sqrt M ≤ vol K := by
  obtain ⟨u,hu⟩ := scaled_attainment hK h0
  have h : 0 < M := by
    refine lt_of_lt_of_le ?_ (hM u)
    rw [centro_eq]
    exact inv_pos.mpr (density_pos hK.isC2Plus h0 _ u)
  have hv := vol_pos_of_hasOriginInInterior h0
  rw [div_le_iff₀ (sqrt_pos.mpr h)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,sq_sqrt h.le]
  have hi := mul_le_mul_of_nonneg_left (hM u) (sq_nonneg (vol K / π))
  rw [hu,div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos pi_pos),one_mul] at hi
  exact hi

/-- The corresponding bounds for the reciprocal curvature, used in the
volume-product estimates. -/
theorem area_bounds_of_attainment (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (_hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M) :
    Real.sqrt m ≤ vol K / vol (unitBall 2) ∧ vol K / vol (unitBall 2) ≤ Real.sqrt M := by
  rw [disk_area]
  constructor
  · have h := eq_3_10 hK h0 (M := m⁻¹) (fun u ↦ by
      rw [centro_eq];exact inv_anti₀ hm (hR u).1)
    rw [sqrt_inv,div_inv_eq_mul,mul_comm] at h
    exact (le_div_iff₀ pi_pos).mpr h
  · obtain ⟨u,hu⟩ := scaled_attainment hK h0
    rw [centro_eq,← div_eq_mul_inv,div_eq_one_iff_eq (density_pos hK.isC2Plus h0 _ u).ne'] at hu
    exact Real.le_sqrt_of_sq_le (hu.le.trans (hR u).2)

end LpStability.Planar

