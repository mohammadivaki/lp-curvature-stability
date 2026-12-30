import CurvatureImageIterations.PDE.MPFixedPointEllipsoid
import LpStability.ProductEstimates

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {f : PosContSphere n} {c : ℝ}

private theorem first_moment (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) :
    ∫ u : Sphere n, f u • u.val ∂sphereMeasure n = 0 := by
  have h := Convex.integral_coe_lpSurfaceAreaMeasure_one_eq_zero K
  rw [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K h0,
    areaMeasure_eq_withDensity_of_hasCurvatureFn hn hf,
    integral_withDensity_eq_integral_toReal_smul f.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)) h
  rw [ENNReal.toReal_ofReal (f.nonneg u)]

/-- Constant reciprocal centro-affine curvature implies the centroid condition
and the normalization of the curvature image. -/
theorem affine_image_of_constant (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    (hd : ∀ u, supportOnSphere K u ^ (1 - (-(n:ℝ))) * f u = c) :
    SatisfiesCentroidCond (-(n:ℝ)) (PosContSphere.one n) K ∧
    (curvatureImageOp_non_even hn (p := -(n:ℝ)) (by linarith) (PosContSphere.one n)).op K = K := by
  have hn' : 0 < n := by omega
  let p := -(n:ℝ)
  obtain ⟨u⟩ := sphere_nonempty hn
  have hc : 0 < c := (hd u) ▸ mul_pos
    (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 u) _) (f.pos u)
  have he (v : Sphere n) : f v = c * (supportOnSphere K v ^ (1-p))⁻¹ := by
    have hu := Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 v) (1-p)
    rw [← div_eq_mul_inv,eq_div_iff hu.ne',mul_comm]
    exact hd v
  have hc' : SatisfiesCentroidCond p (PosContSphere.one n) K := by
    apply (smul_eq_zero.mp (show c • (∫ v : Sphere n,
      (PosContSphere.one n v * (supportOnSphere K v) ^ (1-p))⁻¹ • v.val ∂sphereMeasure n) = 0
      from ?_)).resolve_left hc.ne'
    rw [← integral_smul,← first_moment hn h0 hf]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    change c • (1 * supportOnSphere K v ^ (1-p))⁻¹ • v.val = f v • v.val
    rw [one_mul,smul_smul,← he]
  refine ⟨hc',?_⟩
  have hv : vol K = c * (1 / (n:ℝ) * lpSupportIntegral p (PosContSphere.one n) K) := by
    have h := hf K h0
    have hv := (mixedVolumeContext hn).V₁_self_translate (K := K) (x := 0) h0
    rw [neg_zero,translate_zero] at hv
    rw [← hv,h,mul_left_comm c,lpSupportIntegral,← integral_const_mul c]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    change supportOnSphere K v * f v = c * (supportOnSphere K v ^ p / 1)
    have hu := supportOnSphere_pos_of_hasOriginInInterior h0 v
    rw [div_one,he,Real.rpow_sub hu,Real.rpow_one,inv_div]
    field_simp
  have hf' : (mixedVolumeContext hn).HasCurvatureFn K
      (curvatureImageFn hn' p (PosContSphere.one n) K h0) := by
    intro L hL
    rw [hf L hL]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hI := lpSupportIntegral_pos hn' p (PosContSphere.one n) h0
    have hu := supportOnSphere_pos_of_hasOriginInInterior h0 v
    dsimp only [curvatureImageFn]
    rw [show PosContSphere.one n v = 1 by rfl,hv,mul_div_cancel_right₀ _ (by positivity),div_one,he,
      ← Real.rpow_neg hu.le,neg_sub]
  let Λ := curvatureImageOp_non_even hn (p := p) (by linarith) (PosContSphere.one n)
  exact curvatureImage_unique hn' (mixedVolumeContext hn) (by unfold p; linarith : p ≠ 1)
    (PosContSphere.one n) h0 (Λ.op_hasOriginInInterior h0 hc') h0
    (Λ.op_hasCurvatureFn h0 hc') hf' (Λ.op_centroid h0 hc') hc'

theorem pogorelov_of_hasCurvatureFn (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    (hd : ∀ u, supportOnSphere K u ^ (1 - (-(n:ℝ))) * f u = c) :
    ∃ A : E n ≃ₗ[ℝ] E n, K = linearImage A.toLinearMap (unitBall n) := by
  obtain ⟨hc,hfix⟩ := affine_image_of_constant hn h0 hf hd
  exact mp_fixed_point_ellipsoid hn h0 hc hfix

/-- Pogorelov's theorem on p. 4. -/
theorem pogorelov (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hK : K.IsC2Plus)
    (hd : ∀ u, centroAffineCurvature K u = c) :
    ∃ A : E n ≃ₗ[ℝ] E n, K = linearImage A.toLinearMap (unitBall n) := by
  apply pogorelov_of_hasCurvatureFn hn h0 (has_curvature hn hK) (c := c⁻¹)
  intro u
  rw [← hd u, centroAffineCurvature, inv_inv]
  rfl

end LpStability
