import LpStability.Local
import LpStability.Ellipsoid
import LpStability.Schneider
import LpStability.AffineCenter
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


theorem powerMean_polar (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) K = vol (polarBody K h0) / vol (unitBall n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb := vol_unitBall_pos n
  rw [powerMean,avg,vol_polarBody (by omega),sphereMeasure_real_univ (by omega)]
  field_simp

theorem normalized_mean (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) (normalized K) =
      vol K / vol (unitBall n) * powerMean (-(n:ℝ)) K := by
  rw [normalized_eq,powerMean_smul h0 (scale_pos h0),Real.rpow_neg (scale_pos h0).le,
    Real.rpow_natCast, scale_pow hn h0,inv_div]

theorem volume_product (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) (normalized K) =
      vol K * vol (polarBody K h0) / vol (unitBall n)^2 := by
  rw [normalized_mean hn h0,powerMean_polar hn h0,div_mul_div_comm,sq]

theorem volume_product_image (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (T : E n ≃ₗ[ℝ] E n) :
    powerMean (-(n:ℝ)) (normalized (linearImage T.toLinearMap K)) =
      powerMean (-(n:ℝ)) (normalized K) := by
  have h : |LinearMap.det T.toLinearMap| * |LinearMap.det T.symm.toLinearMap| = 1 := by
    rw [← abs_mul,← LinearMap.det_comp,show T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id by
      ext; simp,LinearMap.det_id,abs_one]
  rw [normalized_mean hn (hasOriginInInterior_linearImage h0),normalized_mean hn h0,
    Affine.mean_image _ hn h0,vol_linearImage,mul_div_assoc,mul_mul_mul_comm,h,one_mul]

theorem product_ellipsoid (hn : 2 ≤ n) (T : E n ≃ₗ[ℝ] E n) :
    powerMean (-(n:ℝ)) (normalized (linearImage T.toLinearMap (unitBall n))) = 1 := by
  rw [volume_product_image hn (hasOriginInInterior_unitBall n),normalized_unitBall]
  simp only [powerMean,supportOnSphere_unitBall,Real.one_rpow,avg_const hn]

end LpStability

