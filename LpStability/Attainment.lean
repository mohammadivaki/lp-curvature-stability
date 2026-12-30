import LpStability.Global
import LpStability.Energy
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


/-- The value between m and M in Remark 3.6, before normalization.
In fact the curvature assumes this value. -/
theorem remark_3_6_value (hn : 2 ≤ n) (hp : 0 ≤ p) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) {f : PosContSphere n}
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) :
    ∃ u, supportOnSphere K u ^ (1-p) * f u =
      (vol K / vol (unitBall n)) ^ (((n:ℝ)-p)/n) := by
  have ht := scale_pos h0
  have hv := vol_pos_of_hasOriginInInterior h0
  have hb := vol_unitBall_pos n
  obtain ⟨u,hu⟩ := remark_3_6 hn hp (normalized_origin h0) (normalized_symm hs)
    (normalized_vol hn h0) (scale_curvature hn ht hf)
  refine ⟨u,?_⟩
  have h : (scale K * supportOnSphere K u) ^ (1-p) * (scale K ^ (n-1) * f u) = 1 := by
    rw [normalized_eq,supportOnSphere_smul_body _ ht.le] at hu
    exact hu
  rw [Real.mul_rpow ht.le (supportOnSphere_pos_of_hasOriginInInterior h0 u).le,
    mul_mul_mul_comm,← Real.rpow_natCast,← Real.rpow_add ht,Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one,show 1-p+((n:ℝ)-1) = n-p by ring] at h
  have hd : (scale K) ^ ((n:ℝ)-p) = ((vol K / vol (unitBall n)) ^ (((n:ℝ)-p)/n))⁻¹ := by
    rw [scale,← Real.rpow_mul (by positivity),← inv_div,Real.inv_rpow (by positivity)]
    ring_nf
  rw [hd,inv_mul_eq_div,div_eq_iff (by positivity),one_mul] at h
  exact h

theorem remark_3_6_bounds (hn : 2 ≤ n) (hp : 0 ≤ p) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) {f : PosContSphere n} {m M : ℝ}
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) (h : CurvatureBounds K f p m M) :
    m ≤ (vol K / vol (unitBall n)) ^ (((n:ℝ)-p)/n) ∧
    (vol K / vol (unitBall n)) ^ (((n:ℝ)-p)/n) ≤ M := by
  obtain ⟨u,hu⟩ := remark_3_6_value hn hp h0 hs hf
  rw [← hu]
  exact h u

end LpStability
