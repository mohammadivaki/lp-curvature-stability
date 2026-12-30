import LpStability.SantaloPoint
import CurvatureImageIterations.PDE.MPFixedPointEllipsoid

/-!
# The Santaló point and the equality case on page 6

The minimizing point for the polar volume is the center for p = −n.
At equality in the Blaschke–Santaló inequality, the volume product
estimate for the curvature image forces equality of the two volumes.
Hence the body centered at the Santaló point is a fixed point of the
curvature image operator and is an ellipsoid.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace Pointwise Topology

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {s : E n}

/-- At the origin, equality characterizes linear images of the unit ball. -/
theorem santalo_product_eq_iff (hn : 2 ≤ n) (hs : IsCenter (-(n:ℝ)) K 0) :
    vol K * vol (polarBody K hs.1) = vol (unitBall n)^2 ↔
      ∃ T : E n ≃ₗ[ℝ] E n, K = linearImage T.toLinearMap (unitBall n) := by
  have hK : HasOriginInInterior K := hs.1
  constructor
  · intro heq
    have hc : SatisfiesCentroidCond (-(n:ℝ)) (PosContSphere.one n) K := by
      simpa only [neg_zero,translate_zero] using hs.2
    let Λ := curvatureImageOp_non_even hn (p := -(n:ℝ)) (by linarith) (PosContSphere.one n)
    have hW := Λ.op_hasOriginInInterior hK hc
    have hsW : IsCenter (-(n:ℝ)) (Λ.op K) 0 :=
      ⟨hW,by simpa only [neg_zero,translate_zero] using Λ.op_centroid hK hc⟩
    have hV := vol_pos_of_hasOriginInInterior hK
    have hr : 0 ≤ vol (Λ.op K) / vol K := div_nonneg (vol_nonneg _) hV.le
    have hstep : vol K * vol (polarBody K hK) ≤
        (vol (Λ.op K) / vol K) ^ (n - 1) * (vol (Λ.op K) * vol (polarBody (Λ.op K) hW)) :=
      volume_product_iterate_step hn (mixedVolumeContext hn) Λ hK hc 0
    rw [heq] at hstep
    have h := hstep.trans (mul_le_mul_of_nonneg_left (santalo_product hn hsW) (pow_nonneg hr _))
    have hvol : vol (Λ.op K) = vol K := by
      refine (vol_curvatureImage_le hn (mixedVolumeContext hn) Λ hK hc).eq_of_not_lt ?_
      intro hlt
      have hh := pow_lt_one₀ hr ((div_lt_one hV).mpr hlt) (show n - 1 ≠ 0 by omega)
      exact h.not_gt (mul_lt_of_lt_one_left (sq_pos_of_pos (vol_unitBall_pos n)) hh)
    exact mp_fixed_point_ellipsoid hn hK hc ((vol_curvatureImage_eq_iff hn
      (mixedVolumeContext hn) (by linarith : -(n:ℝ) ≠ 1) Λ hK hc).mp hvol)
  · rintro ⟨T,hT⟩
    rw [← div_eq_one_iff_eq (sq_pos_of_pos (vol_unitBall_pos n)).ne',
      ← volume_product hn hK,hT]
    exact product_ellipsoid hn T

/-- Blaschke–Santaló with its equality case, for an arbitrary Santaló point. -/
theorem blaschke_santalo_equality (hn : 2 ≤ n) (hs' : IsSantaloPoint K s) :
    let V := vol K * vol (polarBody (translate K (-s))
      (hasOriginInInterior_translate_neg ((santalo_iff hn).mp hs').1))
    V ≤ vol (unitBall n)^2 ∧
    (V = vol (unitBall n)^2 ↔ ∃ (T : E n ≃ₗ[ℝ] E n) (x : E n),
      K = translate (linearImage T.toLinearMap (unitBall n)) x) := by
  have hs := (santalo_iff hn).mp hs'
  have hc : IsCenter (-(n:ℝ)) (translate K (-s)) 0 := by
    refine ⟨hasOriginInInterior_translate_neg hs.1,?_⟩
    rw [neg_zero,translate_zero]
    exact hs.2
  have h := santalo_product hn hc
  have he := santalo_product_eq_iff hn hc
  rw [vol_translate] at h he
  refine ⟨h,fun hv ↦ ?_,fun hT ↦ he.mpr ?_⟩
  · obtain ⟨T,hT⟩ := he.mp hv
    exact ⟨T,s,by rw [← hT,translate_translate,neg_add_cancel,translate_zero]⟩
  · obtain ⟨T,x,hT⟩ := hT
    have hx : IsCenter (-(n:ℝ)) K x := by
      have hm := center_linearImage hn (symmetric_center (hasOriginInInterior_unitBall n)
        (isOriginSymmetric_unitBall n) (-(n:ℝ))) T
      have htx : translate K (-x) = linearImage T.toLinearMap (unitBall n) := by
        rw [hT,translate_translate,add_neg_cancel,translate_zero]
      refine ⟨mem_interior_of_hasOriginInInterior_translate_neg (by rw [htx]; exact hm.1),?_⟩
      rw [htx]
      simpa only [neg_zero,translate_zero] using hm.2
    have hsx := hs.unique hx (by linarith)
    exact ⟨T,by rw [hsx,hT,translate_translate,add_neg_cancel,translate_zero]⟩

end LpStability

