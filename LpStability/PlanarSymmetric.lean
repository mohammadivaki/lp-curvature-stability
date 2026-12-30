import LpStability.PlanarWidthGap
import LpStability.PlanarLocal

/-!
# The symmetric planar estimate

Normalize the mean support to one. The width estimate places K between
concentric disks of radii 1 − d and 1 + d, where d is the square root
of the isoperimetric deficit.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace Pointwise

namespace LpStability.Planar

open Urysohn

variable {K : ConvexBody (E 2)}

theorem symmetric_image (hs : IsOriginSymmetric K) (T : E 2 ≃ₗ[ℝ] E 2) :
    IsOriginSymmetric (linearImage T.toLinearMap K) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨-x,hs _ hx,map_neg _ _⟩

theorem symmetric_distance (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (h : 1 - score K ≤ 1 / 4) :
    BanachMazur K (unitBall 2) ≤ 1 + 4 * Real.sqrt (1 - score K) := by
  let L := (mean K)⁻¹ • K
  have hm := mean_pos h0
  have hi := inv_pos.mpr hm
  have hL : HasOriginInInterior L := hasOriginInInterior_smul hi h0
  have hLs : IsOriginSymmetric L := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,hs _ hx,smul_neg _ _⟩
  have hLm : mean L = 1 := by
    have hh : mean L = (mean K)⁻¹ * mean K := by
      change avg (supportOnSphere L) = (mean K)⁻¹ * avg (supportOnSphere K)
      rw [← avg_mul]
      exact congrArg avg (funext fun u ↦ supportOnSphere_smul_body _ hi.le u)
    exact hh.trans (inv_mul_cancel₀ hm.ne')
  have hv : vol L / vol (unitBall 2) = score K := by
    unfold L
    rw [vol_smul_of_nonneg hi.le,score,inv_pow]
    ring
  let d := Real.sqrt (1 - score K)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd' : d ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have he (u) : 1-d ≤ supportOnSphere L u ∧ supportOnSphere L u ≤ 1+d := by
    have hu := width_gap hL hLs hLm u
    rw [hv] at hu
    have hab : |supportOnSphere L u - 1| ≤ d :=
      (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hu)
    exact ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩
  have hp : 0 < 1-d := by linarith
  rw [← bm_scale K hi]
  refine (banachMazur_le_unitBall hp (by linarith) he).trans ?_
  rw [div_le_iff₀ hp]
  change 1 + d ≤ (1 + 4*d) * (1-d)
  nlinarith

end LpStability.Planar
