import LpStability.Basic
import PaperLib.Geometry.Convex.NonSymmetricJohn

noncomputable section

open CurvatureImageIterations Metric Set
open scoped RealInnerProductSpace Pointwise

namespace LpStability.Planar

/-- John's theorem gives a common inner and outer disk after an affine
change of coordinates, without any symmetry assumption. -/
theorem exists_sandwich :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {K : ConvexBody (E 2)}, HasOriginInInterior K →
      ∃ (T : E 2 ≃ₗ[ℝ] E 2) (x : E 2),
        unitBall 2 ≤ translate (linearImage T.toLinearMap K) x ∧
        translate (linearImage T.toLinearMap K) x ≤ R • unitBall 2 := by
  refine ⟨2,by norm_num,?_⟩
  intro K hK
  obtain ⟨e,hi,ho,_⟩ :=
    Convex.exists_affineEquiv_john_ellipsoid K.convex K.isCompact ⟨0,hK⟩
  have he (z : E 2) : e z = e.linear z + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd 0 z
  have he' : (translate (linearImage e.linear.toLinearMap K) (e 0) : Set (E 2)) =
      e '' (K : Set (E 2)) := by
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,he z⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e.linear z,⟨z,hz,rfl⟩,(he z).symm⟩
  refine ⟨e.linear,e 0,?_,?_⟩
  · change closedBall (0 : E 2) 1 ⊆ (translate (linearImage e.linear.toLinearMap K) (e 0) : Set (E 2))
    rwa [he']
  · apply le_iff_supportOnSphere_le.mpr
    intro u
    rw [supportOnSphere_smul_body _ (by norm_num : (0:ℝ) ≤ 2),supportOnSphere_unitBall,mul_one]
    apply (subset_closedBall_iff_supportOnSphere_le (by norm_num : (0:ℝ) ≤ 2)).mp _ u
    rw [he']
    simpa only [E,finrank_euclideanSpace_fin,Nat.cast_ofNat] using ho

end LpStability.Planar
