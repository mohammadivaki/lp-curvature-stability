import LpStability.EllipsoidProjection
import LpStability.EllipsoidDensity
import LpStability.EllipsoidRegularity
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Ellipsoid

variable {n : ℕ}



open ConvexBody

theorem near_of_hess {A : Sym n} {L : ConvexBody (E n)} {ε : ℝ}
    (hL : L.innerSupportFun = supQ A)
    (h : ∀ u : Sphere n, |supQ A u.val - 1| < ε ∧ ‖Hess A u.val - Hess 1 u.val‖ < ε) :
    Near L ε := by
  intro u
  rw [hL]
  refine ⟨(h u).1.le,fun v ↦ ?_⟩
  let V := (ℝ ∙ u.val)ᗮ
  have he : V.orthogonalProjectionOnto (Hess 1 u.val (v : E n)) = v := by
    change tangentialHessian (supQ 1) u.val v = v
    rw [supQ_id,tangentialHessian_norm_eq_id (mem_sphere_zero_iff_norm.mp u.property)]
    rfl
  change ‖V.orthogonalProjectionOnto (Hess A u.val (v : E n)) - v‖ ≤ _
  have hx := V.norm_orthogonalProjectionOnto_apply_le
    ((Hess A u.val - Hess 1 u.val) (v : E n))
  rw [sub_apply, map_sub, he] at hx
  refine hx.trans ?_
  have hi := (Hess A u.val - Hess 1 u.val).le_opNorm (v : E n)
  rw [sub_apply] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (h u).2.le (norm_nonneg _))

theorem smooth_of_near {A : Sym n} {L : ConvexBody (E n)} {ε : ℝ}
    (ha : ‖A-1‖ < 1) (hL : ∀ x, L.innerSupportFun x = Real.sqrt ⟪A x,x⟫)
    (h : Near L ε) (hε : ε ≤ 1/2) : L.IsSmoothStrictlyConvex := by
  have hs := smooth_sup ha hL
  refine ⟨hs, hs.of_le (by simp),?_⟩
  intro u v hv
  rw [← inner_tangentialHessian_eq]
  let w := tangentialHessian L.innerSupportFun u.val v
  have h1 := (real_inner_le_norm (v-w) v).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev v w).le.trans ((h u).2 v)) (norm_nonneg v))
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h1
  change 0 < ⟪w,v⟫
  nlinarith [mul_le_mul_of_nonneg_right hε (sq_nonneg ‖v‖),sq_pos_of_pos (norm_pos_iff.mpr hv)]

end LpStability.Ellipsoid

namespace LpStability

open Ellipsoid

/-- At p = −n, project the squared support onto quadratic forms.
The ellipsoid with this squared support removes the constant and degree-two modes. -/
theorem exists_ellipsoid {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : ConvexBody (E n)}, Near K δ →
      ∃ T : E n ≃ₗ[ℝ] E n, let L := linearImage T.toLinearMap (unitBall n)
        L.IsSmoothStrictlyConvex ∧ HasOriginInInterior L ∧ Near L ε ∧
        Spectral.ModeFree (-(n:ℝ)) (fun u ↦ (supportOnSphere K u ^2 - supportOnSphere L u ^2)/2) ∧
        (∃ c : ℝ, ∀ u, density (-(n:ℝ)) L u = c) := by
  obtain ⟨η,hη,h⟩ := close_hessian (show 0 < min ε (1/2:ℝ) by positivity) n
  obtain ⟨δ,hδ,hr⟩ := projected (show 0 < min η 1 by positivity) n
  refine ⟨min δ (n:ℝ),by positivity,?_⟩
  intro K hK
  obtain ⟨A,hs,ha,ho⟩ := hr (hK.mono (min_le_left _ _))
  obtain ⟨hηA,ha'⟩ := lt_min_iff.mp ha
  obtain ⟨T,hL⟩ := exists_body A hs ha'
  let L := linearImage T.toLinearMap (unitBall n)
  have he : L.innerSupportFun = supQ A := funext hL
  have hnear := near_of_hess he (h hηA)
  have hsm := smooth_of_near ha' hL hnear (min_le_right _ _)
  refine ⟨T,hsm,hasOriginInInterior_linearImage (hasOriginInInterior_unitBall n),
    hnear.mono (min_le_left _ _),?_,_,fun u ↦ density_eq hs ha' hL hsm.isC2Plus u⟩
  have hu (u : Sphere n) : supportOnSphere L u ^2 = quad n A u := by
    rw [supportOnSphere, supportFn_eq_innerSupportFun,he,supQ, Real.sq_sqrt]
    · rfl
    · exact (qpos A ha' (by
        intro hu
        have := mem_sphere_zero_iff_norm.mp u.property
        rw [hu,norm_zero] at this
        exact zero_ne_one this)).le
  change Spectral.ModeFree _ (fun u ↦ (supportOnSphere K u ^2 - supportOnSphere L u ^2)/2)
  simp only [hu]
  exact ho

end LpStability

