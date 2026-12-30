import LpStability.EllipsoidModes
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Ellipsoid

variable {n : ℕ}



open ContinuousLinearMap

theorem qpos (A : Sym n) (ha : ‖A - 1‖ < 1) {x : E n} (hx : x ≠ 0) :
    0 < ⟪A x,x⟫ := by
  have hx' := norm_pos_iff.mpr hx
  have h := (real_inner_le_norm ((1-A) x) x).trans
    (mul_le_mul_of_nonneg_right ((1-A).le_opNorm x) hx'.le)
  rw [norm_sub_rev, sub_apply, show (1 : Sym n) x = x by rfl, inner_sub_left, real_inner_self_eq_norm_sq] at h
  nlinarith [mul_lt_mul_of_pos_right ha (sq_pos_of_pos hx')]

private theorem factor (A : Sym n) (hs : adjoint A = A) (ha : ‖A - 1‖ < 1) :
    ∃ D : E n →ₗ[ℝ] E n, ∀ x, ‖D x‖^2 = ⟪A x,x⟫ := by
  have hsymm : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪A x,y⟫ = ⟪x,A y⟫
    simpa only [hs] using adjoint_inner_left A y x
  have hn : Module.finrank ℝ (E n) = n := by simp [E]
  let b := hsymm.eigenvectorBasis hn
  let c := hsymm.eigenvalues hn
  have he (i : Fin n) : A (b i) = c i • b i := by
    exact hsymm.apply_eigenvectorBasis hn i
  have hp (i : Fin n) : 0 ≤ c i := by
    have hu := qpos A ha (b.orthonormal.ne_zero i)
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow,mul_one] at hu
    exact hu.le
  let D : E n →ₗ[ℝ] E n :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ Real.sqrt (c i) * ⟪b i,x⟫
      map_add' := by intro x y; ext i; simp [inner_add_right,mul_add]
      map_smul' := by intro a x; ext i; simp [inner_smul_right,mul_left_comm] }
  refine ⟨D,fun x ↦ ?_⟩
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← b.sum_inner_mul_inner (A x) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ⟪A x,b i⟫ = ⟪x,A (b i)⟫ := hsymm x (b i)
  rw [hi,he,inner_smul_right,real_inner_comm (b i) x]
  change ⟪(Real.sqrt (c i) * ⟪b i,x⟫), (Real.sqrt (c i) * ⟪b i,x⟫)⟫ = _
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hp i)]
  ring

private theorem image_support (D : E n →ₗ[ℝ] E n) (u : E n) :
    (linearImage (LinearMap.adjoint D) (unitBall n)).innerSupportFun u = ‖D u‖ := by
  rw [← supportFn_eq_innerSupportFun, ← supportFn_unitBall, supportFn, supportFn]
  congr 1; ext t
  simp only [Set.mem_image, coe_linearImage]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (LinearMap.adjoint_inner_left D u x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨LinearMap.adjoint D x, ⟨x, hx, rfl⟩, LinearMap.adjoint_inner_left D u x⟩

theorem exists_body (A : Sym n) (hs : adjoint A = A) (ha : ‖A - 1‖ < 1) :
    ∃ T : E n ≃ₗ[ℝ] E n, ∀ x, (linearImage T.toLinearMap (unitBall n)).innerSupportFun x =
      Real.sqrt ⟪A x,x⟫ := by
  obtain ⟨D,hD⟩ := factor A hs ha
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro x hx
    by_contra h
    have := qpos A ha h
    rw [← hD, hx, norm_zero] at this
    norm_num at this
  have sur := LinearMap.surjective_of_injective hi
  have hi' : Function.Injective (LinearMap.adjoint D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := sur x
    have h := LinearMap.adjoint_inner_left D y x
    rw [hx,hy,inner_zero_left] at h
    exact inner_self_eq_zero.mp h.symm
  refine ⟨LinearEquiv.ofBijective _ ⟨hi',LinearMap.surjective_of_injective hi'⟩,fun x ↦ ?_⟩
  change (linearImage (LinearMap.adjoint D) (unitBall n)).innerSupportFun x = _
  rw [image_support,← hD,Real.sqrt_sq (norm_nonneg _)]

end LpStability.Ellipsoid

