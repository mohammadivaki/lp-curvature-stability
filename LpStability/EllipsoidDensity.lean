import LpStability.EllipsoidBody
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Ellipsoid

variable {n : ℕ}



open ContinuousLinearMap InnerProductSpace ConvexBody
open scoped ContDiff Gradient

variable {A : Sym n} {K : ConvexBody (E n)}

theorem smooth_sup (ha : ‖A - 1‖ < 1)
    (hK : ∀ x, K.innerSupportFun x = Real.sqrt ⟪A x,x⟫) :
    ContDiffOn ℝ ∞ K.innerSupportFun ({0}ᶜ : Set (E n)) := by
  rw [funext hK]
  intro x hx
  have hd : ContDiffAt ℝ ∞ (fun y ↦ ⟪A y,y⟫) x :=
    A.contDiff.contDiffAt.inner ℝ contDiffAt_id
  exact (hd.sqrt (qpos A ha hx).ne').contDiffWithinAt

theorem grad_quad (hs : adjoint A = A) (ha : ‖A - 1‖ < 1)
    (hK : ∀ x, K.innerSupportFun x = Real.sqrt ⟪A x,x⟫) :
    (fun x ↦ K.innerSupportFun x • gradient K.innerSupportFun x) = A := by
  funext x
  by_cases hx : x = 0
  · simp [hx,hK]
  have hc : DifferentiableAt ℝ K.innerSupportFun x :=
    ((smooth_sup ha hK).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have he : K.innerSupportFun * K.innerSupportFun = fun y ↦ ⟪A y,y⟫ := by
    funext y
    rw [Pi.mul_apply, hK, ← sq, Real.sq_sqrt]
    by_cases hy : y = 0
    · simp [hy]
    exact (qpos A ha hy).le
  apply ext_inner_right ℝ
  intro y
  have hh := congrArg (fun f : E n → ℝ ↦ fderiv ℝ f x y) he
  change fderiv ℝ (K.innerSupportFun * K.innerSupportFun) x y =
      fderiv ℝ (fun z ↦ ⟪A z,z⟫) x y at hh
  rw [fderiv_mul hc hc,add_apply,smul_apply,
    smul_eq_mul] at hh
  have hh' := fderiv_inner_apply ℝ (A.differentiableAt (x := x)) differentiableAt_id y
  rw [A.fderiv,fderiv_id,ContinuousLinearMap.id_apply,id_eq] at hh'
  replace hh := hh.trans hh'
  have hi := adjoint_inner_left A x y
  rw [hs,real_inner_comm (A x) y] at hi
  rw [real_inner_smul_left, inner_gradient_left]
  linarith

theorem density_eq (hs : adjoint A = A) (ha : ‖A - 1‖ < 1)
    (hK : ∀ x, K.innerSupportFun x = Real.sqrt ⟪A x,x⟫) (hc : K.IsC2Plus)
    (u : Sphere n) : density (-(n:ℝ)) K u = LinearMap.det A.toLinearMap := by
  have he := hc.det_fderiv_innerSupportFun_smul_gradient u
  rw [grad_quad hs ha hK,A.fderiv, show Module.finrank ℝ (E n) = n by simp [E]] at he
  rw [density, he,div_eq_mul_inv,sub_neg_eq_add, add_comm, ← Nat.cast_add_one,Real.rpow_natCast]
  rw [supportOnSphere, supportFn_eq_innerSupportFun]

end LpStability.Ellipsoid

