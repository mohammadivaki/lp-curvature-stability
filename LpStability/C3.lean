import LpStability.Near
import TauCeti.Analysis.Calculus.Gradient

/-!
# The local C³ hypothesis

We use the maximum of the suprema of the norms of the derivatives of
orders zero to three of the degree-one homogeneous extension to ℝⁿ ∖ {0},
evaluated on the unit sphere.
-/

noncomputable section

open CurvatureImageIterations Metric ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise Gradient

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {δ : ℝ}

def C3Close (K : ConvexBody (E n)) (δ : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 3 → ∀ u : Sphere n,
    ‖iteratedFDeriv ℝ j (fun x ↦ K.innerSupportFun x - ‖x‖) u.val‖ ≤ δ

private theorem tangential_error (h : C3Close K δ) (hK : K.IsSmoothStrictlyConvex)
    (u : Sphere n) (v w : (ℝ ∙ u.val)ᗮ) :
    ⟪tangentialHessian K.innerSupportFun u.val v - v, w⟫ ≤ δ * (‖v‖ * ‖w‖) := by
  let f := K.innerSupportFun - (fun x : E n ↦ ‖x‖)
  have hu := norm_eq_of_mem_sphere u
  have hx : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hf : ContDiffAt ℝ ((2:ℕ) : ℕ∞ω) K.innerSupportFun u.val :=
    hK.isC2Plus.1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  have hg : ContDiffAt ℝ ((2:ℕ) : ℕ∞ω) (fun x : E n ↦ ‖x‖) u.val :=
    contDiffAt_id.norm ℝ hx
  have he : ⟪tangentialHessian K.innerSupportFun u.val v - v, w⟫ =
      iteratedFDeriv ℝ 2 f u.val ![(v : E n), (w : E n)] := by
    have hi : ⟪v,w⟫ = ⟪tangentialHessian (fun x : E n ↦ ‖x‖) u.val v,w⟫ := by
      rw [tangentialHessian_norm_eq_id hu]
      rfl
    unfold f
    rw [inner_sub_left,hi,inner_tangentialHessian_eq,inner_tangentialHessian_eq,
      TauCeti.inner_fderiv_gradient,TauCeti.inner_fderiv_gradient,
      iteratedFDeriv_sub_apply hf hg]
    rfl
  rw [he]
  have hb := (iteratedFDeriv ℝ 2 f u.val).le_opNorm ![(v : E n), (w : E n)]
  rw [Fin.prod_univ_two] at hb
  exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right
    (h 2 (by decide) u) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))

theorem C3Close.near (h : C3Close K δ) (hK : K.IsSmoothStrictlyConvex) : Near K δ := by
  intro u
  have h0 := h 0 (by decide) u
  rw [norm_iteratedFDeriv_zero,norm_eq_of_mem_sphere u,Real.norm_eq_abs] at h0
  refine ⟨h0,?_⟩
  intro v
  let w := tangentialHessian K.innerSupportFun u.val v - v
  have hw := tangential_error h hK u v w
  change ⟪w,w⟫ ≤ _ at hw
  rw [real_inner_self_eq_norm_sq,sq,← mul_assoc] at hw
  change ‖w‖ ≤ δ * ‖v‖
  by_cases hz : w = 0
  · rw [hz,norm_zero]
    exact mul_nonneg ((abs_nonneg _).trans h0) (norm_nonneg _)
  exact le_of_mul_le_mul_right hw (norm_pos_iff.mpr hz)

end LpStability

