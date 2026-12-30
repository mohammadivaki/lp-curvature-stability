import LpStability.Curvature
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

open ConvexBody

/-- Uniform closeness of the support and of its matrix of principal radii.
These two bounds suffice in the local arguments. -/
def Near (K : ConvexBody (E n)) (δ : ℝ) : Prop :=
  ∀ x : Sphere n, |K.innerSupportFun x.val - 1| ≤ δ ∧
    ∀ v : (ℝ ∙ x.val)ᗮ, ‖tangentialHessian K.innerSupportFun x.val v - v‖ ≤ δ * ‖v‖

theorem Near.mono {δ ε : ℝ} (h : Near K δ) (he : δ ≤ ε) : Near K ε :=
  fun x ↦ ⟨(h x).1.trans he, fun v ↦ ((h x).2 v).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

namespace Spectral

def ModeFree {n : ℕ} (p : ℝ) (z : Sphere n → ℝ) : Prop :=
  ∀ (ℓ : ℕ), (ℓ = 0 ∨ (p = -(n:ℝ) ∧ ℓ = 2)) →
    ∀ P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ ℓ, avg (fun u ↦ MvPolynomial.sphereEval P u * z u) = 0


end Spectral
end LpStability

