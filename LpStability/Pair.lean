import LpStability.InverseEstimate
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


open ConvexBody

variable {d : ℕ}

abbrev Body (d : ℕ) := ConvexBody (E (d+2))

def pair (K L : Body d) (X : Fin d → Body d) : ℝ :=
  (mixedVolume (Fin.cons K (Fin.cons K X)) + mixedVolume (Fin.cons L (Fin.cons L X)) -
    2*mixedVolume (Fin.cons K (Fin.cons L X))) / vol (unitBall (d+2))

def ms (K L : ConvexBody (E n)) :=
  avg (fun u ↦ (supportOnSphere K u-supportOnSphere L u)^2)

theorem ms_nonneg (K L : ConvexBody (E n)) : 0 ≤ ms K L :=
  avg_nn fun _ ↦ sq_nonneg _

end LpStability

