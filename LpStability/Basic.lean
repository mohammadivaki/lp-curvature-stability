import Mathlib
import CurvatureImageIterations.ConvexGeometry.BlaschkeSantalo
import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge
import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

def avg (f : Sphere n → ℝ) : ℝ :=
  (∫ u, f u ∂sphereMeasure n) / (sphereMeasure n).real univ

def powerMean (p : ℝ) (K : ConvexBody (E n)) : ℝ :=
  avg (fun u ↦ supportOnSphere K u ^ p)

def IsCenter (p : ℝ) (K : ConvexBody (E n)) (e : E n) : Prop :=
  e ∈ interior (K : Set (E n)) ∧
  SatisfiesCentroidCond p (PosContSphere.one n) (translate K (-e))

def delta (K : ConvexBody (E n)) (r : ℝ) : ℝ :=
  Real.sqrt (avg fun u ↦ (supportOnSphere K u - r)^2)

def density (p : ℝ) (K : ConvexBody (E n)) (u : Sphere n) : ℝ :=
  supportOnSphere K u ^ (1-p) * (K.gaussCurvature u)⁻¹

def ratio (p : ℝ) (K : ConvexBody (E n)) : ℝ :=
  (⨆ u, density p K u) / (⨅ u, density p K u)

def normalized (K : ConvexBody (E n)) : ConvexBody (E n) :=
  (vol (unitBall n) / vol K) ^ (1 / (n:ℝ)) • K

/-- Definition 2.1, including the mean width at p = 1. -/
def width (p : ℝ) (K : ConvexBody (E n)) : ℝ :=
  if 1 ≤ p ∨ p < 0 then
    ⨅ x : interior (K : Set (E n)), powerMean p (translate K (-x.val))
  else if p = 0 then
    ⨆ x : interior (K : Set (E n)), avg (fun u ↦ Real.log (supportOnSphere (translate K (-x.val)) u))
  else
    ⨆ x : interior (K : Set (E n)), powerMean p (translate K (-x.val))

end LpStability
