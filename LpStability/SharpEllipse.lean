import LpStability.Global

/-!
# Sharpness in Theorem 3.2(1)

We use the ellipses with semiaxes a and 1/a. Their areas equal π.
The mean width excess is at most (a − 1)² by the second moments
of spherical measure.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology symmDiff

namespace LpStability.Sharp

variable {a b t s : ℝ} {K : ConvexBody (E 2)}

def diagonal (a b : ℝ) : E 2 →ₗ[ℝ] E 2 := Matrix.toEuclideanLin !![a,0;0,b]

def ellipse (a : ℝ) : ConvexBody (E 2) := linearImage (diagonal a a⁻¹) (unitBall 2)

theorem det_diag (a b : ℝ) : LinearMap.det (diagonal a b) = a*b := by
  simp [diagonal,Matrix.toEuclideanLin,LinearMap.det_toLpLin,Matrix.det_fin_two]

theorem diag₀ (a b : ℝ) (x : E 2) : diagonal a b x 0 = a * x 0 := by
  simp [diagonal,Matrix.toEuclideanLin,Matrix.toLpLin_apply,
    dotProduct,Fin.sum_univ_two]

theorem diag₁ (a b : ℝ) (x : E 2) : diagonal a b x 1 = b * x 1 := by
  simp [diagonal,Matrix.toEuclideanLin,Matrix.toLpLin_apply,
    dotProduct,Fin.sum_univ_two]

theorem norm_sq (x : E 2) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

theorem ellipse_vol (ha : 0 < a) : vol (ellipse a) = vol (unitBall 2) :=
  vol_linearImage_of_det_eq_one ((det_diag a _).trans (mul_inv_cancel₀ ha.ne')) _

theorem ellipse_origin (ha : 0 < a) : HasOriginInInterior (ellipse a) := by
  have hd : LinearMap.det (diagonal a a⁻¹) ≠ 0 := by rw [det_diag]; positivity
  exact hasOriginInInterior_linearImage (A := LinearMap.equivOfDetNeZero _ hd)
    (hasOriginInInterior_unitBall 2)

private theorem ellipse_support (a : ℝ) (u : Sphere 2) :
    supportOnSphere (ellipse a) u = ‖diagonal a a⁻¹ u.val‖ := by
  let T := diagonal a a⁻¹
  have hh (x : E 2) : ⟪T x,u.val⟫ = ⟪x,T u.val⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
      Fin.sum_univ_two,T,diag₀,diag₁]
    ring
  change supportFn (linearImage T (unitBall 2)) u.val = ‖T u.val‖
  rw [← supportFn_unitBall]
  apply le_antisymm
  · rw [supportFn_le_iff]
    rintro _ ⟨x,hx,rfl⟩
    rw [hh]
    exact inner_le_supportFn hx _
  · obtain ⟨x,hx,he⟩ := exists_mem_supportFn_eq (unitBall 2) (T u.val)
    have h := inner_le_supportFn (K := linearImage T (unitBall 2)) (x := T x)
      ⟨x,hx,rfl⟩ u.val
    rwa [hh,he] at h

private theorem coord_moment (i : Fin 2) :
    avg (fun u : Sphere 2 ↦ (u.val i)^2) = 1/2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h := Negative.second_moment (e i)
  rw [e.orthonormal.1 i,one_pow] at h
  simpa [e] using h

theorem width_bound (ht : 0 < t) : width 1 (ellipse (1+t)) ≤ 1 + t^2 := by
  let a := 1+t
  have ha : 0 < a := by unfold a; positivity
  have hc (i : Fin 2) : Continuous (fun u : Sphere 2 ↦ u.val i ^ 2) := by fun_prop
  have hs : avg (fun u ↦ supportOnSphere (ellipse a) u ^ 2) =
      a^2 * (1/2) + (a⁻¹)^2 * (1/2) := by
    simp only [ellipse_support,norm_sq,diag₀,diag₁,mul_pow]
    rw [avg_add (f := fun u : Sphere 2 ↦ a^2 * u.val 0 ^2)
      (g := fun u ↦ (a⁻¹)^2 * u.val 1 ^2)
      (continuous_const.mul (hc _)) (continuous_const.mul (hc _)),avg_mul,avg_mul,
      coord_moment,coord_moment]
  have h : avg (fun u ↦ 2 * supportOnSphere (ellipse a) u) ≤
      avg (fun u ↦ supportOnSphere (ellipse a) u ^ 2 + 1) := by
    have hc' := continuous_supportOnSphere (ellipse a)
    exact avg_mono (continuous_const.mul hc') ((hc'.pow 2).add continuous_const)
      (fun u ↦ by linarith [sq_nonneg (supportOnSphere (ellipse a) u - 1)])
  rw [avg_mul,avg_add (f := fun u ↦ supportOnSphere (ellipse a) u ^ 2)
    ((continuous_supportOnSphere _).pow 2) continuous_const,avg_const le_rfl,hs] at h
  have hu : (a - a⁻¹)^2 ≤ (2*t)^2 := by
    apply pow_le_pow_left₀
    · have h1 : 1 ≤ a := by unfold a; linarith
      exact sub_nonneg.mpr ((inv_le_one_of_one_le₀ h1).trans h1)
    · rw [sub_le_comm,← one_div,le_div_iff₀ ha]
      unfold a; nlinarith
  have he : a^2 + (a⁻¹)^2 ≤ 2 + (2*t)^2 := by
    linarith only [hu,mul_inv_cancel₀ ha.ne']
  refine (width_le_powerMean (ellipse_origin ha) le_rfl).trans ?_
  simp only [powerMean,Real.rpow_one]
  change avg (supportOnSphere (ellipse a)) ≤ _
  linarith

end LpStability.Sharp


