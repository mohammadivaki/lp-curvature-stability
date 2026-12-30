import LpStability.Near
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Ellipsoid

variable {n : ℕ}

abbrev Sym (n : ℕ) := E n →L[ℝ] E n

open MvPolynomial

/-- Restrictions to the sphere of quadratic forms. -/
def quad (n : ℕ) : Sym n →ₗ[ℝ] C(Sphere n, ℝ) where
  toFun A := ⟨fun u ↦ ⟪A u.val, u.val⟫, by fun_prop⟩
  map_add' A B := by ext u; simp [inner_add_left]
  map_smul' c A := by ext u; simp [real_inner_smul_left]

@[simp] theorem quad_apply (A : Sym n) (u : Sphere n) : quad n A u = ⟪A u.val, u.val⟫ := rfl

theorem quad_id (u : Sphere n) : quad n 1 u = 1 := by
  simp [mem_sphere_zero_iff_norm.mp u.property]

private def coord (i j : Fin n) : Sym n :=
  (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight (EuclideanSpace.single j (1 : ℝ))

private theorem coord_apply (i j : Fin n) (u : Sphere n) :
    quad n (coord i j) u = u.val i * u.val j := by
  simp [coord,real_inner_smul_left]

theorem low_modes {ℓ : ℕ} (hℓ : ℓ = 0 ∨ ℓ = 2)
    {P : MvPolynomial (Fin n) ℝ} (hP : P.IsHomogeneous ℓ) :
    ∃ A : Sym n, sphereEval P = quad n A := by
  rcases hℓ with rfl|rfl
  · have h := hP
    rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at h
    refine ⟨P.coeff 0 • 1, ?_⟩
    ext u
    rw [sphereEval_apply, h, map_smul]
    simp
  · let c (i j : Fin n) : ℝ := (pderiv j (pderiv i P)).coeff 0
    have hc (i j : Fin n) : pderiv j (pderiv i P) = C (c i j) := by
      have hd : (pderiv j (pderiv i P)).IsHomogeneous 0 := hP.pderiv.pderiv
      rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hd
      exact hd
    have h1 (i : Fin n) : pderiv i P = ∑ j : Fin n, X j * C (c i j) := by
      have hi : (pderiv i P).IsHomogeneous 1 := hP.pderiv
      simpa only [hc,one_smul] using hi.sum_X_mul_pderiv.symm
    refine ⟨(2:ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin n, c i j • coord i j, ?_⟩
    ext u
    have h := congrArg (eval (fun i ↦ u.val i)) hP.sum_X_mul_pderiv
    simp only [h1,map_sum,map_mul,eval_X,eval_C,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat] at h
    rw [sphereEval_apply,map_smul,smul_apply,smul_eq_mul,← div_eq_inv_mul]
    apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2
    change (eval (fun i ↦ u.val i) P) * 2 = _
    rw [mul_comm,← h]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,
      coord_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end LpStability.Ellipsoid

