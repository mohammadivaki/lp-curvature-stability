import LpStability.EllipsoidModes
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Ellipsoid

variable {n : ℕ}



private theorem inner_eq (f g : C(Sphere n, ℝ)) :
    ⟪ContinuousMap.toLp 2 (sphereMeasure n) ℝ f, ContinuousMap.toLp 2 (sphereMeasure n) ℝ g⟫ =
      ∫ u, f u * g u ∂sphereMeasure n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (sphereMeasure n),
    g.coeFn_toAEEqFun (sphereMeasure n)] with u h₁ h₂
  simp [h₁,h₂,mul_comm]

set_option maxHeartbeats 850000 in
/-- The orthogonal projection on the space of quadratic forms on the sphere
lifts to a continuous map from continuous data to operators. -/
theorem projection (n : ℕ) :
    ∃ r : C(Sphere n, ℝ) → Sym n, Continuous r ∧ r 0 = 0 ∧
      ∀ (f : C(Sphere n, ℝ)) (B : Sym n),
        ∫ u, quad n B u * (f u - quad n (r f) u) ∂sphereMeasure n = 0 := by
  let t := ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure n) ℝ
  let S := t.toLinearMap.comp (quad n)
  let V := LinearMap.range S
  have : FiniteDimensional ℝ V := by unfold V; infer_instance
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hs : LinearMap.range S.rangeRestrict = ⊤ := by
    refine LinearMap.range_eq_top.mpr ?_
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,h⟩ := S.rangeRestrict.exists_rightInverse_of_surjective hs
  let r (f : C(Sphere n, ℝ)) := s (V.orthogonalProjectionOnto (t f))
  refine ⟨r,s.continuous_of_finiteDimensional.comp
    (V.orthogonalProjectionOnto.continuous.comp t.continuous), by simp [r],?_⟩
  intro f B
  have hproj : V.starProjection (t f) = S (r f) := by
    rw [Submodule.starProjection_apply]
    have he := DFunLike.congr_fun h (V.orthogonalProjectionOnto (t f))
    exact (congrArg Subtype.val he).symm
  have ho := (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal (t f))
    (S B) (LinearMap.mem_range_self S B)
  rw [hproj] at ho
  change ⟪t (quad n B), t f - t (quad n (r f))⟫ = 0 at ho
  rw [← map_sub] at ho
  exact (inner_eq (quad n B) (f - quad n (r f))).symm.trans ho

open ContinuousLinearMap

def sym (A : Sym n) : Sym n := (2:ℝ)⁻¹ • (A + adjoint A)

theorem sym_self (A : Sym n) : adjoint (1 + sym A) = 1 + sym A := by
  simp [sym,add_comm]

theorem sym_apply (A : Sym n) (u : Sphere n) : quad n (1 + sym A) u = 1 + quad n A u := by
  rw [map_add,_root_.add_apply,quad_id]
  simp only [quad_apply,sym,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    adjoint_inner_left,real_inner_comm u.val (A u.val)]
  ring

theorem projected {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : ConvexBody (E n)}, Near K δ →
      ∃ A : Sym n, adjoint A = A ∧ ‖A - 1‖ < η ∧
        Spectral.ModeFree (-(n:ℝ)) (fun u ↦ (supportOnSphere K u ^2 - quad n A u)/2) := by
  obtain ⟨r, hr, h0, h⟩ := projection n
  have hc : Continuous (fun f ↦ sym (r f)) := (continuous_const (y := (2:ℝ)⁻¹)).smul (hr.add (adjoint.continuous.comp hr))
  obtain ⟨a,ha,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) η hη
  refine ⟨min 1 (a/4), by positivity, ?_⟩
  intro K hK
  let f : C(Sphere n, ℝ) :=
    ⟨fun u ↦ supportOnSphere K u ^ 2 - 1, ((continuous_supportOnSphere K).pow 2).sub continuous_const⟩
  have hfa : dist f 0 < a := by
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ 3*(a/4))).mpr ?_) (by linarith)
    intro u
    change ‖supportOnSphere K u ^ 2 - 1‖ ≤ _
    have h1 : |supportOnSphere K u - 1| ≤ min 1 (a/4) := (hK u).1
    have hu := abs_le.mp (le_min_iff.mp h1).1
    rw [Real.norm_eq_abs, show supportOnSphere K u ^2 - 1 =
      (supportOnSphere K u+1)*(supportOnSphere K u-1) by ring,abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
      (le_min_iff.mp h1).2 (abs_nonneg _) (by norm_num)
  refine ⟨1 + sym (r f), sym_self _, ?_, ?_⟩
  · have hh := hδ hfa
    rw [add_sub_cancel_left]
    have hh0 : sym (r 0) = 0 := by rw [h0,sym,map_zero,add_zero]; ext x i; simp
    simpa only [hh0,dist_zero_right] using hh
  intro ℓ hℓ P hP
  obtain ⟨B,hB⟩ := low_modes (hℓ.imp_right And.right)
    (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  have hfunc : (fun u ↦ MvPolynomial.sphereEval P u *
      ((supportOnSphere K u ^2 - quad n (1 + sym (r f)) u)/2)) =
      (fun u ↦ (quad n B u * (f u - quad n (r f) u))/2) := by
    funext u
    rw [hB,sym_apply]
    change _ = (quad n B u * ((supportOnSphere K u^2 - 1) - _))/2
    ring
  rw [hfunc, avg, integral_div, h f B, zero_div, zero_div]

end LpStability.Ellipsoid

