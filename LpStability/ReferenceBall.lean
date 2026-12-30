import LpStability.InverseEstimate

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Topology

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ}

open ConvexBody

private theorem radius_fun {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (t • unitBall n).innerSupportFun = fun x ↦ t * ‖x‖ := by
  funext x
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg ht.le,
    ← innerSupportFun_eq_supportFun_toDual, ← supportFn_eq_innerSupportFun,supportFn_unitBall]

private theorem radius_value {t : ℝ} (ht : 0 < t) (u : Sphere n) :
    supportOnSphere (t • unitBall n) u = t := by
  rw [supportOnSphere_smul_body _ ht.le,supportOnSphere_unitBall,mul_one]

private theorem radius_hess {t : ℝ} (ht : 0 < t) (u : Sphere n) :
    tangentialHessian (t • unitBall n).innerSupportFun u.val = t • LinearMap.id := by
  have hu : u.val ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; norm_num)
  let f := fun y : E n ↦ ‖y‖
  have hg : gradient (t • unitBall n).innerSupportFun =ᶠ[𝓝 u.val] t • gradient f := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hu] with x hx
    rw [radius_fun ht]
    have hd : DifferentiableAt ℝ f x := (contDiffAt_norm ℝ (n := 2) hx).differentiableAt (by simp)
    change gradient (fun y ↦ t*f y) x = t • gradient f x
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_smul]
      exact hd.hasGradientAt.hasFDerivAt.const_mul t)).gradient
  have hd : DifferentiableAt ℝ (gradient f) u.val := by
    have hc : ContDiffAt ℝ 2 f u.val := contDiffAt_norm ℝ hu
    exact (InnerProductSpace.toDual ℝ (E n)).symm.differentiableAt.comp u.val
      ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have hf : fderiv ℝ (gradient (t • unitBall n).innerSupportFun) u.val =
      t • fderiv ℝ (gradient f) u.val :=
    hg.fderiv_eq.trans (hd.hasFDerivAt.const_smul t).fderiv
  ext v
  have hv := congrArg Subtype.val (LinearMap.congr_fun
    (tangentialHessian_norm_eq_id (mem_sphere_zero_iff_norm.mp u.property)) v)
  rw [coe_tangentialHessian_apply] at hv ⊢
  rw [hf,smul_apply,map_smul,hv]; rfl

private theorem radius_near {t ε : ℝ} (ht : 0 < t) (ht' : |t-1| ≤ ε) :
    Near (t • unitBall n) ε := by
  intro u
  have h1 : (t • unitBall n).innerSupportFun u.val = t := radius_value ht u
  rw [h1,radius_hess ht]
  refine ⟨ht',fun v ↦ ?_⟩
  change ‖t • v - v‖ ≤ _
  rw [show t • v - v = (t-1) • v by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht' (norm_nonneg _)

private theorem radius_density {t : ℝ} (ht : 0 < t) (n : ℕ) (p : ℝ) :
    ∃ c : ℝ, ∀ u, density p (t • unitBall n) u = c := by
  refine ⟨t^(1-p)*t^(n-1),fun u ↦ ?_⟩
  have hu : u.val ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; norm_num)
  have he := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u.val)
  rw [finrank_span_singleton hu,show Module.finrank ℝ (E n) = n by simp [E]] at he
  rw [density,radius_value ht,gaussCurvature_def,radius_hess ht,inv_inv,LinearMap.det_smul,
    show Module.finrank ℝ (ℝ ∙ u.val)ᗮ = n-1 by omega, LinearMap.det_id,mul_one]

private theorem reference_mean (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (he : avg (fun u ↦ supportOnSphere K u ^ 2) = t^2)
    (hp : -(n:ℝ) < p) : aligned p K (t • unitBall n) := by
  intro ℓ hℓ P hP
  have h0 : ℓ = 0 := hℓ.resolve_right (fun h ↦ hp.ne h.1.symm)
  subst ℓ
  have hz := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
  have hu (u : Sphere n) : MvPolynomial.sphereEval P u = P.coeff 0 := by
    rw [MvPolynomial.sphereEval_apply,hz]; simp
  have hf : Continuous (fun u ↦ supportOnSphere K u^2) := (continuous_supportOnSphere K).pow 2
  simp only [hu,radius_value ht,avg_mul,div_eq_inv_mul]
  rw [avg_sub hf continuous_const,avg_const hn,he,sub_self,mul_zero,mul_zero]

/-- For −n < p the reference body is the ball with the same second support moment. -/
theorem exists_reference_ball (hn : 2 ≤ n) (hp : -(n:ℝ) < p) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hk : Near K ε) :
    ∃ t : ℝ, 0 < t ∧ (t • unitBall n).IsSmoothStrictlyConvex ∧ Near (t • unitBall n) ε ∧
      aligned p K (t • unitBall n) ∧ (∃ c : ℝ, ∀ u, density p (t • unitBall n) u = c) := by
  let m := avg (fun u ↦ supportOnSphere K u ^ 2)
  have hc : Continuous (fun u ↦ supportOnSphere K u^2) := (continuous_supportOnSphere K).pow 2
  have hb (u : Sphere n) : (1-ε)^2 ≤ supportOnSphere K u^2 ∧ supportOnSphere K u^2 ≤ (1+ε)^2 := by
    have hu : |supportOnSphere K u - 1| ≤ ε := (hk u).1
    obtain ⟨hl,hh⟩ := abs_le.mp hu
    exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) 2,
      pow_le_pow_left₀ (by linarith) (by linarith) 2⟩
  have hl : (1-ε)^2 ≤ m := (avg_const hn _).ge.trans
    (avg_mono continuous_const hc (fun u ↦ (hb u).1))
  have hh : m ≤ (1+ε)^2 := (avg_mono hc continuous_const (fun u ↦ (hb u).2)).trans
    (avg_const hn _).le
  have ht := Real.sqrt_le_sqrt hl
  have ht' := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (by linarith)] at ht ht'
  have ht0 : 0 < Real.sqrt m := by linarith
  have hs : (unitBall n).IsSmoothStrictlyConvex := by
    constructor
    · rw [show (unitBall n).innerSupportFun = fun x ↦ ‖x‖ by
        funext x; rw [← supportFn_eq_innerSupportFun,supportFn_unitBall]]
      exact fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
    · exact IsC2Plus.closedBall 0 zero_lt_one
  exact ⟨_,ht0,hs.smul ht0,radius_near ht0 (abs_le.mpr ⟨by linarith, by linarith⟩),
    reference_mean hn ht0 (Real.sq_sqrt (le_trans (sq_nonneg _) hl)).symm hp,
    radius_density ht0 n p⟩

end LpStability
