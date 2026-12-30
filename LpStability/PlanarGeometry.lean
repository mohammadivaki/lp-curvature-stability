import LpStability.PlanarComparison

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

open ConvexBody
namespace LpStability.Planar

variable {K : ConvexBody (E 2)} {m M : ℝ}

def gram (x v : E 2) := ⟪x,x⟫ * ⟪v,v⟫ - ⟪x,v⟫ ^ 2

theorem gram_add (x v : E 2) (t : ℝ) : gram (x + t • v) v = gram x v := by
  simp only [gram,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm v x]
  ring

theorem gram_smul (x v : E 2) (t : ℝ) : gram (t • x) v = t ^ 2 * gram x v := by
  simp only [gram,real_inner_smul_left,real_inner_smul_right]
  ring

theorem gram_ne {x v : E 2} (hg : 0 < gram x v) : x ≠ 0 := by
  rintro rfl
  simp [gram] at hg

theorem unit_ne (x : Sphere 2) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)

theorem normalize_dir (x : E 2) (hx : x ≠ 0) : ∃ w : Sphere 2, x = ‖x‖ • w.val := by
  have hh := norm_pos_iff.mpr hx
  refine ⟨⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr ?_⟩,(smul_inv_smul₀ hh.ne' x).symm⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']

theorem supp_pos (h0 : HasOriginInInterior K) {x : E 2} (hx : x ≠ 0) :
    0 < K.innerSupportFun x := by
  obtain ⟨w,hw⟩ := normalize_dir x hx
  have hh := norm_pos_iff.mpr hx
  rw [hw,K.innerSupportFun_smul_of_nonneg _ hh.le,← supportFn_eq_innerSupportFun]
  exact mul_pos hh (supportOnSphere_pos_of_hasOriginInInterior h0 w)

theorem tangential_one (K : ConvexBody (E 2)) (w : Sphere 2) :
    tangentialHessian K.innerSupportFun w.val = (K.gaussCurvature w)⁻¹ • LinearMap.id := by
  have hdim : Module.finrank ℝ (ℝ ∙ w.val)ᗮ = 1 := finrank_orth_span_sphere (by decide : 1 ≤ 2) w
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim
    (tangentialHessian K.innerSupportFun w.val)
  rw [gaussCurvature_def,hc,inv_inv,LinearMap.det_smul,hdim,pow_one,LinearMap.det_id,mul_one]

theorem hessian_unit (hK : K.IsSmoothStrictlyConvex) (w : Sphere 2) (v : E 2) :
    fderiv ℝ (gradient K.innerSupportFun) w.val v =
      (K.gaussCurvature w)⁻¹ • (v - ⟪v,w.val⟫ • w.val) := by
  let z : (ℝ ∙ w.val)ᗮ := ⟨v - ⟪v,w.val⟫ • w.val,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (by rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere w,one_pow,mul_one,sub_self])⟩
  have hd := (isC2Plus_iff.mp hK.isC2Plus).1
  have hh : ∀ (x : E 2) (c : ℝ), 0 ≤ c → K.innerSupportFun (c • x) = c * K.innerSupportFun x :=
    fun x _ h ↦ K.innerSupportFun_smul_of_nonneg x h
  have he := coe_tangentialHessian_eq hd hh (unit_ne w) z
  rw [tangential_one,LinearMap.smul_apply,LinearMap.id_apply] at he
  dsimp only [z] at he
  rw [map_sub,map_smul,fderiv_gradient_self hd hh (unit_ne w),smul_zero,sub_zero] at he
  exact he.symm

theorem hessian_identity (hK : K.IsSmoothStrictlyConvex) (x v : E 2) (hx : x ≠ 0) :
    ∃ w : Sphere 2, K.innerSupportFun x ^ 3 * ⟪fderiv ℝ (gradient K.innerSupportFun) x v,v⟫ =
      density (-2) K w * gram x v := by
  obtain ⟨w,hw⟩ := normalize_dir x hx
  have hh := norm_pos_iff.mpr hx
  have hd := (isC2Plus_iff.mp hK.isC2Plus).1
  have he := fderiv_gradient_smul_of_pos hd
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (unit_ne w) hh
  refine ⟨w,?_⟩
  rw [hw,K.innerSupportFun_smul_of_nonneg _ hh.le,he,smul_apply,hessian_unit hK,
    real_inner_smul_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    gram_smul,gram,real_inner_comm w.val v,real_inner_self_eq_norm_sq w.val,
    norm_eq_of_mem_sphere w,density,show (1:ℝ) - -2 = ((3:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast,supportOnSphere,supportFn_eq_innerSupportFun]
  field_simp

theorem line_derivative (x v : E 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

theorem supp_derivative (hK : K.IsSmoothStrictlyConvex)
    {x : E 2} (hx : x ≠ 0) : DifferentiableAt ℝ K.innerSupportFun x :=
  (hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt
    (by simp)

theorem grad_derivative (hK : K.IsSmoothStrictlyConvex)
    {x : E 2} (hx : x ≠ 0) : DifferentiableAt ℝ (gradient K.innerSupportFun) x := by
  have hh := hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  exact (InnerProductSpace.toDual ℝ (E 2)).symm.toContinuousLinearEquiv.differentiableAt.comp _
    ((hh.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)

theorem chart_bounds (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    {x v : E 2} (hg : 0 < gram x v) (hv : ⟪gradient K.innerSupportFun x,v⟫ = 0)
    (t : ℝ) :
    K.innerSupportFun x ^ 2 + m * gram x v / K.innerSupportFun x ^ 2 * t ^ 2 ≤
        K.innerSupportFun (x + t • v) ^ 2 ∧
      K.innerSupportFun (x + t • v) ^ 2 ≤
        K.innerSupportFun x ^ 2 + M * gram x v / K.innerSupportFun x ^ 2 * t ^ 2 := by
  let Y (s : ℝ) := K.innerSupportFun (x + s • v)
  let V (s : ℝ) := ⟪gradient K.innerSupportFun (x + s • v),v⟫
  let W (s : ℝ) := ⟪fderiv ℝ (gradient K.innerSupportFun) (x + s • v) v,v⟫
  have hn (s : ℝ) : x + s • v ≠ 0 := gram_ne (v := v) (by rwa [gram_add])
  have hy (s : ℝ) : HasDerivAt Y (V s) s := by
    unfold V
    rw [inner_gradient_left]
    exact (supp_derivative hK (hn s)).hasFDerivAt.comp_hasDerivAt s (line_derivative x v s)
  have hd (s : ℝ) : HasDerivAt V (W s) s := by
    have hh := (grad_derivative hK (hn s)).hasFDerivAt.comp_hasDerivAt s
      (line_derivative x v s)
    simpa only [inner_zero_right,zero_add] using! hh.inner ℝ (hasDerivAt_const s v)
  have hp (s : ℝ) : 0 < Y s := supp_pos h0 (hn s)
  have hz : V 0 = 0 := by simpa [V] using hv
  have hb (s : ℝ) : m * gram x v ≤ Y s ^ 3 * W s ∧ Y s ^ 3 * W s ≤ M * gram x v := by
    obtain ⟨w,he⟩ := hessian_identity hK _ v (hn s)
    rw [gram_add] at he
    unfold Y W
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right (hR w).1 hg.le,mul_le_mul_of_nonneg_right (hR w).2 hg.le⟩
  have hw (s : ℝ) : 0 ≤ W s :=
    nonneg_of_mul_nonneg_right ((mul_pos hm hg).le.trans (hb s).1) (pow_pos (hp s) _)
  have h := conic_comparison hy hd hp hz hw
  have hlo := h (m * gram x v) 1 (fun s ↦ by rw [one_mul]; exact sub_nonneg.mpr (hb s).1) t
  have hhi := h (M * gram x v) (-1) (fun s ↦ by
    rw [neg_one_mul,neg_sub]
    exact sub_nonneg.mpr (hb s).2) t
  rw [one_mul] at hlo
  rw [neg_one_mul,neg_sub] at hhi
  simpa [Y] using And.intro (sub_nonneg.mp hlo) (sub_nonneg.mp hhi)

theorem half_ellipse (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    {x v : E 2} (hg : 0 < gram x v) (hv : ⟪gradient K.innerSupportFun x,v⟫ = 0)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    K.innerSupportFun x ^ 2 * a ^ 2 + m * gram x v / K.innerSupportFun x ^ 2 * b ^ 2 ≤
        K.innerSupportFun (a • x + b • v) ^ 2 ∧
      K.innerSupportFun (a • x + b • v) ^ 2 ≤
        K.innerSupportFun x ^ 2 * a ^ 2 + M * gram x v / K.innerSupportFun x ^ 2 * b ^ 2 := by
  let f (z : ℝ) := K.innerSupportFun (z • x + b • v) ^ 2
  let g (c z : ℝ) := K.innerSupportFun x ^ 2 * z ^ 2 + c * gram x v / K.innerSupportFun x ^ 2 * b ^ 2
  have hf : Continuous f := by
    have hc : Continuous K.innerSupportFun := by
      simpa only [← funext (supportFn_eq_innerSupportFun K)] using continuous_supportFn K
    unfold f
    fun_prop
  have hc : IsClosed {z | g m z ≤ f z ∧ f z ≤ g M z} := by
    exact (isClosed_le (by unfold g; fun_prop) hf).inter (isClosed_le hf (by unfold g; fun_prop))
  apply closure_minimal (s := Ioi 0) _ hc
  · rw [closure_Ioi]
    exact ha
  intro z hz
  change 0 < z at hz
  have he : z • x + b • v = z • (x + (b/z) • v) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hz.ne']
  have hh := chart_bounds hK h0 hm hR hg hv (b/z)
  have heq (c : ℝ) : g c z = z^2 *
      (K.innerSupportFun x ^ 2 + c * gram x v / K.innerSupportFun x ^ 2 * (b/z)^2) := by
    unfold g
    rw [div_pow,mul_add,← mul_assoc, mul_comm (z^2) (_ / _),mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hz.ne'),mul_comm]
  change g m z ≤ f z ∧ f z ≤ g M z
  unfold f
  rw [he,K.innerSupportFun_smul_of_nonneg _ hz.le,mul_pow,heq,heq]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)⟩

end LpStability.Planar
