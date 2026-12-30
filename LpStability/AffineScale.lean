import LpStability.Scale

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {t : ℝ} {T : E n ≃ₗ[ℝ] E n}

theorem normalized_smul_eq (h0 : HasOriginInInterior K) (hn : 2 ≤ n) (ht : 0 < t) :
    normalized (t • K) = normalized K := by
  have hv := vol_pos_of_hasOriginInInterior h0
  have hb := vol_unitBall_pos n
  rw [normalized_eq, normalized_eq, smul_smul]
  congr 1
  unfold scale
  rw [vol_smul_of_nonneg ht.le,mul_comm (t^n),div_mul_eq_div_div,
    Real.div_rpow (by positivity) (by positivity),one_div,Real.pow_rpow_inv_natCast ht.le
    (by omega),div_mul_cancel₀ _ ht.ne']

theorem smooth_smul (h : K.IsSmoothStrictlyConvex) (ht : 0 < t) :
    (t • K).IsSmoothStrictlyConvex := by
  refine ⟨?_, h.isC2Plus.smul ht⟩
  rw [show (t • K).innerSupportFun = fun x ↦ t * K.innerSupportFun x from
    funext (ConvexBody.innerSupportFun_smul ht.le K)]
  exact contDiffOn_const.mul h.contDiffOn

theorem ratio_eq_of_density (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (p : ℝ) (ht : 0 < t)
    (h : ∀ u, ∃ v, density p L u = t * density p K v)
    (h' : ∀ v, ∃ u, density p L u = t * density p K v) :
    ratio p L = ratio p K := by
  have := sphere_nonempty hn
  have hc := density_cont hn hK.isC2Plus h0 p
  obtain ⟨u,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨v,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have lo : ∀ x, density p K u ≤ density p K x := fun x ↦ hu.2 (mem_univ x)
  have hi : ∀ x, density p K x ≤ density p K v := fun x ↦ hv.2 (mem_univ x)
  obtain ⟨a,ha⟩ := h' u
  obtain ⟨b,hb⟩ := h' v
  have lo' : ∀ x, density p L a ≤ density p L x := by
    intro x
    obtain ⟨w,hw⟩ := h x
    rw [ha,hw]
    exact mul_le_mul_of_nonneg_left (lo w) ht.le
  have hi' : ∀ x, density p L x ≤ density p L b := by
    intro x
    obtain ⟨w,hw⟩ := h x
    rw [hb,hw]
    exact mul_le_mul_of_nonneg_left (hi w) ht.le
  rw [ratio,ratio,ciSup_eq_of_forall_le_of_forall_lt_exists_gt hi
    (fun _ z ↦ ⟨v,z⟩),ciInf_eq_of_forall_ge_of_forall_gt_exists_lt lo (fun _ z ↦ ⟨u,z⟩),
    ciSup_eq_of_forall_le_of_forall_lt_exists_gt hi' (fun _ z ↦ ⟨b,z⟩),
    ciInf_eq_of_forall_ge_of_forall_gt_exists_lt lo' (fun _ z ↦ ⟨a,z⟩),
    ha,hb,mul_div_mul_left _ _ ht.ne']

theorem density_smul (hn : 2 ≤ n) (hK : K.IsC2Plus) (h0 : HasOriginInInterior K)
    (ht : 0 < t) (p : ℝ) (u : Sphere n) :
    density p (t • K) u = (t ^ (1-p) * t ^ (n-1)) * density p K u := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp
    (by rw [norm_eq_of_mem_sphere u]; norm_num)
  rw [density,density,supportOnSphere_smul_body _ ht.le,
    Real.mul_rpow ht.le (supportOnSphere_pos_of_hasOriginInInterior h0 u).le,
    ← (hK.smul ht).det_tangentialHessian_eq_inv_gaussCurvature,
    ← hK.det_tangentialHessian_eq_inv_gaussCurvature,
    show (t • K).innerSupportFun = fun x ↦ t * K.innerSupportFun x from
      funext (ConvexBody.innerSupportFun_smul ht.le K),
    ConvexBody.tangentialHessian_const_mul_of_contDiffOn hK.1 t hu,
    LinearMap.det_smul, ConvexBody.finrank_orth_span_sphere (by omega) u]
  ring

theorem ratio_smul_eq (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (ht : 0 < t) (p : ℝ) :
    ratio p (t • K) = ratio p K :=
  ratio_eq_of_density hn hK h0 p (mul_pos (Real.rpow_pos_of_pos ht _) (pow_pos ht _))
    (fun x ↦ ⟨x,density_smul hn hK.isC2Plus h0 ht p x⟩)
    (fun x ↦ ⟨x,density_smul hn hK.isC2Plus h0 ht p x⟩)

end LpStability

