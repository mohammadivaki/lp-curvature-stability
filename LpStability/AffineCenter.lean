import LpStability.AffineScale
import LpStability.Center

/-!
# The Santaló point under a linear map

The volume of each translated polar changes by the same factor. The
strict estimate along a segment from the minimizing center implies
that the transformed center is again the minimizer.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {t : ℝ} {T : E n ≃ₗ[ℝ] E n}

namespace Affine

theorem adjoint_inverse (T : E n ≃ₗ[ℝ] E n) (x : E n) :
    LinearMap.adjoint T.toLinearMap (LinearMap.adjoint T.symm.toLinearMap x) = x := by
  rw [← LinearMap.comp_apply,← LinearMap.adjoint_comp,T.symm_comp,LinearMap.adjoint_id,
    LinearMap.id_apply]

theorem adjoint_injective (T : E n ≃ₗ[ℝ] E n) :
    Function.Injective (LinearMap.adjoint T.toLinearMap) :=
  Function.LeftInverse.injective (g := LinearMap.adjoint T.symm.toLinearMap)
    (fun x ↦ adjoint_inverse T.symm x)

theorem det_ne_zero (T : E n ≃ₗ[ℝ] E n) : LinearMap.det T.toLinearMap ≠ 0 :=
  by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det T).ne_zero

theorem image_translate (T : E n ≃ₗ[ℝ] E n) (K : ConvexBody (E n)) (x : E n) :
    linearImage T.toLinearMap (translate K (-x)) =
      translate (linearImage T.toLinearMap K) (-T x) := by
  ext y
  simp only [SetLike.mem_coe,mem_translate,sub_neg_eq_add]
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z + x,?_,map_add T _ _⟩
    simpa only [SetLike.mem_coe,mem_translate,sub_neg_eq_add] using hz
  · rintro ⟨z,hz,he⟩
    refine ⟨z - x,?_,?_⟩
    · simpa only [SetLike.mem_coe,mem_translate,sub_neg_eq_add,sub_add_cancel] using hz
    · rw [map_sub,he]
      exact add_sub_cancel_right _ _

theorem polar_image (T : E n ≃ₗ[ℝ] E n) (h0 : HasOriginInInterior K) :
    polarBody (linearImage T.toLinearMap K) (hasOriginInInterior_linearImage h0) =
      linearImage (LinearMap.adjoint T.symm.toLinearMap) (polarBody K h0) := by
  ext y
  simp only [SetLike.mem_coe]
  rw [mem_polarBody]
  constructor
  · intro h
    refine ⟨LinearMap.adjoint T.toLinearMap y,?_,adjoint_inverse T.symm y⟩
    rw [SetLike.mem_coe,mem_polarBody]
    intro x hx
    rw [LinearMap.adjoint_inner_right]
    exact h _ ⟨x,hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩ _ ⟨x,hx,rfl⟩
    rw [LinearMap.adjoint_inner_right]
    change ⟪T.symm (T x),z⟫ ≤ 1
    rw [T.symm_apply_apply]
    exact mem_polarBody.mp hz _ hx

private theorem mean_polar (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) K = vol (polarBody K h0) / vol (unitBall n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb := vol_unitBall_pos n
  rw [powerMean,avg,vol_polarBody (by omega),sphereMeasure_real_univ (by omega)]
  field_simp

theorem mean_image (T : E n ≃ₗ[ℝ] E n) (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    powerMean (-(n:ℝ)) (linearImage T.toLinearMap K) =
      |LinearMap.det T.symm.toLinearMap| * powerMean (-(n:ℝ)) K := by
  rw [mean_polar hn (hasOriginInInterior_linearImage h0),mean_polar hn h0,
    polar_image,vol_linearImage,LinearMap.det_adjoint,star_trivial,mul_div_assoc]

end Affine

/-- Equivariance of the Santaló point at the origin. -/
theorem center_linearImage (hn : 2 ≤ n) (he : IsCenter (-(n:ℝ)) K 0)
    (T : E n ≃ₗ[ℝ] E n) : IsCenter (-(n:ℝ)) (linearImage T.toLinearMap K) 0 := by
  let L := linearImage T.toLinearMap K
  have h0 : HasOriginInInterior K := he.1
  have hL : HasOriginInInterior L := hasOriginInInterior_linearImage h0
  have hp : -(n:ℝ) < 0 := by simp; omega
  obtain ⟨s,hsi,hsc⟩ := exists_entropyPoint_isotropic hn (p := -(n:ℝ)) (by linarith)
    (M := L) ⟨0,hL⟩
  have hs : IsCenter (-(n:ℝ)) L s := ⟨hsi,hsc⟩
  have hs' : T.symm s ∈ interior (K : Set (E n)) := by
    have h := hasOriginInInterior_linearImage (A := T.symm)
      (hasOriginInInterior_translate_neg hs.1)
    rw [Affine.image_translate] at h
    dsimp only [L] at h
    rw [← linearImage_comp,T.symm_comp,linearImage_id] at h
    exact mem_interior_of_hasOriginInInterior_translate_neg h
  have hm := Negative.center_min hn hp he hs'
  rw [neg_zero,translate_zero] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (abs_nonneg (LinearMap.det T.symm.toLinearMap))
  rw [← Affine.mean_image T hn h0, ← Affine.mean_image T hn
    (hasOriginInInterior_translate_neg hs'), Affine.image_translate,T.apply_symm_apply] at hm'
  have hu := Negative.center_min hn hp hs (s := 0) hL
  rw [neg_zero,translate_zero] at hu
  have heq : powerMean (-(n:ℝ)) L = powerMean (-(n:ℝ)) (translate L (-s)) :=
    le_antisymm hm' hu
  have hdist := Negative.segment hn hp hs (s := 0) hL
  rw [neg_zero,translate_zero,heq,sub_self,mul_zero,zero_mul,sub_zero] at hdist
  have hs0 : s = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg s])
  rwa [hs0] at hs

/-!
# Smooth regularity under a linear change of coordinates

Since h(TK,x) = h(K,Tᵀx), the Hessian transforms by congruence.
It is positive away from the radial direction.
-/

namespace Affine

open ConvexBody

theorem support_image (T : E n ≃ₗ[ℝ] E n) (K : ConvexBody (E n)) :
    (linearImage T.toLinearMap K).innerSupportFun =
      K.innerSupportFun ∘ LinearMap.adjoint T.toLinearMap := by
  funext u
  rw [Function.comp_apply,← supportFn_eq_innerSupportFun,← supportFn_eq_innerSupportFun,
    supportFn,supportFn,coe_linearImage,image_image]
  simp only [LinearMap.adjoint_inner_right]

theorem adjoint_ne_zero (T : E n ≃ₗ[ℝ] E n) {x : E n} (hx : x ≠ 0) :
    LinearMap.adjoint T.toLinearMap x ≠ 0 :=
  fun h ↦ hx (adjoint_injective T (h.trans (map_zero _).symm))

theorem image_smooth (T : E n ≃ₗ[ℝ] E n) (hk : K.IsSmoothStrictlyConvex) :
    ContDiffOn ℝ ∞ (linearImage T.toLinearMap K).innerSupportFun ({0}ᶜ : Set (E n)) := by
  rw [support_image]
  exact hk.contDiffOn.comp (LinearMap.adjoint T.toLinearMap).toContinuousLinearMap.contDiff.contDiffOn
    (fun _ hx ↦ adjoint_ne_zero T hx)

theorem grad_diff (hk : K.IsC2Plus) {x : E n} (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradient K.innerSupportFun) x :=
  ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.differentiableAt).comp x
    (((hk.1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
      le_rfl).differentiableAt one_ne_zero)

theorem support_diff (hk : K.IsC2Plus) {x : E n} (hx : x ≠ 0) :
    DifferentiableAt ℝ K.innerSupportFun x :=
  (hk.1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)

theorem gradient_image (T : E n ≃ₗ[ℝ] E n) (hk : K.IsC2Plus) {x : E n} (hx : x ≠ 0) :
    gradient (linearImage T.toLinearMap K).innerSupportFun x =
      T (gradient K.innerSupportFun (LinearMap.adjoint T.toLinearMap x)) := by
  rw [support_image]
  let A := (LinearMap.adjoint T.toLinearMap).toContinuousLinearMap
  have hh := (support_diff hk (adjoint_ne_zero T hx)).hasGradientAt.hasFDerivAt.comp x
    A.hasFDerivAt
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert hh using 1
  ext v
  exact (LinearMap.adjoint_inner_right T.toLinearMap _ v).symm

theorem hessian_image (T : E n ≃ₗ[ℝ] E n) (hk : K.IsC2Plus) {x : E n} (hx : x ≠ 0) (v : E n) :
    ⟪fderiv ℝ (gradient (linearImage T.toLinearMap K).innerSupportFun) x v,v⟫ =
      ⟪fderiv ℝ (gradient K.innerSupportFun) (LinearMap.adjoint T.toLinearMap x)
        (LinearMap.adjoint T.toLinearMap v), LinearMap.adjoint T.toLinearMap v⟫ := by
  let A := (LinearMap.adjoint T.toLinearMap).toContinuousLinearMap
  have hh := T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    ((grad_diff hk (adjoint_ne_zero T hx)).hasFDerivAt.comp x A.hasFDerivAt)
  have he : gradient (linearImage T.toLinearMap K).innerSupportFun =ᶠ[𝓝 x]
      T ∘ (gradient K.innerSupportFun ∘ A) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using
      gradient_image T hk hy
  rw [(hh.congr_of_eventuallyEq he).fderiv, LinearMap.adjoint_inner_right]
  rfl

theorem sphere_ne_zero (u : Sphere n) : u.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; norm_num)

private theorem full_pos (hk : K.IsC2Plus) (u : Sphere n) (v : E n)
    (hv : ∀ a : ℝ, v ≠ a • u.val) :
    0 < ⟪fderiv ℝ (gradient K.innerSupportFun) u.val v, v⟫ := by
  let a := ⟪u.val,v⟫
  have hperp : v - a • u.val ∈ (ℝ ∙ u.val)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere u]
    simp [a]
  let w : (ℝ ∙ u.val)ᗮ := ⟨_,hperp⟩
  have hw : w ≠ 0 := fun h ↦ hv a (sub_eq_zero.mp (congrArg Subtype.val h))
  have hh := hk.2 u w hw
  have hz := fderiv_gradient_self hk.1
    (fun y _ hc ↦ K.innerSupportFun_smul_of_nonneg y hc) (sphere_ne_zero u)
  have hi := inner_fderiv_gradient_symm hk.1 (sphere_ne_zero u) v u.val
  rw [hz,inner_zero_right] at hi
  change 0 < ⟪fderiv ℝ (gradient K.innerSupportFun) u.val (v-a • u.val),v-a • u.val⟫ at hh
  rwa [map_sub,map_smul,hz,smul_zero,sub_zero,inner_sub_right,real_inner_smul_right,
    hi,mul_zero,sub_zero] at hh

def direction (T : E n ≃ₗ[ℝ] E n) (u : Sphere n) : Sphere n :=
  ⟨‖LinearMap.adjoint T.toLinearMap u.val‖⁻¹ • LinearMap.adjoint T.toLinearMap u.val,
    by
      have hh := norm_pos_iff.mpr (adjoint_ne_zero T (sphere_ne_zero u))
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hh.ne']⟩

theorem direction_eq (T : E n ≃ₗ[ℝ] E n) (u : Sphere n) :
    ‖LinearMap.adjoint T.toLinearMap u.val‖ • (direction T u).val =
      LinearMap.adjoint T.toLinearMap u.val :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr (adjoint_ne_zero T (sphere_ne_zero u))) _

theorem direction_inverse (T : E n ≃ₗ[ℝ] E n) (u : Sphere n) :
    direction T (direction T.symm u) = u := by
  ext1
  have hh := norm_pos_iff.mpr (adjoint_ne_zero T.symm (sphere_ne_zero u))
  dsimp only [direction]
  rw [map_smul,adjoint_inverse,norm_smul,Real.norm_of_nonneg (by positivity),
    norm_eq_of_mem_sphere u,mul_one,inv_inv,smul_inv_smul₀ hh.ne']

theorem transverse (T : E n ≃ₗ[ℝ] E n) (u : Sphere n)
    (v : (ℝ ∙ u.val)ᗮ) (hv : v ≠ 0) :
    ∀ a : ℝ, LinearMap.adjoint T.toLinearMap (v : E n) ≠ a • (direction T u).val := by
  intro a ha
  dsimp only [direction] at ha
  rw [smul_smul,← map_smul] at ha
  have h := adjoint_injective T ha
  have hperp := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere u,
    one_pow,mul_one] at hperp
  rw [hperp,zero_smul] at h
  exact hv (Subtype.ext h)

end Affine

theorem smooth_linearImage (h : K.IsSmoothStrictlyConvex) (T : E n ≃ₗ[ℝ] E n) :
    (linearImage T.toLinearMap K).IsSmoothStrictlyConvex := by
  have hc := Affine.image_smooth T h
  refine ⟨hc, hc.of_le (by simp),?_⟩
  intro u v hv
  rw [Affine.hessian_image T h.isC2Plus (Affine.sphere_ne_zero u)]
  have hh := norm_pos_iff.mpr (Affine.adjoint_ne_zero T (Affine.sphere_ne_zero u))
  have hz := ConvexBody.fderiv_gradient_smul_of_pos h.isC2Plus.1
    (fun y _ hy ↦ K.innerSupportFun_smul_of_nonneg y hy)
    (Affine.sphere_ne_zero (Affine.direction T u)) hh
  rw [Affine.direction_eq] at hz
  rw [hz,smul_apply,real_inner_smul_left]
  exact mul_pos (inv_pos.mpr hh)
    (Affine.full_pos h.isC2Plus _ _ (Affine.transverse T u v hv))

/-!
# Affine invariance at p = −n

The determinant of the derivative of h∇h gives the reciprocal centro-affine
curvature. Under a linear map T this derivative transforms by congruence,
so both extrema are multiplied by det(T)².
-/

namespace Affine

def jacobianMap (K : ConvexBody (E n)) (x : E n) :=
  K.innerSupportFun x • gradient K.innerSupportFun x

theorem jacobianMap_diff (hk : K.IsC2Plus) {x : E n} (hx : x ≠ 0) :
    DifferentiableAt ℝ (jacobianMap K) x :=
  (support_diff hk hx).smul (grad_diff hk hx)

theorem jacobianMap_smul (hk : K.IsC2Plus) {x : E n} (hx : x ≠ 0) (ht : 0 < t) :
    jacobianMap K (t • x) = t • jacobianMap K x := by
  rw [jacobianMap,jacobianMap,K.innerSupportFun_smul_of_nonneg x ht.le,
    ConvexBody.gradient_smul_of_pos hk.1
      (fun y _ hy ↦ K.innerSupportFun_smul_of_nonneg y hy) hx ht,mul_smul]

theorem fderiv_jacobianMap_smul (hk : K.IsC2Plus) {x : E n} (hx : x ≠ 0) (ht : 0 < t) :
    fderiv ℝ (jacobianMap K) (t • x) = fderiv ℝ (jacobianMap K) x := by
  have hL := (jacobianMap_diff hk (smul_ne_zero ht.ne' hx)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul t)
  have he : (fun y ↦ t • jacobianMap K y) =ᶠ[𝓝 x] fun y ↦ jacobianMap K (t • y) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using
      (jacobianMap_smul hk hy ht).symm
  have heq := (hL.congr_of_eventuallyEq he).unique
    ((jacobianMap_diff hk hx).hasFDerivAt.const_smul t)
  ext1 v
  have hv := DFunLike.congr_fun heq v
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul] at hv
  have hv' := congrArg (fun z : E n ↦ t⁻¹ • z) hv
  simpa only [inv_smul_smul₀ ht.ne'] using hv'

theorem determinant_eq (hk : K.IsC2Plus) (u : Sphere n) :
    LinearMap.det (fderiv ℝ (jacobianMap K) u.val).toLinearMap = density (-(n:ℝ)) K u := by
  unfold jacobianMap
  rw [hk.det_fderiv_innerSupportFun_smul_gradient,density,supportOnSphere_eq_innerSupportFun,
    finrank_euclideanSpace_fin,div_eq_mul_inv,sub_neg_eq_add,add_comm (1:ℝ),
    ← Real.rpow_natCast]
  push_cast
  rfl

theorem determinant_image (T : E n ≃ₗ[ℝ] E n) (hk : K.IsC2Plus) (u : Sphere n) :
    LinearMap.det (fderiv ℝ (jacobianMap (linearImage T.toLinearMap K)) u.val).toLinearMap =
      (LinearMap.det T.toLinearMap)^2 * density (-(n:ℝ)) K (direction T u) := by
  let A := (LinearMap.adjoint T.toLinearMap).toContinuousLinearMap
  have hx := sphere_ne_zero u
  have hh := T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u.val
    ((jacobianMap_diff hk (adjoint_ne_zero T hx)).hasFDerivAt.comp u.val A.hasFDerivAt)
  have he : jacobianMap (linearImage T.toLinearMap K) =ᶠ[𝓝 u.val] T ∘ (jacobianMap K ∘ A) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    rw [jacobianMap,gradient_image T hk hy,support_image,Function.comp_apply,
      Function.comp_apply,Function.comp_apply,jacobianMap,map_smul]
    rfl
  have hd : (fderiv ℝ (jacobianMap (linearImage T.toLinearMap K)) u.val).toLinearMap =
      T.toLinearMap.comp ((fderiv ℝ (jacobianMap K)
        (LinearMap.adjoint T.toLinearMap u.val)).toLinearMap.comp
        (LinearMap.adjoint T.toLinearMap)) := by
    rw [(hh.congr_of_eventuallyEq he).fderiv]
    rfl
  have hz := fderiv_jacobianMap_smul hk (sphere_ne_zero (direction T u))
    (norm_pos_iff.mpr (adjoint_ne_zero T hx))
  rw [direction_eq] at hz
  rw [hd,hz,LinearMap.det_comp,LinearMap.det_comp,determinant_eq hk,
    LinearMap.det_adjoint,star_trivial]
  ring

end Affine

theorem density_linearImage (hK : K.IsSmoothStrictlyConvex)
    (T : E n ≃ₗ[ℝ] E n) (u : Sphere n) :
    density (-(n:ℝ)) (linearImage T.toLinearMap K) u =
      (LinearMap.det T.toLinearMap)^2 * density (-(n:ℝ)) K (Affine.direction T u) :=
  (Affine.determinant_eq (smooth_linearImage hK T).isC2Plus u).symm.trans
    (Affine.determinant_image T hK.isC2Plus u)

theorem ratio_linearImage (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (T : E n ≃ₗ[ℝ] E n) :
    ratio (-(n:ℝ)) (linearImage T.toLinearMap K) = ratio (-(n:ℝ)) K := by
  refine ratio_eq_of_density hn hK h0 _ (sq_pos_of_ne_zero (Affine.det_ne_zero T))
    (fun u ↦ ⟨_,density_linearImage hK T u⟩) ?_
  intro v
  refine ⟨Affine.direction T.symm v,?_⟩
  rw [density_linearImage hK,Affine.direction_inverse]

end LpStability


