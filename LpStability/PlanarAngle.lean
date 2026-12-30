import LpStability.PlanarGeometry
import LpStability.Minkowski

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

open ConvexBody Real Filter
namespace LpStability.Planar

variable {K : ConvexBody (E 2)} {m M : ℝ}

/-- The polar angle of (w,y), on the arc w ≥ 0. -/
private def phase (w y : ℝ → ℝ) (t : ℝ) := Complex.arg ⟨w t,y t⟩

private theorem phase_derivative {w y : ℝ → ℝ} {a b t : ℝ}
    (hw : HasDerivAt w a t) (hy : HasDerivAt y b t) (hp : 0 < w t) :
    HasDerivAt (phase w y) ((b * w t - y t * a) / (w t ^ 2 + y t ^ 2)) t := by
  have he : phase w y =ᶠ[𝓝 t] (fun s ↦ arctan (y s / w s)) := by
    filter_upwards [hw.continuousAt.eventually (lt_mem_nhds hp)] with s hs
    let z : ℂ := ⟨w s,y s⟩
    change z.arg = arctan (z.im / z.re)
    rw [← Complex.tan_arg]
    exact (Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hs))
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hs))).symm
  have hh := (Real.hasDerivAt_arctan ((y / w) t)).comp t (hy.div hw hp.ne')
  refine (hh.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [Pi.div_apply]
  have hg : 0 < w t ^ 2 + y t ^ 2 := by positivity
  field_simp

private theorem phase_continuous {w y : ℝ → ℝ} (hw : Continuous w)
    (hy : Continuous y) (hp : ∀ t ∈ Ioo 0 π, 0 < w t) (h0 : 0 < y 0) (hπ : y π < 0) :
    ContinuousOn (phase w y) (Icc 0 π) := by
  have hc : Continuous (fun t ↦ (⟨w t,y t⟩ : ℂ)) := by
    refine (hw.ofReal.add (hy.ofReal.mul (continuous_const (y := Complex.I)))).congr ?_
    intro z
    apply Complex.ext <;> simp
  intro t ht
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.comp (f := fun s ↦ (⟨w s,y s⟩ : ℂ)) ?_ hc.continuousAt
  apply Complex.continuousAt_arg
  rw [Complex.mem_slitPlane_iff]
  rcases ht.1.eq_or_lt with h|h
  · subst t
    exact Or.inr h0.ne'
  rcases ht.2.eq_or_lt with he|he
  · subst t
    exact Or.inr hπ.ne
  exact Or.inl (hp _ ⟨h,he⟩)

private theorem angular_bound {h f y : ℝ → ℝ} (hh : ∀ t, 0 < h t)
    (hf : Continuous (fun t ↦ h t * f t)) (h0 : 0 < y 0) (hπ : y π < 0)
    (hy : ∀ t, HasDerivAt y (-(f t * sin t)) t)
    (hw : ∀ t, HasDerivAt (fun z ↦ sin z / h z) (y t / h t ^ 2) t)
    (c s : ℝ) (hc : 0 < c) (hb : ∀ t, 0 ≤ s * (h t ^ 3 * f t - c ^ 2)) :
    0 ≤ s * ((∫ t in (0:ℝ)..π, h t * f t) - c * π) := by
  let w (t : ℝ) := c * (sin t / h t)
  let A (t : ℝ) := ∫ z in (0:ℝ)..t, h z * f z
  have hw' (t : ℝ) : HasDerivAt w (c * (y t / h t ^ 2)) t :=
    (hw t).const_mul c
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw' t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  have hp (t : ℝ) (ht : t ∈ Ioo 0 π) : 0 < w t :=
    mul_pos hc (div_pos (sin_pos_of_mem_Ioo ht) (hh t))
  have hs := phase_continuous hwc hyc hp h0 hπ
  have hd (t : ℝ) : HasDerivAt A (h t * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have ha : Continuous A := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  let B (t : ℝ) := s * (A t + c * phase w y t)
  have he (t : ℝ) (ht : t ∈ Ioo 0 π) : ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt B d t := by
    have hg := phase_derivative (hw' t) (hy t) (hp t ht)
    refine ⟨_,?_,((hd t).add (hg.const_mul c)).const_mul s⟩
    have hh' := hh t
    have hd' : 0 < w t ^ 2 + y t ^ 2 := add_pos_of_pos_of_nonneg
      (pow_pos (hp t ht) _) (sq_nonneg _)
    convert div_nonneg (mul_nonneg (hb t) (sq_nonneg (y t)))
      (mul_pos (pow_pos hh' 2) hd').le using 1
    field_simp
    unfold w
    field_simp
    ring
  have hmono : MonotoneOn B (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuousOn_const.mul (ha.continuousOn.add (continuousOn_const.mul hs))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,_,hd'⟩ := he t ht
      exact hd'.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_,hdn,hd'⟩ := he t ht
      exact hdn.trans_eq hd'.deriv.symm
  have h := hmono (left_mem_Icc.mpr pi_pos.le) (right_mem_Icc.mpr pi_pos.le) pi_pos.le
  have h1 : phase w y 0 = π / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨show w 0 = 0 by simp [w],h0⟩
  have h2 : phase w y π = -(π / 2) :=
    Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨show w π = 0 by simp [w],hπ⟩
  unfold B A at h
  rw [h1,h2,intervalIntegral.integral_same] at h
  linarith only [h]

local instance : Fact (Module.finrank ℝ (E 2) = 2) := ⟨by simp⟩

private def o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

private def ray (u : Sphere 2) (t : ℝ) : Sphere 2 :=
  (o.rotation t).unitSphereEquiv u

private def vel (u : Sphere 2) (t : ℝ) :=
  -sin t • u.val + cos t • o.rightAngleRotation u.val

private theorem ray_formula (u : Sphere 2) (t : ℝ) :
    (ray u t).val = cos t • u.val + sin t • o.rightAngleRotation u.val := by
  change o.rotation t u.val = _
  rw [Orientation.rotation_apply]
  rfl

private theorem ray_deriv (u : Sphere 2) (t : ℝ) :
    HasDerivAt (fun z ↦ (ray u z).val) (vel u t) t := by
  simp_rw [ray_formula]
  exact ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)

private theorem vel_inner (u : Sphere 2) (t : ℝ) :
    ⟪vel u t,u.val⟫ = -sin t := by
  rw [vel,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    Orientation.inner_rightAngleRotation_self,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere u,one_pow,mul_one,mul_zero,add_zero]

private theorem vel_tangent (u : Sphere 2) (t : ℝ) :
    ⟪vel u t,(ray u t).val⟫ = 0 := by
  have ha := o.inner_rightAngleRotation_self u.val
  rw [ray_formula,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    vel_inner,vel,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm _ u.val,ha,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map,
    norm_eq_of_mem_sphere u]
  ring

private theorem ray_cont : Continuous (Function.uncurry ray) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Sphere 2 × ℝ ↦ (ray p.1 p.2).val)
  simp_rw [ray_formula]
  fun_prop

private theorem angular_body (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (u : Sphere 2) (c s : ℝ) (hc : 0 < c)
    (hb : ∀ w, 0 ≤ s * (density (-2) K w - c ^ 2)) :
    0 ≤ s * ((∫ t in (0:ℝ)..π, supportOnSphere K (ray u t) *
      (K.gaussCurvature (ray u t))⁻¹) - c * π) := by
  let X (t : ℝ) := gradient K.innerSupportFun (ray u t).val
  let h (t : ℝ) := supportOnSphere K (ray u t)
  let f (t : ℝ) := (K.gaussCurvature (ray u t))⁻¹
  let y (t : ℝ) := ⟪X t,u.val⟫
  have he (t : ℝ) : ⟪X t,(ray u t).val⟫ = h t := by
    change ⟪gradient K.innerSupportFun (ray u t).val,(ray u t).val⟫ = supportFn _ _
    rw [supportFn_eq_innerSupportFun,inner_gradient_self_eq (isC2Plus_iff.mp hK.isC2Plus).1
      (fun z _ hz ↦ K.innerSupportFun_smul_of_nonneg z hz) (unit_ne _)]
  have hp (t : ℝ) : 0 < h t := supportOnSphere_pos_of_hasOriginInInterior h0 _
  have hr : Continuous (ray u) := ray_cont.comp (f := fun z : ℝ ↦ (u,z)) ((continuous_const (y := u)).prodMk continuous_id)
  have hc' : Continuous (fun t ↦ h t * f t) :=
    ((continuous_supportOnSphere K).comp hr).mul
      ((continuous_reciprocal le_rfl hK.isC2Plus).comp hr)
  refine angular_bound (h := h) (f := f) hp hc' (y := y) ?_ ?_ ?_ ?_ c s hc ?_
  · have hh := he 0
    rw [ray_formula,sin_zero,cos_zero,zero_smul,add_zero,one_smul] at hh
    exact (hp 0).trans_eq hh.symm
  · have hh := he π
    rw [ray_formula,sin_pi,cos_pi,zero_smul,add_zero,neg_one_smul,inner_neg_right] at hh
    exact neg_pos.mp ((hp π).trans_eq hh.symm)
  · intro t
    have hd : HasDerivAt X (f t • vel u t) t := by
      have hh := (grad_derivative hK (unit_ne (ray u t))).hasFDerivAt.comp_hasDerivAt
        (f := fun z ↦ (ray u z).val) t (ray_deriv u t)
      rw [hessian_unit hK,vel_tangent,zero_smul,sub_zero] at hh
      exact hh
    have hh := hd.inner ℝ (hasDerivAt_const t u.val)
    rw [inner_zero_right,zero_add,real_inner_smul_left,vel_inner,mul_neg] at hh
    exact hh
  · intro t
    have hd : HasDerivAt h ⟪X t,vel u t⟫ t := by
      unfold h supportOnSphere X
      simp_rw [supportFn_eq_innerSupportFun,inner_gradient_left]
      exact (supp_derivative hK (unit_ne (ray u t))).hasFDerivAt.comp_hasDerivAt
        (f := fun z ↦ (ray u z).val) t (ray_deriv u t)
    have hh := (hasDerivAt_sin t).div hd (hp t).ne'
    refine hh.congr_deriv ?_
    rw [← he t,← real_inner_smul_right,← real_inner_smul_right,← inner_sub_right]
    have hv : cos t • (ray u t).val - sin t • vel u t = u.val := by
      rw [vel,ray_formula,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
        mul_comm (sin t) (cos t),add_sub_add_right_eq_sub,← sub_smul,
        mul_neg,sub_neg_eq_add,← sq,← sq,cos_sq_add_sin_sq,one_smul]
    rw [hv]
  · intro t
    have hh := hb (ray u t)
    rw [density,show (1:ℝ) - -2 = ((3:ℕ) : ℝ) by norm_num,Real.rpow_natCast] at hh
    exact hh

private theorem integral_ray (g : Sphere 2 → ℝ) (t : ℝ) :
    (∫ u, g (ray u t) ∂sphereMeasure 2) = ∫ u, g u ∂sphereMeasure 2 := by
  let T := o.rotation t
  have hp : MeasurePreserving T.unitSphereEquiv (sphereMeasure 2) (sphereMeasure 2) := by
    refine ⟨T.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
    have hh : (T.unitSphereEquiv : Sphere 2 → Sphere 2) =
        Subtype.map T (fun x hx ↦ by simpa using hx) := by
      ext θ
      simp
    rw [hh]
    change Measure.map _ (volume : Measure (E 2)).toSphere = (volume : Measure (E 2)).toSphere
    rw [T.map_toSphere volume,T.measurePreserving.map_eq]
  exact hp.integral_comp T.isometry_unitSphereEquiv.isClosedEmbedding.measurableEmbedding g

private theorem angular_average (g : Sphere 2 → ℝ) (hg : Continuous g) (c s : ℝ)
    (hb : ∀ u, 0 ≤ s * ((∫ t in (0:ℝ)..π, g (ray u t)) - c * π)) :
    0 ≤ s * (avg g - c) := by
  let G (u : Sphere 2) (t : ℝ) := g (ray u t)
  let μ := sphereMeasure 2
  let ν := (volume : Measure ℝ).restrict (Ioc 0 π)
  have hi : Integrable (Function.uncurry G) (μ.prod ν) := by
    have hc : Continuous (Function.uncurry G) := hg.comp ray_cont
    have hh := hc.continuousOn.integrableOn_compact
      (μ := μ.prod (volume : Measure ℝ)) (isCompact_univ.prod (isCompact_Icc (a := 0) (b := π)))
    have he := hh.mono_set (Set.prod_mono (Subset.refl _) Ioc_subset_Icc_self)
    unfold ν
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact he
  simp_rw [intervalIntegral.integral_of_le pi_pos.le] at hb
  have hn := integral_nonneg (μ := μ) hb
  change 0 ≤ ∫ u, s * ((∫ t, G u t ∂ν) - c * π) ∂μ at hn
  rw [integral_const_mul,integral_sub (by exact hi.integral_prod_left) (integrable_const _),
    integral_const,integral_integral_swap hi] at hn
  have he (t : ℝ) : (∫ u, G u t ∂μ) = ∫ u, g u ∂μ := integral_ray g t
  simp_rw [he] at hn
  have hν : ν.real univ = volume.real (Ioc (0:ℝ) π) := by
    simp only [Measure.real,ν,Measure.restrict_apply_univ]
  rw [integral_const,hν,Real.volume_real_Ioc,
    sub_zero,max_eq_left pi_pos.le, smul_eq_mul,smul_eq_mul] at hn
  have hp : 0 < μ.real univ := sphereMeasure_real_univ_pos (by decide : 1 ≤ 2)
  have hh : π * μ.real univ * (s * (avg g - c)) =
      s * (π * (∫ u, g u ∂μ) - μ.real univ * (c * π)) := by
    change π * μ.real univ * (s * ((∫ u,g u ∂μ) / μ.real univ - c)) = _
    field_simp
  exact nonneg_of_mul_nonneg_right (hh.ge.trans' hn) (mul_pos pi_pos hp)

/-- The angular comparison integrates over a half-turn, then over the
initial direction. Here c² bounds the reciprocal centro-affine curvature. -/
theorem area_comparison (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (c s : ℝ) (hc : 0 < c) (hb : ∀ w, 0 ≤ s * (density (-2) K w - c ^ 2)) :
    0 ≤ s * (vol K / vol (unitBall 2) - c) := by
  have hf := has_curvature le_rfl hK.isC2Plus
  rw [← volume_identity le_rfl h0 hf]
  exact angular_average _ ((continuous_supportOnSphere K).mul
    (continuous_reciprocal le_rfl hK.isC2Plus)) c s (fun u ↦ angular_body hK h0 u c s hc hb)

/-- Equation (3.10) and the reverse inequality with the opposite bound. -/
theorem area_bounds (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M) :
    Real.sqrt m ≤ vol K / vol (unitBall 2) ∧ vol K / vol (unitBall 2) ≤ Real.sqrt M := by
  have hM := hm.trans_le hmM
  have hl := area_comparison hK h0 _ 1 (sqrt_pos.mpr hm) (fun u ↦ by
    rw [sq_sqrt hm.le,one_mul]; exact sub_nonneg.mpr (hR u).1)
  have hu := area_comparison hK h0 _ (-1) (sqrt_pos.mpr hM) (fun u ↦ by
    rw [sq_sqrt hM.le,neg_one_mul,neg_sub]; exact sub_nonneg.mpr (hR u).2)
  rw [one_mul] at hl
  rw [neg_one_mul,neg_sub] at hu
  exact ⟨sub_nonneg.mp hl,sub_nonneg.mp hu⟩

end LpStability.Planar
