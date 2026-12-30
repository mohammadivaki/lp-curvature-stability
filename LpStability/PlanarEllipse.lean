import LpStability.PlanarGeometry

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

open ConvexBody
namespace LpStability.Planar

variable {K : ConvexBody (E 2)} {m M : ℝ}

private theorem tangent_exists (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (u : Sphere 2) :
    ∃ v, 0 < gram u.val v ∧ ⟪gradient K.innerSupportFun u.val,v⟫ = 0 := by
  have hd : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = 1 := finrank_orth_span_sphere (by decide : 1 ≤ 2) u
  have : Nontrivial (ℝ ∙ u.val)ᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by rw [hd]; decide)
  obtain ⟨z,hz⟩ := exists_ne (0 : (ℝ ∙ u.val)ᗮ)
  let a := ⟪gradient K.innerSupportFun u.val,z.val⟫ / K.innerSupportFun u.val
  refine ⟨z.val - a • u.val,?_,?_⟩
  · have hh := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
    have hg : gram u.val (z.val - a • u.val) = ‖z.val‖ ^ 2 := by
      simp only [gram,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm z.val u.val,hh,real_inner_self_eq_norm_sq u.val,real_inner_self_eq_norm_sq z.val,norm_eq_of_mem_sphere u]
      ring
    rw [hg]
    exact pow_pos (norm_pos_iff.mpr (fun h ↦ hz (Subtype.ext h))) _
  · rw [inner_sub_right,real_inner_smul_right,
      inner_gradient_self_eq (isC2Plus_iff.mp hK.isC2Plus).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (unit_ne u)]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (supp_pos h0 (unit_ne u)).ne').symm

/-- At a maximum of h(u)/h(−u), the two supporting points are collinear. -/
theorem antipodal_pair (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K) :
    ∃ x v : E 2, 0 < gram x v ∧ K.innerSupportFun (-x) ≤ K.innerSupportFun x ∧
      ⟪gradient K.innerSupportFun x,v⟫ = 0 ∧ ⟪gradient K.innerSupportFun (-x),v⟫ = 0 := by
  let R (u : Sphere 2) := K.innerSupportFun u.val / K.innerSupportFun (-u.val)
  have hc : Continuous K.innerSupportFun := by
    simpa only [← funext (supportFn_eq_innerSupportFun K)] using continuous_supportFn K
  have hr : Continuous R := (hc.comp continuous_subtypeVal).div
    (hc.comp continuous_subtypeVal.neg) (fun u ↦ (supp_pos h0 (neg_ne_zero.mpr (unit_ne u))).ne')
  have := sphere_nonempty (n := 2) le_rfl
  obtain ⟨u,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hr.continuousOn
  have ha := supp_pos h0 (unit_ne u)
  have hb := supp_pos h0 (neg_ne_zero.mpr (unit_ne u))
  have hm (x : E 2) : K.innerSupportFun x ≤ R u * K.innerSupportFun (-x) := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨y,hy⟩ := normalize_dir x hx
    have hh := (div_le_iff₀ (supp_pos h0 (neg_ne_zero.mpr (unit_ne y)))).mp (hu.2 (mem_univ y))
    rw [hy,← smul_neg,K.innerSupportFun_smul_of_nonneg _ (norm_nonneg _),
      K.innerSupportFun_smul_of_nonneg _ (norm_nonneg _),mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  obtain ⟨v,hg,hv⟩ := tangent_exists hK h0 u
  refine ⟨u.val,v,hg,?_,hv,?_⟩
  · have hh := hm (-u.val)
    unfold R at hh
    rw [neg_neg,div_mul_eq_mul_div,le_div_iff₀ hb] at hh
    nlinarith
  · have ha' : HasDerivAt (fun t : ℝ ↦ K.innerSupportFun (u.val + t • v)) 0 0 := by
      rw [inner_gradient_left] at hv
      have hd := line_derivative u.val v 0
      have hh : HasFDerivAt K.innerSupportFun (fderiv ℝ K.innerSupportFun u.val)
          (u.val + (0:ℝ) • v) := by
        simpa using (supp_derivative hK (unit_ne u)).hasFDerivAt
      have h := hh.comp_hasDerivAt (f := fun t : ℝ ↦ u.val + t • v) 0 hd
      rw [hv] at h
      exact h
    have hb' : HasDerivAt (fun t : ℝ ↦ K.innerSupportFun (-(u.val + t • v)))
        (-⟪gradient K.innerSupportFun (-u.val),v⟫) 0 := by
      have hh : HasFDerivAt K.innerSupportFun (fderiv ℝ K.innerSupportFun (-u.val))
          (-(u.val + (0:ℝ) • v)) := by
        simpa using (supp_derivative hK (neg_ne_zero.mpr (unit_ne u))).hasFDerivAt
      rw [inner_gradient_left,← map_neg]
      exact hh.comp_hasDerivAt (f := fun t : ℝ ↦ -(u.val + t • v)) 0 (line_derivative u.val v 0).neg
    have hs : IsLocalMax (fun t : ℝ ↦ K.innerSupportFun (u.val + t • v) -
        R u * K.innerSupportFun (-(u.val + t • v))) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only
      rw [zero_smul,add_zero,show R u * _ = K.innerSupportFun u.val from div_mul_cancel₀ _ hb.ne',
        sub_self]
      exact sub_nonpos.mpr (hm _)
    have h := hs.hasDerivAt_eq_zero (ha'.sub (hb'.const_mul (R u)))
    rw [zero_sub,neg_eq_zero,mul_neg,neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (div_pos ha hb).ne'


private theorem compare_scales {A B C a b D : ℝ} (_hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hm : 0 < m) (hM : 0 < M) (hBC : B ≤ C) (hCA : C ≤ A) :
    B ^ 2 * a ^ 2 + m * D / A ^ 2 * b ^ 2 ≤ C ^ 2 * a ^ 2 + m * D / C ^ 2 * b ^ 2 ∧
    C ^ 2 * a ^ 2 + M * D / C ^ 2 * b ^ 2 ≤ A ^ 2 * a ^ 2 + M * D / B ^ 2 * b ^ 2 := by
  constructor <;> gcongr

/-- The two half-ellipses share the transverse directions ±v. -/
theorem ellipse_pair (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    {x v : E 2} (hg : 0 < gram x v) (hle : K.innerSupportFun (-x) ≤ K.innerSupportFun x)
    (hv : ⟪gradient K.innerSupportFun x,v⟫ = 0)
    (hw : ⟪gradient K.innerSupportFun (-x),v⟫ = 0) :
    let A := K.innerSupportFun x
    let B := K.innerSupportFun (-x)
    let D := gram x v
    A ^ 2 / B ^ 2 ≤ M / m ∧
    ∀ a b : ℝ, B ^ 2 * a ^ 2 + m * D / A ^ 2 * b ^ 2 ≤ K.innerSupportFun (a • x + b • v) ^ 2 ∧
      K.innerSupportFun (a • x + b • v) ^ 2 ≤ A ^ 2 * a ^ 2 + M * D / B ^ 2 * b ^ 2 := by
  dsimp only
  have he : gram (-x) v = gram x v := by simp [gram]
  have hA := supp_pos h0 (gram_ne hg)
  have hB := supp_pos h0 (neg_ne_zero.mpr (gram_ne hg))
  have hl {a : ℝ} := half_ellipse hK h0 hm hR hg hv (a := a)
  have hr {a : ℝ} := half_ellipse hK h0 hm hR (he.symm ▸ hg : 0 < gram (-x) v) hw (a := a)
  simp_rw [he] at hr
  constructor
  · have h := (hr (a := 0) le_rfl 1).1.trans (by
      simpa only [zero_smul] using (hl (a := 0) le_rfl 1).2)
    norm_num at h
    rw [div_le_div_iff₀ (pow_pos hB _) (pow_pos hA _)] at h
    rw [div_le_div_iff₀ (pow_pos hB _) hm]
    apply le_of_mul_le_mul_left _ hg
    linarith only [h]
  · intro a b
    have hc {C : ℝ} := compare_scales (C := C) (m := m) (M := M) (a := a) (b := b) hA hB (D := gram x v)
    rcases le_total 0 a with ha|ha
    · have h := hc hA hg hm (hm.trans_le hmM) hle le_rfl
      exact ⟨h.1.trans (hl ha b).1,(hl ha b).2.trans h.2⟩
    · have h := hc hB hg hm (hm.trans_le hmM) le_rfl hle
      have hh := hr (neg_nonneg.mpr ha) b
      rw [neg_smul,smul_neg,neg_neg,neg_sq] at hh
      exact ⟨h.1.trans hh.1,hh.2.trans h.2⟩


private theorem support_linear (A : E 2 →ₗ[ℝ] E 2) (u : E 2) :
    supportFn (linearImage (LinearMap.adjoint A) K) u = K.innerSupportFun (A u) := by
  rw [← supportFn_eq_innerSupportFun]
  apply le_antisymm
  · rw [supportFn_le_iff]
    rintro _ ⟨y,hy,rfl⟩
    rw [LinearMap.adjoint_inner_left]
    exact inner_le_supportFn hy _
  · obtain ⟨y,hy,he⟩ := exists_mem_supportFn_eq K (A u)
    have h := inner_le_supportFn
      (K := linearImage (LinearMap.adjoint A) K)
      (x := LinearMap.adjoint A y) ⟨y,hy,rfl⟩ u
    rwa [LinearMap.adjoint_inner_left,he] at h

theorem unit_sandwich (h0 : HasOriginInInterior K) (A : E 2 →ₗ[ℝ] E 2)
    {c : ℝ} (hc : 1 ≤ c) (hs : ∀ u, ‖u‖^2 ≤ K.innerSupportFun (A u) ^ 2 ∧
      K.innerSupportFun (A u) ^ 2 ≤ c * ‖u‖^2) :
    BanachMazur K (unitBall 2) ≤ Real.sqrt c := by
  have ha : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    have hh := (hs x).1
    rw [hx] at hh
    simpa using hh
  have hb : Function.Injective (LinearMap.adjoint A) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp ha x
    have hh := LinearMap.adjoint_inner_left A y x
    rw [hx,hy,inner_zero_left,real_inner_self_eq_norm_sq] at hh
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)
  let T := LinearEquiv.ofBijective (LinearMap.adjoint A)
    ⟨hb,LinearMap.injective_iff_surjective.mp hb⟩
  rw [← banachMazur_linearImage T,← div_one (Real.sqrt c)]
  refine banachMazur_le_unitBall zero_lt_one (Real.one_le_sqrt.mpr hc) ?_
  intro u
  change _ ≤ supportFn (linearImage (LinearMap.adjoint A) K) u.val ∧
    supportFn (linearImage (LinearMap.adjoint A) K) u.val ≤ _
  rw [support_linear]
  have hp := supp_pos h0 (fun h : A u.val = 0 ↦ unit_ne u (ha (h.trans (map_zero A).symm)))
  have hh := hs u.val
  rw [norm_eq_of_mem_sphere u,one_pow,mul_one] at hh
  exact ⟨by nlinarith [hh.1],(Real.le_sqrt hp.le (zero_le_one.trans hc)).mpr hh.2⟩


private theorem axes_normalization {A B D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (hm : 0 < m) (hmM : m ≤ M) (a b : ℝ) :
    let j := a / B
    let k := b / Real.sqrt (m * D / A ^ 2)
    B ^ 2 * j ^ 2 + m * D / A ^ 2 * k ^ 2 = a ^ 2 + b ^ 2 ∧
    A ^ 2 * j ^ 2 + M * D / B ^ 2 * k ^ 2 ≤
      M / m * (A ^ 2 / B ^ 2) * (a ^ 2 + b ^ 2) := by
  dsimp only
  have hh : 0 < m * D / A ^ 2 := by positivity
  rw [div_pow,div_pow,Real.sq_sqrt hh.le]
  constructor
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ hB.ne'),mul_div_cancel₀ _ hh.ne']
  · have he : M * D / B ^ 2 * (b ^ 2 / (m * D / A ^ 2)) =
        M / m * (A ^ 2 / B ^ 2) * b ^ 2 := by field_simp
    rw [he,mul_add,← mul_div_assoc, mul_comm (A ^ 2) (a ^ 2),mul_div_assoc]
    have he' : A ^ 2 / B ^ 2 ≤ M / m * (A ^ 2 / B ^ 2) :=
      le_mul_of_one_le_left (by positivity) ((one_le_div hm).mpr hmM)
    exact add_le_add_left (by rw [mul_comm]; gcongr) _


theorem ellipse_factor (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    {x v : E 2} (hg : 0 < gram x v) (hle : K.innerSupportFun (-x) ≤ K.innerSupportFun x)
    (hv : ⟪gradient K.innerSupportFun x,v⟫ = 0)
    (hw : ⟪gradient K.innerSupportFun (-x),v⟫ = 0) :
    BanachMazur K (unitBall 2) ≤ Real.sqrt
      (M / m * (K.innerSupportFun x ^ 2 / K.innerSupportFun (-x) ^ 2)) := by
  let A := K.innerSupportFun x
  let B := K.innerSupportFun (-x)
  have hA := supp_pos h0 (gram_ne hg)
  have hB := supp_pos h0 (neg_ne_zero.mpr (gram_ne hg))
  let C := Real.sqrt (m * gram x v / A ^ 2)
  let T : E 2 →ₗ[ℝ] E 2 :=
    (EuclideanSpace.projₗ 0).smulRight (B⁻¹ • x) + (EuclideanSpace.projₗ 1).smulRight (C⁻¹ • v)
  have hc : 1 ≤ M / m * (A ^ 2 / B ^ 2) := (mul_one (1:ℝ)).symm.le.trans <|
    mul_le_mul ((one_le_div hm).mpr hmM)
      ((one_le_div (pow_pos hB _)).mpr (pow_le_pow_left₀ hB.le hle _))
      zero_le_one (div_pos (hm.trans_le hmM) hm).le
  refine unit_sandwich h0 T hc fun u ↦ ?_
  have he : T u = (u 0 / B) • x + (u 1 / C) • v := by
    change u 0 • B⁻¹ • x + u 1 • C⁻¹ • v = _
    rw [smul_smul,smul_smul,div_eq_mul_inv,div_eq_mul_inv]
  have hs : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  rw [he,hs]
  have hq := (ellipse_pair hK h0 hm hmM hR hg hle hv hw).2 (u 0 / B) (u 1 / C)
  have hy := axes_normalization hA hB hg hm hmM (u 0) (u 1)
  exact ⟨hy.1.symm.le.trans hq.1,hq.2.trans hy.2⟩

end LpStability.Planar

