import LpStability.PlanarAttainment
import CurvatureImageIterations.ConvexGeometry.IsotropicEntropyAndOp

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

variable {K : ConvexBody (E 2)} {m M : ℝ}

private theorem vpos (h0 : HasOriginInInterior K) : 0 < vol K / vol (unitBall 2) :=
  div_pos (vol_pos_of_hasOriginInInterior h0) (vol_unitBall_pos 2)

private theorem third (x : ℝ) (hx : 0 < x) : (x ^ (1/3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx.le]
  norm_num

def affineIntegrand (K : ConvexBody (E 2)) (u : Sphere 2) :=
  ((K.gaussCurvature u)⁻¹ ^ (1/3 : ℝ)) ^ 2

private theorem affine_cont (hK : K.IsSmoothStrictlyConvex) : Continuous (affineIntegrand K) :=
  ((continuous_reciprocal le_rfl hK.isC2Plus).rpow_const
    (fun u ↦ Or.inl (inv_pos.mpr (hK.isC2Plus.gaussCurvature_pos u)).ne')).pow 2

/-- At each direction the planar affine length integrand equals h f H^{1/3},
where H is the centro-affine curvature. -/
theorem affine_eq (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K) (u : Sphere 2) :
    affineIntegrand K u = supportOnSphere K u * (K.gaussCurvature u)⁻¹ *
      (density (-2) K u)⁻¹ ^ (1/3:ℝ) := by
  have hh := supportOnSphere_pos_of_hasOriginInInterior h0 u
  have hf := inv_pos.mpr (hK.isC2Plus.gaussCurvature_pos u)
  have he := third _ hf
  have hd := density_pos hK.isC2Plus h0 (-2) u
  rw [Real.inv_rpow hd.le,density,show (1:ℝ) - -2 = ((3:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.mul_rpow (pow_pos hh 3).le hf.le,
    ← Real.rpow_natCast,← Real.rpow_mul hh.le,show ((3:ℕ) : ℝ) * (1/3) = 1 by norm_num,
    Real.rpow_one,affineIntegrand]
  have hc := Real.rpow_pos_of_pos hf (1/3:ℝ)
  rw [← div_eq_mul_inv,eq_div_iff (mul_pos hh hc).ne',mul_left_comm,← pow_succ,he]

theorem affine_lower (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hM : 0 < M) (hb : ∀ u, density (-2) K u ≤ M) :
    (vol K / vol (unitBall 2)) ^ 3 / M ≤ (avg (affineIntegrand K)) ^ 3 := by
  let c := M⁻¹ ^ (1/3 : ℝ)
  have he := avg_mono (continuous_const.mul
    ((continuous_supportOnSphere K).mul (continuous_reciprocal le_rfl hK.isC2Plus)))
    (affine_cont hK) (f := fun u ↦ c * (supportOnSphere K u * (K.gaussCurvature u)⁻¹))
    (fun u ↦ by
      rw [affine_eq hK h0,mul_comm c]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (inv_pos.mpr hM).le (inv_anti₀ (density_pos hK.isC2Plus h0 _ u) (hb u)) (by norm_num))
        (mul_pos (supportOnSphere_pos_of_hasOriginInInterior h0 u)
          (inv_pos.mpr (hK.isC2Plus.gaussCurvature_pos u))).le)
  rw [avg_mul] at he
  have hv := volume_identity le_rfl h0 (has_curvature le_rfl hK.isC2Plus)
  change c * avg (fun u ↦ supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus) u) ≤ _ at he
  rw [hv] at he
  have hh := pow_le_pow_left₀ (mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hM) _)
    (vpos h0)).le he 3
  rw [mul_pow, third _ (inv_pos.mpr hM),inv_mul_eq_div] at hh
  exact hh


private theorem affine_young {a h c : ℝ} (ha : 0 < a) (hh : 0 < h) (hc : 0 ≤ c) :
    3*c^2 * (a ^ (1/3:ℝ))^2 ≤ 2*c^3 * (h*a) + h ^ (-2:ℝ) := by
  let t := a ^ (1/3:ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos ha _
  have ht3 : t^3 = a := third a ha
  have hn := mul_nonneg (sq_nonneg (h*c*t - 1)) (by positivity : 0 ≤ 2*h*c*t + 1)
  rw [Real.rpow_neg hh.le,Real.rpow_two]
  change 3*c^2 * t^2 ≤ _
  rw [← ht3]
  field_simp
  nlinarith only [hn]

theorem polar_average (h0 : HasOriginInInterior K) :
    powerMean (-2) K = vol (polarBody K h0) / vol (unitBall 2) := by
  rw [vol_polarBody (by decide : 0 < 2),powerMean,avg,sphereMeasure_real_univ (by decide)]
  norm_num
  have := vol_unitBall_pos 2
  field_simp

/-- Hölder's inequality for the affine length and a polar with arbitrary interior pole. -/
theorem affine_holder (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (x : E 2) (hx : HasOriginInInterior (translate K x)) :
    avg (affineIntegrand K) ^ 3 ≤ (vol K / vol (unitBall 2)) ^ 2 *
      (vol (polarBody (translate K x) hx) / vol (unitBall 2)) := by
  let L := translate K x
  let f := curvatureFn le_rfl hK.isC2Plus
  let A := avg (affineIntegrand K)
  let V := vol K / vol (unitBall 2)
  let c := A / V
  have hV : 0 < V := vpos h0
  have hc : 0 ≤ c := div_nonneg (avg_nn fun u ↦ sq_nonneg _) hV.le
  have hf : Continuous (fun u ↦ supportOnSphere L u * f u) :=
    (continuous_supportOnSphere L).mul f.continuous
  have ha : avg (fun u ↦ 3*c^2 * affineIntegrand K u) ≤
      avg (fun u ↦ 2*c^3 * (supportOnSphere L u * f u) + supportOnSphere L u ^ (-2:ℝ)) :=
    avg_mono (continuous_const.mul (affine_cont hK))
      ((continuous_const.mul hf).add (cont_power hx (-2))) fun u ↦
        affine_young (f.pos u) (supportOnSphere_pos_of_hasOriginInInterior hx u) hc
  have hid := volume_identity le_rfl hx (hasCurvatureFn_translate le_rfl
    (has_curvature le_rfl hK.isC2Plus) x)
  rw [vol_translate] at hid
  change avg (fun u ↦ supportOnSphere L u * f u) = V at hid
  rw [avg_mul,avg_add (f := fun u ↦ 2*c^3 * (supportOnSphere L u * f u))
    (continuous_const.mul hf) (cont_power hx (-2)),avg_mul,hid] at ha
  rw [← polar_average hx]
  change 3*c^2 * A ≤ 2*c^3 * V + powerMean (-2) L at ha
  change A^3 ≤ V^2 * powerMean (-2) L
  dsimp only [c] at ha
  field_simp at ha
  linarith


/-- The Hölder and (3.10) lower bound holds in particular at the Santaló point. -/
theorem product_lower (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    (x : E 2) (hx : HasOriginInInterior (translate K x)) :
    m/M ≤ (vol K / vol (unitBall 2)) * (vol (polarBody (translate K x) hx) / vol (unitBall 2)) := by
  let V := vol K / vol (unitBall 2)
  let W := vol (polarBody (translate K x) hx) / vol (unitBall 2)
  have hM := hm.trans_le hmM
  have hb := (area_bounds_of_attainment hK h0 hm hmM hR).1
  have hc : m ≤ V ^ 2 := (Real.sqrt_le_iff.mp hb).2
  have ha := (affine_lower hK h0 hM (fun u ↦ (hR u).2)).trans (affine_holder hK h0 x hx)
  change V^3 / M ≤ V^2 * W at ha
  have hV : 0 < V := vpos h0
  have hVW : V / M ≤ W := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hV)
    convert ha using 1
    ring
  exact (div_le_div_of_nonneg_right hc hM.le).trans (by
    rw [sq,mul_div_assoc]; exact mul_le_mul_of_nonneg_left hVW hV.le)

theorem polar_identity (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (u : Sphere 2) :
    density (-2) K u * density (-2) (K.polarBody h0) (K.polarGaussDir hK.isC2Plus h0 u) = 1 := by
  have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have he := ConvexBody.polarBody_gaussCurvature_eq_one (n := 1) le_rfl hK h0 u
  rw [density,density,show (1:ℝ) - -2 = ((3:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, mul_mul_mul_comm,← mul_inv,← div_eq_mul_inv]
  exact he

theorem polar_density_bounds (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (_hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    (u : Sphere 2) :
    M⁻¹ ≤ density (-2) (K.polarBody h0) u ∧ density (-2) (K.polarBody h0) u ≤ m⁻¹ := by
  have hP := hK.polarBody (by simp [E]) h0
  have hP0 := K.zero_mem_interior_polarBody h0
  have he := polar_identity hP hP0 u
  let v := (K.polarBody h0).polarGaussDir hP.isC2Plus hP0 u
  change _ * density (-2) ((K.polarBody h0).polarBody hP0) v = 1 at he
  rw [K.polarBody_polarBody h0] at he
  rw [eq_inv_of_mul_eq_one_left he]
  exact ⟨inv_anti₀ (hm.trans_le (hR v).1) (hR v).2,inv_anti₀ hm (hR v).1⟩

theorem polar_product_lower (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M) :
    Real.sqrt (m/M) ≤ (vol K / vol (unitBall 2)) * (vol (polarBody K h0) / vol (unitBall 2)) := by
  have hP := hK.polarBody (by simp [E]) h0
  have hP0 := K.zero_mem_interior_polarBody h0
  have hl := (area_bounds_of_attainment hK h0 hm hmM hR).1
  have hu := (area_bounds_of_attainment hP hP0 (inv_pos.mpr (hm.trans_le hmM)) (inv_anti₀ hm hmM)
    (polar_density_bounds hK h0 hm hmM hR)).1
  rw [polarBody_eq_paperLib,div_eq_mul_inv,Real.sqrt_mul hm.le]
  exact mul_le_mul hl hu (Real.sqrt_nonneg _) (vpos h0).le

end LpStability.Planar

