import LpStability.Endpoint

/-!
# The volume product in Theorem 1.6

We use the centro-affine curvature H and its reciprocal, the
density at p = −n. The two polar-volume estimates are (3.13) and
(3.14) on p. 14.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {m M : ℝ}

def centroAffineCurvature (K : ConvexBody (E n)) (u : Sphere n) : ℝ :=
  (density (-(n:ℝ)) K u)⁻¹

theorem quotient_polar (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    quotient (-(n:ℝ)) K = vol K / vol (polarBody K h0) := by
  rw [quotient,powerMean_polar hn h0,div_div_div_cancel_right₀ (vol_unitBall_pos n).ne']

theorem quotient_polar_integral (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hK : K.IsSmoothStrictlyConvex) :
    vol K / vol (polarBody K h0) =
      (∫ u, supportOnSphere K u * (K.gaussCurvature u)⁻¹ ∂sphereMeasure n) /
      (∫ u, supportOnSphere K u * (K.gaussCurvature u)⁻¹ * centroAffineCurvature K u
        ∂sphereMeasure n) := by
  have he (u : Sphere n) :
      supportOnSphere K u * (K.gaussCurvature u)⁻¹ * centroAffineCurvature K u =
        supportOnSphere K u ^ (-(n:ℝ)) := by
    have hu := supportOnSphere_pos_of_hasOriginInInterior h0 u
    have hg := hK.isC2Plus.gaussCurvature_pos u
    rw [centroAffineCurvature,density,sub_neg_eq_add,Real.rpow_add hu,Real.rpow_one,
      Real.rpow_neg hu.le]
    have := Real.rpow_pos_of_pos hu (n:ℝ)
    field_simp
  have h := volume_identity hn h0 (has_curvature hn hK.isC2Plus)
  rw [← quotient_polar hn h0,quotient,← h,powerMean,avg,avg,
    div_div_div_cancel_right₀ (sphereMeasure_real_univ_pos (by omega)).ne']
  simp_rw [he]
  rfl

theorem eq_3_13 (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hK : K.IsSmoothStrictlyConvex) (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ u, m ≤ centroAffineCurvature K u ∧ centroAffineCurvature K u ≤ M) :
    1/M ≤ vol K / vol (polarBody K h0) ∧ vol K / vol (polarBody K h0) ≤ 1/m ∧
      ∀ u, |vol K / vol (polarBody K h0) - 1 / centroAffineCurvature K u| ≤
        (M-m) / (M*m) := by
  have hd (u : Sphere n) : 1/M ≤ density (-(n:ℝ)) K u ∧ density (-(n:ℝ)) K u ≤ 1/m := by
    have hp : 0 < centroAffineCurvature K u := hm.trans_le (hb u).1
    have lo := (inv_le_inv₀ hM hp).mpr (hb u).2
    have hi := (inv_le_inv₀ hp hm).mpr (hb u).1
    simpa only [one_div,centroAffineCurvature,inv_inv] using And.intro lo hi
  obtain ⟨hl,hu⟩ := quotient_bounds hn h0 hK hd
  rw [← quotient_polar hn h0]
  refine ⟨hl,hu,fun u ↦ ?_⟩
  have he : (M-m) / (M*m) = 1/m - 1/M := by field_simp
  rw [he,show 1 / centroAffineCurvature K u = density (-(n:ℝ)) K u by
    rw [one_div,centroAffineCurvature,inv_inv],abs_le]
  constructor <;> linarith [(hd u).1,(hd u).2]

theorem santalo_product (hn : 2 ≤ n) (he : IsCenter (-(n:ℝ)) K 0) :
    vol K * vol (polarBody K he.1) ≤ vol (unitBall n)^2 := by
  have h0 : HasOriginInInterior K := he.1
  have hn' : 0 < (n:ℝ) := by positivity
  have h := center_bound hn le_rfl (neg_neg_of_pos hn') (normalized_vol hn h0)
    (normalized_center_zero he)
  rw [neg_zero,translate_zero,volume_product hn h0,div_le_iff₀
    (sq_pos_of_pos (vol_unitBall_pos n)),one_mul] at h
  exact h

theorem eq_3_14 (hn : 2 ≤ n) (he : IsCenter (-(n:ℝ)) K 0)
    (hK : K.IsSmoothStrictlyConvex) (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ u, m ≤ centroAffineCurvature K u ∧ centroAffineCurvature K u ≤ M) :
    vol (polarBody K he.1)^2 ≤ M * vol (unitBall n)^2 := by
  have h0 : HasOriginInInterior K := he.1
  have hv := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hl := (eq_3_13 hn h0 hK hm hM hb).1
  rw [div_le_div_iff₀ hM hv,one_mul] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_left (santalo_product hn he) hM.le)
  rw [sq,← mul_assoc,mul_comm M]
  exact mul_le_mul_of_nonneg_right hl hv.le

theorem Near.polar_volumes (hk : Near K (1/2)) (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    (1/2:ℝ)^n * vol (unitBall n) ≤ vol (polarBody K h0) ∧
      vol (polarBody K h0) ≤ (2:ℝ)^n * vol (unitBall n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := cont_power h0 (-(n:ℝ))
  have hl := avg_mono (continuous_const (y := (2:ℝ)^(-(n:ℝ)))) hs
    (fun u ↦ Real.rpow_le_rpow_of_nonpos (supportOnSphere_pos_of_hasOriginInInterior h0 u)
      (hk.bounds le_rfl u).2 (neg_nonpos.mpr hn'.le))
  have hu := avg_mono hs (continuous_const (y := (1/2:ℝ)^(-(n:ℝ))))
    (fun u ↦ Real.rpow_le_rpow_of_nonpos (by norm_num) (hk.bounds le_rfl u).1
      (neg_nonpos.mpr hn'.le))
  rw [avg_const hn] at hl hu
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at hl
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/2),Real.rpow_natCast] at hu
  rw [← le_div_iff₀ (vol_unitBall_pos n),← div_le_iff₀ (vol_unitBall_pos n),
    ← powerMean_polar hn h0,one_div,inv_pow]
  refine ⟨hl,?_⟩
  rw [one_div,inv_pow,inv_inv] at hu
  exact hu

def reciprocalProduct (K : ConvexBody (E n)) (h0 : HasOriginInInterior K) :=
  1 / (vol K * vol (polarBody K h0))

theorem reciprocalProduct_unitBall (hn : 2 ≤ n) :
    reciprocalProduct (unitBall n) (hasOriginInInterior_unitBall n) =
      1 / vol (unitBall n)^2 := by
  have he := powerMean_polar hn (hasOriginInInterior_unitBall n)
  simp only [powerMean,supportOnSphere_unitBall,Real.one_rpow,avg_const hn] at he
  rw [eq_div_iff (vol_unitBall_pos n).ne',one_mul] at he
  rw [reciprocalProduct,← he,sq]

theorem reciprocalProduct_sub_le {t : ℝ} (hn : 2 ≤ n) (hk : Near K (1/2))
    (h0 : HasOriginInInterior K) (ht : 0 ≤ t) (h : 1 - powerMean (-(n:ℝ)) (normalized K) ≤ t) :
    reciprocalProduct K h0 - 1 / vol (unitBall n)^2 ≤
      t / ((1/2:ℝ)^n * vol (unitBall n))^2 := by
  have hb := vol_unitBall_pos n
  have hv := vol_pos_of_hasOriginInInterior h0
  have hp := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hlo : 0 < (1/2:ℝ)^n * vol (unitBall n) := by positivity
  have hprod : ((1/2:ℝ)^n * vol (unitBall n))^2 ≤ vol K * vol (polarBody K h0) :=
    (sq _).le.trans (mul_le_mul hk.volumes.1 (hk.polar_volumes hn h0).1 hlo.le hv.le)
  rw [volume_product hn h0] at h
  have hx : reciprocalProduct K h0 - 1 / vol (unitBall n)^2 =
      (1 - vol K * vol (polarBody K h0) / vol (unitBall n)^2) /
      (vol K * vol (polarBody K h0)) := by
    unfold reciprocalProduct
    field_simp
  rw [hx]
  exact div_le_div₀ ht h (sq_pos_of_pos hlo) hprod

theorem reciprocalProduct_estimate (hn : 2 ≤ n) (hk : Near K (1/2))
    (he : IsCenter (-(n:ℝ)) K 0) {C : ℝ}
    (h : 1 - powerMean (-(n:ℝ)) (normalized K) ≤ C * (ratio (-(n:ℝ)) K - 1)^2) :
    |reciprocalProduct K he.1 - 1 / vol (unitBall n)^2| ≤
      (C / ((1/2:ℝ)^n * vol (unitBall n))^2) * (ratio (-(n:ℝ)) K - 1)^2 := by
  have hp := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody
    (show HasOriginInInterior K from he.1))
  have hv := vol_pos_of_hasOriginInInterior (show HasOriginInInterior K from he.1)
  have hz : 1 / vol (unitBall n)^2 ≤ reciprocalProduct K he.1 :=
    one_div_le_one_div_of_le (mul_pos hv hp) (santalo_product hn he)
  rw [abs_of_nonneg (sub_nonneg.mpr hz), div_mul_eq_mul_div]
  have hi : powerMean (-(n:ℝ)) (normalized K) ≤ 1 := by
    rw [volume_product hn (show HasOriginInInterior K from he.1),
      div_le_iff₀ (sq_pos_of_pos (vol_unitBall_pos n)),one_mul]
    exact santalo_product hn he
  exact reciprocalProduct_sub_le hn hk he.1 ((sub_nonneg.mpr hi).trans h) h

theorem defect_sq_of_3_13 (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hK : K.IsSmoothStrictlyConvex) (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ u, m ≤ centroAffineCurvature K u ∧ centroAffineCurvature K u ≤ M) :
    avg (fun u ↦ defect (-(n:ℝ)) K u ^ 2) ≤ (M/m - 1)^2 := by
  obtain ⟨hl,_,h⟩ := eq_3_13 hn h0 hK hm hM hb
  have hp := quotient_pos hn h0 (-(n:ℝ))
  rw [← quotient_polar hn h0] at hl
  have hpt (u) : |defect (-(n:ℝ)) K u| ≤ M/m-1 := by
    have hu := h u
    rw [← quotient_polar hn h0,one_div,centroAffineCurvature,inv_inv,abs_sub_comm] at hu
    rw [defect,div_sub_one hp.ne',abs_div,abs_of_pos hp]
    have hmM := (hb u).1.trans (hb u).2
    have h' := div_le_div₀ (div_nonneg (sub_nonneg.mpr hmM) (mul_pos hM hm).le)
      hu (one_div_pos.mpr hM) hl
    refine h'.trans_eq ?_
    field_simp
  have hh : avg (fun u ↦ defect (-(n:ℝ)) K u ^ 2) ≤ avg (fun _ : Sphere n ↦ (M/m-1)^2) := by
    refine avg_mono ((defect_cont hn hK h0 _).pow _) continuous_const (fun u ↦ ?_)
    rw [← sq_abs (defect _ K u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpt u) 2
  rwa [avg_const hn] at hh

theorem product_defect_sq (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hK : K.IsSmoothStrictlyConvex) :
    avg (fun u ↦ defect (-(n:ℝ)) K u ^ 2) ≤ (ratio (-(n:ℝ)) K - 1)^2 := by
  obtain ⟨a,b,ha,hab,h,he⟩ := ratio_bounds hn hK h0 (-(n:ℝ))
  have hb := ha.trans_le hab
  rw [he,show b/a = a⁻¹ / b⁻¹ by rw [inv_div_inv]]
  refine defect_sq_of_3_13 hn h0 hK (inv_pos.mpr hb) (inv_pos.mpr ha) (fun u ↦ ?_)
  have hu := ha.trans_le (h u).1
  exact ⟨(inv_le_inv₀ hb hu).mpr (h u).2, (inv_le_inv₀ hu ha).mpr (h u).1⟩

end LpStability

