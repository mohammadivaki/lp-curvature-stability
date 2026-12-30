import LpStability.PlanarEllipse
import LpStability.PlanarAttainment

/-!
# Corollary 4 of [15]

The affine support function is h f^(1/3). Its cube is the density
for p = −2. We use the area normalization of Andrews' lemma and the
ellipse comparison for an origin-symmetric body.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

variable {K : ConvexBody (E 2)} {m M : ℝ}

theorem affine_support_eq (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (u : Sphere 2) :
    supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ) =
      density (-2) K u ^ (1 / 3 : ℝ) := by
  have hh := supportOnSphere_pos_of_hasOriginInInterior h0 u
  have hf := inv_pos.mpr (hK.isC2Plus.gaussCurvature_pos u)
  rw [density,show (1:ℝ) - -2 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.mul_rpow (pow_nonneg hh.le _) hf.le,
    show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hh.le (by decide : (3:ℕ) ≠ 0)]
  rfl

/-- Ivaki [15, Corollary 4], pp. 454–455. Only the first assertion
requires area π. -/
theorem corollary_4 (hK : K.IsSmoothStrictlyConvex) (hs : IsOriginSymmetric K)
    (hm : 0 < m) (hM : 0 < M)
    (h : ∀ u, m ≤ supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ) ∧
      supportOnSphere K u * (curvatureFn le_rfl hK.isC2Plus u) ^ (1 / 3 : ℝ) ≤ M) :
    (vol K = Real.pi → m ≤ 1 ∧ 1 ≤ M) ∧
      BanachMazur K (unitBall 2) ≤ (M / m) ^ (3 / 2 : ℝ) := by
  have h0 := hasOriginInInterior_of_symmetric hs
    (hK.isC2Plus.interior_nonempty (by simp [E]))
  simp only [affine_support_eq hK h0] at h
  constructor
  · intro hV
    obtain ⟨u,hu⟩ := andrews_lemma_10 hK h0 hV
    have hu' : density (-2) K u = 1 := by
      norm_num [centroAffineCurvature] at hu
      exact hu
    simpa only [hu',Real.one_rpow] using h u
  have hd (u : Sphere 2) : m^3 ≤ density (-2) K u ∧ density (-2) K u ≤ M^3 := by
    have hp := density_pos hK.isC2Plus h0 (-2) u
    have he : (density (-2) K u ^ (1 / 3 : ℝ)) ^ 3 = density (-2) K u := by
      rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
        Real.rpow_inv_natCast_pow hp.le (by decide : (3:ℕ) ≠ 0)]
    exact ⟨(pow_le_pow_left₀ hm.le (h u).1 3).trans_eq he,
      he.ge.trans (pow_le_pow_left₀ (Real.rpow_pos_of_pos hp _).le (h u).2 3)⟩
  obtain ⟨u⟩ := sphere_nonempty (show 2 ≤ 2 from le_rfl)
  obtain ⟨x,v,hg,hle,hv,hw⟩ := antipodal_pair hK h0
  have hh := ellipse_factor hK h0 (pow_pos hm 3) ((hd u).1.trans (hd u).2) hd hg hle hv hw
  have he := supportFn_neg_of_symmetric hs x
  rw [supportFn_eq_innerSupportFun,supportFn_eq_innerSupportFun] at he
  rw [he,div_self (pow_ne_zero _ (supp_pos h0 (gram_ne hg)).ne'),mul_one,← div_pow,
    Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (div_pos hM hm).le] at hh
  convert hh using 1
  norm_num

/-- The symmetric assertion of Theorem 1.5, by [15, Corollary 4]. -/
theorem symmetric (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) :
    BanachMazur K (unitBall 2) ≤ Real.sqrt (ratio (-2) K) := by
  obtain ⟨m,M,hm,hmM,hR,hr⟩ := ratio_bounds le_rfl hK h0 (-2)
  have hM := hm.trans_le hmM
  have hc := (corollary_4 hK hs (Real.rpow_pos_of_pos hm (1 / 3 : ℝ))
    (Real.rpow_pos_of_pos hM (1 / 3 : ℝ)) (fun u ↦ by
      rw [affine_support_eq hK h0]
      exact ⟨Real.rpow_le_rpow hm.le (hR u).1 (by norm_num),
        Real.rpow_le_rpow (hm.le.trans (hR u).1) (hR u).2 (by norm_num)⟩)).2
  rw [← Real.div_rpow hM.le hm.le,← Real.rpow_mul (div_pos hM hm).le,
    show (1/3:ℝ)*(3/2) = 1/2 by ring,← Real.sqrt_eq_rpow,← hr] at hc
  exact hc

end LpStability.Planar

