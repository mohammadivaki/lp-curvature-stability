import LpStability.Energy
import LpStability.Taylor
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace Variation

theorem mixed_lower (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hL : HasOriginInInterior L)
    {f : PosContSphere n} (hf : (mixedVolumeContext hn).HasCurvatureFn K f) :
    scale K / scale L * (vol K / vol (unitBall n)) ≤
      avg (fun u ↦ supportOnSphere L u * f u) := by
  have hk := vol_pos_of_hasOriginInInterior h0
  have hl := vol_pos_of_hasOriginInInterior hL
  have hb := vol_unitBall_pos n
  have hI : 0 ≤ ∫ u, supportOnSphere L u * f u ∂sphereMeasure n :=
    integral_nonneg fun u ↦ (mul_pos (supportOnSphere_pos_of_hasOriginInInterior hL u) (f.pos u)).le
  have h : scale K / scale L * vol K ≤ (mixedVolumeContext hn).V₁ K L := by
    refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by rw [hf L hL]; positivity) ?_
    apply le_trans _ ((mixedVolumeContext hn).minkowski_ineq h0 hL)
    rw [mul_pow,div_pow,scale_pow hn h0,scale_pow hn hL]
    have he : vol K^n = vol K^(n-1)*vol K := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [he]
    exact le_of_eq (by field_simp)
  rw [hf L hL,one_div,inv_mul_eq_div] at h
  rw [avg,sphereMeasure_real_univ (by omega),← div_div,← mul_div_assoc] 
  exact div_le_div_of_nonneg_right h hb.le

private lemma scaled_lower {p a b v z I : ℝ} (hp : p < 0) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) (hv : v = b * a) (hi : z * v ≤ I) :
    a + p * (b⁻¹ * (I-v)) ≤ z^p * a := by
  have h : (z-1)*a ≤ b⁻¹*(I-v) := by
    rw [inv_mul_eq_div,le_div_iff₀ hb]
    rw [hv] at hi ⊢
    linarith
  linarith only [mul_le_mul_of_nonpos_left h hp.le,
    mul_le_mul_of_nonneg_right (tangent hp hz) ha.le]

private lemma integrate {x y f g : Sphere n → ℝ} (hp : p < 0) (b : ℝ)
    (hx : ∀ u, 1/2 ≤ x u) (hy : ∀ u, 1/2 ≤ y u)
    (cx : Continuous x) (cy : Continuous y) (cf : Continuous f) (cg : Continuous g)
    (he : ∀ u, (x u)^(p-1) * (1+g u) = b⁻¹ * f u) :
    avg (fun u ↦ y u ^ p) - avg (fun u ↦ x u ^ p) -
      p * (b⁻¹ * (avg (fun u ↦ y u * f u) - avg (fun u ↦ x u * f u))) ≤
      k p * (avg (fun u ↦ (x u-y u)^2) + avg (fun u ↦ g u^2)) := by
  have hx' (u) : 0 < x u := by linarith [hx u]
  have hy' (u) : 0 < y u := by linarith [hy u]
  have c1 : Continuous (fun u ↦ y u^p) := cy.rpow_const (fun u ↦ Or.inl (hy' u).ne')
  have c2 : Continuous (fun u ↦ x u^p) := cx.rpow_const (fun u ↦ Or.inl (hx' u).ne')
  have c3 : Continuous (fun u ↦ y u*f u) := cy.mul cf
  have c4 : Continuous (fun u ↦ x u*f u) := cx.mul cf
  have c5 : Continuous (fun u ↦ (x u-y u)^2) := (cx.sub cy).pow _
  have c6 : Continuous (fun u ↦ g u^2) := cg.pow _
  rw [← avg_sub c1 c2,← avg_sub c3 c4,← avg_mul,← avg_mul,← avg_add c5 c6,← avg_mul]
  rw [← avg_sub (f := fun u ↦ y u^p-x u^p)
    (g := fun u ↦ p * (b⁻¹ * (y u*f u-x u*f u)))
    (c1.sub c2) (continuous_const.mul (continuous_const.mul (c3.sub c4)))]
  refine avg_mono ((c1.sub c2).sub (continuous_const.mul (continuous_const.mul (c3.sub c4))))
    (continuous_const.mul (c5.add c6)) (fun u ↦ ?_)
  have h := pointwise hp (hx u) (hy u) (g u)
  rw [he u] at h
  convert h using 1
  ring

set_option maxHeartbeats 850000 in
theorem comparison (hn : 2 ≤ n) (hp : p < 0) (hK : K.IsSmoothStrictlyConvex)
    (hk : Near K (1/2)) (hl : Near L (1/2)) :
    powerMean p (normalized L) - powerMean p (normalized K) ≤
      ((1/2:ℝ)^p * k p) * (avg (fun u ↦ (supportOnSphere K u-supportOnSphere L u)^2) +
        avg (fun u ↦ defect p K u^2)) := by
  let f := curvatureFn hn hK.isC2Plus
  have hf : (mixedVolumeContext hn).HasCurvatureFn K f := has_curvature hn hK.isC2Plus
  have h0 := hk.origin le_rfl
  have hL := hl.origin le_rfl
  have ht := scale_pos h0
  have hu := scale_pos hL
  have ha := Negative.pos (by omega) p h0
  have hb := quotient_pos hn h0 p
  have he (u) : supportOnSphere K u ^ (p-1) * (1+defect p K u) =
      (quotient p K)⁻¹ * f u := by
    have hu' := supportOnSphere_pos_of_hasOriginInInterior h0 u
    rw [defect,add_sub_cancel, density,← mul_div_assoc,← mul_assoc,← Real.rpow_add hu',
      show p-1+(1-p) = 0 by ring,Real.rpow_zero,one_mul,div_eq_inv_mul]
    rfl
  have h := integrate hp _ (fun u ↦ (hk.bounds le_rfl u).1) (fun u ↦ (hl.bounds le_rfl u).1)
    (continuous_supportOnSphere K) (continuous_supportOnSphere L) f.continuous
    (defect_cont hn hK h0 p) he
  rw [volume_identity hn h0 hf] at h
  have hi := scaled_lower hp ha hb (div_pos ht hu)
    (show vol K / vol (unitBall n) = quotient p K * powerMean p K from
      (div_mul_cancel₀ _ ha.ne').symm) (mixed_lower hn h0 hL hf)
  have hsub : powerMean p L - (scale K / scale L)^p * powerMean p K ≤ k p *
      (avg (fun u ↦ (supportOnSphere K u-supportOnSphere L u)^2) + avg (fun u ↦ defect p K u^2)) := by
    unfold powerMean at hi ⊢
    linarith only [h,hi]
  have hs := mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos hu p).le
  rw [mul_sub, Real.div_rpow ht.le hu.le,← mul_assoc,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hu p).ne'] at hs
  rw [normalized_eq,normalized_eq,powerMean_smul hL hu,powerMean_smul h0 ht, mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (hl.scales hn).1 hp.le)
    (mul_nonneg (k_pos hp).le (add_nonneg (avg_nn fun _ ↦ sq_nonneg _) (avg_nn fun _ ↦ sq_nonneg _))))

end Variation

end LpStability

