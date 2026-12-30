import LpStability.Curvature
import LpStability.Average
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

variable {f : PosContSphere n}

theorem volume_identity (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) :
    avg (fun u ↦ supportOnSphere K u * f u) = vol K / vol (unitBall n) := by
  have h := MixedVolumeContext.integral_support_mul_curvatureFn
    (by omega) (mixedVolumeContext hn) (L := K) (x := 0) h0 hf
  rw [neg_zero, translate_zero] at h
  rw [avg,h,sphereMeasure_real_univ (by omega),mul_div_mul_left _ _ (by positivity)]

theorem minkowski_ball (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hV : vol K = vol (unitBall n)) (hf : (mixedVolumeContext hn).HasCurvatureFn K f) :
    1 ≤ avg f := by
  have h := (mixedVolumeContext hn).minkowski_ineq h0 (hasOriginInInterior_unitBall n)
  rw [hf _ (hasOriginInInterior_unitBall n), hV, ← pow_succ,
    Nat.sub_add_cancel (by omega)] at h
  simp only [supportOnSphere_unitBall, one_mul] at h
  have hi : 0 ≤ ∫ u, f u ∂sphereMeasure n := integral_nonneg fun u ↦ (f.pos u).le
  have h' := le_of_pow_le_pow_left₀ (by omega) (by positivity) h
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h'
  rw [avg, le_div_iff₀ (sphereMeasure_real_univ_pos (by omega)),one_mul,
    sphereMeasure_real_univ (by omega), mul_comm]
  exact h'

/-- The Lq-Minkowski inequality (2.1) with the second body equal to the ball. -/
theorem lp_minkowski_ball (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hV : vol K = vol (unitBall n)) (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    (hq : 1 ≤ q) :
    1 ≤ avg (fun u ↦ supportOnSphere K u ^ (1-q) * f u) := by
  have hc := (continuous_supportOnSphere K).mul f.continuous
  have h := avg_mono ((continuous_const (y := 1-q) |>.mul hc).add
    (continuous_const (y := q) |>.mul f.continuous))
    ((cont_power h0 (1-q)).mul f.continuous) (fun u ↦ by
      have ha := supportOnSphere_pos_of_hasOriginInInterior h0 u
      have hb := one_add_mul_self_le_rpow_one_add (s := (supportOnSphere K u)⁻¹ - 1)
        (by linarith [inv_pos.mpr ha]) hq
      rw [add_sub_cancel,Real.inv_rpow ha.le] at hb
      have hd := mul_le_mul_of_nonneg_right hb (mul_pos ha (f.pos u)).le
      change (1-q) * (supportOnSphere K u * f u) + q * f u ≤
        supportOnSphere K u ^ (1-q) * f u
      rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv]
      convert hd using 1
      · field_simp; ring
      · ring)
  change avg (fun u ↦ (1-q) * (supportOnSphere K u * f u) + q * f u) ≤ _ at h
  rw [avg_add (f := fun u ↦ (1-q) * (supportOnSphere K u * f u)) (g := fun u ↦ q * f u)
    (continuous_const.mul hc) (continuous_const.mul f.continuous),avg_mul,
    avg_mul, volume_identity hn h0 hf, hV, div_self (vol_unitBall_pos n).ne'] at h
  exact le_trans (by nlinarith [minkowski_ball hn h0 hV hf]) h

theorem width_le_powerMean (h0 : HasOriginInInterior K) (hp : 1 ≤ p) :
    width p K ≤ powerMean p K := by
  rw [width,ite_eq_left (Or.inl hp)]
  let x : interior (K : Set (E n)) := ⟨0,h0⟩
  have h := ciInf_le (f := fun z : interior (K : Set (E n)) ↦
    powerMean p (translate K (-z.val)))
    (show BddBelow _ from ⟨0,by
      rintro _ ⟨z,rfl⟩
      exact powerMean_nn (hasOriginInInterior_translate_neg z.property) _⟩) x
  simpa [x,translate_zero] using h

end LpStability

