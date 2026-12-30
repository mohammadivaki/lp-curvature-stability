import LpStability.Minkowski
import LpStability.Scale
import LpStability.Center
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

variable {f : PosContSphere n} {m M : ℝ}

theorem symm_neg (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (h : IsOriginSymmetric K)
    (hV : vol K = vol (unitBall n)) (hp : -(n:ℝ) ≤ p) (hp' : p < 0) : powerMean p K ≤ 1 := by
  simpa only [neg_zero, translate_zero] using center_bound hn hp hp' hV (symmetric_center h0 h p)

/-- The Cauchy--Schwarz step in (2.3), for any fixed center. -/
theorem mean_product (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (p : ℝ) :
    1 ≤ powerMean p K * powerMean (-p) K := by
  let a := powerMean p K
  have ha := Negative.pos (by omega) p h0
  have h : avg (fun _ : Sphere n ↦ 2*a) ≤ avg (fun u ↦
      supportOnSphere K u ^ p + a^2 * supportOnSphere K u ^ (-p)) := by
    refine avg_mono continuous_const ((cont_power h0 p).add
      (continuous_const.mul (cont_power h0 (-p)))) (fun u ↦ ?_)
    have hx := supportOnSphere_pos_of_hasOriginInInterior h0 u
    rw [Real.rpow_neg hx.le,← div_eq_mul_inv,add_comm,← sub_le_iff_le_add,le_div_iff₀
      (Real.rpow_pos_of_pos hx _)]
    nlinarith [sq_nonneg (supportOnSphere K u ^ p - a)]
  rw [avg_const hn, avg_add (cont_power h0 p) (g := fun u ↦ a^2 * supportOnSphere K u ^ (-p))
    (continuous_const.mul (cont_power h0 _)),avg_mul] at h
  change 2*a ≤ a + a^2 * powerMean (-p) K at h
  exact le_of_mul_le_mul_left (a := a) (by nlinarith) ha

theorem eq_2_4_symm (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (h : IsOriginSymmetric K)
    (hV : vol K = vol (unitBall n)) (hp : 0 ≤ p) (hp' : p < 1) : 1 ≤ powerMean p K := by
  rcases hp.eq_or_lt with rfl | hpos
  · simpa [powerMean] using (avg_const hn 1).ge
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (mean_product hn h0 p).trans (mul_le_of_le_one_right (powerMean_nn h0 _)
    (symm_neg hn h0 h hV (by linarith) (by linarith)))

theorem moment_bounds (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) (h : CurvatureBounds K f p m M) :
    m * powerMean p K ≤ vol K / vol (unitBall n) ∧ vol K / vol (unitBall n) ≤ M * powerMean p K := by
  have hp := cont_power h0 p
  have hc : Continuous (fun u ↦ supportOnSphere K u * f u) :=
    (continuous_supportOnSphere K).mul f.continuous
  have he (u : Sphere n) : supportOnSphere K u ^ (1-p) * f u * supportOnSphere K u ^ p =
      supportOnSphere K u * f u := by
    rw [mul_right_comm, ← Real.rpow_add (supportOnSphere_pos_of_hasOriginInInterior h0 u),
      sub_add_cancel, Real.rpow_one]
  rw [← volume_identity hn h0 hf, powerMean, ← avg_mul, ← avg_mul]
  constructor
  · exact avg_mono (continuous_const.mul hp) hc fun u ↦ by
      rw [← he]; exact mul_le_mul_of_nonneg_right (h u).1
        (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 u) _).le
  · exact avg_mono hc (continuous_const.mul hp) fun u ↦ by
      rw [← he]; exact mul_le_mul_of_nonneg_right (h u).2
        (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 u) _).le

theorem mean_le_of_bounds (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hV : vol K = vol (unitBall n)) (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    (h : CurvatureBounds K f p m M) (hm : 0 < m) (hp : 1 ≤ p) :
    powerMean p K ≤ M/m := by
  have hl := (moment_bounds hn h0 hf h).1
  rw [hV,div_self (vol_unitBall_pos n).ne'] at hl
  have hu := (lp_minkowski_ball hn h0 hV hf hp).trans
    (avg_mono ((cont_power h0 _).mul f.continuous) (continuous_const (y := M)) (fun u ↦ (h u).2))
  rw [avg_const hn] at hu
  rw [le_div_iff₀ hm,mul_comm]
  exact hl.trans hu

/-- Equation (3.8) after volume normalization, with q = p+1. -/
theorem eq_3_8 (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hV : vol K = vol (unitBall n)) (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    (h : CurvatureBounds K f p m M) (hp : 0 ≤ p) :
    1 ≤ M * powerMean (-1) K := by
  rw [powerMean,← avg_mul]
  refine (lp_minkowski_ball hn h0 hV hf (q := p+1) (by linarith)).trans ?_
  refine avg_mono ((cont_power h0 _).mul f.continuous)
    (continuous_const.mul (cont_power h0 _)) (fun u ↦ ?_)
  have ha := supportOnSphere_pos_of_hasOriginInInterior h0 u
  rw [show 1-(p+1) = (1-p)+(-1) by ring,Real.rpow_add ha,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h u).2 (Real.rpow_pos_of_pos ha _).le

theorem eq_3_9 (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (hV : vol K = vol (unitBall n)) (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    (h : CurvatureBounds K f p m M) (hm : 0 < m) (hp : 0 ≤ p) (hp' : p < 1) :
    m ≤ 1 := by
  have hl := (moment_bounds hn h0 hf h).1
  rw [hV,div_self (vol_unitBall_pos n).ne'] at hl
  exact le_trans (le_mul_of_one_le_right hm.le (eq_2_4_symm hn h0 hs hV hp hp')) hl

theorem mean_inv_le_of_bounds (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (hV : vol K = vol (unitBall n)) (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    (h : CurvatureBounds K f p m M) (hm : 0 < m) (hmM : m ≤ M) (hp : 0 ≤ p) (hp' : p < 1) :
    (M/m)⁻¹ ≤ powerMean (-1) K := by
  rw [inv_div,div_le_iff₀ (hm.trans_le hmM),mul_comm]
  exact (eq_3_9 hn h0 hs hV hf h hm hp hp').trans (eq_3_8 hn h0 hV hf h hp)

end LpStability

