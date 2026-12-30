import LpStability.SharpArea
import LpStability.SharpCaps

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology symmDiff

namespace LpStability

/-- Remark 3.3. No exponent larger than 1/2 is possible in Theorem 3.2(1),
already in the plane for p = 1, even arbitrarily close to equality. -/
theorem remark_3_3_one {β : ℝ} (hβ : 1/2 < β) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ConvexBody (E 2)) (ε : ℝ), vol K = vol (unitBall 2) ∧ HasOriginInInterior K ∧
      0 < ε ∧ ε < η ∧ width 1 K ≤ 1 + ε ∧ C * ε^β < asymmetry K := by
  have hp : 0 < 2*β-1 := by linarith
  have hc : ContinuousAt (fun t : ℝ ↦ C * t^(2*β-1)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))
  have hs₀ : C * (0:ℝ)^(2*β-1) < 1/32 := by rw [Real.zero_rpow hp.ne',mul_zero]; norm_num
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t^(2*β-1) < 1/32 :=
    hc.continuousWithinAt (gt_mem_nhds hs₀)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 < η :=
    (show Continuous (fun t : ℝ ↦ t^2) by fun_prop).continuousWithinAt
      (gt_mem_nhds (by simpa using hη : (0:ℝ)^2 < η))
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨t,ht,ht',he',hs'⟩ := (ht0.and (ht1.and (he.and hs))).exists
  have ha : 0 < 1+t := by positivity
  refine ⟨_,t^2,Sharp.ellipse_vol ha,Sharp.ellipse_origin ha,sq_pos_of_pos ht,
    he',Sharp.width_bound ht,lt_of_lt_of_le ?_ (Sharp.ellipse_asymmetry ht ht'.le)⟩
  have hx : (t^2)^β = t^(2*β-1) * t := by
    rw [← Real.rpow_natCast_mul ht.le,Real.rpow_sub ht,Real.rpow_one]
    norm_num
    rw [div_mul_cancel₀ _ ht.ne']
  rw [hx,← mul_assoc]
  exact (mul_lt_mul_of_pos_right hs' ht).trans_eq (by ring)

/-- The two opposite caps in Remark 3.3 rule out order greater than one
in Theorem 3.2(2), even for centrally symmetric planar bodies. -/
theorem remark_3_3_two {β : ℝ} (hβ : 1 < β) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ConvexBody (E 2)) (ε : ℝ), IsOriginSymmetric K ∧ HasOriginInInterior K ∧
      vol K = vol (unitBall 2) ∧ K ≤ (2:ℝ) • unitBall 2 ∧
      0 < ε ∧ ε < min η 1 ∧ 1-ε ≤ width (-1) K ∧
      ∀ r : ℝ, 1 ≤ r → C * ε^β < delta K r := by
  let c := Real.sqrt (Papers.arxiv_2408_06172.schneiderAlpha 1 / 32)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos
    (Papers.arxiv_2408_06172.schneiderAlpha_pos le_rfl) (by norm_num))
  have hp : 0 < 3*β-3 := by linarith
  have hf : ContinuousAt (fun t : ℝ ↦ C * 8^β * t^(3*β-3)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, C * 8^β * t^(3*β-3) < c :=
    hf.continuousWithinAt (gt_mem_nhds (by simpa only [Real.zero_rpow hp.ne',mul_zero] using hc))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 8*t^3 < min η 1 :=
    (show Continuous (fun t : ℝ ↦ 8*t^3) by fun_prop).continuousWithinAt
      (gt_mem_nhds (by simpa using (lt_min hη one_pos) : (8:ℝ)*0^3 < min η 1))
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/16 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  obtain ⟨t,ht,ht',he',hs'⟩ := (ht0.and (ht1.and (he.and hs))).exists
  obtain ⟨K,hK,h0,hv,hscl,hw,hd⟩ := Sharp.cap_example ht ht'.le
  refine ⟨K,8*t^3,hK,h0,hv,hscl,by positivity,he',hw,fun r hr ↦ lt_of_lt_of_le ?_ (hd r hr)⟩
  have hx : (t^3)^β = t^(3*β-3) * t^3 := by
    rw [← Real.rpow_natCast_mul ht.le,Real.rpow_sub ht]
    norm_num
    rw [div_mul_cancel₀ _ (pow_pos ht _).ne']
  rw [Real.mul_rpow (by norm_num) (by positivity),hx,← mul_assoc,← mul_assoc]
  exact mul_lt_mul_of_pos_right hs' (pow_pos ht 3)

end LpStability




