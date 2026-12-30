import LpStability.GradientInequality
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace Gradient
open FirstVariation

def ballValue (n : ℕ) (p : ℝ) :=
  ((n:ℝ) * vol (unitBall n)) ^ ((n:ℝ)/p) / vol (unitBall n)

theorem ballValue_pos (hn : 2 ≤ n) (p : ℝ) : 0 < ballValue n p := by
  have hv := vol_unitBall_pos n
  unfold ballValue
  positivity

theorem paper_ratio (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hp : p < 0) :
    paperEnergy p (supportOnSphere K) = ballValue n p * energy p K := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := scale_pos h0
  have hm := Negative.pos (by omega) p h0
  have hv := vol_unitBall_pos n
  have hk := vol_pos_of_hasOriginInInterior h0
  rw [paperEnergy,I_support hn,V_support,ballValue,energy,normalized_eq,
    powerMean_smul h0 hs,Real.mul_rpow (by positivity) hm.le,
    Real.mul_rpow (by positivity) hm.le,← Real.rpow_mul hs.le,
    show p*((n:ℝ)/p) = n by rw [mul_div_cancel₀ _ hp.ne], Real.rpow_natCast, scale_pow hn h0]
  field_simp

theorem paper_at_ball (hn : 2 ≤ n) (p : ℝ) :
    paperEnergy p (supportOnSphere (unitBall n)) = ballValue n p := by
  rw [paperEnergy,I_support hn,V_support,ballValue]
  simp only [powerMean,supportOnSphere_unitBall,Real.one_rpow,avg_const hn,mul_one]

set_option maxHeartbeats 650000 in
theorem paper_grad (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hp : p < 0) (u : Sphere n) :
    paperGradient p K u = ballValue n p * grad p K u := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm := Negative.pos (by omega) p h0
  have hv := vol_unitBall_pos n
  have hk := vol_pos_of_hasOriginInInterior h0
  have h := paper_ratio hn h0 hp
  rw [paperEnergy,V_support] at h
  rw [paperGradient,grad,factor,mul_neg,← mul_assoc,← mul_div_assoc,← mul_assoc,← h,
    I_support hn, defect,quotient]
  field_simp
  ring

/-- Rescale the functional and its gradient by the same positive constant.
The squared norm uses the spherical average. -/
theorem rescale {F A B c t : ℝ} {g : Sphere n → ℝ} (hc : 0 < c)
    (hF : F = c * energy p K) (hg : ∀ u, g u = c * grad p K u)
    (h : |energy p K - 1| ≤ A * avg (fun u ↦ grad p K u^2))
    (h' : avg (fun u ↦ grad p K u^2) ≤ B * t) :
    |F - c| ≤ A / c * avg (fun u ↦ g u^2) ∧
    avg (fun u ↦ g u^2) ≤ c^2 * B * t := by
  have he : (fun u ↦ g u^2) = fun u ↦ c^2 * grad p K u^2 := by
    funext u; rw [hg,mul_pow]
  rw [hF,← mul_sub_one,abs_mul,abs_of_pos hc,he,avg_mul]
  constructor
  · refine (mul_le_mul_of_nonneg_left h hc.le).trans_eq ?_
    field_simp
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

theorem oscillation {F A B c t : ℝ} {g : Sphere n → ℝ} (hc : 0 < c)
    (hF : F = c * energy p K)
    (h : |F - c| ≤ A * avg (fun u ↦ g u^2))
    (hA : 0 < A) (h' : avg (fun u ↦ g u^2) ≤ B * t) :
    |energy p K - 1| ≤ A * B / c * t := by
  rw [hF,← mul_sub_one,abs_mul,abs_of_pos hc] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left h' hA.le)

theorem paper_inequality (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0) :
    ∃ C D ρ : ℝ, 0 < C ∧ 0 < D ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K L : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → L.IsSmoothStrictlyConvex →
      Near K ρ → Near L ρ → aligned p K L → ∀ {c : ℝ}, (∀ u, density p L u = c) →
      powerMean p (normalized L) = 1 →
      |paperEnergy p (supportOnSphere K) - paperEnergy p (supportOnSphere (unitBall n))| ≤
        C * avg (fun u ↦ paperGradient p K u^2) ∧
      avg (fun u ↦ paperGradient p K u^2) ≤ D * (ratio p K - 1)^2 := by
  obtain ⟨A,B,ρ,hA,hB,hρ,hρ',h⟩ := inequality hn hp hp'
  have hv := ballValue_pos hn p
  refine ⟨A/ballValue n p,ballValue n p^2*B,ρ,by positivity,by positivity,hρ,hρ',?_⟩
  intro K L hK hL hk hl ha c hc he
  have h0 := hk.origin hρ'
  obtain ⟨hl',hu⟩ := h hK hL hk hl ha hc he
  rw [paper_at_ball hn]
  exact rescale hv (paper_ratio hn h0 hp') (paper_grad hn h0 hp') hl'
    (hu.trans (mul_le_mul_of_nonneg_left (defect_sq hn hK h0 p) hB.le))

end Gradient
end LpStability

