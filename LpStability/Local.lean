import LpStability.PaperEnergy
import LpStability.AffineScale
import LpStability.Delta
import LpStability.ReferenceBall
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


theorem normalized_unitBall (n : ℕ) : normalized (unitBall n) = unitBall n := by
  simp [normalized,div_self (vol_unitBall_pos n).ne']


open FirstVariation

/-- The two inequalities immediately before the application of
Theorem 3.2 on p. 13. -/
theorem local_energy (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → Near K ρ →
      |powerMean p (normalized K) ^ ((n:ℝ)/p) - 1| ≤ C * (ratio p K - 1)^2 ∧
      (1+C*(ratio p K - 1)^2)^(p/(n:ℝ)) ≤ powerMean p (normalized K) := by
  obtain ⟨A,B,ρ,hA,hB,hρ,hρ',h⟩ := Gradient.paper_inequality hn hp.le hp'
  have hv := Gradient.ballValue_pos hn p
  refine ⟨A*B/Gradient.ballValue n p,ρ,by positivity,hρ,hρ',?_⟩
  intro K hK hk
  obtain ⟨t,ht,hB',hb,ha,c,hc⟩ := exists_reference_ball hn hp hρ hρ' hk
  have hu : powerMean p (normalized (t • unitBall n)) = 1 := by
    rw [normalized_smul_eq (hasOriginInInterior_unitBall n) hn ht,normalized_unitBall]
    simp only [powerMean,supportOnSphere_unitBall,Real.one_rpow,avg_const hn]
  obtain ⟨h1,h2⟩ := h hK hB' hk hb ha hc hu
  rw [Gradient.paper_at_ball hn] at h1
  have h0 := hk.origin hρ'
  have he := Gradient.oscillation hv (Gradient.paper_ratio hn h0 hp') h1 hA h2
  exact ⟨he,Gradient.lower_bound hn hp' (Negative.pos (by omega) p (normalized_origin h0)) he⟩

theorem local_power_bound (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → Near K ρ →
      1 - powerMean p (normalized K) ≤ C * (ratio p K - 1)^2 := by
  obtain ⟨C,ρ,hC,hρ,hρ',h⟩ := local_energy hn hp hp'
  refine ⟨-(p/(n:ℝ))*C,ρ,mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hp' (by positivity))) hC,
    hρ,hρ',?_⟩
  intro K hK hk
  exact Gradient.linear_bound hn hp' hC (h hK hk).2

/-- Theorem 1.3. Only the support and principal radii need to be close. -/
theorem local_three (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → IsCenter p K 0 →
      ∀ {t : ℝ}, 0 < t → Near (t • K) ρ →
      delta (normalized K) 1 ≤ γ * (ratio p K - 1) := by
  obtain ⟨C,ρ,hC,hρ,hρ',h⟩ := local_power_bound hn hp hp'
  obtain ⟨γ,hγ,hd⟩ := delta_of_width hn hp hp' hC
  refine ⟨γ,ρ,hγ,hρ,?_⟩
  intro K hK he t ht hk
  have h0 : HasOriginInInterior K := he.1
  have hpow := h (smooth_smul hK ht) hk
  have hdiam := (hk.mono hρ').diam_normalized hn
  rw [normalized_smul_eq h0 hn ht,ratio_smul_eq hn hK h0 ht p] at hpow
  rw [normalized_smul_eq h0 hn ht] at hdiam
  exact hd (normalized_center_zero he) (normalized_vol hn h0) hdiam (defect_le hn hK h0 p).1 hpow

end LpStability


