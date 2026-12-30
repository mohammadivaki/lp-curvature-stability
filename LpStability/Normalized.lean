import LpStability.Widths
import LpStability.Symmetric
import LpStability.Centroid
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


theorem theorem_3_2_one_normalized :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {p ε : ℝ}, 1 ≤ p →
    ∀ {K : ConvexBody (E n)}, 0 < vol K → width p (normalized K) ≤ 1 + ε →
    asymmetry (normalized K) ^ 2 ≤ C * (n:ℝ)^5 * ((1+ε)^(1/p)-1) := by
  obtain ⟨C,hC,h⟩ := theorem_3_2_one
  refine ⟨C,hC,?_⟩
  intro n hn p ε hp K hv hw
  have he := normalized_vol_of_pos hn hv
  exact h hn hp he (Negative.interior_nonempty he) hw

theorem theorem_3_4_normalized {ε : ℝ} (hn : 2 ≤ n)
    (hv : 0 < vol K) (hs : IsOriginSymmetric K)
    (hw : 1 - ε ≤ width (-1) (normalized K)) (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ (1-ε)⁻¹ ∧
      delta (normalized K) r ≤ diam (normalized K : Set (E n)) * Real.sqrt ε ∧
      diam (normalized K : Set (E n)) ≤
        2 * ((1 + Real.sqrt (4 * omegaArea (n-1) / omegaArea n)) * (1-ε)⁻¹)^3 := by
  have hV := normalized_vol_of_pos hn hv
  have h := normalized_symm hs
  have hK := hasOriginInInterior_of_symmetric h (Negative.interior_nonempty hV)
  rw [width_neg_eq hn (by norm_num) (symmetric_center hK h (-1)),neg_zero,translate_zero] at hw
  exact theorem_3_4 hn hK h hV hw he he'

theorem remark_3_3_normalized (hn : 2 ≤ n) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {p ε : ℝ}, 1 ≤ p → ε ≤ η →
    ∀ {K : ConvexBody (E n)}, 0 < vol K → width p (normalized K) ≤ 1 + ε →
    dist (translate (normalized K) (-(Convex.centroid (normalized K : Set (E n))))) (unitBall n) ≤
      C * ε^(1 / ((n:ℝ)+1)) := by
  obtain ⟨C,η,hC,hη,h⟩ := remark_3_3_hausdorff hn
  refine ⟨C,η,hC,hη,?_⟩
  intro p ε hp he K hv hw
  have ht := normalized_vol_of_pos hn hv
  exact h hp he ht (Negative.interior_nonempty ht) hw

end LpStability
