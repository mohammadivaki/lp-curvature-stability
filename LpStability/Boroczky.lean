import LpStability.ProductGap
import LpStability.LowModes
import LpStability.Schneider
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


/-- Local stability of the Blaschke--Santaló inequality at the ball.
The estimate here is for the volume product alone. -/
theorem product_stability (hn : 2 ≤ n) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → IsCenter (-(n:ℝ)) K 0 →
      Near K η → ∃ T : E n ≃ₗ[ℝ] E n, let L := linearImage T.toLinearMap (unitBall n)
        Near L (1/2) ∧ ms K L ≤ 10*(1-powerMean (-(n:ℝ)) (normalized K)) := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, n = d+2 := ⟨n-2,by omega⟩
  obtain ⟨δ,hδ,hδ',h⟩ := Product.combined d
  obtain ⟨τ,hτ,hm⟩ := low_modes_ball d
  obtain ⟨ρ,hρ,ha⟩ := exists_ellipsoid hn (lt_min hδ hτ)
  have he := (min_le_left (min δ τ) ρ).trans (min_le_left _ _)
  refine ⟨min (min δ τ) ρ,lt_min (lt_min hδ hτ) hρ,he.trans hδ',?_⟩
  intro K hK hk hnear
  obtain ⟨T,hL,_,hl,hz,c,hc⟩ := ha (hnear.mono (min_le_right _ _))
  have hB := symmetric_center (hasOriginInInterior_unitBall (d+2))
    (isOriginSymmetric_unitBall _) (-((d+2:ℕ):ℝ))
  have hu := center_linearImage hn hB T
  have hw := hm hK hL (hnear.mono ((min_le_left _ _).trans (min_le_right _ _)))
    (hl.mono (min_le_right _ _)) hk hu hz
  have hl' := hl.mono (min_le_left _ _)
  refine ⟨T,hl'.mono hδ',h hK.isC2Plus hL.isC2Plus (hnear.mono he) hl' ?_ hc
    (product_ellipsoid hn T)⟩
  rw [show ((d+2:ℕ):ℝ)-1 = (d:ℝ)+1 by push_cast; ring,
    show ((d+2:ℕ):ℝ)+1 = (d:ℝ)+3 by push_cast; ring] at hw
  exact hw

/-- The local case of [5, Theorem 1.1] used on p. 15. -/
theorem local_boroczky (hn : 2 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ γ η : ℝ, 0 < γ ∧ 0 < η ∧
      ∀ {K : ConvexBody (E n)} {R : ℝ}, K.IsSmoothStrictlyConvex →
      IsCenter (-(n:ℝ)) K 0 → Near K η → 1 ≤ R →
      1 - C*(R-1)^2 ≤ powerMean (-(n:ℝ)) (normalized K) →
      BanachMazur K (unitBall n) ≤ γ * (R-1)^(1/(3*((n:ℝ)+1))) + 1 := by
  obtain ⟨η,hη,hη',h⟩ := product_stability hn
  obtain ⟨γ,hγ,hd⟩ := banachMazur_of_mean_square hn (by positivity : 0 < 10*C)
  refine ⟨γ,η,hγ,hη,?_⟩
  intro K R hK he hk hR hv
  obtain ⟨T,hl,hw⟩ := h hK he hk
  apply hd (T := T) (hk.mono hη') hl hR
  exact hw.trans (by linarith only [hv])

end LpStability

