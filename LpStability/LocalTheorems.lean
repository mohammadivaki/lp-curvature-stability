import LpStability.Boroczky
import LpStability.ProductGradient
import LpStability.C3
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}



/-- Combine (3.11)–(3.14) and pass from the reciprocal to the product. -/
theorem local_product (hn : 2 ≤ n) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → IsCenter (-(n:ℝ)) K 0 →
      Near K ρ → 1 - C * (ratio (-(n:ℝ)) K - 1)^2 ≤ powerMean (-(n:ℝ)) (normalized K) := by
  obtain ⟨A,ρ,hA,hρ,hρ',h⟩ := ProductGradient.eq_3_12 hn
  have hc : 0 < 1 / vol (unitBall n)^2 := one_div_pos.mpr (sq_pos_of_pos (vol_unitBall_pos n))
  have hb := ProductGradient.bound_pos n
  let C := A * ProductGradient.bound n ^ 2 / (1 / vol (unitBall n)^2)
  have hC : 0 < C := by unfold C; positivity
  have hp := neg_neg_of_pos (by positivity : 0 < (n:ℝ))
  have hr := div_neg_of_neg_of_pos hp (by positivity : 0 < (n:ℝ))
  refine ⟨-(-(n:ℝ)/(n:ℝ))*C,ρ,mul_pos (neg_pos.mpr hr) hC,hρ,hρ',?_⟩
  intro K hK he hk
  have h0 : HasOriginInInterior K := he.1
  have hg := ProductGradient.squared hn he hK (hk.mono hρ')
  have hh := Gradient.oscillation hc (ProductGradient.reciprocal hn h0) (h h0 hK hk) hA hg
  have hx := Negative.pos (by omega) (-(n:ℝ)) (normalized_origin h0)
  have hu := Gradient.linear_bound hn hp hC (Gradient.lower_bound hn hp hx hh)
  linarith only [hu]

theorem theorem_1_3 (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → IsCenter p K 0 →
      (∃ t : ℝ, 0 < t ∧ C3Close (t • K) ρ) →
      delta (normalized K) 1 ≤ γ * (ratio p K - 1) := by
  obtain ⟨γ,ρ,hγ,hρ,h⟩ := local_three hn hp hp'
  refine ⟨γ,ρ,hγ,hρ,?_⟩
  rintro K hK he ⟨t,ht,hc⟩
  exact h hK he ht (hc.near (smooth_smul hK ht))

theorem endpoint_joint (hn : 2 ≤ n) :
    ∃ γ ρ C : ℝ, 0 < γ ∧ 0 < ρ ∧ 0 < C ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → IsCenter (-(n:ℝ)) K 0 →
      (∃ T : E n ≃ₗ[ℝ] E n, C3Close (linearImage T.toLinearMap K) ρ) →
      (1 - C * (ratio (-(n:ℝ)) K - 1)^2 ≤ powerMean (-(n:ℝ)) (normalized K) ∧
        powerMean (-(n:ℝ)) (normalized K) ≤ 1) ∧
      BanachMazur K (unitBall n) ≤ γ * (ratio (-(n:ℝ)) K - 1)^(1/(3*((n:ℝ)+1))) + 1 := by
  obtain ⟨C,ρ,hC,hρ,_,h⟩ := local_product hn
  obtain ⟨γ,η,hγ,hη,hd⟩ := local_boroczky hn hC
  refine ⟨γ,min ρ η,C,hγ,lt_min hρ hη,hC,?_⟩
  rintro K hK he ⟨T,ht⟩
  have h0 : HasOriginInInterior K := he.1
  have hM := smooth_linearImage hK T
  have hm := ht.near hM
  have hc := center_linearImage hn he T
  have hv := h hM hc (hm.mono (min_le_left _ _))
  have hu := center_bound hn (p := -(n:ℝ)) le_rfl (neg_neg_of_pos (by positivity))
    (normalized_vol hn hc.1) (normalized_center_zero hc)
  rw [neg_zero,translate_zero] at hu
  have hb := hd hM hc (hm.mono (min_le_right _ _)) (defect_le hn hM hc.1 (-(n:ℝ))).1 hv
  rw [ratio_linearImage hn hK h0 T,volume_product_image hn h0 T] at hv
  rw [volume_product_image hn h0 T] at hu
  rw [ratio_linearImage hn hK h0 T,banachMazur_linearImage] at hb
  exact ⟨⟨hv,hu⟩,hb⟩

theorem theorem_1_6 (hn : 2 ≤ n) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → IsCenter (-(n:ℝ)) K 0 →
      (∃ T : E n ≃ₗ[ℝ] E n, C3Close (linearImage T.toLinearMap K) ρ) →
      BanachMazur K (unitBall n) ≤ γ * (ratio (-(n:ℝ)) K - 1)^(1/(3*((n:ℝ)+1))) + 1 := by
  obtain ⟨γ,ρ,_,hγ,hρ,_,h⟩ := endpoint_joint hn
  exact ⟨γ,ρ,hγ,hρ,fun hK he hc ↦ (h hK he hc).2⟩

end LpStability


