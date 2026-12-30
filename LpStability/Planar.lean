import LpStability.PlanarStability
import LpStability.PlanarCorollary

/-!
# Theorem 1.5

Apply [15, p. 452] with ε = R − 1 and, in Santaló position, with
ε = √R − 1. For symmetric bodies apply [15, Corollary 4] directly.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

/-- Both volume-product estimates on p. 13 give the required hypothesis
of [15]. The constant in the fourth-power estimate is γ⁴. -/
theorem stability_ratio :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {K : ConvexBody (E 2)}, K.IsSmoothStrictlyConvex → HasOriginInInterior K →
      ratio (-2) K ≤ 1 + δ →
      (BanachMazur K (unitBall 2) - 1)^4 ≤ C * (ratio (-2) K - 1) ∧
      (IsCenter (-2) K 0 →
        (BanachMazur K (unitBall 2) - 1)^4 ≤ C * (Real.sqrt (ratio (-2) K) - 1)) := by
  obtain ⟨γ,δ,hγ,hδ,h15⟩ := ivaki_2015
  refine ⟨γ^4,δ,pow_pos hγ _,hδ,?_⟩
  intro K hK h0 hr
  obtain ⟨s,hs,_⟩ := exists_unique_santalo (K := K) le_rfl ⟨0,h0⟩
  have apply15 {r : ℝ} (hl : 1 ≤ r) (hu : r ≤ 1 + δ) (hp : ProductBound K r⁻¹) :
      (BanachMazur K (unitBall 2) - 1)^4 ≤ γ^4 * (r - 1) := by
    have he := sub_nonneg.mpr hl
    have hv := (santalo_bound_iff hs (r-1)).mp (by rwa [show 1+(r-1) = r by ring])
    have hd := (h15 hs he (by linarith) hv).1
    have h := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_banachMazur_unitBall h0))
      (show BanachMazur K (unitBall 2) - 1 ≤ γ * (r-1) ^ (1/4 : ℝ) by linarith) 4
    rwa [mul_pow,fourth_root_pow he] at h
  have hR : 1 ≤ ratio (-2) K := by
    obtain ⟨m,M,hm,hmM,_,hr'⟩ := ratio_bounds le_rfl hK h0 (-2)
    rwa [hr',one_le_div hm]
  refine ⟨apply15 hR hr (ratio_product hK h0),fun hc ↦ ?_⟩
  have hle : Real.sqrt (ratio (-2) K) ≤ ratio (-2) K :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  exact apply15 (Real.one_le_sqrt.mpr hR) (hle.trans hr) (ratio_product_santalo hK h0 hc)

end LpStability.Planar

namespace LpStability

/-- Theorem 1.5, by (3.10), Hölder's inequality, polarity and [15]. -/
theorem theorem_1_5 :
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
      ∀ K : ConvexBody (E 2), K.IsSmoothStrictlyConvex → HasOriginInInterior K →
      (ratio (-2) K ≤ 1 + δ →
        (BanachMazur K (unitBall 2) - 1)^4 ≤ γ * (ratio (-2) K - 1) ∧
        (IsCenter (-2) K 0 →
          (BanachMazur K (unitBall 2) - 1)^4 ≤ γ * (Real.sqrt (ratio (-2) K) - 1))) ∧
      (IsOriginSymmetric K → BanachMazur K (unitBall 2) ≤ Real.sqrt (ratio (-2) K)) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := Planar.stability_ratio
  exact ⟨C,δ,hC,hδ,fun _ hK h0 ↦ ⟨h hK h0,Planar.symmetric hK h0⟩⟩

end LpStability

