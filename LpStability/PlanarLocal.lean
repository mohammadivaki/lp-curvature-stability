import LpStability.PlanarQuadratic
import LpStability.PlanarSchneider

/-!
# The planar case

We prove the local estimate for the planar volume product. The compactness
argument in PlanarCompact removes the proximity assumption.
An affine position of minimal mean width removes the quadratic harmonics.
The mixed area formula and the spectral gap above degree two then bound
the variance of the translated support by the volume-product deficit.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}

open Papers.arxiv_2408_06172

private theorem factor_translate {c : ℝ} (h : IsFactor K (unitBall 2) c) (x : E 2) :
    IsFactor (translate K x) (unitBall 2) c := by
  obtain ⟨hc,A,y,w,hh⟩ := h
  refine ⟨hc,A,x+y,w,?_⟩
  rw [translate_translate,show x + -(x+y) = -y by abel]
  exact hh

theorem bm_translate (K : ConvexBody (E 2)) (x : E 2) :
    BanachMazur (translate K x) (unitBall 2) = BanachMazur K (unitBall 2) := by
  apply congrArg sInf
  ext c
  refine ⟨fun h ↦ ?_,fun h ↦ factor_translate h x⟩
  have hh := factor_translate (K := translate K x) (c := c) h (-x)
  rwa [translate_translate,add_neg_cancel,translate_zero] at hh

theorem bm_scale (K : ConvexBody (E 2)) {s : ℝ} (hs : 0 < s) :
    BanachMazur (s • K) (unitBall 2) = BanachMazur K (unitBall 2) := by
  let T : E 2 ≃ₗ[ℝ] E 2 := LinearEquiv.smulOfUnit (Units.mk0 s hs.ne')
  exact banachMazur_linearImage T K _

theorem normalize_optimal (h0 : HasOriginInInterior K) (ho : Optimal K) :
    ∃ z : E 2, let L := (mean K)⁻¹ • translate K (-z)
               mean L = 1 ∧ vol L / vol (unitBall 2) = score K ∧
               8 * dev L ≤ 1 - score K := by
  obtain ⟨z,hz⟩ := optimal_variance h0 ho
  have hm := mean_pos h0
  have hi := inv_pos.mpr hm
  let L := (mean K)⁻¹ • translate K (-z)
  have he (u) : supportOnSphere L u = (mean K)⁻¹ * supportOnSphere (translate K (-z)) u :=
    supportOnSphere_smul_body _ hi.le _
  refine ⟨z,?_,?_,?_⟩
  · have hh : mean L = (mean K)⁻¹ * mean (translate K (-z)) := by
      change avg (supportOnSphere L) = (mean K)⁻¹ * avg (supportOnSphere (translate K (-z)))
      rw [← avg_mul]
      exact congrArg avg (funext he)
    rw [mean_translate le_rfl,inv_mul_cancel₀ hm.ne'] at hh
    exact hh
  · rw [vol_smul_of_nonneg hi.le,vol_translate,score,inv_pow]
    ring
  · have hd : dev L = ((mean K)^2)⁻¹ *
        avg (fun u ↦ (supportOnSphere (translate K (-z)) u - mean K)^2) := by
      rw [dev,← avg_mul]
      refine congrArg avg (funext fun u ↦ ?_)
      rw [he]
      field_simp
    change 8 * dev L ≤ _
    rw [hd,score]
    field_simp
    field_simp at hz
    linarith

theorem optimal_control {b : ℝ} (h0 : HasOriginInInterior K) (ho : Optimal K)
    (hp : ProductBound K b) (hd : BanachMazur K (unitBall 2) ≤ 1 + tol) :
    1 - score K ≤ 3 * (1-b) ∧
    (BanachMazur K (unitBall 2) - 1)^4 ≤ (256 / schneiderAlpha 1) * (1-b) := by
  obtain ⟨z,hm,hv,hv'⟩ := normalize_optimal h0 ho
  have hi := inv_pos.mpr (mean_pos h0)
  have he := small_dev hv' (dev_nonneg _) (score_near h0 ho tol_pos hd)
  have hh := stability_normalized ((hp.shift (-z)).scale hi) hm (by rwa [hv]) he
  rwa [hv,bm_scale _ hi,bm_translate] at hh

/-- Local form of the planar Blaschke–Santaló stability estimate [15].
The smallness condition involves the Banach–Mazur distance only. -/
theorem planar_stability {b : ℝ} (h0 : HasOriginInInterior K) (hp : ProductBound K b)
    (hd : BanachMazur K (unitBall 2) ≤ 1 + tol) :
    (BanachMazur K (unitBall 2) - 1)^4 ≤ (256 / schneiderAlpha 1) * (1-b) := by
  obtain ⟨T,ho,_⟩ := exists_optimal h0
  let L := linearImage T.toLinearMap K
  have hL : HasOriginInInterior L := hasOriginInInterior_linearImage h0
  rw [← banachMazur_linearImage T] at hd ⊢
  exact (optimal_control hL ho (hp.image T) hd).2

end LpStability.Planar

