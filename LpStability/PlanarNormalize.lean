import LpStability.PlanarPosition
import LpStability.PlanarProduct
import LpStability.Center

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}

private theorem image_shift (T : E 2 ≃ₗ[ℝ] E 2) (K : ConvexBody (E 2)) (x : E 2) :
    linearImage T.toLinearMap (translate K x) = translate (linearImage T.toLinearMap K) (T x) := by
  ext y
  simp only [SetLike.mem_coe,mem_translate]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z - x,mem_translate.mp hz,map_sub T _ _⟩
  · rintro ⟨z,hz,he⟩
    refine ⟨z + x,?_,?_⟩
    · simpa only [SetLike.mem_coe,mem_translate,add_sub_cancel_right] using hz
    · rw [map_add,he]
      exact sub_add_cancel _ _

private theorem score_shift (K : ConvexBody (E 2)) (x : E 2) :
    score (translate K x) = score K := by
  rw [score,vol_translate,mean_translate le_rfl]; rfl

theorem score_bound (h0 : HasOriginInInterior K) (ho : Optimal K)
    {c : ℝ} (hc : IsFactor K (unitBall 2) c) : 1 ≤ c^2 * score K := by
  obtain ⟨hc,T,x,y,hk,hl⟩ := hc
  let L := linearImage T.symm.toLinearMap (translate K (-x))
  have hs : L ≤ translate (unitBall 2) (-y) := by
    have hh : L ≤ linearImage T.symm.toLinearMap
        (linearImage T.toLinearMap (translate (unitBall 2) (-y))) := Set.image_mono hk
    rwa [← linearImage_comp,T.symm_comp,linearImage_id] at hh
  have ht : translate (unitBall 2) (-y) ≤ c • L := by
    have hh : linearImage T.symm.toLinearMap (linearImage T.toLinearMap (translate (unitBall 2) (-y))) ≤
        linearImage T.symm.toLinearMap (c • translate K (-x)) := Set.image_mono hl
    rw [← linearImage_comp,T.symm_comp,linearImage_id] at hh
    intro z hz
    obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hh hz
    exact ⟨T.symm w,⟨w,hw,rfl⟩,(map_smul T.symm c w).symm⟩
  have hpos := mean_pos (hasOriginInInterior_linearImage (A := T.symm) h0)
  have he : mean L = mean (linearImage T.symm.toLinearMap K) := by
    dsimp [L]; rw [image_shift,mean_translate le_rfl]
  have hμ : 0 < mean L := he.symm ▸ hpos
  have hμ1 : mean L ≤ 1 := by
    have hh : mean L ≤ mean (translate (unitBall 2) (-y)) :=
      avg_mono (continuous_supportOnSphere _) (continuous_supportOnSphere _)
        (le_iff_supportOnSphere_le.mp hs)
    rw [mean_translate le_rfl] at hh
    exact hh.trans_eq (by rw [mean,show supportOnSphere (unitBall 2) = fun _ ↦ 1 from funext supportOnSphere_unitBall,avg_const le_rfl])
  have hv := vol_mono ht
  rw [vol_translate,vol_smul_of_nonneg (zero_le_one.trans hc)] at hv
  have hsc : score L ≤ score K := by
    dsimp [L]; rw [image_shift,score_shift]; exact ho T.symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsc (sq_nonneg c))
  rw [score,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hμ),one_mul,
    ← mul_div_assoc,le_div_iff₀ (vol_unitBall_pos 2)]
  exact (mul_le_of_le_one_left (vol_unitBall_pos 2).le (by nlinarith)).trans hv

theorem score_near (h0 : HasOriginInInterior K) (ho : Optimal K)
    {δ : ℝ} (hd : 0 < δ) (h : BanachMazur K (unitBall 2) ≤ 1 + δ) :
    1 ≤ (1+2*δ)^2 * score K := by
  have hne : {c | IsFactor K (unitBall 2) c}.Nonempty := by
    obtain ⟨a,b,ha,hs⟩ := exists_bounds_supportOnSphere h0
    exact ⟨_, factor_unitBall ha (le_max_left a b)
      (K := K) (fun u ↦ ⟨(hs u).1,(hs u).2.trans (le_max_right _ _)⟩)⟩
  obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt hne (show BanachMazur K (unitBall 2) < 1+2*δ by linarith)
  change IsFactor K (unitBall 2) c at hc
  exact (score_bound h0 ho hc).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans hc.1) hc'.le 2) (score_pos h0).le)

/-- The lower bound is required for every pole. This is equivalent to
testing at the Santaló point, which minimizes the polar area. -/
def ProductBound (K : ConvexBody (E 2)) (b : ℝ) :=
  ∀ x : E 2, HasOriginInInterior (translate K x) →
    b ≤ Convex.polarVolumeProduct ((translate K x : ConvexBody (E 2)) : Set (E 2)) /
      vol (unitBall 2)^2

variable {b : ℝ}

theorem product_eq (h0 : HasOriginInInterior K) :
    Convex.polarVolumeProduct (K : Set (E 2)) / vol (unitBall 2)^2 =
      (vol K / vol (unitBall 2)) * (vol (polarBody K h0) / vol (unitBall 2)) := by
  rw [div_mul_div_comm,← sq]
  rfl

theorem ProductBound.test (h : ProductBound K b) (h0 : HasOriginInInterior K) :
    b ≤ (vol K / vol (unitBall 2)) * powerMean (-2) K := by
  rw [polar_average h0,← product_eq]
  have hh := h 0
  rw [translate_zero] at hh
  exact hh h0

theorem ProductBound.shift (h : ProductBound K b) (x : E 2) :
    ProductBound (translate K x) b := by
  intro y
  rw [translate_translate]
  exact h _

theorem ProductBound.image (h : ProductBound K b) (T : E 2 ≃ₗ[ℝ] E 2) :
    ProductBound (linearImage T.toLinearMap K) b := by
  intro y
  obtain ⟨x,rfl⟩ := T.surjective y
  rw [← image_shift]
  intro hx
  have hh := hasOriginInInterior_linearImage (A := T.symm) hx
  rw [← linearImage_comp,T.symm_comp,linearImage_id] at hh
  rw [coe_linearImage]
  change b ≤ Convex.polarVolumeProduct (T '' (translate K x : Set (E 2))) / _
  rw [Convex.polarVolumeProduct_image_linearEquiv]
  exact h x hh

theorem ProductBound.scale (h : ProductBound K b) {s : ℝ} (hs : 0 < s) :
    ProductBound (s • K) b := by
  let T : E 2 ≃ₗ[ℝ] E 2 := LinearEquiv.smulOfUnit (Units.mk0 s hs.ne')
  exact h.image T

theorem ratio_product (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K) :
    ProductBound K (ratio (-2) K)⁻¹ := by
  obtain ⟨m,M,hm,hmM,hR,hr⟩ := ratio_bounds le_rfl hK h0 (-2)
  intro x hx
  rw [product_eq hx,vol_translate,hr,inv_div]
  exact product_lower hK h0 hm hmM hR x hx

theorem ratio_product_santalo (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hs : IsCenter (-2) K 0) : ProductBound K (Real.sqrt (ratio (-2) K))⁻¹ := by
  obtain ⟨m,M,hm,hmM,hR,hr⟩ := ratio_bounds le_rfl hK h0 (-2)
  intro x hx
  rw [product_eq hx,vol_translate,hr,← Real.sqrt_inv,inv_div]
  refine (polar_product_lower hK h0 hm hmM hR).trans (mul_le_mul_of_nonneg_left ?_ (div_pos (vol_pos_of_hasOriginInInterior h0) (vol_unitBall_pos 2)).le)
  rw [← polar_average h0,← polar_average hx]
  have hx' : -x ∈ interior (K : Set (E 2)) :=
    mem_interior_of_hasOriginInInterior_translate_neg (by rwa [neg_neg])
  simpa only [neg_zero,translate_zero,neg_neg] using
    Negative.center_min le_rfl (by norm_num) hs hx'

end LpStability.Planar

