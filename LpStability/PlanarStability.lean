import LpStability.PlanarCompact
import LpStability.PlanarSymmetric
import LpStability.PlanarPole

/-!
# Stability of the planar Blaschke–Santaló inequality

We prove the theorem on p. 452 of M. N. Ivaki, *Stability of the
Blaschke–Santaló inequality in the plane*, Monatsh. Math. 177 (2015).
The proof here uses compactness, the mixed area formula and an affine
normalization of the mean width. It applies to arbitrary planar convex
bodies with nonempty interior.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}


open Papers.arxiv_2408_06172

private theorem inv_gap {r : ℝ} (hr : 1 ≤ r) : 1 - r⁻¹ ≤ r - 1 := by
  have hp := zero_lt_one.trans_le hr
  have hh : 2-r ≤ r⁻¹ := by
    rw [← one_div,le_div_iff₀ hp]
    nlinarith [sq_nonneg (r-1)]
  linarith


theorem fourth_root_pow {ε : ℝ} (he : 0 ≤ ε) : (ε ^ (1 / 4 : ℝ)) ^ 4 = ε := by
  rw [← Real.rpow_mul_natCast he]
  norm_num

private theorem general_bound {ε γ : ℝ} (he : 0 ≤ ε) (hg : 1 ≤ γ)
    (hc : 256 / schneiderAlpha 1 ≤ γ) (h0 : HasOriginInInterior K)
    (hp : ProductBound K (1+ε)⁻¹) (hd : BanachMazur K (unitBall 2) ≤ 1 + tol) :
    BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/4 : ℝ) := by
  have ha := schneiderAlpha_pos (n:=1) le_rfl
  have hg' := zero_lt_one.trans_le hg
  rw [add_comm,← sub_le_iff_le_add]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow,fourth_root_pow he]
  have hi : 1 - (1+ε)⁻¹ ≤ ε := by
    simpa using inv_gap (show 1 ≤ 1+ε by linarith)
  refine (planar_stability h0 hp hd).trans
    ((mul_le_mul_of_nonneg_left hi (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ he))
  exact hc.trans (le_self_pow₀ hg (by decide : (4:ℕ) ≠ 0))

private theorem symmetric_bound {ε γ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/12)
    (hg : 4 * Real.sqrt 3 ≤ γ) (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (hp : ProductBound K (1+ε)⁻¹) (hd : BanachMazur K (unitBall 2) ≤ 1 + tol) :
    BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/2 : ℝ) := by
  obtain ⟨T,ho,_⟩ := exists_optimal h0
  let L := linearImage T.toLinearMap K
  have hL : HasOriginInInterior L := hasOriginInInterior_linearImage h0
  rw [← banachMazur_linearImage T] at hd ⊢
  have hscore := (optimal_control hL ho (hp.image T) hd).1
  have hi : 1 - (1+ε)⁻¹ ≤ ε := by
    simpa using inv_gap (show 1 ≤ 1+ε by linarith)
  have hc : 1 - score L ≤ 3 * ε := hscore.trans (by linarith)
  refine (symmetric_distance hL (symmetric_image hs T) (by linarith)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  refine add_le_add_right ?_ _
  calc
    _ ≤ 4 * Real.sqrt (3 * ε) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num)
    _ = 4 * Real.sqrt 3 * Real.sqrt ε := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _)

/-- The theorem of [15, p. 452], including the endpoint ε = 0. -/
theorem ivaki_2015 :
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
      ∀ {K : ConvexBody (E 2)} {s : E 2} {ε : ℝ} (hs : IsSantaloPoint K s),
        0 ≤ ε → ε ≤ δ →
        Real.pi^2 / (1+ε) ≤ vol K * vol (polarBody (translate K (-s))
          (hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1)) →
        BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/4 : ℝ) ∧
        (IsOriginSymmetric K → BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/2 : ℝ)) := by
  obtain ⟨δ,hδ,hn⟩ := near_of_product
  let γ := max (max 1 (256 / schneiderAlpha 1)) (4 * Real.sqrt 3)
  have hg : 1 ≤ γ := (le_max_left _ _).trans (le_max_left _ _)
  have hc : 256 / schneiderAlpha 1 ≤ γ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨γ,min δ (1/12),zero_lt_one.trans_le hg,lt_min hδ (by norm_num),?_⟩
  intro K s ε hs he he' hv
  obtain ⟨hd,hε⟩ := le_min_iff.mp he'
  have hp := (santalo_bound_iff hs ε).mpr hv
  have hi := ((santalo_iff le_rfl).mp hs).1
  have h0 := hasOriginInInterior_translate_neg hi
  have ht := hn h0 he hd (hp.shift (-s))
  constructor
  · rw [← bm_translate _ (-s)]
    exact general_bound he hg hc h0 (hp.shift (-s)) ht
  · intro hsym
    rw [bm_translate] at ht
    exact symmetric_bound he hε (le_max_right _ _)
      (hasOriginInInterior_of_symmetric hsym ⟨s,hi⟩) hsym hp ht

end LpStability.Planar

