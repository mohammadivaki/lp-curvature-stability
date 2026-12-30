import LpStability.PlanarLocal
import LpStability.PlanarSandwich
import LpStability.PlanarLimit

/-!
# Compactness for the planar volume product

Normalize by John's theorem and pass to a Hausdorff limit. The equality
case of the Blaschke–Santaló inequality identifies the limit as an ellipse.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}


private theorem ellipsoid_near {A : ℕ → ConvexBody (E 2)}
    (hA : Tendsto A atTop (𝓝 K)) (T : E 2 ≃ₗ[ℝ] E 2) (x : E 2)
    (he : K = translate (linearImage T.toLinearMap (unitBall 2)) x) :
    ∀ᶠ i in atTop, BanachMazur (A i) (unitBall 2) ≤ 1 + tol := by
  have ht : Tendsto (fun i ↦ translate (A i) (-x)) atTop (𝓝 (translate K (-x))) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun i ↦ ?_) (tendsto_iff_dist_tendsto_zero.mp hA))
    refine dist_le_of_abs_supportOnSphere_sub_le dist_nonneg fun u ↦ ?_
    rw [← supportOnSphere_sub_inner_eq_translate,← supportOnSphere_sub_inner_eq_translate,
      sub_sub_sub_cancel_right]
    exact abs_supportOnSphere_sub_le_dist _ _ u
  rw [he,translate_translate,add_neg_cancel,translate_zero] at ht
  have hl := ((continuous_linearImage T.symm.toLinearMap).tendsto _).comp ht
  rw [← linearImage_comp,T.symm_comp,linearImage_id] at hl
  let d := min (1/2) (tol/4)
  have hd : 0 < d := lt_min (by norm_num) (div_pos tol_pos (by norm_num))
  have hd' : d ≤ 1/2 := min_le_left _ _
  filter_upwards [Metric.tendsto_nhds.mp hl d hd] with i hi
  rw [← bm_translate _ (-x),← banachMazur_linearImage T.symm]
  refine (banachMazur_le_unitBall (a := 1-d) (b := 1+d) (by linarith) (by linarith) ?_).trans ?_
  · intro u
    have hu := (abs_supportOnSphere_sub_le_dist _ _ u).trans hi.le
    simp only [Function.comp_apply,supportOnSphere_unitBall] at hu
    constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
  · refine le_trans (b := 1+4*d) ?_ (by linarith [show d ≤ tol/4 from min_le_right _ _])
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem near_of_product :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : ConvexBody (E 2)} {ε : ℝ},
      HasOriginInInterior K → 0 ≤ ε → ε ≤ δ → ProductBound K (1+ε)⁻¹ →
      BanachMazur K (unitBall 2) ≤ 1 + tol := by
  obtain ⟨R,hR,hn⟩ := exists_sandwich
  by_contra! h
  have bad (i : ℕ) : ∃ (ε : ℝ) (A : ConvexBody (E 2)),
      0 ≤ ε ∧ ε ≤ 1 / (i+1 : ℝ) ∧
      (∀ u, 1 ≤ supportOnSphere A u ∧ supportOnSphere A u ≤ R) ∧
      ProductBound A (1+ε)⁻¹ ∧ 1 + tol < BanachMazur A (unitBall 2) := by
    obtain ⟨K,ε,h0,hε,hi,hp,hd⟩ := h (1 / (i+1 : ℝ)) (by positivity)
    obtain ⟨T,x,hi',ho⟩ := hn h0
    refine ⟨ε,_,hε,hi,?_,(hp.image T).shift x,?_⟩
    · intro u
      have hl := le_iff_supportOnSphere_le.mp hi' u
      have hu := le_iff_supportOnSphere_le.mp ho u
      rw [supportOnSphere_unitBall] at hl
      rw [supportOnSphere_smul_body _ (zero_le_one.trans hR),
        supportOnSphere_unitBall,mul_one] at hu
      exact ⟨hl,hu⟩
    · rwa [bm_translate,banachMazur_linearImage]
  choose ε A hε hi hb hp hd using bad
  obtain ⟨φ,L,hφ,hL,hA⟩ := blaschke_selection zero_lt_one hR hb
  have h0 := hasOriginInInterior_of_pos_lower_bound zero_lt_one (K := L) (fun u ↦ (hL u).1)
  have he : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero hε hi tendsto_one_div_add_atTop_nhds_zero_nat
  have hi' : Tendsto (fun i ↦ (1+ε i)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add he).inv₀ (by norm_num)
  obtain ⟨T,x,hx⟩ := product_limit h0 hA (hi'.comp hφ.tendsto_atTop) (fun i ↦ hp (φ i))
  obtain ⟨i,hi⟩ := (ellipsoid_near hA T x hx).exists
  exact (hd (φ i)).not_ge hi

end LpStability.Planar

