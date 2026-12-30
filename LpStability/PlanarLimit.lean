import LpStability.PlanarNormalize
import LpStability.SantaloEquality

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

variable {K : ConvexBody (E 2)} {A : ℕ → ConvexBody (E 2)} {b : ℕ → ℝ}

private theorem product_tendsto (h0 : HasOriginInInterior K)
    (hi : ∀ i, HasOriginInInterior (A i)) (hA : Tendsto A atTop (𝓝 K)) :
    Tendsto (fun i ↦ Convex.polarVolumeProduct (A i : Set (E 2)) / vol (unitBall 2)^2)
      atTop (𝓝 (vol K * vol (polarBody K h0) / vol (unitBall 2)^2)) := by
  let B := {L : ConvexBody (E 2) // (0 : E 2) ∈ interior (L : Set (E 2))}
  let L : B := ⟨K,h0⟩
  let X : ℕ → B := fun i ↦ ⟨A i,hi i⟩
  have hx : Tendsto X atTop (𝓝 L) := tendsto_subtype_rng.mpr hA
  have hp : Tendsto (fun i ↦ (A i).polarBody (hi i)) atTop (𝓝 (K.polarBody h0)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp
      (ConvexBody.continuous_polarBody_subtype.continuousAt.tendsto.comp hx)
  rw [polarBody_eq_paperLib]
  exact ((tendsto_vol_of_tendsto h0 hA).mul
    (tendsto_vol_of_tendsto (K.zero_mem_interior_polarBody h0) hp)).div_const _

/-- Test the lower bound along the sequence at the fixed Santaló point
of the limit. Equality in the Blaschke–Santaló inequality gives an ellipse. -/
theorem product_limit (h0 : HasOriginInInterior K) (hA : Tendsto A atTop (𝓝 K))
    (hb : Tendsto b atTop (𝓝 1)) (h : ∀ i, ProductBound (A i) (b i)) :
    ∃ (T : E 2 ≃ₗ[ℝ] E 2) (x : E 2), K = translate (linearImage T.toLinearMap (unitBall 2)) x := by
  obtain ⟨s,hs,_⟩ := exists_unique_santalo (K := K) le_rfl ⟨0,h0⟩
  have hM := hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1
  let X := fun i ↦ translate (A i) (-s)
  have hx : Tendsto X atTop (𝓝 (translate K (-s))) := by
    refine tendsto_iff_uniform_supportOnSphere.mpr fun ε hε ↦ ?_
    obtain ⟨N,hN⟩ := tendsto_iff_uniform_supportOnSphere.mp hA ε hε
    refine ⟨N,fun i hi u ↦ ?_⟩
    simp only [X,supportOnSphere,supportFn_translate,add_sub_add_right_eq_sub]
    exact hN i hi u
  obtain ⟨a,_,ha,hm⟩ := exists_bounds_supportOnSphere hM
  obtain ⟨N,hN⟩ := tendsto_iff_uniform_supportOnSphere.mp hx a ha
  have hi (i : ℕ) : HasOriginInInterior (X (i+N)) := by
    apply (X (i+N)).zero_mem_interior_iff_forall_sphere_pos.mpr
    intro u
    change 0 < supportOnSphere (X (i+N)) u
    linarith only [(abs_lt.mp (hN (i+N) (Nat.le_add_left N i) u)).1,(hm u).1]
  have hv := product_tendsto hM hi (hx.comp (tendsto_add_atTop_nat N))
  have hl := le_of_tendsto_of_tendsto (hb.comp (tendsto_add_atTop_nat N)) hv
    (Eventually.of_forall fun i ↦ h (i+N) (-s) (hi i))
  rw [vol_translate,one_le_div (sq_pos_of_pos (vol_unitBall_pos 2))] at hl
  obtain ⟨hu,he⟩ := blaschke_santalo_equality le_rfl hs
  exact he.mp (le_antisymm hu hl)

end LpStability.Planar
