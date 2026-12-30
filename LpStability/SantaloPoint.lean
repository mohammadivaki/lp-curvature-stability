import LpStability.ProductEstimates
import LpStability.Widths
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


theorem width_neg_iff (hn : 2 ≤ n) (hp : p < 0) (he : e ∈ interior (K : Set (E n))) :
    width p K = powerMean p (translate K (-e)) ↔ IsCenter p K e := by
  refine ⟨fun hw ↦ ?_,width_neg_eq hn hp⟩
  obtain ⟨x,hx,_⟩ := exists_unique_center hn (hp.trans zero_lt_one) ⟨e,he⟩
  have hd := Negative.segment hn hp hx he
  rw [← hw,width_neg_eq hn hp hx,sub_self,mul_zero,zero_mul] at hd
  have hh : x = e := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-e)]))
  rwa [hh] at hx

/-- The polar volume definition on p. 6. -/
def IsSantaloPoint (K : ConvexBody (E n)) (x : E n) : Prop :=
  ∃ h : x ∈ interior (K : Set (E n)), ∀ (y : E n) (hy : y ∈ interior (K : Set (E n))),
    vol (polarBody (translate K (-x)) (hasOriginInInterior_translate_neg h)) ≤
    vol (polarBody (translate K (-y)) (hasOriginInInterior_translate_neg hy))

theorem santalo_iff (hn : 2 ≤ n) : IsSantaloPoint K e ↔ IsCenter (-(n:ℝ)) K e := by
  have hp := neg_neg_of_pos (by positivity : 0 < (n:ℝ))
  have hb := vol_unitBall_pos n
  have h {x y : E n} (hx : x ∈ interior (K : Set (E n))) (hy : y ∈ interior (K : Set (E n))) :
      powerMean (-(n:ℝ)) (translate K (-x)) ≤ powerMean (-(n:ℝ)) (translate K (-y)) ↔
      vol (polarBody (translate K (-x)) (hasOriginInInterior_translate_neg hx)) ≤
      vol (polarBody (translate K (-y)) (hasOriginInInterior_translate_neg hy)) := by
    rw [powerMean_polar hn (hasOriginInInterior_translate_neg hx),
      powerMean_polar hn (hasOriginInInterior_translate_neg hy),div_le_div_iff_of_pos_right hb]
  constructor
  · rintro ⟨he,hmin⟩
    obtain ⟨x,hx,_⟩ := exists_unique_center hn (hp.trans zero_lt_one) ⟨e,he⟩
    rw [← width_neg_iff hn hp he,width_neg_eq hn hp hx]
    exact le_antisymm (Negative.center_min hn hp hx he) ((h he hx.1).mpr (hmin x hx.1))
  · exact fun he ↦ ⟨he.1,fun _ hy ↦ (h he.1 hy).mp (Negative.center_min hn hp he hy)⟩

theorem exists_unique_santalo (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) :
    ∃! x, IsSantaloPoint K x := by
  simp only [santalo_iff hn]
  have : 0 < (n:ℝ) := by positivity
  exact exists_unique_center hn (by linarith) hi

/-- Both extrema in (1.1) are invariant since the range is unchanged. -/
theorem eq_1_1 (hK : K.IsSmoothStrictlyConvex)
    (T : E n ≃ₗ[ℝ] E n) (hd : LinearMap.det T.toLinearMap = 1) :
    (⨅ u, centroAffineCurvature (linearImage T.toLinearMap K) u) =
      (⨅ u, centroAffineCurvature K u) ∧
    (⨆ u, centroAffineCurvature (linearImage T.toLinearMap K) u) =
      (⨆ u, centroAffineCurvature K u) := by
  have he : range (centroAffineCurvature (linearImage T.toLinearMap K)) =
      range (centroAffineCurvature K) := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨Affine.direction T u,?_⟩
      simp only [centroAffineCurvature,density_linearImage hK T,hd,one_pow,one_mul]
    · rintro ⟨u,rfl⟩
      refine ⟨Affine.direction T.symm u,?_⟩
      simp only [centroAffineCurvature,density_linearImage hK T,hd,one_pow,one_mul,
        Affine.direction_inverse]
  exact ⟨congrArg sInf he,congrArg sSup he⟩

end LpStability
