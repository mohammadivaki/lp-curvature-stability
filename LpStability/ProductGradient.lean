import LpStability.ProductEstimates
import LpStability.PaperEnergy
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace ProductGradient
open FirstVariation

theorem reciprocal (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    P (supportOnSphere K) = (1 / vol (unitBall n)^2) * Gradient.energy (-(n:ℝ)) K := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hb := vol_unitBall_pos n
  have hv := vol_pos_of_hasOriginInInterior h0
  have hw := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  rw [P_support hn h0, Gradient.energy, volume_product hn h0, div_neg_eq_neg_div,
    div_self hn'.ne',Real.rpow_neg_one]
  field_simp

theorem grad (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (u : Sphere n) :
    PGradient K h0 u = (1 / vol (unitBall n)^2) * Gradient.grad (-(n:ℝ)) K u := by
  have hb := vol_unitBall_pos n
  have hv := vol_pos_of_hasOriginInInterior h0
  have hw := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hu := supportOnSphere_pos_of_hasOriginInInterior h0 u
  rw [PGradient_eq,Gradient.grad,Gradient.factor,mul_neg,← mul_assoc,← mul_div_assoc,
    ← mul_assoc,← reciprocal hn h0, P_support hn h0,powerMean_polar hn h0,defect,quotient_polar hn h0,
    show -(n:ℝ)-1 = -((n+1:ℕ):ℝ) by push_cast; ring,Real.rpow_neg hu.le,Real.rpow_natCast]
  field_simp
  ring

def lower (n : ℕ) := (1/2:ℝ)^n * vol (unitBall n)
def bound (n : ℕ) := vol (unitBall n)^2 / lower n * (lower n ^ 2)⁻¹ ^ 2 / (1/2:ℝ)^(n+1)

theorem lower_pos (n : ℕ) : 0 < lower n :=
  mul_pos (by positivity) (vol_unitBall_pos n)

theorem bound_pos (n : ℕ) : 0 < bound n := by
  have hl := lower_pos n
  have hv := vol_unitBall_pos n
  unfold bound
  positivity

/-- Estimates (3.13) and (3.14) with one factor of the polar volume. -/
theorem polar_difference (hn : 2 ≤ n) (he : IsCenter (-(n:ℝ)) K 0)
    (hK : K.IsSmoothStrictlyConvex) (hk : Near K (1/2)) {m M : ℝ} (hm : 0 < m)
    (hM : 0 < M) (hb : ∀ u, m ≤ centroAffineCurvature K u ∧ centroAffineCurvature K u ≤ M)
    (u : Sphere n) :
    vol (polarBody K he.1) * |vol K / vol (polarBody K he.1) - density (-(n:ℝ)) K u| ≤
      vol (unitBall n)^2 / lower n * (M/m - 1) := by
  have h0 : HasOriginInInterior K := he.1
  let w := vol (polarBody K h0)
  have hw : 0 < w := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hw' : lower n ≤ w := (hk.polar_volumes hn h0).1
  have h1 := (eq_3_13 hn h0 hK hm hM hb).2.2 u
  rw [centroAffineCurvature,one_div,inv_inv] at h1
  have h2 := eq_3_14 hn he hK hm hM hb
  have hmM := (hb u).1.trans (hb u).2
  have h3 : w / M ≤ vol (unitBall n)^2 / lower n := by
    rw [div_le_div_iff₀ hM (lower_pos n), mul_comm _ M]
    exact (mul_le_mul_of_nonneg_left hw' hw.le).trans ((sq w).symm.le.trans h2)
  refine (mul_le_mul_of_nonneg_left h1 hw.le).trans ?_
  have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr ((one_le_div hm).mpr hmM))
  refine le_trans (le_of_eq ?_) h4
  field_simp

theorem pointwise (hn : 2 ≤ n) (he : IsCenter (-(n:ℝ)) K 0)
    (hK : K.IsSmoothStrictlyConvex) (hk : Near K (1/2)) (u : Sphere n) :
    |PGradient K he.1 u| ≤ bound n * (ratio (-(n:ℝ)) K - 1) := by
  have h0 : HasOriginInInterior K := he.1
  obtain ⟨a,b,ha,hab,h,hr⟩ := ratio_bounds hn hK h0 (-(n:ℝ))
  have hb := ha.trans_le hab
  have hw := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hv := vol_pos_of_hasOriginInInterior h0
  have hl := lower_pos n
  have hu := supportOnSphere_pos_of_hasOriginInInterior h0 u
  have hd := polar_difference hn he hK hk (inv_pos.mpr hb) (inv_pos.mpr ha)
    (fun v ↦ ⟨(inv_le_inv₀ hb (ha.trans_le (h v).1)).mpr (h v).2,
      (inv_le_inv₀ (ha.trans_le (h v).1) ha).mpr (h v).1⟩) u
  rw [inv_div_inv,← hr] at hd
  have hP : P (supportOnSphere K) ≤ (lower n ^ 2)⁻¹ := by
    rw [P_support hn h0,inv_le_inv₀ (mul_pos hv hw) (by positivity),sq]
    exact mul_le_mul hk.volumes.1 (hk.polar_volumes hn h0).1 hl.le hv.le
  have hP' : 0 < P (supportOnSphere K) := by rw [P_support hn h0]; positivity
  have hR := sub_nonneg.mpr (defect_le hn hK h0 (-(n:ℝ))).1
  change |PGradient K h0 u| ≤ _
  rw [PGradient_eq h0 u,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ vol (polarBody K h0) * P (supportOnSphere K)^2 / supportOnSphere K u ^ (n+1)),
    div_mul_eq_mul_div, mul_right_comm, bound,div_mul_eq_mul_div,mul_right_comm _ _ (ratio _ _ - 1)]
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (pow_le_pow_left₀ (by norm_num) (hk.bounds le_rfl u).1 _)
  exact mul_le_mul hd (pow_le_pow_left₀ hP'.le hP _) (sq_nonneg _) (by positivity)

theorem squared (hn : 2 ≤ n) (he : IsCenter (-(n:ℝ)) K 0)
    (hK : K.IsSmoothStrictlyConvex) (hk : Near K (1/2)) :
    avg (fun u ↦ PGradient K he.1 u ^ 2) ≤ (bound n)^2 * (ratio (-(n:ℝ)) K - 1)^2 := by
  have h0 : HasOriginInInterior K := he.1
  have hc : Continuous (PGradient K h0) := by
    refine continuous_const.mul (Continuous.sub ?_ (continuous_const.mul
      (continuous_reciprocal hn hK.isC2Plus)))
    exact continuous_const.div ((continuous_supportOnSphere K).pow (n+1))
      (fun u ↦ pow_ne_zero (n+1) (supportOnSphere_pos_of_hasOriginInInterior h0 u).ne')
  change avg (fun u ↦ PGradient K h0 u ^ 2) ≤ _
  rw [← mul_pow,← avg_const (n := n) hn ((bound n * (ratio (-(n:ℝ)) K - 1))^2)]
  refine avg_mono (hc.pow _) continuous_const (fun u ↦ ?_)
  rw [← sq_abs (PGradient _ _ _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (pointwise hn he hK hk u) _

/-- The squared form of (3.12), with α = 1/2, in the normalization of (3.11). -/
theorem eq_3_12 (hn : 2 ≤ n) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K : ConvexBody (E n)} (h0 : HasOriginInInterior K),
      K.IsSmoothStrictlyConvex → Near K ρ →
      |P (supportOnSphere K) - 1 / vol (unitBall n)^2| ≤ C * avg (fun u ↦ PGradient K h0 u^2) := by
  obtain ⟨A,B,ρ,hA,_,hρ,hρ',h⟩ := Gradient.inequality hn (p := -(n:ℝ)) le_rfl
    (neg_neg_of_pos (by positivity))
  obtain ⟨δ,hδ,ha⟩ := exists_ellipsoid hn hρ
  have hc : 0 < 1 / vol (unitBall n)^2 := one_div_pos.mpr (sq_pos_of_pos (vol_unitBall_pos n))
  refine ⟨A/(1 / vol (unitBall n)^2),min ρ δ,div_pos hA hc,
    lt_min hρ hδ,(min_le_left _ _).trans hρ',?_⟩
  intro K h0 hK hk
  obtain ⟨T,hL,_,hl,hz,c,hd⟩ := ha (hk.mono (min_le_right _ _))
  obtain ⟨h1,h2⟩ := h hK hL (hk.mono (min_le_left _ _)) hl hz hd (product_ellipsoid hn T)
  exact (Gradient.rescale hc (reciprocal hn h0) (grad hn h0) h1 h2).1

end ProductGradient
end LpStability

