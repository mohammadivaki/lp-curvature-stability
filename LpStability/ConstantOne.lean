import LpStability.Curvature
import CurvatureImageIterations.ConvexGeometry.IsotropicEntropyAndOp

/-!
# Constant curvature at p = 1

The curvature function of a ball of radius r is r^(n−1).
Minkowski's uniqueness theorem determines the body up to translation.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace Pointwise

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {r c : ℝ}

private theorem translated_ball_eq (hr : 0 < r) (x : E n) :
    translate (r • unitBall n) x = ConvexBody.closedBall x r hr.le := by
  ext y
  change y ∈ translate (r • unitBall n) x ↔ y ∈ closedBall x r
  rw [mem_translate,mem_closedBall,dist_eq_norm]
  constructor
  · rintro ⟨z,hz,hz'⟩
    rw [← hz',norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)
  · intro h
    refine ⟨r⁻¹ • (y - x),mem_closedBall_zero_iff.mpr ?_,smul_inv_smul₀ hr.ne' _⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div]
    exact (div_le_one hr).mpr h

theorem density_one_ball (hr : 0 < r) (x : E n) (u : Sphere n) :
    density 1 (translate (r • unitBall n) x) u = r^(n-1) := by
  rw [translated_ball_eq hr,density,sub_self,Real.rpow_zero,one_mul,
    ConvexBody.gaussCurvature_closedBall x hr,inv_inv,finrank_euclideanSpace_fin]

/-- At p = 1 a constant curvature function determines a ball of radius r
with arbitrary center. -/
theorem density_one_iff (hn : 2 ≤ n) (hK : K.IsC2Plus) (hr : 0 < r) :
    (∀ u, density 1 K u = r^(n-1)) ↔ ∃ x : E n, K = translate (r • unitBall n) x := by
  refine ⟨fun hd ↦ ?_,by rintro ⟨x,rfl⟩;exact density_one_ball hr x⟩
  let B := r • unitBall n
  have hB : B.IsC2Plus := (ConvexBody.IsC2Plus.closedBall (0 : E n) zero_lt_one).smul hr
  have hB₀ : HasOriginInInterior B := hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n)
  have he (u) : curvatureFn hn hB u = curvatureFn hn hK u := by
    have hu := (density_one_ball hr (0 : E n) u).trans (hd u).symm
    rw [translate_zero,density,density,sub_self,Real.rpow_zero,Real.rpow_zero,one_mul,one_mul] at hu
    exact hu
  have hf : (mixedVolumeContext hn).HasCurvatureFn B (curvatureFn hn hK) := by
    intro L hL
    rw [has_curvature hn hB L hL]
    simp_rw [he]
  obtain ⟨z,hz⟩ := hK.interior_nonempty (by rwa [finrank_euclideanSpace_fin])
  obtain ⟨x,hx⟩ := (mixedVolumeContext hn).minkowski_unique hB₀
    (hasOriginInInterior_translate_neg hz) hf (hasCurvatureFn_translate hn (has_curvature hn hK) (-z))
  refine ⟨x + z,?_⟩
  rw [← translate_translate,← hx,translate_translate,neg_add_cancel,translate_zero]

theorem constant_one (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (hd : ∀ u, density 1 K u = c) :
    ∃ r : ℝ, 0 < r ∧ ∃ x : E n, K = translate (r • unitBall n) x := by
  obtain ⟨u⟩ := sphere_nonempty hn
  have hc : 0 < c := by
    rw [← hd u,density,sub_self,Real.rpow_zero,one_mul]
    exact inv_pos.mpr (hK.isC2Plus.gaussCurvature_pos u)
  let r := c ^ (((n-1:ℕ) : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  refine ⟨r,hr,(density_one_iff hn hK.isC2Plus hr).mp (fun u ↦ ?_)⟩
  rw [hd,show r^(n-1) = c from Real.rpow_inv_natCast_pow hc.le (by omega)]

theorem density_one_unit (hn : 2 ≤ n) (hK : K.IsC2Plus) :
    (∀ u, density 1 K u = 1) ↔ ∃ x : E n, K = translate (unitBall n) x := by
  simpa only [one_pow,one_smul] using density_one_iff hn hK one_pos

end LpStability

