import PaperLib.Geometry.Convex.Centroid
import LpStability.Hausdorff
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


open Papers.arxiv_2408_06172
namespace Hausdorff

theorem centroid (hv : vol K = vol (unitBall n)) (hd : dist K (unitBall n) ≤ 1) :
    ‖Convex.centroid (K : Set (E n))‖ ≤ 2 * ((n:ℝ)*2^n) * dist K (unitBall n) := by
  let d := dist K (unitBall n)
  have hd0 : 0 ≤ d := dist_nonneg
  have hd1 : 1+d ≤ 2 := by unfold d; linarith
  let B := closedBall (0 : E n) (1+d)
  let A := (K : Set (E n))
  have hsub : A ⊆ B := outer K
  have hi : IntegrableOn (fun x : E n ↦ x) B volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hvb : volume.real B = (1+d)^n * vol (unitBall n) := by
    have hh : B = ((1+d) • unitBall n : ConvexBody (E n)) := by
      change closedBall (0 : E n) (1+d) = (1+d) • closedBall (0 : E n) 1
      rw [smul_closedBall _ _ (by positivity),smul_zero,Real.norm_of_nonneg (by positivity),mul_one]
    rw [hh]
    exact vol_smul_of_nonneg (by positivity) _
  have hb : 0 < volume.real B := hvb.symm ▸ mul_pos (pow_pos (by positivity) n) (vol_unitBall_pos n)
  have hne : -B = B := by ext x; simp [B]
  have hzero := Convex.centroid_eq_zero_of_neg_eq hne
  rw [Convex.centroid_def,smul_eq_zero] at hzero
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B \ A)
    (f := fun x ↦ x) (C := 2)
    ((measure_mono sdiff_subset).trans_lt (isCompact_closedBall _ _).measure_lt_top)
    (fun x hx ↦ (mem_closedBall_zero_iff.mp hx.1).trans hd1)
  have hmeas : MeasurableSet A := K.isCompact.measurableSet
  rw [setIntegral_sdiff hmeas hi hsub,hzero.resolve_left (inv_ne_zero hb.ne'),zero_sub,norm_neg,
    measureReal_sdiff hsub hmeas (isCompact_closedBall _ _).measure_lt_top.ne,hvb] at hbound
  have hA : volume.real A = vol (unitBall n) := hv
  rw [hA] at hbound
  rw [Convex.centroid_def,norm_smul,Real.norm_of_nonneg (by positivity)]
  change (volume.real A)⁻¹ * ‖∫ x in A, x‖ ≤ _
  rw [hA,inv_mul_eq_div,div_le_iff₀ (vol_unitBall_pos n)]
  have he := (Urysohn.pow_bound (show 1 ≤ 1+d by linarith) n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd1 n)
      (mul_nonneg (by positivity) (by linarith)))
  change _ ≤ 2*((n:ℝ)*2^n)*d*vol (unitBall n)
  linarith only [hbound,mul_le_mul_of_nonneg_right he (vol_unitBall_pos n).le]

theorem center_dist (hv : vol K = vol (unitBall n)) (hd : dist K (unitBall n) ≤ 1) :
    dist (translate K (-(Convex.centroid (K : Set (E n))))) (unitBall n) ≤
      (1+2*((n:ℝ)*2^n)) * dist K (unitBall n) := by
  let c := Convex.centroid (K : Set (E n))
  refine dist_le_of_abs_supportOnSphere_sub_le (by positivity) fun u ↦ ?_
  rw [← supportOnSphere_sub_inner_eq_translate,sub_right_comm]
  apply (abs_sub _ _).trans
  have hc : |⟪c,u.val⟫| ≤ ‖c‖ := by
    simpa [mem_sphere_zero_iff_norm.mp u.property] using abs_real_inner_le_norm c u.val
  linarith only [abs_supportOnSphere_sub_le_dist K (unitBall n) u,hc.trans (centroid hv hd)]

theorem eq_center_translate (hv : vol K = vol (unitBall n)) (x : E n) :
    translate (translate K x) (-(Convex.centroid (translate K x : Set (E n)))) =
      translate K (-(Convex.centroid (K : Set (E n)))) := by
  have he : (translate K x : Set (E n)) = x +ᵥ (K : Set (E n)) := by
    change (fun y ↦ y+x) '' (K : Set (E n)) = (fun y ↦ x+y) '' (K : Set (E n))
    congr 1; funext; exact add_comm _ _
  have hp : 0 < volume.real (K : Set (E n)) := (vol_unitBall_pos n).trans_eq hv.symm
  rw [he,Convex.centroid_vadd_of_isCompact x K.isCompact hp,CurvatureImageIterations.translate_translate]
  congr 1; abel

end Hausdorff

open Hausdorff

/-- Remark 3.3, the Hausdorff estimate after placing the centroid at the origin. -/
theorem remark_3_3_hausdorff (hn : 2 ≤ n) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {p ε : ℝ}, 1 ≤ p → ε ≤ η →
    ∀ {K : ConvexBody (E n)}, vol K = vol (unitBall n) →
    (interior (K : Set (E n))).Nonempty → width p K ≤ 1 + ε →
    dist (translate K (-(Convex.centroid (K : Set (E n))))) (unitBall n) ≤
      C * ε^(1 / ((n:ℝ)+1)) := by
  cases n with
  | zero => omega
  | succ n =>
    have hn' : 1 ≤ n := by omega
    let a := schneiderAlpha n
    have ha : 0 < a := schneiderAlpha_pos hn'
    let C := (4^n * 4 / a)^(((n+2:ℕ):ℝ)⁻¹)
    have hc : 0 < C := by unfold C; positivity
    refine ⟨(1+2*(((n+1:ℕ):ℝ)*2^(n+1)))*C,min 1 (a / (4^n*4)),
      by positivity,by positivity,?_⟩
    intro p ε hp he K hv hi hw
    have hu := Urysohn.one_le_mean hn hv
    have hm := (Real.self_le_rpow_of_one_le hu hp).trans
      ((Urysohn.mean_le_power_width hn hp hi).trans hw)
    have hε : 0 ≤ ε := by linarith
    have he1 := he.trans (min_le_left _ _)
    have he' := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right _ _))
    obtain ⟨z,hz⟩ := Urysohn.centered_support hn hv (by linarith)
    let T := translate K (-z)
    let d := dist T (unitBall (n+1))
    have hd0 : 0 ≤ d := dist_nonneg
    have hs := Hausdorff.schneider hn' T
    have ht := hs.trans (mul_le_mul_of_nonneg_left
      (hz.trans (show 4*(Urysohn.mean K - 1) ≤ 4*ε by linarith)) (by positivity))
    obtain ⟨hd,hb⟩ := Hausdorff.scalar (n := n) ha hd0 hε (by linarith only [he']) ht
    have hh : d^(n+2) ≤ 4^n*4/a*ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith only [hb]
    have hpow := Real.rpow_le_rpow (pow_nonneg hd0 _) hh
      (show 0 ≤ ((n+2:ℕ):ℝ)⁻¹ by positivity)
    rw [Real.mul_rpow (by positivity) hε,← Real.rpow_natCast,← Real.rpow_mul hd0,
      mul_inv_cancel₀ (by positivity),Real.rpow_one] at hpow
    rw [← eq_center_translate hv (-z), show 1/(((n+1:ℕ):ℝ)+1) =
      (((n+2:ℕ):ℝ)⁻¹) by push_cast; ring, mul_assoc]
    exact (center_dist (by rwa [vol_translate]) hd).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))

end LpStability
