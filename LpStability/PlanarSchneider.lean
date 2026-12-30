import LpStability.PlanarNormalize
import Papers.arxiv_2408_06172.DiameterBound

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}

open Papers.arxiv_2408_06172

def dev (K : ConvexBody (E 2)) := avg (fun u ↦ (supportOnSphere K u - 1)^2)

theorem dev_nonneg (K : ConvexBody (E 2)) : 0 ≤ dev K := avg_nn (fun _ ↦ sq_nonneg _)

theorem planar_schneider (K : ConvexBody (E 2)) :
    ∃ d : ℝ, 0 ≤ d ∧ (∀ u, |supportOnSphere K u - 1| ≤ d) ∧
      schneiderAlpha 1 * d ^ 3 ≤ 2*(1+d) * dev K := by
  let d := hausdorffSupportDist (n := 1) K (unitBall 2)
  have he (u : Sphere 2) : |supportOnSphere K u - 1| ≤ d := by
    change _ ≤ sSup (Set.range fun x : Sphere 2 ↦
      |K.innerSupportFun x.val - (unitBall 2).innerSupportFun x.val|)
    have hh : (fun x : Sphere 2 ↦ |K.innerSupportFun x.val - (unitBall 2).innerSupportFun x.val|) =
        (fun x : Sphere 2 ↦ |supportOnSphere K x - 1|) := funext fun x ↦ by
      rw [← supportOnSphere_unitBall x]
      rfl
    rw [hh]
    have hc : Continuous (fun x ↦ |supportOnSphere K x - 1|) :=
      ((continuous_supportOnSphere K).sub continuous_const).abs
    exact le_csSup (isCompact_range hc).bddAbove ⟨u,rfl⟩
  obtain ⟨u⟩ := sphere_nonempty (n := 2) le_rfl
  have hd := (abs_nonneg _).trans (he u)
  refine ⟨d,hd,he,?_⟩
  let U := (K : Set (E 2)) ∪ (unitBall 2 : Set (E 2))
  have hs : U ⊆ closedBall (0:E 2) (1+d) := by
    refine Set.union_subset ?_ (closedBall_subset_closedBall (by linarith))
    refine (subset_closedBall_iff_supportOnSphere_le (by linarith)).mpr (fun v ↦ ?_)
    linarith [(abs_le.mp (he v)).2]
  have hu : 0 < diam U := by
    have hu1 : u.val ∈ U := Or.inr (mem_closedBall.mpr (le_of_eq u.property))
    have hu0 : (0:E 2) ∈ U := Or.inr (mem_closedBall_self zero_le_one)
    exact lt_of_lt_of_le (dist_pos.mpr (unit_ne u))
      (dist_le_diam_of_mem (isBounded_closedBall.subset hs) hu1 hu0)
  have hu' := (diam_mono hs isBounded_closedBall).trans (diam_closedBall (by linarith : 0 ≤ 1+d))
  have hl : l2Dist (n:=1) K (unitBall 2) ^ 2 = dev K := by
    have heq : sphereAvg (n:=1)
        (fun x ↦ (K.innerSupportFun x.val - (unitBall 2).innerSupportFun x.val)^2) = dev K := by
      rw [sphereAvg_def,integral_const,smul_eq_mul,mul_one,dev,avg]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (supportOnSphere K x - supportOnSphere (unitBall 2) x)^2 =
        (supportOnSphere K x - 1)^2
      rw [supportOnSphere_unitBall x]
    rw [l2Dist_def,heq,Real.sq_sqrt (dev_nonneg K)]
  have hh := schneider_l2Dist_sq_ge (n:=1) le_rfl K (unitBall 2)
  rw [hl,pow_one,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ hu] at hh
  exact hh.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_right hu' (dev_nonneg K))

private theorem taylor {x : ℝ} (hx : 7/8 ≤ x) :
    x ^ (-2:ℝ) ≤ 1 - 2 * (x-1) + 5 * (x-1)^2 := by
  have hp : 0 < x := by linarith
  rw [Real.rpow_neg hp.le,Real.rpow_two,inv_le_iff_one_le_mul₀ (sq_pos_of_pos hp)]
  have he : 0 ≤ 5*x^2 - 2*x - 1 := by nlinarith
  linarith only [mul_nonneg he (sq_nonneg (x-1))]

private theorem polar_bound (hm : mean K = 1) (hs : ∀ u, 7/8 ≤ supportOnSphere K u) :
    powerMean (-2) K ≤ 1 + 5 * dev K := by
  have h0 := hasOriginInInterior_of_pos_lower_bound (by norm_num : (0:ℝ) < 7/8) hs
  have hc : Continuous (fun x ↦ supportOnSphere K x - 1) :=
    (continuous_supportOnSphere K).sub continuous_const
  have h1 : Continuous (fun x ↦ 1 - 2*(supportOnSphere K x - 1)) :=
    continuous_const.sub (continuous_const.mul hc)
  have he := avg_mono (cont_power h0 (-2))
    (g := fun x ↦ 1 - 2 * (supportOnSphere K x - 1) + 5 * (supportOnSphere K x - 1)^2)
    (h1.add (continuous_const.mul (hc.pow 2))) (fun u ↦ taylor (hs u))
  rw [avg_add h1 (g := fun x ↦ 5 * (supportOnSphere K x - 1)^2) (continuous_const.mul (hc.pow 2)),
    avg_sub (f := fun _ ↦ 1) (g := fun x ↦ 2 * (supportOnSphere K x - 1)) continuous_const
      (continuous_const.mul hc),avg_mul,avg_mul,avg_const le_rfl,
    avg_sub (continuous_supportOnSphere _) continuous_const,avg_const le_rfl,← mean,hm,
    sub_self,mul_zero,sub_zero] at he
  exact he

def tol := min 1 (schneiderAlpha 1 / 2000)

theorem tol_pos : 0 < tol :=
  lt_min zero_lt_one (div_pos (schneiderAlpha_pos le_rfl) (by norm_num))

theorem small_dev {v a : ℝ} (hv : 8 * v ≤ 1 - a) (hv0 : 0 ≤ v)
    (h : 1 ≤ (1+2*tol)^2 * a) : v ≤ tol := by
  have h1 : a ≤ 1 := by linarith
  have ht := tol_pos
  have ht' : tol ≤ 1 := min_le_left _ _
  have hx : (1+2*tol)^2 ≤ 1+8*tol := by nlinarith
  linarith only [hv,h,hx,mul_le_mul_of_nonneg_right
    (show 1 ≤ (1+2*tol)^2 by nlinarith) (sub_nonneg.mpr h1)]

theorem stability_normalized {b : ℝ} (hb : ProductBound K b) (hm : mean K = 1)
    (hv : 8 * dev K ≤ 1 - vol K / vol (unitBall 2)) (hsmall : dev K ≤ tol) :
    1 - vol K / vol (unitBall 2) ≤ 3 * (1-b) ∧
    (BanachMazur K (unitBall 2) - 1)^4 ≤ (256 / schneiderAlpha 1) * (1-b) := by
  obtain ⟨d,hd,h,he⟩ := planar_schneider K
  have ha := schneiderAlpha_pos (n := 1) le_rfl
  have hnn := dev_nonneg K
  have hd' : d < 1 / 8 := by
    by_contra! hge
    have hc : schneiderAlpha 1 * d ^ 3 ≤ 18*d*dev K :=
      he.trans (mul_le_mul_of_nonneg_right (by linarith) hnn)
    have h1 : schneiderAlpha 1 * d^2 ≤ 18*dev K := by
      exact le_of_mul_le_mul_left (by linarith only [hc]) (by linarith : 0 < d)
    have h2 := hsmall.trans (min_le_right 1 (schneiderAlpha 1 / 2000))
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hge 2) ha.le
    linarith
  have hs u : 1 - d ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ 1 + d := by
    constructor <;> linarith [(abs_le.mp (h u)).1,(abs_le.mp (h u)).2]
  have h0 := hasOriginInInterior_of_pos_lower_bound (by linarith : (0:ℝ) < 1-d)
    (K:=K) (fun u ↦ (hs u).1)
  have hc := polar_bound hm fun u ↦ by linarith [(hs u).1]
  have hp := hb.test h0
  have hvp : 0 ≤ vol K / vol (unitBall 2) :=
    (div_pos (vol_pos_of_hasOriginInInterior h0) (vol_unitBall_pos 2)).le
  have hdef : 3 * dev K ≤ 1-b := by
    have hx := hp.trans (mul_le_mul_of_nonneg_left hc hvp)
    nlinarith only [hx,hv,mul_le_mul_of_nonneg_right
      (show vol K / vol (unitBall 2) ≤ 1 by linarith) hnn]
  constructor
  · have hx := hp.trans (mul_le_mul_of_nonneg_left hc hvp)
    linarith only [hx,hdef,hnn,mul_le_mul_of_nonneg_right
      (show vol K / vol (unitBall 2) ≤ 1 by linarith) hnn]
  have hBM := banachMazur_le_unitBall (by linarith) (by linarith) hs
  have hBM' : BanachMazur K (unitBall 2) - 1 ≤ 4*d := by
    suffices h : (1+d)/(1-d) ≤ 1 + 4*d by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (one_le_banachMazur_unitBall h0)) hBM' 4).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  have h3 : schneiderAlpha 1 * d^3 ≤ 1-b :=
    he.trans ((mul_le_mul_of_nonneg_right (by linarith) hnn).trans hdef)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd (by linarith) (by decide : 3 ≤ 4)) ha.le
  linarith

end LpStability.Planar


