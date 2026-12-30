import LpStability.Schneider
import LpStability.Urysohn
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


open Papers.arxiv_2408_06172

namespace Hausdorff

theorem support_dist {K L : ConvexBody (E (n+1))} :
    hausdorffSupportDist K L = dist K L := by
  let f := fun u : Sphere (n+1) ↦ |K.innerSupportFun u.val - L.innerSupportFun u.val|
  have h (u) : f u ≤ dist K L := abs_supportOnSphere_sub_le_dist K L u
  have hb : BddAbove (range f) := ⟨dist K L,forall_mem_range.mpr h⟩
  let i : Fin (n+1) := 0
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let v : Sphere (n+1) := ⟨b i,mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i)⟩
  refine le_antisymm (csSup_le ⟨_,mem_range_self v⟩ (forall_mem_range.mpr h)) ?_
  have he (u) : f u ≤ sSup (range f) := le_csSup hb (mem_range_self u)
  exact dist_le_of_abs_supportOnSphere_sub_le ((abs_nonneg _).trans (he v)) he

theorem outer (K : ConvexBody (E n)) :
    (K : Set (E n)) ⊆ closedBall 0 (1 + dist K (unitBall n)) := by
  apply (subset_closedBall_iff_supportOnSphere_le (by positivity)).mpr
  intro u
  have h := (abs_le.mp (abs_supportOnSphere_sub_le_dist K (unitBall n) u)).2
  rw [supportOnSphere_unitBall] at h
  linarith

theorem schneider (hn : 1 ≤ n) (K : ConvexBody (E (n+1))) :
    let d := dist K (unitBall (n+1))
    schneiderAlpha n * d^(n+2) ≤ (2*(1+d))^n *
      avg (fun u ↦ (supportOnSphere K u-1)^2) := by
  intro d
  let B := unitBall (n+1)
  have hd : 0 ≤ d := dist_nonneg
  have hm := schneider_l2Dist_sq_ge hn K B
  rw [support_dist,Schneider.l2_sq] at hm
  have hB : (B : Set (E (n+1))) ⊆ closedBall 0 (1+d) :=
    closedBall_subset_closedBall (by linarith : 1 ≤ 1+d)
  let D := diam ((K : Set (E (n+1))) ∪ B)
  have hl : 0 < D := by
    have h := diam_mono (subset_union_right (s := (K : Set (E (n+1)))) (t := (B : Set _)))
      (K.isCompact.isBounded.union B.isCompact.isBounded)
    change diam (closedBall (0 : E (n+1)) 1) ≤ D at h
    rw [diam_closedBall_eq _ (by norm_num)] at h
    linarith
  have hu : D ≤ 2*(1+d) :=
    (diam_mono (union_subset (outer K) hB) isBounded_closedBall).trans
      (diam_closedBall (by positivity))
  simp only [B,supportOnSphere_unitBall] at hm
  rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (pow_pos hl _),mul_comm _ (D^n)] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hu _) (avg_nn fun _ ↦ sq_nonneg _))

theorem scalar {a d ε : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hε : 0 ≤ ε) (hs : 4^n * (4*ε) ≤ a)
    (h : a * d^(n+2) ≤ (2*(1+d))^n * (4*ε)) :
    d ≤ 1 ∧ a * d^(n+2) ≤ 4^n * (4*ε) := by
  have he : d ≤ 1 := by
    by_contra! hh
    have hu := (h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith : 2*(1+d) ≤ 4*d) n) (by positivity)))
    rw [pow_add, mul_pow] at hu
    have hlo : a * d^n < a * (d^n * d^2) := by
      rw [← mul_assoc]
      exact (mul_one _).symm.trans_lt (mul_lt_mul_of_pos_left (one_lt_pow₀ hh (by decide : (2:ℕ) ≠ 0)) (by positivity))
    linarith only [hlo,hu,mul_le_mul_of_nonneg_right hs (pow_nonneg hd n)]
  exact ⟨he,h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : 2*(1+d) ≤ 4) n) (by positivity))⟩

end Hausdorff
end LpStability

