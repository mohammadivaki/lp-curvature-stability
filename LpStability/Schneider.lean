import LpStability.Near
import LpStability.BanachMazur
import LpStability.Average
import Papers.arxiv_2408_06172.DiameterBound

/-!
# From the support estimate to Banach–Mazur distance

Schneider's inequality bounds the uniform distance between the support
functions. The inner radius estimates turn this bound into inclusions.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open Papers.arxiv_2408_06172
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

namespace Schneider

variable {n : ℕ} {K L : ConvexBody (E n)} {T : E n ≃ₗ[ℝ] E n}

theorem pointwise (hk : Near K (1/2)) (u : Sphere n) :
    1/2 ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ 3/2 := by
  rw [supportOnSphere_eq_innerSupportFun]
  obtain ⟨hl,hu⟩ := abs_le.mp (hk u).1
  constructor <;> linarith

theorem uniform (hk : Near K (1/2)) (hl : Near L (1/2)) (u : Sphere n) :
    |supportOnSphere K u - supportOnSphere L u| ≤ 1 := by
  obtain ⟨h1,h2⟩ := pointwise hk u
  obtain ⟨h3,h4⟩ := pointwise hl u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem scaled_image (T : E n ≃ₗ[ℝ] E n) {a : ℝ} (ha : 0 < a) :
    ∃ S : E n ≃ₗ[ℝ] E n, linearImage S.toLinearMap (unitBall n) =
      a • linearImage T.toLinearMap (unitBall n) := by
  let W : E n ≃ₗ[ℝ] E n := LinearEquiv.smulOfUnit (Units.mk0 a ha.ne')
  refine ⟨T.trans W,?_⟩
  rw [show (T.trans W).toLinearMap = W.toLinearMap.comp T.toLinearMap from rfl,linearImage_comp]
  ext x
  rfl

theorem sandwich {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hk : Near K (1/2)) (hl : Near (linearImage T.toLinearMap (unitBall n)) (1/2))
    (h : ∀ u, |supportOnSphere K u - supportOnSphere (linearImage T.toLinearMap (unitBall n)) u| ≤ d) :
    BanachMazur K (unitBall n) ≤ 8*d + 1 := by
  let a := 1 + 2*d
  have ha : 1 ≤ a := by unfold a; linarith
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨S,he⟩ := scaled_image T ha0
  have hi : IsFactor K (unitBall n) (a^2) := by
    refine ⟨one_le_pow₀ ha,S,0,0,?_⟩
    rw [neg_zero,translate_zero,translate_zero,he,le_iff_supportOnSphere_le,
      le_iff_supportOnSphere_le]
    constructor
    · intro u
      rw [supportOnSphere_smul_body _ ha0.le]
      obtain ⟨_,hu⟩ := abs_le.mp (h u)
      have hh := (pointwise hl u).1
      unfold a
      nlinarith
    · intro u
      rw [supportOnSphere_smul_body _ ha0.le,supportOnSphere_smul_body _ (sq_nonneg _),
        sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      obtain ⟨hu,_⟩ := abs_le.mp (h u)
      have hh := (pointwise hk u).1
      unfold a
      nlinarith
  exact hi.bound.trans (by unfold a; nlinarith)

theorem diam_bounds (hn : 2 ≤ n) (hk : Near K (1/2)) (hl : Near L (1/2)) :
    0 < diam ((K : Set (E n)) ∪ (L : Set (E n))) ∧
    diam ((K : Set (E n)) ∪ (L : Set (E n))) ≤ 3 := by
  have : Nontrivial (E n) := nontrivial_E_of_pos (by omega)
  have hlo : closedBall (0 : E n) (1/2) ⊆ (K : Set (E n)) :=
    (closedBall_subset_iff_le_supportOnSphere (by norm_num)).mpr fun u => (pointwise hk u).1
  have hhi : (K : Set (E n)) ∪ (L : Set (E n)) ⊆ closedBall (0 : E n) (3/2) :=
    union_subset
      ((subset_closedBall_iff_supportOnSphere_le (by norm_num)).mpr fun u => (pointwise hk u).2)
      ((subset_closedBall_iff_supportOnSphere_le (by norm_num)).mpr fun u => (pointwise hl u).2)
  have hu := diam_mono hhi isBounded_closedBall
  have hd := diam_mono (hlo.trans (subset_union_left (t := (L : Set (E n)))))
    (K.isCompact.isBounded.union L.isCompact.isBounded)
  rw [diam_closedBall_eq _ (by norm_num)] at hu
  rw [diam_closedBall_eq _ (by norm_num)] at hd
  constructor <;> linarith

section Succ

variable {A B : ConvexBody (E (n+1))}

theorem distance_bounds (hn : 1 ≤ n) (ha : Near A (1/2)) (hb : Near B (1/2)) :
    0 ≤ hausdorffSupportDist A B ∧ hausdorffSupportDist A B ≤ 1 ∧
    ∀ u, |supportOnSphere A u - supportOnSphere B u| ≤ hausdorffSupportDist A B := by
  obtain ⟨u⟩ := sphere_nonempty (show 2 ≤ n+1 by omega)
  let f := fun u : Sphere (n+1) ↦ |A.innerSupportFun u.val - B.innerSupportFun u.val|
  have h : ∀ u, f u ≤ 1 := fun v ↦ by
    simpa only [supportOnSphere_eq_innerSupportFun] using uniform ha hb v
  have hh : ∀ u, f u ≤ hausdorffSupportDist A B := fun v ↦
    le_csSup (show BddAbove (range f) from ⟨1,forall_mem_range.mpr h⟩) (mem_range_self v)
  refine ⟨(abs_nonneg _).trans (hh u),csSup_le ⟨_,mem_range_self u⟩ (forall_mem_range.mpr h),?_⟩
  intro v
  rw [supportOnSphere_eq_innerSupportFun,supportOnSphere_eq_innerSupportFun]
  exact hh v

theorem l2_sq (A B : ConvexBody (E (n+1))) :
    l2Dist A B ^ 2 = avg (fun u ↦ (supportOnSphere A u - supportOnSphere B u)^2) := by
  unfold l2Dist sphereAvg
  simp only [integral_const,smul_eq_mul,mul_one]
  rw [Real.sq_sqrt (div_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) measureReal_nonneg)]
  simp only [supportOnSphere_eq_innerSupportFun, avg, sphereMeasure]

theorem uniform_power (hn : 1 ≤ n) (ha : Near A (1/2)) (hb : Near B (1/2)) :
    (schneiderAlpha n * ((3:ℝ)^n)⁻¹) * hausdorffSupportDist A B ^ (n + 2) ≤
      avg (fun u ↦ (supportOnSphere A u - supportOnSphere B u)^2) := by
  have h := schneider_l2Dist_sq_ge hn A B
  rw [l2_sq] at h
  obtain ⟨hd0,hd3⟩ := diam_bounds (by omega) ha hb
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (distance_bounds hn ha hb).1 _)) h
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (by positivity) (pow_pos hd0 _)).mpr (pow_le_pow_left₀ hd0.le hd3 n))
    (schneiderAlpha_pos hn).le

end Succ

private theorem convert_bound {d a C t : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (ha : 0 < a)
    (hC : 0 < C) (ht : 0 ≤ t) (h : a * d ^ (n + 2) ≤ C * t^2) :
    d ≤ (C/a)^(((6 * (n + 2):ℕ):ℝ)⁻¹) * t^(1 / (3 * (((n+1:ℕ):ℝ)+1))) := by
  have hd : d ^ (6 * (n+2)) ≤ (C/a) * t^2 := by
    refine le_trans (pow_le_pow_of_le_one hd0 hd1 (show n+2 ≤ 6*(n+2) by omega)) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact h
  have hh := Real.rpow_le_rpow (pow_nonneg hd0 _) hd
    (show 0 ≤ ((6 * (n + 2):ℕ):ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast hd0 (by omega),Real.mul_rpow (by positivity) (sq_nonneg _),
    ← Real.rpow_natCast_mul ht] at hh
  convert hh using 2
  congr 1
  push_cast
  field_simp
  ring

end Schneider

theorem banachMazur_of_mean_square {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {K : ConvexBody (E n)} {T : E n ≃ₗ[ℝ] E n} {R : ℝ},
      let L := linearImage T.toLinearMap (unitBall n)
      Near K (1/2) → Near L (1/2) → 1 ≤ R →
      avg (fun u ↦ (supportOnSphere K u - supportOnSphere L u)^2) ≤ C * (R - 1)^2 →
      BanachMazur K (unitBall n) ≤ γ * (R-1)^(1 / (3*((n:ℝ)+1))) + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    have hn' : 1 ≤ n := by omega
    let a := schneiderAlpha n * ((3:ℝ)^n)⁻¹
    have ha : 0 < a := mul_pos (schneiderAlpha_pos hn') (by positivity)
    let e := ((6*(n+2):ℕ):ℝ)⁻¹
    refine ⟨8 * (C/a)^e, by positivity, ?_⟩
    intro K T R L hk hl hr hl2
    obtain ⟨hd0,hd1,hd⟩ := Schneider.distance_bounds hn' hk hl
    have h := (Schneider.uniform_power hn' hk hl).trans hl2
    have h' := Schneider.convert_bound hd0 hd1 ha hC (sub_nonneg.mpr hr) h
    refine (Schneider.sandwich hd0 hd1 hk hl hd).trans ?_
    rw [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h' (by norm_num)) le_rfl

end LpStability

