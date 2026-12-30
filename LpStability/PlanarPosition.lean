import LpStability.PlanarGeometry
import LpStability.UrysohnMixed
import LpStability.Average

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}

private abbrev Op := E 2 →L[ℝ] E 2

def score (K : ConvexBody (E 2)) := (vol K / vol (unitBall 2)) / mean K ^ 2

def Optimal (K : ConvexBody (E 2)) : Prop :=
  ∀ T : E 2 ≃ₗ[ℝ] E 2, score (linearImage T.toLinearMap K) ≤ score K

theorem support_image (T : Op) (u : E 2) :
    supportFn (linearImage T.toLinearMap K) u = supportFn K (T.adjoint u) := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    rintro _ ⟨y,hy,rfl⟩
    change ⟪T y,u⟫ ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_le_supportFn hy _
  · obtain ⟨y,hy,he⟩ := exists_mem_supportFn_eq K (T.adjoint u)
    have h := inner_le_supportFn
      (K := linearImage T.toLinearMap K) (x := T y) ⟨y,hy,rfl⟩ u
    rwa [← ContinuousLinearMap.adjoint_inner_right,he] at h

private theorem mean_cont (K : ConvexBody (E 2)) :
    Continuous (fun T : Op ↦ mean (linearImage T.toLinearMap K)) := by
  let f (T : Op) (u : Sphere 2) := supportOnSphere (linearImage T.toLinearMap K) u
  have hc : Continuous (Function.uncurry f) := by
    simp only [f,supportOnSphere,support_image]
    exact (continuous_supportFn K).comp (by fun_prop)
  have he := continuous_parametric_integral_of_continuous (μ := sphereMeasure 2) hc isCompact_univ
  simp only [Measure.restrict_univ] at he
  exact he.div_const _

private theorem mean_pos_op (h0 : HasOriginInInterior K) {T : Op} (ht : T ≠ 0) :
    0 < mean (linearImage T.toLinearMap K) := by
  obtain ⟨x,hx⟩ : ∃ x : E 2, T.adjoint x ≠ 0 := by
    by_contra! h
    apply ht
    have hh : T.adjoint = 0 := ContinuousLinearMap.ext h
    simpa using congrArg ContinuousLinearMap.adjoint hh
  obtain ⟨u,hu⟩ := normalize_dir x (fun he ↦ hx (by simp [he]))
  have hpos : 0 < supportOnSphere (linearImage T.toLinearMap K) u := by
    rw [supportOnSphere,support_image,supportFn_eq_innerSupportFun]
    refine supp_pos h0 (fun he ↦ hx ?_)
    rw [hu,map_smul,he,smul_zero]
  have hnn : 0 ≤ supportOnSphere (linearImage T.toLinearMap K) := by
    intro w
    have h' := inner_le_supportFn (K := linearImage T.toLinearMap K)
      (x := 0) ⟨0,interior_subset h0,map_zero T⟩ w.val
    rwa [inner_zero_left] at h'
  exact div_pos (integral_pos_of_integrable_nonneg_ne_zero (continuous_supportOnSphere _)
    (sphere_int (continuous_supportOnSphere _)) hnn hpos.ne') (sphereMeasure_real_univ_pos (by decide))

theorem mean_pos (h0 : HasOriginInInterior K) : 0 < mean K :=
  div_pos (integral_pos_of_pos_cont (by decide : 0 < 2) (continuous_supportOnSphere K)
    (supportOnSphere_pos_of_hasOriginInInterior h0)) (sphereMeasure_real_univ_pos (by decide))

theorem score_smul {t : ℝ} (ht : 0 < t) (K : ConvexBody (E 2)) :
    score (t • K) = score K := by
  have he : mean (t • K) = t * mean K := by
    rw [mean,mean,← avg_mul]
    exact congrArg avg (funext fun u ↦ supportOnSphere_smul_body K ht.le u)
  rw [score,vol_smul_of_nonneg ht.le,he,mul_pow,mul_div_assoc,mul_div_mul_left _ _ (pow_pos ht _).ne']
  rfl

private theorem score_sphere (K : ConvexBody (E 2)) {T : Op} (ht : T ≠ 0) :
    ∃ B ∈ sphere (0 : Op) 1, score (linearImage T.toLinearMap K) =
      score (linearImage B.toLinearMap K) := by
  let c := ‖T‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr ht)
  refine ⟨c • T,mem_sphere_zero_iff_norm.mpr ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)
  · have he : linearImage (c • T).toLinearMap K = c • linearImage T.toLinearMap K := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨T y,⟨y,hy,rfl⟩,rfl⟩
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨y,hy,rfl⟩
    rw [he,score_smul hc]

theorem score_pos (h0 : HasOriginInInterior K) : 0 < score K :=
  div_pos (div_pos (vol_pos_of_hasOriginInInterior h0) (vol_unitBall_pos 2))
    (sq_pos_of_pos (mean_pos h0))

theorem exists_optimal (h0 : HasOriginInInterior K) :
    ∃ T : E 2 ≃ₗ[ℝ] E 2, Optimal (linearImage T.toLinearMap K) ∧ score K ≤ score (linearImage T.toLinearMap K) := by
  let g (T : Op) := score (linearImage T.toLinearMap K)
  have hc : ContinuousOn g (sphere (0 : Op) 1) := by
    have hv : Continuous (fun T : Op ↦ vol (linearImage T.toLinearMap K)) := by
      simp only [vol_linearImage]
      exact ContinuousLinearMap.continuous_det.abs.mul continuous_const
    refine ((hv.div_const _).continuousOn.div ((mean_cont K).pow 2).continuousOn ?_)
    intro T ht
    exact (sq_pos_of_pos (mean_pos_op h0 (fun h ↦ by simp [h] at ht))).ne'
  obtain ⟨B,hB,hBid⟩ := score_sphere K (T := ContinuousLinearMap.id ℝ (E 2)) (by
    intro he
    obtain ⟨x,hx⟩ := exists_ne (0:E 2)
    exact hx (DFunLike.congr_fun he x))
  obtain ⟨A,hA,hmax⟩ := (isCompact_sphere (0:Op) 1).exists_isMaxOn ⟨B,hB⟩ hc
  change score (linearImage LinearMap.id K) = g B at hBid
  rw [linearImage_id] at hBid
  have hs := hBid.le.trans (hmax hB)
  have hd : LinearMap.det A.toLinearMap ≠ 0 := by
    intro he
    have hp := (score_pos h0).trans_le hs
    simp [g,score,vol_linearImage,he] at hp
  let T := LinearMap.equivOfDetNeZero _ hd
  refine ⟨T,?_,hs⟩
  intro S
  rw [← linearImage_comp]
  let R := (T.trans S).toContinuousLinearEquiv.toContinuousLinearMap
  have hR : R ≠ 0 := by
    intro he
    have hi : Function.Injective R := (T.trans S).injective
    rw [he] at hi
    obtain ⟨x,y,hxy⟩ := exists_pair_ne (E 2)
    exact hxy (hi rfl)
  obtain ⟨C,hC,hRC⟩ := score_sphere K hR
  exact hRC.le.trans (hmax hC)
open ConvexBody

theorem pair_scale (K L : ConvexBody (E 2)) (T : E 2 →ₗ[ℝ] E 2) :
    mixedQuermassintegral 0 (linearImage T K) (linearImage T L) =
      |LinearMap.det T| * mixedQuermassintegral 0 K L := by
  have he : linearImage T K + linearImage T L = linearImage T (K+L) := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,map_add T a b⟩
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨T a,⟨a,ha,rfl⟩,T b,⟨b,hb,rfl⟩,(map_add T a b).symm⟩
  have h (A B : ConvexBody (E 2)) : vol (A+B) =
      vol A + 2 * mixedQuermassintegral 0 A B + vol B := by
    simp only [vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2)]
    exact second_add le_rfl _ _
  have hx := h (linearImage T K) (linearImage T L)
  rw [he,vol_linearImage,vol_linearImage,vol_linearImage,h K L] at hx
  linarith

theorem pair_mean (K : ConvexBody (E 2)) :
    mixedQuermassintegral 0 K (unitBall 2) = vol (unitBall 2) * mean K := by
  rw [← mean_eq le_rfl,mixedQuermassintegral_def,quermassintegralMixed_def]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem optimal_pair (h0 : HasOriginInInterior K) (ho : Optimal K)
    (T : E 2 →ₗ[ℝ] E 2) :
    Real.sqrt |LinearMap.det T| * (vol (unitBall 2) * mean K) ≤
      mixedQuermassintegral 0 K (linearImage T (unitBall 2)) := by
  by_cases hh : LinearMap.det T = 0
  · rw [hh,abs_zero,Real.sqrt_zero,zero_mul]
    exact mixedQuermassintegral_nonneg _ _ _
  let B := T.equivOfDetNeZero hh
  let L := linearImage B.symm.toLinearMap K
  have he : linearImage T L = K := by
    change linearImage B.toLinearMap (linearImage B.symm.toLinearMap K) = K
    rw [← linearImage_comp,B.comp_symm,linearImage_id]
  have hL : HasOriginInInterior L := hasOriginInInterior_linearImage (A := B.symm) h0
  have hv : vol K = |LinearMap.det T| * vol L := he ▸ vol_linearImage T L
  have hq := ho B.symm
  change score L ≤ score K at hq
  rw [score,score,hv,mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos (mean_pos hL))
    (sq_pos_of_pos (mean_pos h0))] at hq
  have ha : mean K ≤ Real.sqrt |LinearMap.det T| * mean L := by
    refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (mean_pos hL).le) ?_
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
    refine le_of_mul_le_mul_left ?_ (div_pos (vol_pos_of_hasOriginInInterior hL) (vol_unitBall_pos 2))
    exact hq.trans_eq (by ring)
  have heq := pair_scale L (unitBall 2) T
  rw [he,pair_mean] at heq
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (vol_unitBall_pos 2).le)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc, mul_comm _ (vol (unitBall 2)),mul_assoc,← mul_assoc (Real.sqrt _),← sq,
    Real.sq_sqrt (abs_nonneg _)]
  ring

end LpStability.Planar
