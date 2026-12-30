import LpStability.PlanarPosition
import LpStability.UrysohnHarmonics

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}

open MvPolynomial ConvexBody

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

private lemma quadratic {Y : C(Sphere 2,ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin 2) 2) :
    ∃ Q : Mat, Q 0 0 + Q 1 1 = 0 ∧ ∀ u : Sphere 2,
      ⟪u.val, Matrix.toEuclideanLin Q u.val⟫ = Y u := by
  obtain ⟨p,hp,rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  obtain ⟨h,h'⟩ := mem_harmonicSubmodule_iff.mp hp
  let c (i j : Fin 2) := (pderiv j (pderiv i p)).coeff 0
  have he (i j : Fin 2) : pderiv j (pderiv i p) = MvPolynomial.C (c i j) :=
    (homogeneousComponent_eq_self (show (pderiv j (pderiv i p)).IsHomogeneous 0 from
      h.pderiv.pderiv)).symm.trans (homogeneousComponent_zero _)
  let Q : Mat := Matrix.of fun i j ↦ c i j / 2
  refine ⟨Q,?_,?_⟩
  · rw [laplacian_apply,Fin.sum_univ_two] at h'
    have hsum : c 0 0 + c 1 1 = 0 := by
      simpa [he] using congrArg (eval (fun _ : Fin 2 ↦ (0:ℝ))) h'
    change c 0 0 / 2 + c 1 1 / 2 = 0
    linarith
  intro u
  have hline (i : Fin 2) : eval u.val (pderiv i p) =
      u.val 0 * c i 0 + u.val 1 * c i 1 := by
    have hu := congrArg (eval u.val) (IsHomogeneous.sum_X_mul_pderiv (h.pderiv (i := i)))
    simpa [Fin.sum_univ_two,he] using hu.symm
  have hu := congrArg (eval u.val) h.sum_X_mul_pderiv
  simp [Fin.sum_univ_two,hline] at hu
  rw [sphereEval_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]
  simp [Q,dotProduct,Matrix.mulVec,Fin.sum_univ_two]
  linarith

private theorem det_estimate {Q : Mat} (hQ : Q 0 0 + Q 1 1 = 0) (t : ℝ) :
    1 - t^2 * |Q.det| ≤ Real.sqrt |LinearMap.det
      (LinearMap.adjoint (Matrix.toEuclideanLin (1 - t • Q)))| := by
  have he : LinearMap.det (LinearMap.adjoint (Matrix.toEuclideanLin (1 - t • Q))) =
      1 + t^2 * Q.det := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.toEuclideanLin,
      LinearMap.det_toLpLin,Matrix.det_conjTranspose,star_trivial,Matrix.det_fin_two,Matrix.det_fin_two]
    simp
    linarith [congrArg (fun r : ℝ ↦ t*r) hQ]
  rw [he]
  have hb : 1 - t^2 * |Q.det| ≤ |1 + t^2 * Q.det| := by
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs Q.det) (sq_nonneg t)]
  rcases le_total |1 + t^2 * Q.det| 1 with h|h
  · exact hb.trans (Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (1+t^2*Q.det)]))
  · exact le_trans (sub_le_self _ (by positivity)) (Real.one_le_sqrt.mpr h)

private def height (Q : Mat) : ℝ := ‖(Matrix.toEuclideanLin Q).toContinuousLinearMap‖^2

private theorem conic_majorant {Y : C(Sphere 2,ℝ)} {Q : Mat} {a : ℝ}
    (hy : ∀ u : Sphere 2, ⟪u.val, Matrix.toEuclideanLin Q u.val⟫ = Y u)
    (hl : ∀ u, supportOnSphere L u = a - Y u)
    {t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ 1 - t*a + t^2 * height Q) :
    linearImage (LinearMap.adjoint (Matrix.toEuclideanLin (1-t • Q))) (unitBall 2) ≤
      t • L + (1 - t*a + t^2 * height Q) • unitBall 2 := by
  refine le_iff_supportOnSphere_le.mpr (fun u ↦ ?_)
  have he (A : E 2 →ₗ[ℝ] E 2) : supportOnSphere (linearImage (LinearMap.adjoint A)
      (unitBall 2)) u = ‖A u.val‖ := by
    change supportFn (linearImage (LinearMap.adjoint A).toContinuousLinearMap.toLinearMap
      (unitBall 2)) u.val = _
    rw [support_image,supportFn_unitBall]
    change ‖(LinearMap.adjoint (LinearMap.adjoint A)) u.val‖ = _
    rw [LinearMap.adjoint_adjoint]
  have hs : ∀ (A B : ConvexBody (E 2)), supportOnSphere (A+B) u =
      supportOnSphere A u + supportOnSphere B u := fun A B ↦ innerSupportFun_add A B u.val
  rw [hs,supportOnSphere_smul_body _ ht,supportOnSphere_smul_body _ ha,hl,
    supportOnSphere_unitBall,mul_one,he,map_sub,map_smul,Matrix.toEuclideanLin,Matrix.toLpLin_one]
  let R := Matrix.toEuclideanLin Q
  have hn := norm_eq_of_mem_sphere u
  have hc : ‖R u.val‖ ^ 2 ≤ height Q := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := R.toContinuousLinearMap.le_opNorm u.val
    rwa [hn,mul_one] at h
  change ‖u.val - t • R u.val‖ ≤ _
  have hx := norm_sub_sq_real u.val (t • R u.val)
  rw [real_inner_smul_right,show ⟪u.val,R u.val⟫ = Y u from hy u,hn,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht,mul_pow] at hx
  have hnon := mul_nonneg (sq_nonneg t) (sq_nonneg ‖R u.val‖)
  nlinarith only [hx,sq_nonneg (‖u.val - t • R u.val‖ - 1),hnon,
    mul_le_mul_of_nonneg_left hc (sq_nonneg t)]

private theorem degree_two_nonneg (h0 : HasOriginInInterior K) (ho : Optimal K)
    {Y : C(Sphere 2,ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin 2) 2) :
    0 ≤ ∫ x, supportOnSphere K x * Y x ∂sphereMeasure 2 := by
  obtain ⟨Q,hQ,hy⟩ := quadratic hY
  obtain ⟨L,a,b,hb,hL,hpair⟩ := harmonic_body le_rfl le_rfl hY
  let V := vol (unitBall 2) * mean K
  let Z := ∫ x, supportOnSphere K x * Y x ∂sphereMeasure 2
  have hd : 0 ≤ V := (mul_pos (vol_unitBall_pos 2) (mean_pos h0)).le
  have he : 2 * mixedQuermassintegral 0 K L = 2*a*V + b*Z := by
    have h := hpair K
    rw [← mean_mul_measure le_rfl,sphereMeasure_real_univ (by decide)] at h
    norm_num at h
    dsimp only [V,Z]
    linarith
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ b*Z + 2*t*(height Q + |Q.det|)*V := by
    have hc : Continuous (fun t : ℝ ↦ 1 - t*a + t^2 * height Q) := by fun_prop
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 1 - t*a + t^2 * height Q :=
      hc.continuousWithinAt (lt_mem_nhds (by norm_num : 0 < 1 - 0*a + (0:ℝ)^2 * height Q))
    filter_upwards [hh,self_mem_nhdsWithin] with t ht ht'
    change 0 < t at ht'
    have h := (mul_le_mul_of_nonneg_right (det_estimate hQ t) hd).trans
      ((optimal_pair h0 ho _).trans (mixedQuermassintegral_mono 0 le_rfl
        (conic_majorant hy hL ht'.le ht.le)))
    rw [mixedQuermassintegral_add_right (by decide),
      mixedQuermassintegral_smul_right (by decide) ht'.le,
      mixedQuermassintegral_smul_right (by decide) ht.le,pair_mean] at h
    change (1 - t^2*|Q.det|)*V ≤ t * mixedQuermassintegral 0 K L +
      (1-t*a+t^2 * height Q)*V at h
    exact nonneg_of_mul_nonneg_right (by linarith only [h,congrArg (fun x ↦ t*x) he]) ht'
  have hc : Continuous (fun t : ℝ ↦ b*Z + 2*t*(height Q + |Q.det|)*V) := by fun_prop
  have hz : 0 ≤ b*Z := by simpa using ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0)) hn
  exact nonneg_of_mul_nonneg_right hz (zero_lt_one.trans_le hb)

theorem degree_two_zero (h0 : HasOriginInInterior K) (ho : Optimal K)
    {Y : C(Sphere 2,ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin 2) 2) :
    (∫ x, supportOnSphere K x * Y x ∂sphereMeasure 2) = 0 := by
  have h := degree_two_nonneg h0 ho ((sphericalHarmonicSubmodule (Fin 2) 2).neg_mem hY)
  simp only [neg_apply,mul_neg,integral_neg,neg_nonneg] at h
  exact le_antisymm h (degree_two_nonneg h0 ho hY)

/-- In a position of minimal mean width, shifting by the degree-one mode
leaves only harmonics of degree at least three. -/
theorem optimal_variance (h0 : HasOriginInInterior K) (ho : Optimal K) :
    ∃ z : E 2, 8 * avg (fun u ↦ (supportOnSphere (translate K (-z)) u - mean K)^2) ≤
      mean K ^ 2 - vol K / vol (unitBall 2) := by
  obtain ⟨z,hz⟩ := weighted_variance (k := 3) (w := 8) (by decide)
    (by
      intro d hd
      have hh : 3 ≤ (d:ℝ) := by exact_mod_cast hd
      norm_num
      nlinarith)
    (K := K) (fun d hd he Z hZ ↦ by
      have heq : d = 2 := by omega
      subst d
      exact degree_two_zero h0 ho hZ) le_rfl
  refine ⟨z,?_⟩
  rw [deficit,← vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2),sphereMeasure_real_univ (by decide)] at hz
  rw [avg,sphereMeasure_real_univ (by decide)]
  norm_num at hz ⊢
  have := vol_unitBall_pos 2
  field_simp
  linarith

end LpStability.Planar

