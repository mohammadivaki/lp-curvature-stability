import LpStability.SymmetricDelta
import LpStability.SymmetricSlab

/-!
# Theorem 3.4

We split the integral of the reciprocal support function at the level
R^(1/3), where R is the circumradius. The Cauchy–Schwarz inequality
and the measure of the equatorial band give the diameter bound.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

namespace Symmetric

variable {n : ℕ} {K : ConvexBody (E n)} {ε : ℝ}

theorem cauchy_schwarz (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (hv : vol K = vol (unitBall n)) (S : Set (Sphere n)) :
    (∫ x in S, reciprocal K x ∂sphereMeasure n) / omegaArea n ≤
      Real.sqrt ((sphereMeasure n).real S / omegaArea n) := by
  let μ := sphereMeasure n
  have ha := area_pos (n := n) (by omega)
  have hc := rec_cont h0
  have h2 : (∫ x in S, reciprocal K x ^ 2 ∂μ) ≤ omegaArea n := by
    have hu := square_bound hn h0 hs hv
    rw [avg,div_le_iff₀ (sphereMeasure_real_univ_pos (by omega)),one_mul] at hu
    exact (setIntegral_le_integral (sphere_int (hc.pow 2))
      (Eventually.of_forall fun _ => sq_nonneg _)).trans hu
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S)
    (f := reciprocal K) (g := fun _ => 1) Real.HolderConjugate.two_two
    (Eventually.of_forall fun x =>
      (inv_pos.mpr (supportOnSphere_pos_of_hasOriginInInterior h0 x)).le)
    (Eventually.of_forall fun _ => zero_le_one)
    (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (memLp_const (1:ℝ))
  simp only [mul_one,Real.rpow_two,one_pow,← Real.sqrt_eq_rpow,setIntegral_const,
    smul_eq_mul] at hi
  refine (div_le_div_of_nonneg_right
    (hi.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2)
      (Real.sqrt_nonneg _))) ha.le).trans ?_
  rw [Real.sqrt_div' _ ha.le,mul_comm, mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv]

theorem split (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (hv : vol K = vol (unitBall n))
    {q : ℝ} (hq : 0 < q) :
    powerMean (-1) K ≤
      Real.sqrt ((sphereMeasure n).real {u | supportOnSphere K u ≤ q} / omegaArea n)
      + q⁻¹ := by
  let S := {u | supportOnSphere K u ≤ q}
  have hS : MeasurableSet S := (isClosed_le (continuous_supportOnSphere K)
    continuous_const).measurableSet
  have ha := area_pos (n := n) (by omega)
  have hi := sphere_int (rec_cont h0)
  have hj : (∫ x in Sᶜ, reciprocal K x ∂sphereMeasure n) ≤ q⁻¹ * omegaArea n := by
    calc
      _ ≤ ∫ _ in Sᶜ, q⁻¹ ∂sphereMeasure n := by
        refine setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
          hS.compl (fun x hx => ?_)
        exact (inv_le_inv₀ (supportOnSphere_pos_of_hasOriginInInterior h0 x) hq).mpr
          (le_of_not_ge hx)
      _ ≤ _ := by
        rw [setIntegral_const,smul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
          (inv_pos.mpr hq).le
  rw [← rec_avg,avg,← integral_add_compl hS hi,add_div]
  exact add_le_add (cauchy_schwarz hn h0 hs hv S) ((div_le_iff₀ ha).mpr hj)

private theorem narrow_band (hn : 2 ≤ n) (hs : IsOriginSymmetric K)
    {q : ℝ} (hq : 1 < q) {v : E n} (hu : ‖v‖ = 1) (hx : q^3 • v ∈ K) :
    (sphereMeasure n).real {u | supportOnSphere K u ≤ q} / omegaArea n ≤
      (4 * omegaArea (n-1) / omegaArea n) * (q^2)⁻¹ := by
  have hp : 0 < q := by linarith
  refine band_measure hn hu (by positivity) (inv_lt_one_of_one_lt₀ (by nlinarith)) ?_
  intro u hu'
  change supportOnSphere K u ≤ q at hu'
  have huPos := (mem_iff_forall_inner_le_supportOnSphere.mp hx u).trans hu'
  have huNeg := (mem_iff_forall_inner_le_supportOnSphere.mp (hs _ hx) u).trans hu'
  rw [real_inner_smul_left] at huPos
  rw [inner_neg_left,real_inner_smul_left] at huNeg
  have ha : q^3 * |⟪v,u.val⟫| ≤ q := by
    rw [← abs_of_pos (show 0 < q^3 by positivity),← abs_mul]
    exact abs_le.mpr ⟨neg_le.mp huNeg,huPos⟩
  rw [← one_div,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by nlinarith) hp


theorem radius_bound (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (hv : vol K = vol (unitBall n))
    (hw : 1 - ε ≤ powerMean (-1) K) (he : 0 ≤ ε) (he' : ε < 1)
    {x : E n} (hx : x ∈ K) :
    ‖x‖ ≤ ((1 + Real.sqrt (4 * omegaArea (n-1) / omegaArea n)) * (1-ε)⁻¹)^3 := by
  let c := 4 * omegaArea (n-1) / omegaArea n
  have hp : 0 < 1 - ε := by linarith
  by_cases h : ‖x‖ ≤ 1
  · have hε := (one_le_inv₀ hp).mpr (show 1 - ε ≤ 1 by linarith)
    exact h.trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (by linarith [Real.sqrt_nonneg c] : 1 ≤ 1 + Real.sqrt c) hε))
  have hr : 1 < ‖x‖ := lt_of_not_ge h
  have hx0 : 0 < ‖x‖ := by linarith
  let q := ‖x‖ ^ (((3:ℕ):ℝ)⁻¹)
  have hq : 1 < q := Real.one_lt_rpow hr (by positivity)
  have hq0 : 0 < q := by linarith
  have heq : q ^ 3 = ‖x‖ := Real.rpow_inv_natCast_pow hx0.le (by decide)
  let v := ‖x‖⁻¹ • x
  have hu : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx0.ne']
  have hx' : q^3 • v ∈ K := by
    unfold v
    rwa [heq,smul_smul,mul_inv_cancel₀ hx0.ne',one_smul]
  have hc : 0 ≤ c := div_nonneg
    (mul_nonneg (by norm_num) (area_pos (by omega)).le) (area_pos (by omega)).le
  have hl := hw.trans ((split hn h0 hs hv hq0).trans
    (add_le_add (Real.sqrt_le_sqrt (narrow_band hn hs hq hu hx')) le_rfl))
  rw [Real.sqrt_mul hc,Real.sqrt_inv,Real.sqrt_sq hq0.le] at hl
  change 1 - ε ≤ Real.sqrt c * q⁻¹ + q⁻¹ at hl
  have hle : q ≤ (1 + Real.sqrt c) * (1-ε)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    rw [← add_one_mul,← div_eq_mul_inv,le_div_iff₀ hq0] at hl
    linarith
  exact heq.ge.trans (pow_le_pow_left₀ hq0.le hle 3)

end Symmetric

theorem theorem_3_4 {n : ℕ} {K : ConvexBody (E n)} {ε : ℝ} (hn : 2 ≤ n)
    (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (hV : vol K = vol (unitBall n)) (hw : 1 - ε ≤ powerMean (-1) K)
    (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ (1-ε)⁻¹ ∧
      delta K r ≤ diam (K : Set (E n)) * Real.sqrt ε ∧
      diam (K : Set (E n)) ≤
        2 * ((1 + Real.sqrt (4 * omegaArea (n-1) / omegaArea n)) * (1-ε)⁻¹)^3 := by
  obtain ⟨r,h1,h2,h3⟩ := Symmetric.radius hn h0 hs hV hw he he'
  refine ⟨r,h1,h2,h3,?_⟩
  have hx0 : 0 < 1-ε := by linarith
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rw [dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (Symmetric.radius_bound hn h0 hs hV hw he he' hx)
    (Symmetric.radius_bound hn h0 hs hV hw he he' hy))

end LpStability
