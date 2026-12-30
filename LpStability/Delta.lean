import LpStability.Negative
import LpStability.Scale

/-!
# The last step in Theorem 1.3

Apply Theorem 3.2(2) with ε equal to the actual width deficit. The
diameter bound also bounds r, so the passage from Bᵣ to B is uniform
for all values of the curvature ratio.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p r : ℝ}

theorem center_smul_zero (he : IsCenter p K 0) {a : ℝ} (ha : 0 < a) :
    IsCenter p (a • K) 0 := by
  have hK : HasOriginInInterior K := he.1
  refine ⟨hasOriginInInterior_smul ha hK,?_⟩
  have hc := he.2
  rw [neg_zero,translate_zero] at hc ⊢
  let g (u : Sphere n) := ((PosContSphere.one n) u * supportOnSphere K u ^ (1-p))⁻¹ • u.val
  change ∫ u, g u ∂sphereMeasure n = 0 at hc
  unfold SatisfiesCentroidCond
  calc _
    _ = ∫ u, (a^(1-p))⁻¹ • g u ∂sphereMeasure n := by
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp [g]
      rw [one_mul,one_mul,supportOnSphere_smul_body _ ha.le,
        Real.mul_rpow ha.le (supportOnSphere_pos_of_hasOriginInInterior hK u).le,
        mul_inv,smul_smul]
    _ = 0 := by rw [integral_smul,hc,smul_zero]

theorem normalized_center_zero (he : IsCenter p K 0) : IsCenter p (normalized K) 0 :=
  center_smul_zero he (scale_pos he.1)

private theorem delta_shift (hn : 2 ≤ n) (K : ConvexBody (E n)) (hr : 1 ≤ r) :
    delta K 1 ≤ delta K r + (r-1) := by
  let f (u : Sphere n) := supportOnSphere K u - r
  let m := avg f
  have hf : Continuous f := (continuous_supportOnSphere K).sub continuous_const
  have hm : m ≤ delta K r := by
    have hh : avg (fun u ↦ (2*m) * f u) ≤ avg (fun u ↦ f u ^ 2 + m^2) :=
      avg_mono (continuous_const.mul hf) ((hf.pow 2).add continuous_const)
        (fun u ↦ by nlinarith [sq_nonneg (f u - m)])
    rw [avg_mul, avg_add (f := fun u ↦ f u ^ 2) (g := fun _ ↦ m^2)
      (hf.pow 2) continuous_const,avg_const hn] at hh
    change 2*m * m ≤ _ at hh
    apply Real.le_sqrt_of_sq_le
    change m^2 ≤ avg (fun u ↦ f u ^ 2)
    nlinarith
  have he : (fun u ↦ (supportOnSphere K u - 1)^2) =
      fun u ↦ f u ^ 2 + (2*(r-1)) * f u + (r-1)^2 := by
    funext u
    unfold f
    ring
  have hd : 0 ≤ delta K r := Real.sqrt_nonneg _
  have hs : delta K r ^ 2 = avg (fun u ↦ f u ^ 2) :=
    Real.sq_sqrt (avg_nn fun _ ↦ sq_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith,?_⟩
  rw [he,avg_add (f := fun u ↦ f u ^ 2 + (2*(r-1)) * f u) (g := fun _ ↦ (r-1)^2)
      ((hf.pow 2).add (continuous_const.mul hf)) continuous_const,
    avg_add (f := fun u ↦ f u ^ 2) (g := fun u ↦ (2*(r-1)) * f u)
      (hf.pow 2) (continuous_const.mul hf),avg_mul,avg_const hn,← hs]
  change delta K r ^ 2 + (2*(r-1))*m + (r-1)^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hr)]

private theorem radius_lipschitz (hp : p < 0) (hr : 1 ≤ r) (hr' : r ≤ 8) :
    -p * (8:ℝ)^(p-1) * (r-1) ≤ 1 - r^p := by
  rcases hr.eq_or_lt with rfl|h
  · simp
  have hc : ContinuousOn (fun a : ℝ ↦ a^p) (Icc 1 r) :=
    continuousOn_id.rpow_const (fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne')
  have hd : ∀ a ∈ Ioo 1 r, HasDerivAt (fun x : ℝ ↦ x^p) (p * a^(p-1)) a :=
    fun a ha ↦ by
      simpa using! (hasDerivAt_id' a).rpow_const (p := p) (Or.inl (zero_lt_one.trans ha.1).ne')
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x^p)
    (fun x ↦ p * x^(p-1)) h hc hd
  rw [Real.one_rpow,eq_div_iff (sub_pos.mpr h).ne'] at he
  have hz' := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hz.1) (hz.2.le.trans hr')
    (show p-1 ≤ 0 by linarith)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz' (neg_nonneg.mpr hp.le)) (sub_nonneg.mpr hr)
  linarith


private theorem radius_diam (hn : 2 ≤ n) (hp : p < 0) (he : IsCenter p K 0)
    (hd : diam (K : Set (E n)) ≤ 8) (hr : 1 ≤ r) (hw : powerMean p K ≤ r^p) :
    r ≤ 8 := by
  have hK : HasOriginInInterior K := he.1
  have h8 : (8:ℝ)^p ≤ powerMean p K := by
    refine le_trans (avg_const hn _).ge ?_
    refine avg_mono continuous_const (cont_power hK _) (fun u ↦ ?_)
    have hu := Negative.support_le_diam (interior_subset he.1) u
    rw [neg_zero,translate_zero] at hu
    exact Real.rpow_le_rpow_of_nonpos (supportOnSphere_pos_of_hasOriginInInterior hK u)
      (hu.trans hd) hp.le
  have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 8) p)
    (h8.trans hw) (inv_nonpos.mpr hp.le)
  rwa [Real.rpow_rpow_inv (zero_le_one.trans hr) hp.ne,
    Real.rpow_rpow_inv (by norm_num) hp.ne] at hh

private theorem delta_deficit (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (he : IsCenter p K 0) (hv : vol K = vol (unitBall n))
    (hd : diam (K : Set (E n)) ≤ 8) :
    delta K 1 ≤ (Real.sqrt (2 * c₁ n p * 16^(n+1)) + Real.sqrt (c₀ n p * 8^(2-p)) +
      (-p * (8:ℝ)^(p-1))⁻¹) * Real.sqrt (1 - powerMean p K) := by
  let ε := 1 - powerMean p K
  have hε : 0 ≤ ε := by
    have hh := center_bound hn hp.le hp' hv he
    rw [neg_zero,translate_zero] at hh
    exact sub_nonneg.mpr hh
  have hε1 : ε ≤ 1 := sub_le_self _ (powerMean_nn he.1 p)
  have hc := Negative.c₁_pos hn hp
  have hc' := Negative.c₀_pos hn hp'
  have hw : 1 - ε ≤ powerMean p (translate K (-(0:E n))) := by
    simp [ε]
  obtain ⟨r,hr,hrp,_,hrd⟩ := theorem_3_2_two_width hn hp hp' hv he hw
  rw [neg_zero,translate_zero] at hrp hrd
  have hr8 := radius_diam hn hp' he hd hr hrp
  have hA : 0 < -p * (8:ℝ)^(p-1) := mul_pos (neg_pos.mpr hp') (by positivity)
  have hR : r - 1 ≤ (-p * (8:ℝ)^(p-1))⁻¹ * Real.sqrt ε := by
    rw [← div_eq_inv_mul,le_div_iff₀ hA,mul_comm]
    have h1 := radius_lipschitz hp' hr hr8
    refine le_trans (h1.trans (show 1 - r ^ p ≤ ε by unfold ε; linarith)) ?_
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hd0 : 0 ≤ diam (K : Set (E n)) := diam_nonneg
  have hT : diam (K : Set (E n)) + r ≤ 16 := by linarith
  have hd1 : 0 ≤ diam (K : Set (E n)) + r := by linarith
  rw [add_mul,add_mul]
  refine (delta_shift hn K hr).trans (add_le_add (hrd.trans ?_) hR)
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  gcongr
  linarith

/-- The passage from the squared width deficit to Theorem 1.3. -/
theorem delta_of_width (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0) {C : ℝ} (hC : 0 < C) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {K : ConvexBody (E n)} {R : ℝ}, IsCenter p K 0 →
      vol K = vol (unitBall n) → diam (K : Set (E n)) ≤ 8 → 1 ≤ R →
      1 - powerMean p K ≤ C * (R - 1)^2 → delta K 1 ≤ γ * (R - 1) := by
  have hc := Negative.c₁_pos hn hp
  have hc' := Negative.c₀_pos hn hp'
  let A := Real.sqrt (2 * c₁ n p * 16^(n+1)) + Real.sqrt (c₀ n p * 8^(2-p)) +
      (-p * (8:ℝ)^(p-1))⁻¹
  have hA : 0 < A := add_pos (by positivity) (inv_pos.mpr (mul_pos (neg_pos.mpr hp') (by positivity)))
  refine ⟨A * Real.sqrt C,by positivity,?_⟩
  intro K R he hv hd hR hw
  have hh := Real.sqrt_le_sqrt hw
  rw [Real.sqrt_mul hC.le,Real.sqrt_sq (sub_nonneg.mpr hR)] at hh
  rw [mul_assoc]
  exact (delta_deficit hn hp hp' he hv hd).trans (mul_le_mul_of_nonneg_left hh hA.le)

end LpStability
