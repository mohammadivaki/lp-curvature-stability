import LpStability.LpMixed
import PaperLib.Geometry.Convex.LpMinkowski.Basic

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Topology ENNReal

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p : ℝ}

/-- The support of the Firey sum with coefficients 1 and t. -/
def firey (p : ℝ) (K L : ConvexBody (E n)) (t : ℝ) (u : Sphere n) :=
  (supportOnSphere K u ^ p + t * supportOnSphere L u ^ p) ^ (1 / p)

theorem firey_zero (hK : HasOriginInInterior K) (hp : 1 ≤ p) (L : ConvexBody (E n)) :
    firey p K L 0 = supportOnSphere K := by
  funext u
  rw [firey,zero_mul,add_zero,← Real.rpow_mul (supportOnSphere_pos_of_hasOriginInInterior hK u).le,
    mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]

theorem firey_eq_support (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    ∃ B : ConvexBody (E n), supportOnSphere B = firey p K L t ∧
      (B : Set (E n)) = Convex.lpMinkowskiSum (ENNReal.ofReal p)
        (K : Set (E n)) ((t^(1/p) • L : ConvexBody (E n)) : Set (E n)) := by
  have hp' : 0 < p := by linarith
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have ht' : 0 ≤ t^(1/p) := Real.rpow_nonneg ht _
  have hl : (0 : E n) ∈ (t^(1/p) • L : ConvexBody (E n)) :=
    ⟨0,interior_subset hL,smul_zero _⟩
  let B := ConvexBody.lpMinkowskiSum hp₁ K (t^(1/p) • L) (interior_subset hK) hl
  refine ⟨B,?_,rfl⟩
  funext u
  rw [supportOnSphere,supportFn_eq_innerSupportFun]
  unfold B
  rw [ConvexBody.innerSupportFun_lpMinkowskiSum,Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le,Convex.supportFun_eq_innerSupportFun,
    Convex.supportFun_eq_innerSupportFun]
  change (supportOnSphere K u^p + supportOnSphere (t^(1/p) • L) u^p)^(1/p) = _
  rw [supportOnSphere_smul_body _ ht',Real.mul_rpow ht' (supportOnSphere_pos_of_hasOriginInInterior hL u).le,
    ← Real.rpow_mul ht,one_div, inv_mul_cancel₀ hp'.ne',Real.rpow_one]
  simp only [firey, one_div]

namespace Mixed

private theorem tangent_bounds {x y M t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 1 ≤ p) (ht : 0 ≤ t) (hM : y^p / x^p ≤ M) :
    let G := (1/p) * (y^p * x^(1-p))
    x + (t/(1+t*M))*G ≤ (x^p + t*y^p)^(1/p) ∧ (x^p + t*y^p)^(1/p) ≤ x + t*G := by
  intro G
  let r := y^p / x^p
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)
  have hp' : 0 < p := by linarith
  have hM' := hr.trans_le hM
  have h0 : 0 < 1+t*r := by positivity
  have he : G = x * (1/p) * r := by
    unfold G r; rw [Real.rpow_sub hx,Real.rpow_one]; ring
  have hf : (x^p + t*y^p)^(1/p) = x * (1+t*r)^(1/p) := by
    have hu : x^p + t*y^p = x^p*(1+t*r) := by
      unfold r
      have := Real.rpow_pos_of_pos hx p
      field_simp
    rw [hu, Real.mul_rpow (Real.rpow_pos_of_pos hx _).le h0.le, ← Real.rpow_mul hx.le,
      mul_one_div_cancel hp'.ne', Real.rpow_one]
  have hl : t*r / (1+t*M) ≤ Real.log (1+t*r) := by
    refine le_trans (div_le_div_of_nonneg_left (mul_nonneg ht hr.le) h0
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM ht))) ?_
    have heq : t*r / (1+t*r) = 1 - (1+t*r)⁻¹ := by field_simp; ring
    rw [heq]
    exact Real.one_sub_inv_le_log_of_pos h0
  have he' : 1 + (t*r / (1+t*M)) * (1/p) ≤ (1+t*r)^(1/p) := by
    rw [Real.rpow_def_of_pos h0]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1/p))).trans
      (by rw [add_comm]; exact Real.add_one_le_exp _)
  have hu := rpow_one_add_le_one_add_mul_self (s := t*r)
    (by linarith [mul_nonneg ht hr.le]) (p := 1/p) (by positivity)
    (div_le_self (by norm_num) hp)
  rw [hf,he]
  constructor
  · convert mul_le_mul_of_nonneg_left he' hx.le using 1; ring
  · convert mul_le_mul_of_nonneg_left hu hx.le using 1; ring

private theorem squeeze {F J : ℝ → ℝ} {M a : ℝ} (hd : HasDerivAt J a 0)
    (h : ∀ t : ℝ, 0 < t → J (t/(1+t*M)) ≤ F t ∧ F t ≤ J t) :
    Tendsto (fun t ↦ (F t - J 0)/t) (𝓝[>] 0) (𝓝 a) := by
  let r := fun t : ℝ ↦ t/(1+t*M)
  have he : r 0 = 0 := by simp [r]
  have hr : HasDerivAt r 1 0 := by
    refine ((hasDerivAt_id' 0).div (((hasDerivAt_id' 0).mul_const M).const_add 1)
      (by norm_num)).congr_deriv ?_
    norm_num
  have hh : HasDerivAt (fun t ↦ J (r t)) a 0 := by
    have hc : HasDerivAt J a (r 0) := by rwa [he]
    exact (hc.comp 0 hr).congr_deriv (by simp)
  have hlo := (hasDerivAt_iff_tendsto_slope_left_right.mp hh).2
  have hhi := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,sub_zero,he]
    exact div_le_div_of_nonneg_right (sub_le_sub (h t ht).1 le_rfl) (le_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,sub_zero]
    exact div_le_div_of_nonneg_right (sub_le_sub (h t ht).2 le_rfl) (le_of_lt ht)

private theorem vol_mono_wulff {h h' : Sphere n → ℝ} (hh : h ≤ h') (hc : Continuous h') :
    volume.real (Convex.wulffShape h) ≤ volume.real (Convex.wulffShape h') :=
  measureReal_mono (Convex.wulffShape_le_of_le hh) (Convex.isCompact_wulffShape hc).measure_lt_top.ne

end Mixed

/-- Definition of the mixed Lp-volume as a first variation, §2. -/
theorem lpMixed_first_variation (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hK : HasOriginInInterior K) (hL : HasOriginInInterior L) :
    Tendsto (fun t ↦ (volume.real (Convex.wulffShape (firey p K L t)) - vol K)/t)
      (𝓝[>] 0) (𝓝 ((n:ℝ)/p * lpMixed p K L)) := by
  let g := fun u ↦ (1/p) * (supportOnSphere L u ^ p * supportOnSphere K u ^ (1-p))
  let J := fun t : ℝ ↦ volume.real (Convex.wulffShape (fun u ↦ supportOnSphere K u + t * g u))
  have hg : Continuous g := continuous_const.mul ((cont_power hL p).mul (cont_power hK _))
  have hn' : 0 < (n:ℝ) := by positivity
  have hp' : 0 < p := by linarith
  have hd : HasDerivAt J ((n:ℝ)/p * lpMixed p K L) 0 := by
    have h := Convex.hasDerivAt_volumeReal_wulffShape K hK hg
    rw [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K hK] at h
    refine h.congr_deriv ?_
    unfold g
    rw [integral_const_mul,lpMixed]
    field_simp
  have he : J 0 = vol K := by
    simp only [J,zero_mul,add_zero]
    unfold vol; congr 1; exact Convex.wulffShape_innerSupportFun_eq K
  let R := fun u ↦ supportOnSphere L u ^ p / supportOnSphere K u ^ p
  have hc : Continuous R := (cont_power hL _).div (cont_power hK _)
    (fun u ↦ (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hK u) p).ne')
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  rw [← he]
  refine Mixed.squeeze (M := M) hd ?_
  intro t ht
  have hs (u : Sphere n) := Mixed.tangent_bounds
    (supportOnSphere_pos_of_hasOriginInInterior hK u)
    (supportOnSphere_pos_of_hasOriginInInterior hL u) hp ht.le
    (hM (mem_image_of_mem R (mem_univ u)))
  have hf : Continuous (firey p K L t) :=
    ((cont_power hK p).add ((continuous_const (y := t)).mul (cont_power hL p))).rpow_const
      (fun _ ↦ Or.inr (by positivity : 0 ≤ 1/p))
  exact ⟨Mixed.vol_mono_wulff (fun u ↦ (hs u).1) hf,
    Mixed.vol_mono_wulff (fun u ↦ (hs u).2)
      ((continuous_supportOnSphere K).add ((continuous_const (y := t)).mul hg))⟩


/-- The two-parameter Firey combination in §2. -/
theorem lpCombination (hp : 1 ≤ p) (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ConvexBody (E n), (∀ u, supportOnSphere B u =
      (a * supportOnSphere K u ^ p + b * supportOnSphere L u ^ p) ^ (1 / p)) ∧
      (B : Set (E n)) = Convex.lpMinkowskiSum (ENNReal.ofReal p)
        ((a^(1/p) • K : ConvexBody (E n)) : Set (E n))
        ((b^(1/p) • L : ConvexBody (E n)) : Set (E n)) := by
  have ha' := Real.rpow_pos_of_pos ha (1/p)
  obtain ⟨B,hf,hs⟩ := firey_eq_support (hasOriginInInterior_smul ha' hK) hL hp hb
  refine ⟨B,fun u ↦ ?_,hs⟩
  rw [hf,firey,supportOnSphere_smul_body _ ha'.le,
    Real.mul_rpow ha'.le (supportOnSphere_pos_of_hasOriginInInterior hK u).le,
    ← Real.rpow_mul ha.le,one_div_mul_cancel (by linarith : p ≠ 0),Real.rpow_one]

theorem lpMixed_limit (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hK : HasOriginInInterior K) (hL : HasOriginInInterior L) :
    Tendsto (fun t : ℝ ↦ (volume.real (Convex.lpMinkowskiSum (ENNReal.ofReal p)
      (K : Set (E n)) ((t^(1/p) • L : ConvexBody (E n)) : Set (E n))) - vol K)/t)
      (𝓝[>] 0) (𝓝 ((n:ℝ)/p * lpMixed p K L)) := by
  refine (lpMixed_first_variation hn hp hK hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨B,hf,hs⟩ := firey_eq_support hK hL hp (le_of_lt ht)
  have he : Convex.wulffShape (supportOnSphere B) = (B : Set (E n)) :=
    Convex.wulffShape_innerSupportFun_eq B
  rw [← hs,← hf,he]

end LpStability
