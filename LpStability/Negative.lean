import LpStability.Center

/-!
# Stability for negative exponents

We apply the sharpened Hölder inequality to the Santaló translate. In
probability normalization its two unit vectors in (3.1) are (h/r)^(-n/2)
and 1. This gives (3.5) on multiplying pointwise by h^(n/2).
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p ε : ℝ} {e s : E n}

namespace Negative

/-- The pointwise refinement of Young's inequality underlying (3.1). -/
private theorem young_gap {t z c : ℝ} (hz : 0 < z) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : 0 < c) (hct : 1 ≤ c * t) (hct' : 1 ≤ c * (1-t)) :
    (z-1)^2 ≤ c * (1-t + t * z^2 - z ^ (2*t)) := by
  by_cases h : 2*t ≤ 1
  · have H := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 2*t by positivity)
      (sub_nonneg.mpr h) hz.le zero_le_one (by ring)
    rw [Real.one_rpow,mul_one,mul_one] at H
    exact (le_mul_of_one_le_left (sq_nonneg _) hct).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
  · have H := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 2*t - 1 by linarith)
      (show 0 ≤ 2 - 2*t by linarith) hz.le zero_le_one (by ring)
    rw [Real.one_rpow,mul_one,mul_one] at H
    have H' := mul_le_mul_of_nonneg_right H hz.le
    rw [← Real.rpow_add_one hz.ne',sub_add_cancel] at H'
    exact (le_mul_of_one_le_left (sq_nonneg _) hct').trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le)


theorem c₁_pos (hn : 2 ≤ n) (hp : -(n:ℝ) < p) : 0 < c₁ n p := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact lt_max_of_lt_left (div_pos hnR (by linarith))

private theorem holder_gap (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    {z : Sphere n → ℝ} (hz : Continuous z) (hz' : ∀ u, 0 < z u)
    (hI : avg (fun u ↦ z u ^ 2) = 1) :
    avg (fun u ↦ (z u - 1)^2) ≤ c₁ n p *
      (1 - avg (fun u ↦ z u ^ (2 * (-p / (n:ℝ))))) := by
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  let t := -p / (n:ℝ)
  have ht : 0 < t := div_pos (neg_pos.mpr hp') hnR
  have hlt : t < 1 := (div_lt_iff₀ hnR).mpr (by linarith)
  have ha : 1 ≤ c₁ n p * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
    unfold t
    apply le_of_eq
    field_simp [hp'.ne]
  have hb : 1 ≤ c₁ n p * (1-t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hlt.le))
    have hpn : 0 < p + n := by linarith
    unfold t
    apply le_of_eq
    field_simp
    ring
  have hA : Continuous (fun u ↦ t * z u ^ 2) := continuous_const.mul (hz.pow 2)
  have hB : Continuous (fun u ↦ 1-t + t * z u ^ 2) := continuous_const.add hA
  have hC : Continuous (fun u ↦ z u ^ (2*t)) := hz.rpow_const (fun u ↦ Or.inl (hz' u).ne')
  calc avg (fun u ↦ (z u - 1)^2)
    _ ≤ avg (fun u ↦ c₁ n p * (1-t + t * z u ^ 2 - z u ^ (2*t))) :=
      mono ((hz.sub continuous_const).pow 2) (continuous_const.mul (hB.sub hC))
        (fun u ↦ young_gap (hz' u) ht.le hlt.le (c₁_pos hn hp) ha hb)
    _ = _ := by
      rw [mul,sub hB hC, add (f := fun _ ↦ 1-t) continuous_const hA,const hn',mul,hI,mul_one,
        sub_add_cancel]

private theorem ratio_avg (hK : HasOriginInInterior K) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    avg (fun u ↦ ((supportOnSphere K u / r) ^ a) ^ b) = (r ^ (a * b))⁻¹ * powerMean (a*b) K := by
  unfold powerMean
  rw [← mul]
  congr 1
  funext u
  have hu := supportOnSphere_pos_of_hasOriginInInterior hK u
  rw [← Real.rpow_mul (div_pos hu hr).le,Real.div_rpow hu.le hr.le,div_eq_inv_mul]

/-- Equations (3.1) and (3.4), with normalized area. -/
private theorem refined_holder (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hK : HasOriginInInterior K) {r : ℝ} (hr : 0 < r)
    (hR : r ^ (-(n:ℝ)) = powerMean (-(n:ℝ)) K) :
    avg (fun u ↦ ((supportOnSphere K u / r) ^ (-(n:ℝ) / 2) - 1)^2) ≤
      c₁ n p * (1 - powerMean p K / r ^ p) := by
  let z (u : Sphere n) := (supportOnSphere K u / r) ^ (-(n:ℝ) / 2)
  have hpos : ∀ u, 0 < supportOnSphere K u / r :=
    fun u ↦ div_pos (supportOnSphere_pos_of_hasOriginInInterior hK u) hr
  have hz : Continuous z := ((continuous_supportOnSphere K).div_const r).rpow_const
    (fun u ↦ Or.inl (hpos u).ne')
  have hz' : ∀ u, 0 < z u := fun u ↦ Real.rpow_pos_of_pos (hpos u) _
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hI : avg (fun u ↦ z u ^ 2) = 1 := by
    unfold z
    simp_rw [← Real.rpow_two]
    rw [ratio_avg hK hr,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), hR,
      inv_mul_cancel₀ (pos hn' _ hK).ne']
  have hh := holder_gap hn hp hp' hz hz' hI
  unfold z at hh
  rw [ratio_avg hK hr, show -(n:ℝ)/2 * (2 * (-p / (n:ℝ))) = p by field_simp, ← div_eq_inv_mul] at hh
  exact hh


private theorem rescale {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : a ≤ d) (n : ℕ) :
    (a ^ ((n:ℝ)/2) - b ^ ((n:ℝ)/2))^2 ≤ d^n * ((a/b)^(-(n:ℝ)/2) - 1)^2 := by
  let m := (n:ℝ)/2
  have he : a ^ m - b ^ m = -(a ^ m) * ((a/b)^(-(n:ℝ)/2) - 1) := by
    rw [neg_div,Real.rpow_neg (div_pos ha hb).le,Real.div_rpow ha.le hb.le]
    change a ^ m - b ^ m = -(a ^ m) * ((a ^ m / b ^ m)⁻¹ - 1)
    have h1 := Real.rpow_pos_of_pos ha m
    have h2 := Real.rpow_pos_of_pos hb m
    field_simp
    ring
  have hsq : (a ^ m)^2 = a^n := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le,show m * 2 = (n:ℝ) by unfold m; ring,
      Real.rpow_natCast]
  rw [he,mul_pow,neg_sq,hsq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hd n) (sq_nonneg _)

set_option maxHeartbeats 500000 in
/-- Equation (3.5), with the radius in (3.6). -/
theorem eq_3_5 (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hK : HasOriginInInterior K) (hV : powerMean (-(n:ℝ)) K ≤ 1)
    (hw : 1 - ε ≤ powerMean p K) {d : ℝ} (hd : ∀ u, supportOnSphere K u ≤ d) :
    ∃ r : ℝ, 1 ≤ r ∧ powerMean p K ≤ r^p ∧ r ^ (-(n:ℝ)) = powerMean (-(n:ℝ)) K ∧
      avg (fun u ↦ (supportOnSphere K u ^ ((n:ℝ)/2) - r ^ ((n:ℝ)/2))^2) ≤
        c₁ n p * d^n * ε := by
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hm := pos hn' (-(n:ℝ)) hK
  let r := powerMean (-(n:ℝ)) K ^ (-(n:ℝ))⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  have hR : r ^ (-(n:ℝ)) = powerMean (-(n:ℝ)) K := by
    unfold r
    rw [← Real.rpow_mul hm.le,inv_mul_cancel₀ (neg_ne_zero.mpr hnR.ne'),
      Real.rpow_one]
  have hr1 : 1 ≤ r := by
    unfold r
    rw [← Real.one_rpow (-(n:ℝ))⁻¹]
    exact Real.rpow_le_rpow_of_nonpos hm hV (by simp)
  have hc := c₁_pos hn hp
  have hh := refined_holder hn hp hp' hK hr hR
  have hpR := Real.rpow_pos_of_pos hr p
  have hI : powerMean p K ≤ r^p := by
    have hz : 0 ≤ avg (fun u ↦ ((supportOnSphere K u / r) ^ (-(n:ℝ) / 2) - 1)^2) :=
      div_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) measureReal_nonneg
    exact (div_le_one hpR).mp (sub_nonneg.mp (nonneg_of_mul_nonneg_right (hz.trans hh) hc))
  refine ⟨r, hr1,hI,hR,?_⟩
  have hpr : r ^ p ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hr1 hp'.le
  have hw' : 1 - ε ≤ powerMean p K / r ^ p :=
    hw.trans (le_div_iff₀ hpR |>.mpr (mul_le_of_le_one_right (pos hn' _ hK).le hpr))
  have hz : Continuous (fun u ↦ ((supportOnSphere K u / r) ^ (-(n:ℝ) / 2) - 1)^2) :=
    ((((continuous_supportOnSphere K).div_const r).rpow_const (fun u ↦ Or.inl
      (div_pos (supportOnSphere_pos_of_hasOriginInInterior hK u) hr).ne')).sub continuous_const).pow 2
  have hd' : 0 < d := by
    let u : Sphere n := ⟨EuclideanSpace.single ⟨0,hn'⟩ (1:ℝ),mem_sphere_zero_iff_norm.mpr (by simp)⟩
    exact (supportOnSphere_pos_of_hasOriginInInterior hK u).trans_le (hd u)
  refine (mono (f := fun u ↦ (supportOnSphere K u ^ ((n:ℝ)/2) - r ^ ((n:ℝ)/2))^2)
    (g := fun u ↦ d^n * ((supportOnSphere K u / r) ^ (-(n:ℝ) / 2) - 1)^2)
    (((cont ((n:ℝ)/2) hK).sub continuous_const).pow 2) (continuous_const.mul hz)
    (fun u ↦ rescale (supportOnSphere_pos_of_hasOriginInInterior hK u) hr (hd u) n)).trans ?_
  change avg (fun u ↦ d^n * ((supportOnSphere K u / r) ^ (-(n:ℝ) / 2) - 1)^2) ≤ _
  rw [mul,mul_comm (c₁ n p) (d^n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (by linarith) hc.le)) (pow_nonneg hd'.le n)


private theorem power_difference {a r : ℝ} (ha : 0 < a) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (a-r)^2 ≤ (a ^ ((n:ℝ)/2) - r ^ ((n:ℝ)/2))^2 := by
  let m := (n:ℝ) / 2
  have hm : 0 ≤ m - 1 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold m
    linarith
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have h1 : 1 ≤ r ^ (m-1) := Real.one_le_rpow hr hm
  have he (x : ℝ) (hx : 0 < x) : x ^ m = x ^ (m-1) * x := by
    rw [← Real.rpow_add_one hx.ne',sub_add_cancel]
  rw [sq_le_sq]
  change |a-r| ≤ |a ^ m - r ^ m|
  rw [he a ha,he r hr']
  rcases le_total a r with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine le_trans ?_ (neg_le_abs _)
    have h2 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le h hm) ha.le
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr'.le h hm) ha.le
    nlinarith

/-- Equation (3.7), followed by (√d + √r)² ≤ 2 (d+r). -/
theorem eq_3_7 (hn : 2 ≤ n) (hp : -(n:ℝ) < p)
    (hK : HasOriginInInterior K) {r d : ℝ} (hr : 1 ≤ r) (hd : 0 ≤ d)
    (hε : 0 ≤ ε)
    (hI : avg (fun u ↦ (supportOnSphere K u ^ ((n:ℝ)/2) - r ^ ((n:ℝ)/2))^2) ≤
        c₁ n p * d^n * ε) :
    delta K r ≤ Real.sqrt (2 * c₁ n p * (d + r) ^ (n + 1) * ε) := by
  have hc := c₁_pos hn hp
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have h1 : 1 ≤ (Real.sqrt d + Real.sqrt r)^2 := by
    nlinarith [Real.sq_sqrt hr'.le, Real.sqrt_nonneg d, Real.sqrt_nonneg r]
  have h2 : (Real.sqrt d + Real.sqrt r)^2 ≤ 2 * (d+r) := by
    nlinarith [Real.sq_sqrt hd,Real.sq_sqrt hr'.le,sq_nonneg (Real.sqrt d - Real.sqrt r)]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ ((hI.trans (le_mul_of_one_le_left (by positivity) h1)).trans ?_)
  · exact mono (((continuous_supportOnSphere K).sub continuous_const).pow 2)
      (((cont ((n:ℝ)/2) hK).sub continuous_const).pow 2)
      (fun u ↦ power_difference (supportOnSphere_pos_of_hasOriginInInterior hK u) hr hn)
  · calc (Real.sqrt d + Real.sqrt r)^2 * (c₁ n p * d^n * ε)
      _ ≤ 2 * (d+r) * (c₁ n p * (d+r)^n * ε) := by
        gcongr
        linarith
      _ = _ := by rw [pow_succ]; ring

private theorem abs_mean (hn : 0 < n) {f : Sphere n → ℝ} (hf : Continuous f) :
    avg (fun u ↦ |f u|) ≤ Real.sqrt (avg fun u ↦ f u ^ 2) := by
  let m := avg (fun u ↦ |f u|)
  have hh : avg (fun u ↦ (2*m) * |f u|) ≤ avg (fun u ↦ f u ^ 2 + m^2) :=
    mono (continuous_const.mul hf.abs) ((hf.pow 2).add continuous_const) (fun u ↦ by
      nlinarith [sq_abs (f u),sq_nonneg (|f u| - m)])
  rw [mul, add (f := fun u ↦ f u ^ 2) (g := fun _ ↦ m^2) (hf.pow 2) continuous_const, const hn] at hh
  have hs : m^2 ≤ avg (fun u ↦ f u ^ 2) := by
    change 2*m * m ≤ _ at hh
    nlinarith
  exact Real.le_sqrt_of_sq_le hs

theorem delta_translate (hn : 0 < n) (K : ConvexBody (E n)) (r : ℝ) (e s : E n) :
    delta (translate K (-e)) r ≤ delta (translate K (-s)) r + ‖e-s‖ := by
  let f (u : Sphere n) := supportOnSphere (translate K (-s)) u - r
  let g (u : Sphere n) := supportOnSphere (translate K (-e)) u - r
  let d := ‖e-s‖
  have hd : 0 ≤ d := norm_nonneg _
  have hf : Continuous f := (continuous_supportOnSphere _).sub continuous_const
  have hg : Continuous g := (continuous_supportOnSphere _).sub continuous_const
  have hfg (u : Sphere n) : |g u| ≤ |f u| + d := by
    have heq : g u = f u - ⟪e-s,u.val⟫ := by
      unfold f g
      rw [← supportOnSphere_sub_inner_eq_translate,← supportOnSphere_sub_inner_eq_translate,
        inner_sub_left]
      ring
    rw [heq]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    simpa [mem_sphere_zero_iff_norm.mp u.property,d] using abs_real_inner_le_norm (e-s) u.val
  have hI : avg (fun u ↦ g u ^ 2) ≤
      avg (fun u ↦ (f u ^ 2 + (2*d)*|f u|) + d^2) := by
    refine mono (hg.pow 2) (((hf.pow 2).add (continuous_const.mul hf.abs)).add continuous_const)
      (fun u ↦ ?_)
    nlinarith [sq_abs (f u),sq_abs (g u),pow_le_pow_left₀ (abs_nonneg _) (hfg u) 2]
  rw [add (f := fun u ↦ f u ^ 2 + (2*d)*|f u|) (g := fun _ ↦ d^2)
      ((hf.pow 2).add (continuous_const.mul hf.abs)) continuous_const,
    add (f := fun u ↦ f u ^ 2) (g := fun u ↦ (2*d)*|f u|) (hf.pow 2) (continuous_const.mul hf.abs),mul,const hn] at hI
  have hn0 : 0 ≤ avg (fun u ↦ f u ^ 2) := div_nonneg
    (integral_nonneg (fun _ ↦ sq_nonneg _)) measureReal_nonneg
  change Real.sqrt (avg fun u ↦ g u ^ 2) ≤ Real.sqrt (avg fun u ↦ f u ^ 2) + d
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt hn0,
    mul_le_mul_of_nonneg_left (abs_mean hn hf) hd]⟩


private theorem radius_upper {r b : ℝ} (hr : 1 ≤ r) (hp : p < 0)
    (hb : 0 < b) (hb' : b ≤ r^p) : r ≤ b ^ (1 / p) := by
  have hh := Real.rpow_le_rpow_of_nonpos hb hb'
    (show 1 / p ≤ 0 by rw [one_div]; exact inv_nonpos.mpr hp.le)
  rw [← Real.rpow_mul (zero_le_one.trans hr),mul_one_div_cancel hp.ne,Real.rpow_one] at hh
  exact hh

private theorem displace (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hvol : vol K = vol (unitBall n)) (he : IsCenter p K e) (hs : IsCenter (-(n:ℝ)) K s)
    (hw : 1 - ε ≤ powerMean p (translate K (-e))) :
    ‖e-s‖ ≤ Real.sqrt (c₀ n p * diam (K : Set (E n)) ^ (2-p) * ε) := by
  apply Real.le_sqrt_of_sq_le
  refine (lemma_3_1 hn hp.le hp' hvol he hs).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (c₀_pos hn hp').le (Real.rpow_nonneg diam_nonneg _))

theorem interior_nonempty (hvol : vol K = vol (unitBall n)) :
    (interior (K : Set (E n))).Nonempty := by
  by_contra! h
  have hfr : frontier (K : Set (E n)) = K := by
    rw [frontier,K.isCompact.isClosed.closure_eq, h, sdiff_empty]
  have h0 := K.convex.addHaar_frontier volume
  rw [hfr] at h0
  have hV : vol K = 0 := by rw [vol, measureReal_def,h0,ENNReal.toReal_zero]
  exact (vol_unitBall_pos n).ne (hV.symm.trans hvol)

private theorem symm_diam (h : IsOriginSymmetric K) (u : Sphere n) :
    supportOnSphere K u ≤ diam (K : Set (E n)) / 2 := by
  obtain ⟨x,hx,hxe⟩ := exists_mem_supportFn_eq K u.val
  have hd := dist_le_diam_of_mem K.isCompact.isBounded hx (h x hx)
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ x,norm_smul,Real.norm_of_nonneg (by norm_num)] at hd
  rw [supportOnSphere,← hxe]
  refine (real_inner_le_norm _ _).trans ?_
  rw [mem_sphere_zero_iff_norm.mp u.property,mul_one]
  linarith

end Negative

/-- Theorem 3.2(2). The bound on r written as a power of the actual width
also makes sense when ε ≥ 1. -/
theorem theorem_3_2_two_width (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hvol : vol K = vol (unitBall n)) (he : IsCenter p K e)
    (hw : 1 - ε ≤ powerMean p (translate K (-e))) :
    ∃ r : ℝ, 1 ≤ r ∧ powerMean p (translate K (-e)) ≤ r^p ∧
      r ≤ powerMean p (translate K (-e)) ^ (1 / p) ∧
      delta (translate K (-e)) r ≤
        Real.sqrt (2 * c₁ n p * (diam (K : Set (E n)) + r) ^ (n + 1) * ε) +
        Real.sqrt (c₀ n p * diam (K : Set (E n)) ^ (2 - p) * ε) := by
  have hn' : 0 < n := by omega
  have hε : 0 ≤ ε := by linarith [center_bound hn hp.le hp' hvol he]
  obtain ⟨s,hs,hc⟩ := exists_entropyPoint_isotropic hn (p := -(n:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) ⟨e,he.1⟩
  have hs' : IsCenter (-(n:ℝ)) K s := ⟨hs,hc⟩
  have hK := hasOriginInInterior_translate_neg hs
  have hmin := Negative.center_min hn hp' he hs
  obtain ⟨r,hr,hW,_,hI⟩ := Negative.eq_3_5 hn hp hp' hK
    (Negative.santalo hn hvol hs') (hw.trans hmin)
    (Negative.support_le_diam (interior_subset hs))
  have hM := hmin.trans hW
  refine ⟨r,hr,hM,Negative.radius_upper hr hp'
    (Negative.pos hn' _ (hasOriginInInterior_translate_neg he.1)) hM,?_⟩
  exact (Negative.delta_translate hn' K r e s).trans (add_le_add
    (Negative.eq_3_7 hn hp hK hr diam_nonneg hε hI)
    (Negative.displace hn hp hp' hvol he hs' hw))

/-- Theorem 3.2(2), with the upper bound (3.6) for the radius. -/
theorem theorem_3_2_two (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hvol : vol K = vol (unitBall n)) (he : IsCenter p K e)
    (hw : 1 - ε ≤ powerMean p (translate K (-e))) (hε : ε < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ (1 - ε) ^ (1 / p) ∧
      delta (translate K (-e)) r ≤
        Real.sqrt (2 * c₁ n p * (diam (K : Set (E n)) + r) ^ (n + 1) * ε) +
        Real.sqrt (c₀ n p * diam (K : Set (E n)) ^ (2 - p) * ε) := by
  obtain ⟨r,hr,hrp,_,hd⟩ := theorem_3_2_two_width hn hp hp' hvol he hw
  exact ⟨r,hr,Negative.radius_upper hr hp' (sub_pos.mpr hε) (hw.trans hrp),hd⟩

/-- The origin-symmetric case in Theorem 3.2(2). -/
theorem theorem_3_2_two_symmetric (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hvol : vol K = vol (unitBall n)) (h : IsOriginSymmetric K)
    (hw : 1 - ε ≤ powerMean p K) (hε : ε < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ (1 - ε) ^ (1 / p) ∧
      delta K r ≤ Real.sqrt (2 * c₁ n p * (diam (K : Set (E n)) / 2 + r) ^ (n + 1) * ε) := by
  have hK := hasOriginInInterior_of_symmetric h (Negative.interior_nonempty hvol)
  have hc : ∀ q : ℝ, IsCenter q K 0 := by
    intro q
    refine ⟨hK,?_⟩
    rw [neg_zero,translate_zero]
    exact satisfiesCentroidCond_of_even_symmetric q (fun _ ↦ rfl) h
  have hV := Negative.santalo hn hvol (hc _)
  have hL := center_bound hn hp.le hp' hvol (hc _)
  rw [neg_zero,translate_zero] at hV hL
  obtain ⟨r,hr,hrp,_,hI⟩ := Negative.eq_3_5 hn hp hp' hK hV hw (Negative.symm_diam h)
  exact ⟨r,hr,Negative.radius_upper hr hp' (sub_pos.mpr hε) (hw.trans hrp),
    Negative.eq_3_7 hn hp hK hr (div_nonneg diam_nonneg (by norm_num)) (by linarith) hI⟩

end LpStability
