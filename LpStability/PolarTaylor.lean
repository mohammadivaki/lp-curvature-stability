import LpStability.Pair
import LpStability.Energy

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Topology ENNReal

namespace LpStability

namespace PolarTaylor

variable {n d : ℕ} {K L : ConvexBody (E n)} {c δ : ℝ}

private theorem taylor {F D DD : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (D t) t)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt D (DD t) t)
    (h3 : ∀ t ∈ Icc (0:ℝ) 1, DD t ≤ 2*M) :
    F 1 - F 0 - D 0 ≤ M := by
  let G := fun t ↦ 2*M*t - D t
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt G (2*M-DD t) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (2*M)).sub (h2 t ht))
  have hm : MonotoneOn G (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ 2*M-DD t) (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (h3 t (interior_subset ht)))
  let H := fun t ↦ M*t^2 - F t + D 0*t
  have hd' (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt H (G t-G 0) t := by
    refine ((((hasDerivAt_id' t).pow 2).const_mul M).sub (h1 t ht) |>.add
      ((hasDerivAt_id' t).const_mul (D 0))).congr_deriv ?_
    unfold G; norm_num; ring
  have hm' : MonotoneOn H (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ G t-G 0) (convex_Icc 0 1)
      (fun t ht ↦ (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd' t (interior_subset ht)).hasDerivWithinAt)
      (fun _ ht ↦ sub_nonneg.mpr (hm (left_mem_Icc.mpr zero_le_one) (interior_subset ht)
        (interior_subset ht).1))
  have he := hm' (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [H,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,mul_zero,mul_one] at he
  linarith

theorem pointwise {x y N : ℝ} (hn : 0 < N) (hδ : δ ≤ 1/2)
    (hsmall : (1-δ)^(-N-1-1) ≤ 6/5)
    (hx : 1-δ ≤ x) (hy : 1-δ ≤ y) :
    x^(-N) - y^(-N) + N * ((x-y) * y^(-N-1)) ≤ 0.6*N*(N+1)*(x-y)^2 := by
  let z := fun t : ℝ ↦ y + t * (x-y)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1-δ ≤ z t := by
    unfold z
    nlinarith [mul_le_mul_of_nonneg_left hx ht.1,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2)]
  have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < z t := by linarith [hz t ht]
  have zd (t) : HasDerivAt z (x-y) t := by
    simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (x-y)).const_add y)
  let F := fun t ↦ z t ^ (-N)
  let D := fun t ↦ (x-y) * (-N) * z t ^ (-N-1)
  let DD := fun t ↦ (x-y) * (-N) * ((x-y) * (-N-1) * z t ^ (-N-1-1))
  have hh : F 1 - F 0 - D 0 ≤ 0.6*N*(N+1)*(x-y)^2 := by
    refine taylor (DD := DD) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact (zd t).rpow_const (p := -N) (.inl (hp t ht).ne')
    · exact ((zd t).rpow_const (p := -N-1) (.inl (hp t ht).ne')).const_mul _
    · have h := (Real.rpow_le_rpow_of_nonpos (show 0 < 1-δ by linarith) (hz t ht)
        (show -N-1-1 ≤ 0 by linarith)).trans hsmall
      unfold DD
      convert mul_le_mul_of_nonneg_left h
        (show 0 ≤ N * (N+1) * (x-y)^2 by positivity) using 1 <;> ring
  simp only [F,D,z,zero_mul,one_mul,add_zero,add_sub_cancel] at hh
  linarith only [hh]

theorem small_radius (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ (1-δ)^(-(n:ℝ)-1-1) ≤ 6/5 ∧
      (1+δ)^n ≤ (1.1:ℝ) * (1+δ)^(-(n:ℝ)) := by
  have h1 : ContinuousAt (fun t : ℝ ↦ (1-t)^(-(n:ℝ)-1-1)) 0 :=
    (show ContinuousAt (fun t : ℝ ↦ 1-t) 0 by fun_prop).rpow_const (.inl (by norm_num))
  have h2 : ContinuousAt (fun t : ℝ ↦ (1+t)^(-(n:ℝ))) 0 :=
    (show ContinuousAt (fun t : ℝ ↦ 1+t) 0 by fun_prop).rpow_const (.inl (by norm_num))
  have h3 : ContinuousAt (fun t : ℝ ↦ (1+t)^n) 0 := by fun_prop
  have h := (h1.eventually (gt_mem_nhds (show (1-(0:ℝ))^(-(n:ℝ)-1-1) < 6/5 by norm_num))).and
    (h3.eventually_lt (continuousAt_const.mul h2) (show (1+(0:ℝ))^n <
      (1.1:ℝ)*(1+(0:ℝ))^(-(n:ℝ)) by norm_num))
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 :=
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hd,ha,hb⟩ := (hi.and (hl.and (h.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨δ,hδ,hd.le,ha.le,hb.le⟩

private theorem mixed_avg {K L : Body d} (hL : L.IsC2Plus) :
    ConvexBody.mixedVolume (Fin.cons K (fun _ : Fin (d+1) ↦ L)) / vol (unitBall (d+2)) =
      avg (fun u ↦ supportOnSphere K u * (L.gaussCurvature u)⁻¹) := by
  have hn : 2 ≤ d+2 := by omega
  have ha : ConvexBody.mixedAreaMeasure (fun _ : Fin (d+2-1) ↦ L) =
      ConvexBody.areaMeasure (d+2-1) L := by
    rw [ConvexBody.areaMeasure_def]
    congr 1; funext i; rw [ite_eq_left i.isLt]
  have h := ConvexBody.mixedVolume_finCons_eq_inv_mul_integral_mixedAreaMeasure
    (n := d+2) (by omega) K (fun _ ↦ L)
  erw [ha,areaMeasure_eq_withDensity_of_hasCurvatureFn hn (has_curvature hn hL),
    integral_withDensity_eq_integral_toReal_smul
      (curvatureFn hn hL).continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
  have he : ConvexBody.mixedVolume (Fin.cons K (fun _ : Fin (d+1) ↦ L)) =
      ((d+2:ℕ):ℝ)⁻¹ * ∫ u, supportOnSphere K u * (L.gaussCurvature u)⁻¹ ∂sphereMeasure (d+2) := by
    refine h.trans (congrArg _ (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)))
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal ((curvatureFn hn hL).pos u).le, mul_comm]
    rfl
  rw [he,avg,sphereMeasure_real_univ (by omega), inv_mul_eq_div, div_div]

private theorem density_factor (h0 : HasOriginInInterior L)
    (he : ∀ u, density (-(n:ℝ)) L u = c) (u : Sphere n) :
    (L.gaussCurvature u)⁻¹ = c * supportOnSphere L u ^ (-(n:ℝ)-1) := by
  rw [← he u, density,mul_right_comm, ← Real.rpow_add (supportOnSphere_pos_of_hasOriginInInterior h0 u),
    show 1 - -(n:ℝ) + (-(n:ℝ)-1) = 0 by ring, Real.rpow_zero, one_mul]

theorem volume_eq (hn : 2 ≤ n) (h0 : HasOriginInInterior L) (hL : L.IsC2Plus)
    (he : ∀ u, density (-(n:ℝ)) L u = c) :
    vol L / vol (unitBall n) = c * powerMean (-(n:ℝ)) L := by
  rw [← volume_identity hn h0 (has_curvature hn hL), powerMean,← avg_mul]
  congr 1
  funext u
  change supportOnSphere L u * (L.gaussCurvature u)⁻¹ = _
  rw [density_factor h0 he, mul_left_comm]
  conv_lhs =>
    rhs
    lhs
    rw [← Real.rpow_one (supportOnSphere L u)]
  rw [← Real.rpow_add (supportOnSphere_pos_of_hasOriginInInterior h0 u),
    show 1 + (-(n:ℝ)-1) = -(n:ℝ) by ring]

private theorem mixed_correction {K L : Body d} (h0 : HasOriginInInterior L) (hL : L.IsC2Plus)
    (he : ∀ u, density (-((d+2:ℕ):ℝ)) L u = c) (hc : 0 < c) :
    (ConvexBody.mixedVolume (Fin.cons K (fun _ : Fin (d+1) ↦ L)) - vol L) /
      (c * vol (unitBall (d+2))) =
    avg (fun u ↦ (supportOnSphere K u - supportOnSphere L u) *
      supportOnSphere L u ^ (-((d+2:ℕ):ℝ)-1)) := by
  have hn : 2 ≤ d+2 := by omega
  have h1 : Continuous (fun u ↦ supportOnSphere K u * (L.gaussCurvature u)⁻¹) :=
    (continuous_supportOnSphere K).mul (continuous_reciprocal hn hL)
  have h2 : Continuous (fun u ↦ supportOnSphere L u * (L.gaussCurvature u)⁻¹) :=
    (continuous_supportOnSphere L).mul (continuous_reciprocal hn hL)
  rw [mul_comm c,← div_div, sub_div, mixed_avg hL,
    ← volume_identity hn h0 (has_curvature hn hL), div_eq_iff hc.ne', mul_comm _ c,← avg_mul]
  change avg (fun u ↦ supportOnSphere K u * (L.gaussCurvature u)⁻¹) -
    avg (fun u ↦ supportOnSphere L u * (L.gaussCurvature u)⁻¹) = _
  rw [← avg_sub h1 h2]
  congr 1
  funext u
  rw [density_factor h0 he]
  ring

theorem density_upper (hn : 2 ≤ n) (hδ : 0 < δ) (hd : δ ≤ 1/2)
    (hsmall : (1+δ)^n ≤ (1.1:ℝ) * (1+δ)^(-(n:ℝ)))
    (hL : L.IsC2Plus) (hl : Near L δ) (he : ∀ u, density (-(n:ℝ)) L u = c) : c ≤ 1.1 := by
  have h0 := hl.origin hd
  have hv := vol_unitBall_pos n
  have hsup (u : Sphere n) : supportOnSphere L u ≤ 1+δ := by
    change L.innerSupportFun u.val ≤ _
    linarith [(abs_le.mp (hl u).1).2]
  have hV : vol L / vol (unitBall n) ≤ (1+δ)^n := by
    rw [div_le_iff₀ hv, ← vol_smul_of_nonneg (by positivity : 0 ≤ 1+δ)]
    apply vol_mono
    apply le_iff_supportOnSphere_le.mpr
    intro u
    rw [supportOnSphere_smul_body _ (by positivity), supportOnSphere_unitBall,mul_one]
    exact hsup u
  have hm : (1+δ)^(-(n:ℝ)) ≤ powerMean (-(n:ℝ)) L := by
    refine (avg_const hn _).ge.trans (avg_mono continuous_const (cont_power h0 _) ?_)
    exact fun u ↦ Real.rpow_le_rpow_of_nonpos (supportOnSphere_pos_of_hasOriginInInterior h0 u)
      (hsup u) (by simp)
  have hc := (hV.trans hsmall).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 1.1))
  rw [volume_eq hn h0 hL he] at hc
  exact le_of_mul_le_mul_right hc (Negative.pos (by omega) _ h0)

theorem integrated {K L : Body d} (hd : δ ≤ 1/2)
    (hsmall : (1-δ)^(-((d+2:ℕ):ℝ)-1-1) ≤ 6/5)
    (hL : L.IsC2Plus) (hk : Near K δ) (hl : Near L δ)
    (he : ∀ u, density (-((d+2:ℕ):ℝ)) L u = c) (hc : 0 < c) :
    let N := ((d+2:ℕ):ℝ)
    powerMean (-N) K - powerMean (-N) L + N *
      ((ConvexBody.mixedVolume (Fin.cons K (fun _ : Fin (d+1) ↦ L)) - vol L) /
        (c * vol (unitBall (d+2)))) ≤ 0.6*N*(N+1)*ms K L := by
  intro N
  have ho := hl.origin hd
  have h1 : Continuous (fun u ↦ supportOnSphere K u ^ (-N) - supportOnSphere L u ^ (-N)) :=
    (cont_power (hk.origin hd) _).sub (cont_power ho _)
  have h2 : Continuous (fun u ↦ N * ((supportOnSphere K u - supportOnSphere L u) *
      supportOnSphere L u ^ (-N-1))) :=
    continuous_const.mul (((continuous_supportOnSphere K).sub (continuous_supportOnSphere L)).mul
      (cont_power ho _))
  have h3 : Continuous (fun u ↦ 0.6*N*(N+1) * (supportOnSphere K u - supportOnSphere L u)^2) :=
    continuous_const.mul (((continuous_supportOnSphere K).sub (continuous_supportOnSphere L)).pow 2)
  rw [mixed_correction ho hL he hc, powerMean,powerMean,ms,
    ← avg_sub (cont_power (hk.origin hd) _) (cont_power ho _),← avg_mul,← avg_add h1 h2,← avg_mul]
  refine avg_mono (h1.add h2) h3 ?_
  intro u
  have hk' : |supportOnSphere K u - 1| ≤ δ := (hk u).1
  have hl' : |supportOnSphere L u - 1| ≤ δ := (hl u).1
  exact pointwise (N := N) (x := supportOnSphere K u) (y := supportOnSphere L u)
    (by unfold N; positivity) hd hsmall (by linarith [(abs_le.mp hk').1])
      (by linarith [(abs_le.mp hl').1])

/-- The polar volume term and its sharp quadratic estimate near the ball. -/
theorem estimate (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ {K L : Body d}, L.IsC2Plus → Near K δ → Near L δ →
      ∀ {c : ℝ}, (∀ u, density (-((d+2:ℕ):ℝ)) L u = c) →
      let N := ((d+2:ℕ):ℝ)
      0 < c ∧ c ≤ 1.1 ∧ vol L / vol (unitBall (d+2)) = c * powerMean (-N) L ∧
      powerMean (-N) K - powerMean (-N) L + N *
        (ConvexBody.mixedVolume (Fin.cons K (fun _ : Fin (d+1) ↦ L)) - vol L) /
        (c * vol (unitBall (d+2))) ≤ 0.6*N*(N+1)*ms K L := by
  obtain ⟨δ,hδ,hd,h1,h2⟩ := small_radius (d+2)
  refine ⟨δ,hδ,hd,?_⟩
  intro K L hL hk hl c he N
  have hn : 2 ≤ d+2 := by omega
  have ho := hl.origin hd
  obtain ⟨u⟩ := sphere_nonempty hn
  have hc : 0 < c := (he u) ▸ density_pos hL ho _ u
  refine ⟨hc, density_upper hn hδ hd h2 hL hl he, volume_eq hn ho hL he,?_⟩
  rw [mul_div_assoc]
  exact integrated hd h1 hL hk hl he hc

end PolarTaylor

end LpStability
