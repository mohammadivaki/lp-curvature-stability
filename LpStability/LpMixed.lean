import LpStability.Minkowski

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Topology ENNReal

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p : ℝ}

/-- The mixed volume in §2. For p = 1 and arbitrary positions, the usual
area measure is used directly. -/
def lpMixed (p : ℝ) (K L : ConvexBody (E n)) :=
  (1 / (n:ℝ)) * ∫ u, supportOnSphere L u ^ p * supportOnSphere K u ^ (1-p)
    ∂ConvexBody.areaMeasure (n-1) K

theorem lpMixed_eq_integral (hn : 2 ≤ n) (hK : HasOriginInInterior K)
    (L : ConvexBody (E n)) (p : ℝ) :
    lpMixed p K L = (1 / (n:ℝ)) * ∫ u, supportOnSphere L u ^ p ∂Convex.lpSurfaceAreaMeasure p K := by
  rw [Convex.integral_lpSurfaceAreaMeasure_eq_integral_one p K hK,
    Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K hK]
  rfl

theorem lpMixed_one (hn : 2 ≤ n) (K L : ConvexBody (E n)) :
    lpMixed 1 K L = ConvexBody.mixedQuermassintegral 0 K L := by
  simp only [lpMixed,sub_self,Real.rpow_zero,Real.rpow_one,mul_one]
  exact (V₁_eq_inv_mul_integral_areaMeasure (by omega) K L).symm

theorem lpMixed_self (hn : 2 ≤ n) (hK : HasOriginInInterior K) (p : ℝ) :
    lpMixed p K K = vol K := by
  have := nontrivial_E_of_pos (n := n) (by omega)
  rw [lpMixed_eq_integral hn hK,one_div]
  have h := Convex.inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self p K hK
  rw [show Module.finrank ℝ (E n) = n by simp [E]] at h
  exact h

theorem lpMixed_smul {a : ℝ} (ha : 0 < a) (hL : HasOriginInInterior L) (K : ConvexBody (E n))
    (p : ℝ) : lpMixed p K (a • L) = a^p * lpMixed p K L := by
  rw [lpMixed, lpMixed, mul_left_comm (a^p)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards with u
  rw [supportOnSphere_smul_body _ ha.le,
    Real.mul_rpow ha.le (supportOnSphere_pos_of_hasOriginInInterior hL u).le,mul_assoc]

private theorem rhs_pow_one (hn : 2 ≤ n) (hK : 0 < vol K) (hL : 0 < vol L) :
    (vol K ^ (1 - 1/(n:ℝ)) * vol L ^ (1/(n:ℝ))) ^ n = vol K ^ (n-1) * vol L := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [mul_pow,one_div, Real.rpow_inv_natCast_pow hL.le (by omega), ← Real.rpow_mul_natCast hK.le,
    show (1 - (n:ℝ)⁻¹) * n = ((n-1:ℕ):ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ hn'.ne'],
    Real.rpow_natCast]

private theorem volume_pos (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) :
    0 < vol K := by
  have h := ConvexBody.quermassintegralMixed_pos_of_nonempty_interior 0 hi
  rw [ConvexBody.quermassintegralMixed_zero (by omega)] at h
  exact h

/-- The classical Minkowski inequality and its equality case, for arbitrary
convex bodies with nonempty interior. -/
theorem minkowski_one (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty) :
    let b := vol K ^ (1 - 1/(n:ℝ)) * vol L ^ (1/(n:ℝ))
    b ≤ lpMixed 1 K L ∧ (lpMixed 1 K L = b ↔
      ∃ a : ℝ, 0 < a ∧ ∃ x : E n, L = translate (a • K) x) := by
  intro b
  have hk := volume_pos hn hK
  have hl := volume_pos hn hL
  have he := rhs_pow_one hn hk hl
  have hm := ConvexBody.quermassintegralMixed_genMinkowski hn le_rfl K L
  have hi := ConvexBody.quermassintegralMixed_genMinkowski_eq_iff hn le_rfl hK hL
  rw [Nat.sub_self,ConvexBody.quermassintegralMixed_zero (by omega),
    ConvexBody.quermassintegralMixed_zero (by omega)] at hm hi
  rw [lpMixed_one hn]
  have hnn := ConvexBody.mixedQuermassintegral_nonneg 0 K L
  refine ⟨le_of_pow_le_pow_left₀ (by omega : n ≠ 0) hnn (he.trans_le hm),?_⟩
  rw [← pow_left_inj₀ hnn (by unfold b; positivity) (by omega : n ≠ 0)]
  unfold b
  rw [he]
  change ConvexBody.mixedQuermassintegral 0 K L ^ n =
      volume.real (K : Set (E n)) ^ (n - 1) * volume.real (L : Set (E n)) ↔ _
  rw [hi,PaperLib.Convex.isHomotheticSet_comm,ConvexBody.isHomotheticSet_coe_iff]
  constructor
  · rintro ⟨a,x,ha,h⟩
    exact ⟨a,ha,x,by rw [h, translate_eq_vadd]⟩
  · rintro ⟨a,ha,x,h⟩
    exact ⟨a,x,ha,by rw [h, translate_eq_vadd]⟩

namespace Mixed

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 1 < p) :
    x + p * (y-x) ≤ y^p * x^(1-p) ∧ (x + p*(y-x) = y^p * x^(1-p) → x = y) := by
  have hr : -1 ≤ y/x - 1 := by linarith [div_pos hy hx]
  have h1 : (1 + p * (y/x-1)) * x = x + p * (y-x) := by field_simp
  have h2 : (1 + (y/x-1))^p * x = y^p * x^(1-p) := by
    rw [add_sub_cancel, Real.div_rpow hy.le hx.le,Real.rpow_sub hx,Real.rpow_one]
    ring
  rw [← h1,← h2]
  refine ⟨mul_le_mul_of_nonneg_right (one_add_mul_self_le_rpow_one_add hr hp.le) hx.le,fun h ↦ ?_⟩
  by_contra hne
  have hne' : y/x - 1 ≠ 0 := sub_ne_zero.mpr (fun he ↦ hne ((div_eq_one_iff_eq hx.ne').mp he).symm)
  exact (mul_lt_mul_of_pos_right (one_add_mul_self_lt_rpow_one_add hr hne' hp) hx).ne h

private theorem translate_zero_of_ae (hn : 2 ≤ n) (hK : HasOriginInInterior K) {x : E n}
    (h : ∀ᵐ u ∂ConvexBody.areaMeasure (n-1) K,
      supportOnSphere K u = supportOnSphere (translate K x) u) : x = 0 := by
  by_contra hx
  let v : Sphere n := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
  have hp := Convex.lpSurfaceAreaMeasure_inner_ne_zero_ne_zero 1 hK v
  rw [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K hK] at hp
  have he : ∀ᵐ u ∂ConvexBody.areaMeasure (n-1) K, ⟪u.val,v.val⟫ = 0 := by
    filter_upwards [h] with u hu
    rw [supportOnSphere, supportOnSphere,supportFn_translate] at hu
    change ⟪u.val,‖x‖⁻¹ • x⟫ = 0
    rw [inner_smul_right, real_inner_comm x u.val]
    exact mul_eq_zero_of_right _ (by linarith)
  exact hp (ae_iff.mp he)

private theorem eq_of_ae (hn : 2 ≤ n) (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hv : vol L = vol K) (he : lpMixed 1 K L = vol K)
    (h : ∀ᵐ u ∂ConvexBody.areaMeasure (n-1) K, supportOnSphere K u = supportOnSphere L u) :
    L = K := by
  have hk := vol_pos_of_hasOriginInInterior hK
  have hpow : ConvexBody.mixedQuermassintegral 0 K L ^ n = vol K ^ (n-1) * vol L := by
    rw [← lpMixed_one hn,he,hv,← pow_succ,Nat.sub_add_cancel (by omega)]
  obtain ⟨a,ha,x,hx⟩ := ((mixedVolumeContext hn).minkowski_eq_iff hK hL).mp hpow
  have ha1 : a = 1 := by
    rw [hx,vol_translate,vol_smul_of_nonneg ha.le] at hv
    apply (pow_left_inj₀ ha.le zero_le_one (by omega : n ≠ 0)).mp
    rw [one_pow]
    exact mul_right_cancel₀ hk.ne' (hv.trans (one_mul (vol K)).symm)
  rw [ha1,one_smul] at hx
  rw [hx] at h
  rw [hx,translate_zero_of_ae hn hK h,translate_zero]

theorem equal_volume (hn : 2 ≤ n) (hp : 1 < p)
    (hK : HasOriginInInterior K) (hL : HasOriginInInterior L) (hv : vol L = vol K) :
    vol K ≤ lpMixed p K L ∧ (lpMixed p K L = vol K → L = K) := by
  let μ := ConvexBody.areaMeasure (n-1) K
  let a := fun u ↦ supportOnSphere K u + p * (supportOnSphere L u - supportOnSphere K u)
  let b := fun u ↦ supportOnSphere L u ^ p * supportOnSphere K u ^ (1-p)
  have hc : Continuous a :=
    (continuous_supportOnSphere K).add
      (continuous_const.mul ((continuous_supportOnSphere L).sub (continuous_supportOnSphere K)))
  have hd : Continuous b := (cont_power hL _).mul (cont_power hK _)
  have hik : Integrable (supportOnSphere K) μ :=
    (continuous_supportOnSphere K).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hil : Integrable (supportOnSphere L) μ :=
    (continuous_supportOnSphere L).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hia : Integrable a μ := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hib : Integrable b μ := hd.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht (u) := tangent (supportOnSphere_pos_of_hasOriginInInterior hK u)
    (supportOnSphere_pos_of_hasOriginInInterior hL u) hp
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : (1/(n:ℝ)) * (∫ u, supportOnSphere K u ∂μ) = vol K := by
    exact (V₁_eq_inv_mul_integral_areaMeasure (by omega) K K).symm.trans
      ((lpMixed_one hn K K).symm.trans (lpMixed_self hn hK 1))
  have hm : (1/(n:ℝ)) * (∫ u, supportOnSphere L u ∂μ) = lpMixed 1 K L :=
    (V₁_eq_inv_mul_integral_areaMeasure (by omega) K L).symm.trans (lpMixed_one hn K L).symm
  have he : (1/(n:ℝ)) * (∫ u, a u ∂μ) =
      vol K + p * (lpMixed 1 K L - vol K) := by
    unfold a
    rw [integral_add hik (show Integrable (fun u ↦ p * (supportOnSphere L u - supportOnSphere K u)) μ
      from (hil.sub hik).const_mul p),integral_const_mul,
      integral_sub hil hik,← hm,← hs]
    ring
  have hh : vol K ≤ lpMixed 1 K L := by
    have hh := (minkowski_one hn ⟨0,hK⟩ ⟨0,hL⟩).1
    rwa [hv, ← Real.rpow_add (vol_pos_of_hasOriginInInterior hK),sub_add_cancel,Real.rpow_one] at hh
  have ha : vol K ≤ (1/(n:ℝ)) * (∫ u, a u ∂μ) := by
    rw [he]; nlinarith
  have hb : (1/(n:ℝ)) * (∫ u, a u ∂μ) ≤ lpMixed p K L :=
    mul_le_mul_of_nonneg_left (integral_mono hia hib (fun u ↦ (ht u).1)) (by positivity)
  refine ⟨ha.trans hb,fun heq ↦ ?_⟩
  have h1 := le_antisymm (hb.trans_eq heq) ha
  have h2 : lpMixed 1 K L = vol K := by
    rw [he] at h1
    nlinarith
  have h3 : ∫ u, b u ∂μ = ∫ u, a u ∂μ :=
    mul_left_cancel₀ (show (1/(n:ℝ)) ≠ 0 by positivity) (heq.trans h1.symm)
  have h4 : ∀ᵐ u ∂μ, b u - a u = 0 := by
    have hi : Integrable (fun u ↦ b u - a u) μ := hib.sub hia
    apply (integral_eq_zero_iff_of_nonneg (fun u ↦ sub_nonneg.mpr (ht u).1) hi).mp
    rw [integral_sub hib hia,h3,sub_self]
  apply eq_of_ae hn hK hL hv h2
  filter_upwards [h4] with u hu
  exact (ht u).2 (sub_eq_zero.mp hu).symm

end Mixed

/-- Lutwak's Lp-Minkowski inequality with its equality case. -/
theorem lp_minkowski (hn : 2 ≤ n) (hp : 1 < p)
    (hK : HasOriginInInterior K) (hL : HasOriginInInterior L) :
    let b := vol K ^ (1 - p/(n:ℝ)) * vol L ^ (p/(n:ℝ))
    b ≤ lpMixed p K L ∧ (lpMixed p K L = b ↔
      ∃ a : ℝ, 0 < a ∧ K = a • L) := by
  intro b
  let a := (vol K / vol L) ^ (1/(n:ℝ))
  have hk := vol_pos_of_hasOriginInInterior hK
  have hl := vol_pos_of_hasOriginInInterior hL
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hk hl) _
  have hv : vol (a • L) = vol K := by
    rw [vol_smul_of_nonneg ha.le]
    unfold a
    rw [one_div,Real.rpow_inv_natCast_pow (div_pos hk hl).le (by omega),div_mul_cancel₀ _ hl.ne']
  have hb : a^p * b = vol K := by
    unfold a b
    rw [← Real.rpow_mul (div_pos hk hl).le,show 1/(n:ℝ)*p = p/n by ring,
      Real.div_rpow hk.le hl.le,Real.rpow_sub hk,Real.rpow_one]
    have := Real.rpow_pos_of_pos hk (p/(n:ℝ))
    have := Real.rpow_pos_of_pos hl (p/(n:ℝ))
    field_simp
  have h := Mixed.equal_volume hn hp hK (hasOriginInInterior_smul ha hL) hv
  rw [lpMixed_smul ha hL] at h
  refine ⟨le_of_mul_le_mul_left (hb.trans_le h.1) (Real.rpow_pos_of_pos ha p),
    fun he ↦ ⟨a,ha,(h.2 (by rw [he,hb])).symm⟩,?_⟩
  rintro ⟨r,hr,he⟩
  have hr' : r = a := by
    apply (pow_left_inj₀ hr.le ha.le (by omega : n ≠ 0)).mp
    apply mul_right_cancel₀ hl.ne'
    rw [← vol_smul_of_nonneg hr.le,← vol_smul_of_nonneg ha.le,hv,← he]
  have hs : a • L = K := by rw [← hr',← he]
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos ha p).ne'
  rw [hb,← lpMixed_smul ha hL,hs,lpMixed_self hn hK]

end LpStability
