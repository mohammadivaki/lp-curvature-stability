import LpStability.Negative
import LpStability.Bounds

/-!
# Widths of normalized convex bodies

Definition 2.1 and (2.2)–(2.4). The center is characterized by the
centroid equation. For negative powers we also use the equality case
of Theorem 3.2(2).
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ} {e s : E n}

theorem IsCenter.unique (he : IsCenter p K e) (hs : IsCenter p K s) (hp : p ≠ 1) :
    e = s := by
  have heq : translate (translate K (-e)) (e-s) = translate K (-s) := by
    rw [translate_translate,show -e + (e-s) = -s by abel]
  have hK := hasOriginInInterior_translate_neg he.1
  have hL : HasOriginInInterior (translate (translate K (-e)) (e-s)) := by
    rw [heq]
    exact hasOriginInInterior_translate_neg hs.1
  refine sub_eq_zero.mp (unique_translation_integral_zero hp
    (PosContSphere.one n).continuous (PosContSphere.one n).pos hK hL he.2 ?_)
  rw [heq]
  exact hs.2

theorem exists_unique_center (hn : 2 ≤ n) (hp : p < 1)
    (hi : (interior (K : Set (E n))).Nonempty) : ∃! e, IsCenter p K e := by
  obtain ⟨e,he,hc⟩ := exists_entropyPoint_isotropic hn hp hi
  exact ⟨e,⟨he,hc⟩,fun _ h ↦ h.unique ⟨he,hc⟩ hp.ne⟩

theorem width_neg_eq (hn : 2 ≤ n) (hp : p < 0) (he : IsCenter p K e) :
    width p K = powerMean p (translate K (-e)) := by
  let : Nonempty (interior (K : Set (E n))) := ⟨⟨e,he.1⟩⟩
  rw [width,ite_eq_left (Or.inr hp)]
  have hmin : ∀ x : interior (K : Set (E n)),
      powerMean p (translate K (-e)) ≤ powerMean p (translate K (-x.val)) :=
    fun x ↦ Negative.center_min hn hp he x.property
  exact le_antisymm (ciInf_le ⟨_,forall_mem_range.mpr hmin⟩ ⟨e,he.1⟩) (le_ciInf hmin)

private theorem maximizes_width (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (he : IsCenter p K e) (hs : s ∈ interior (K : Set (E n))) :
    powerMean p (translate K (-s)) ≤ powerMean p (translate K (-e)) := by
  obtain ⟨x,hx,hM,hc⟩ := exists_entropyPoint_isotropic_pos hn hp hp' ⟨e,he.1⟩
  obtain rfl : e = x := he.unique ⟨hx,hc⟩ hp'.ne
  have h := hM s (interior_subset hs)
  simp only [posEnergy,supportOnSphere_sub_inner_eq_translate] at h
  exact div_le_div_of_nonneg_right h measureReal_nonneg

theorem width_pos_eq (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (he : IsCenter p K e) :
    width p K = powerMean p (translate K (-e)) := by
  let : Nonempty (interior (K : Set (E n))) := ⟨⟨e,he.1⟩⟩
  simp only [width,not_le.mpr hp',not_lt.mpr hp.le,or_self,ite_false,hp.ne']
  have hmax : ∀ x : interior (K : Set (E n)),
      powerMean p (translate K (-x.val)) ≤ powerMean p (translate K (-e)) :=
    fun x ↦ maximizes_width hn hp hp' he x.property
  exact le_antisymm (ciSup_le hmax) (le_ciSup ⟨_,forall_mem_range.mpr hmax⟩ ⟨e,he.1⟩)

private theorem log_cont (hK : HasOriginInInterior K) :
    Continuous (fun u ↦ Real.log (supportOnSphere K u)) :=
  (continuous_supportOnSphere K).log
    (fun u ↦ (supportOnSphere_pos_of_hasOriginInInterior hK u).ne')

private theorem log_identity (hn : 2 ≤ n) (he : e ∈ interior (K : Set (E n))) :
    logEnergy (diam (K : Set (E n))) K e =
      ENNReal.ofReal ((sphereMeasure n).real univ * Real.log (diam (K : Set (E n))) -
        ∫ u, Real.log (supportOnSphere (translate K (-e)) u) ∂sphereMeasure n) := by
  have hd := Negative.diam_pos hn he
  have hK := hasOriginInInterior_translate_neg he
  rw [logEnergy_eq_ofReal_integral he (fun u ↦ by
    rw [supportOnSphere_sub_inner_eq_translate]
    exact Negative.support_le_diam (interior_subset he) u)]
  simp_rw [supportOnSphere_sub_inner_eq_translate]
  rw [← smul_eq_mul,← integral_const,← integral_sub (integrable_const _) (sphere_int (log_cont hK))]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun u ↦
    Real.log_div hd.ne' (supportOnSphere_pos_of_hasOriginInInterior hK u).ne')

private theorem log_max (hn : 2 ≤ n) (he : IsCenter 0 K e) (hs : s ∈ interior (K : Set (E n))) :
    avg (fun u ↦ Real.log (supportOnSphere (translate K (-s)) u)) ≤
      avg (fun u ↦ Real.log (supportOnSphere (translate K (-e)) u)) := by
  let D := diam (K : Set (E n))
  have hd : 0 < D := Negative.diam_pos hn he.1
  obtain ⟨x,hx,hM,hc⟩ := exists_entropyPoint_isotropic_zero hn ⟨e,he.1⟩ hd
    (fun y hy u ↦ by rw [supportOnSphere_sub_inner_eq_translate]; exact Negative.support_le_diam hy u)
  obtain rfl : e = x := he.unique ⟨hx,hc⟩ zero_ne_one
  have hh := hM s (interior_subset hs)
  unfold D at hh
  rw [log_identity hn he.1,log_identity hn hs] at hh
  have hK := hasOriginInInterior_translate_neg hs
  have hm := integral_mono (sphere_int (log_cont hK))
    (integrable_const (Real.log D)) (fun u ↦ Real.log_le_log
      (supportOnSphere_pos_of_hasOriginInInterior hK u)
      (Negative.support_le_diam (interior_subset hs) u))
  rw [integral_const,smul_eq_mul] at hm
  have h := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hm)).mp hh
  exact div_le_div_of_nonneg_right (by linarith) measureReal_nonneg

theorem width_zero_eq (hn : 2 ≤ n) (he : IsCenter 0 K e) :
    width 0 K = avg (fun u ↦ Real.log (supportOnSphere (translate K (-e)) u)) := by
  let : Nonempty (interior (K : Set (E n))) := ⟨⟨e,he.1⟩⟩
  norm_num [width]
  have hmax : ∀ x : interior (K : Set (E n)),
      avg (fun u ↦ Real.log (supportOnSphere (translate K (-x.val)) u)) ≤
        avg (fun u ↦ Real.log (supportOnSphere (translate K (-e)) u)) :=
    fun x ↦ log_max hn he x.property
  exact le_antisymm (ciSup_le hmax) (le_ciSup ⟨_,forall_mem_range.mpr hmax⟩ ⟨e,he.1⟩)


private theorem integral_comparison_eq (hn : 2 ≤ n) {f g : Sphere n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ u, f u ≤ g u) (h : avg g ≤ avg f) :
    f = g := by
  have he := (avg_mono hf hg hfg).antisymm h
  have hi := div_left_inj₀ (sphereMeasure_real_univ_pos (n:=n) (by omega)).ne' |>.mp he
  exact (hf.ae_eq_iff_eq (sphereMeasure n) hg).mp
    ((integral_eq_iff_of_ae_le (sphere_int hf) (sphere_int hg) (Eventually.of_forall hfg)).mp hi)

private theorem logarithmic_santalo (hn : 2 ≤ n) (hv : vol K = vol (unitBall n))
    (hs : IsCenter (-(n:ℝ)) K s) :
    0 ≤ avg (fun u ↦ Real.log (supportOnSphere (translate K (-s)) u)) ∧
      (avg (fun u ↦ Real.log (supportOnSphere (translate K (-s)) u)) ≤ 0 →
        translate K (-s) = unitBall n) := by
  let L := translate K (-s)
  have hL : HasOriginInInterior L := hasOriginInInterior_translate_neg hs.1
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let f (u : Sphere n) := -(n:ℝ) * Real.log (supportOnSphere L u)
  let g (u : Sphere n) := supportOnSphere L u ^ (-(n:ℝ)) - 1
  have hf : Continuous f := continuous_const.mul (log_cont hL)
  have hg : Continuous g := (cont_power hL _).sub continuous_const
  have hfg (u : Sphere n) : f u ≤ g u := by
    have hu := supportOnSphere_pos_of_hasOriginInInterior hL u
    simpa only [Real.log_rpow hu] using Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos hu (-(n:ℝ)))
  have h0 : avg g ≤ 0 := by
    unfold g
    rw [avg_sub (cont_power hL _) (g := fun _ ↦ 1) continuous_const,avg_const hn]
    exact sub_nonpos.mpr (Negative.santalo hn hv hs)
  have he : avg f = -(n:ℝ) * avg (fun u ↦ Real.log (supportOnSphere L u)) := avg_mul _ _
  constructor
  · have hh := (avg_mono hf hg hfg).trans h0
    rw [he,neg_mul] at hh
    exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hh) hnR
  · intro hm
    have heq : f = g := integral_comparison_eq hn hf hg hfg (h0.trans
      (he.symm ▸ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hnR.le) hm))
    apply ext_of_supportOnSphere_eq
    intro u
    rw [supportOnSphere_unitBall]
    have hu := supportOnSphere_pos_of_hasOriginInInterior hL u
    apply (Real.rpow_left_inj hu.le zero_le_one (neg_ne_zero.mpr hnR.ne')).mp
    rw [Real.one_rpow]
    by_contra hne
    have hh := Real.log_lt_sub_one_of_pos (Real.rpow_pos_of_pos hu (-(n:ℝ))) hne
    rw [Real.log_rpow hu] at hh
    exact (congrFun heq u).not_lt hh

theorem eq_2_2_zero (hn : 2 ≤ n) (hv : vol K = vol (unitBall n)) : 0 ≤ width 0 K := by
  have hi := Negative.interior_nonempty hv
  obtain ⟨e,he,_⟩ := exists_unique_center hn (p := 0) zero_lt_one hi
  obtain ⟨s,hs,_⟩ := exists_unique_center hn (p := -(n:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hi
  rw [width_zero_eq hn he]
  exact (logarithmic_santalo hn hv hs).1.trans (log_max hn he hs.1)

theorem eq_2_2 (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0)
    (hv : vol K = vol (unitBall n)) : width p K ≤ 1 := by
  obtain ⟨e,he,_⟩ := exists_unique_center hn (hp'.trans zero_lt_one) (Negative.interior_nonempty hv)
  rw [width_neg_eq hn hp' he]
  exact center_bound hn hp hp' hv he

theorem eq_2_3 (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hi : (interior (K : Set (E n))).Nonempty) : 1 ≤ width p K * width (-p) K := by
  obtain ⟨s,hs,_⟩ := exists_unique_center hn ((neg_neg_of_pos hp).trans zero_lt_one) hi
  obtain ⟨e,he,_⟩ := exists_unique_center hn hp' hi
  rw [width_neg_eq hn (neg_neg_of_pos hp) hs,width_pos_eq hn hp hp' he]
  have hK := hasOriginInInterior_translate_neg hs.1
  exact (mean_product hn hK p).trans
    (mul_le_mul_of_nonneg_right (maximizes_width hn hp hp' he hs.1) (powerMean_nn hK _))

theorem eq_2_4 (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hv : vol K = vol (unitBall n)) : 1 ≤ width p K := by
  have hi := Negative.interior_nonempty hv
  obtain ⟨e,he,_⟩ := exists_unique_center hn hp' hi
  have hnn : 0 ≤ width p K := by
    rw [width_pos_eq hn hp hp' he]
    exact powerMean_nn (hasOriginInInterior_translate_neg he.1) _
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (eq_2_3 hn hp hp' hi).trans (mul_le_of_le_one_right hnn
    (eq_2_2 hn (by linarith) (neg_neg_of_pos hp) hv))

private theorem ball_of_delta_zero (hn : 2 ≤ n) (h : delta K 1 ≤ 0) : K = unitBall n := by
  let f (u : Sphere n) := (supportOnSphere K u - 1)^2
  have hf : Continuous f := ((continuous_supportOnSphere K).sub continuous_const).pow 2
  have hI : avg f ≤ 0 := Real.sqrt_eq_zero'.mp
    (h.antisymm (Real.sqrt_nonneg _))
  have heq : (fun _ : Sphere n ↦ (0:ℝ)) = f :=
    integral_comparison_eq hn continuous_const hf (fun u ↦ sq_nonneg _) (by rwa [avg_const hn])
  refine ext_of_supportOnSphere_eq (fun u ↦ ?_)
  rw [supportOnSphere_unitBall]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun heq.symm u))

theorem eq_2_2_equality (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hv : vol K = vol (unitBall n)) (hw : width p K = 1) :
    ∃ e, translate K (-e) = unitBall n := by
  obtain ⟨e,he,_⟩ := exists_unique_center hn (hp'.trans zero_lt_one) (Negative.interior_nonempty hv)
  rw [width_neg_eq hn hp' he] at hw
  obtain ⟨r,hr,hr',hd⟩ := theorem_3_2_two hn hp hp' hv he (ε := 0)
    (by rw [hw,sub_zero]) zero_lt_one
  simp at hr'
  obtain rfl : r = 1 := hr'.antisymm hr
  exact ⟨e,ball_of_delta_zero hn (by simpa using hd)⟩

theorem eq_2_2_zero_equality (hn : 2 ≤ n) (hv : vol K = vol (unitBall n)) (hw : width 0 K = 0) :
    ∃ e, translate K (-e) = unitBall n := by
  have hi := Negative.interior_nonempty hv
  obtain ⟨e,he,_⟩ := exists_unique_center hn (p := 0) zero_lt_one hi
  obtain ⟨s,hs,_⟩ := exists_unique_center hn (p := -(n:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hi
  rw [width_zero_eq hn he] at hw
  exact ⟨s,(logarithmic_santalo hn hv hs).2 ((log_max hn he hs.1).trans hw.le)⟩

theorem eq_2_4_equality (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hv : vol K = vol (unitBall n)) (hw : width p K = 1) :
    ∃ e, translate K (-e) = unitBall n := by
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := eq_2_3 hn hp hp' (Negative.interior_nonempty hv)
  rw [hw,one_mul] at h
  exact eq_2_2_equality hn (by linarith) (neg_neg_of_pos hp) hv
    ((eq_2_2 hn (by linarith) (neg_neg_of_pos hp) hv).antisymm h)


/-- The equalities in (2.2) and (2.4) for a translate of the unit ball. -/
theorem width_ball (hn : 2 ≤ n) (hp : p < 1) (hb : translate K (-e) = unitBall n) :
    width p K = if p = 0 then 0 else 1 := by
  have he : IsCenter p K e := by
    refine ⟨mem_interior_of_hasOriginInInterior_translate_neg ?_,?_⟩
    · rw [hb]
      exact hasOriginInInterior_unitBall n
    · rw [hb]
      exact satisfiesCentroidCond_of_even_symmetric p (fun _ ↦ rfl) (isOriginSymmetric_unitBall n)
  rcases lt_trichotomy p 0 with h|rfl|h
  · rw [width_neg_eq hn h he,hb,ite_eq_right h.ne]
    simpa [powerMean] using avg_const hn 1
  · rw [width_zero_eq hn he,hb,ite_eq_left rfl]
    simp [avg]
  · rw [width_pos_eq hn h hp he,hb,ite_eq_right h.ne']
    simpa [powerMean] using avg_const hn 1

/-- Lemma 3.1 with the infimum in Definition 2.1. -/
theorem lemma_3_1_width (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0)
    (hv : vol K = vol (unitBall n)) (he : IsCenter p K e) (hs : IsCenter (-(n:ℝ)) K s) :
    ‖e - s‖ ^ 2 ≤ c₀ n p * (1 - width p K) * diam (K : Set (E n)) ^ (2 - p) := by
  rw [width_neg_eq hn hp' he]
  exact lemma_3_1 hn hp hp' hv he hs

/-- The normalized body in Theorem 3.2(2) need not contain the origin
before translation. -/
theorem normalized_vol_of_pos (hn : 2 ≤ n) (hv : 0 < vol K) :
    vol (normalized K) = vol (unitBall n) := by
  have ht : 0 < scale K := Real.rpow_pos_of_pos (div_pos (vol_unitBall_pos n) hv) _
  rw [normalized_eq,vol_smul_of_nonneg ht.le,scale,one_div,
    Real.rpow_inv_natCast_pow (div_pos (vol_unitBall_pos n) hv).le (by omega),
    div_mul_cancel₀ _ hv.ne']

theorem theorem_3_2_two_normalized (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 0)
    (hv : 0 < vol K) {ε : ℝ} (hw : 1 - ε ≤ width p (normalized K)) (hε : ε < 1) :
    ∃ e, IsCenter p (normalized K) e ∧ ∃ r : ℝ, 1 ≤ r ∧ r ≤ (1 - ε) ^ (1 / p) ∧
      delta (translate (normalized K) (-e)) r ≤
        Real.sqrt (2 * c₁ n p * (diam (normalized K : Set (E n)) + r) ^ (n + 1) * ε) +
        Real.sqrt (c₀ n p * diam (normalized K : Set (E n)) ^ (2 - p) * ε) := by
  have h := normalized_vol_of_pos hn hv
  obtain ⟨e,he,_⟩ := exists_unique_center hn (hp'.trans zero_lt_one) (Negative.interior_nonempty h)
  rw [width_neg_eq hn hp' he] at hw
  exact ⟨e,he,theorem_3_2_two hn hp hp' h he hw hε⟩

theorem theorem_3_2_two_normalized_symmetric (hn : 2 ≤ n)
    (hp : -(n:ℝ) < p) (hp' : p < 0) (hv : 0 < vol K)
    (h : IsOriginSymmetric (normalized K)) {ε : ℝ}
    (hw : 1 - ε ≤ width p (normalized K)) (hε : ε < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ (1 - ε) ^ (1 / p) ∧
      delta (normalized K) r ≤
        Real.sqrt (2 * c₁ n p * (diam (normalized K : Set (E n)) / 2 + r) ^ (n + 1) * ε) := by
  have hV := normalized_vol_of_pos hn hv
  have hK := hasOriginInInterior_of_symmetric h (Negative.interior_nonempty hV)
  rw [width_neg_eq hn hp' (symmetric_center hK h p),neg_zero,translate_zero] at hw
  exact theorem_3_2_two_symmetric hn hp hp' hV h hw hε

end LpStability
