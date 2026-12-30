import LpStability.LowModesFourier

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter MvPolynomial TauCeti TauCeti.Manifold
open CurvatureImageIterations
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology Manifold

namespace LpStability.LowModes

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} {K L : ConvexBody (E n)} {p r : ℝ}

private theorem first_evaluation {P : MvPolynomial (Fin n) ℝ} (h : P.IsHomogeneous 1) :
    ∃ a : E n, ∀ u : Sphere n, sphereEval P u = ⟪a,u.val⟫ := by
  let c (i : Fin n) := (pderiv i P).coeff 0
  have he (i : Fin n) : pderiv i P = MvPolynomial.C (c i) :=
    (homogeneousComponent_eq_self (show (pderiv i P).IsHomogeneous 0 from
      h.pderiv)).symm.trans (homogeneousComponent_zero _)
  let a : E n := WithLp.toLp 2 c
  refine ⟨a,fun u ↦ ?_⟩
  have hu := congrArg (eval u.val) h.sum_X_mul_pderiv
  simp [he] at hu
  rw [sphereEval_apply,EuclideanSpace.inner_eq_star_dotProduct]
  simpa [star_trivial,dotProduct,a,mul_comm] using hu.symm

private theorem first_center (he : IsCenter p K 0) :
    FirstFree (fun u ↦ supportOnSphere K u ^ (p-1)) := by
  intro P hP
  obtain ⟨v,hv⟩ := first_evaluation (mem_harmonicSubmodule_iff.mp hP).1
  let g (u : Sphere n) := supportOnSphere K u ^ (p-1) • u.val
  have h0 : HasOriginInInterior K := he.1
  have hc : Continuous g := (cont_power h0 _).smul continuous_subtypeVal
  have hg : ∫ u, g u ∂sphereMeasure n = 0 := by
    have hh := he.2
    rw [neg_zero,translate_zero] at hh
    unfold SatisfiesCentroidCond at hh
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)) hh
    dsimp [g]
    rw [one_mul, ← Real.rpow_neg
      (supportOnSphere_pos_of_hasOriginInInterior h0 u).le,neg_sub]
  have hi := hc.integrable_of_hasCompactSupport (μ := sphereMeasure n) (HasCompactSupport.of_compactSpace _)
  have hI : ∫ u, ⟪v,g u⟫ ∂sphereMeasure n = 0 := by
    rw [integral_inner (𝕜 := ℝ) hi,hg,inner_zero_right]
  have heq : (fun u ↦ sphereEval P u * supportOnSphere K u ^ (p-1)) = fun u ↦ ⟪v,g u⟫ := by
    funext u; rw [hv]; exact (mul_comm _ _).trans (real_inner_smul_right _ _ _).symm
  rw [heq,avg,hI,zero_div]

private theorem weighted_first (hk : IsCenter p K 0) (hl : IsCenter p L 0) :
    FirstFree (fun u ↦ (p-1)⁻¹ * (supportOnSphere K u ^ (p-1) - supportOnSphere L u ^ (p-1))) := by
  intro P hP
  simp only [mul_left_comm (sphereEval P _ : ℝ) ((p-1)⁻¹),avg_mul]
  simp only [mul_sub]
  have hc (A : ConvexBody (E n)) (h : HasOriginInInterior A) :
      Continuous (fun u ↦ sphereEval P u * supportOnSphere A u ^ (p-1)) :=
    (sphereEval P).continuous.mul (cont_power h _)
  rw [avg_sub (hc K hk.1) (hc L hl.1),first_center hk P hP,first_center hl P hP,sub_self,mul_zero]

private theorem point_first {a b : ℝ} (hr : r ≠ 0) {δ : ℝ} (hd : δ ≤ 1/10)
    (hh : ∀ t : ℝ, |t-1| ≤ δ → |t^(r-1)-1| ≤ 1/10)
    (ha : |a-1| ≤ δ) (hb : |b-1| ≤ δ) :
    ((a-b) - r⁻¹ * (a^r - b^r))^2 ≤ (1/100:ℝ) * (a-b)^2 := by
  suffices hh' : ∀ x y : ℝ, x < y → |x-1| ≤ δ → |y-1| ≤ δ →
      ((y-x) - r⁻¹ * (y^r-x^r))^2 ≤ (1/100:ℝ) * (y-x)^2 by
    rcases lt_trichotomy a b with h | h | h
    · convert hh' a b h ha hb using 1 <;> ring
    · simp [h]
    · exact hh' b a h hb ha
  intro x y h hx hy
  have hx' : 0 < x := by linarith [(abs_le.mp hx).1]
  have hc : ContinuousOn (fun a : ℝ ↦ a^r) (Icc x y) :=
    continuousOn_id.rpow_const (fun t ht ↦ Or.inl (hx'.trans_le ht.1).ne')
  have hf : ∀ a ∈ Ioo x y, HasDerivAt (fun t : ℝ ↦ t^r) (r * a^(r-1)) a :=
    fun t ht ↦ by
      simpa using! (hasDerivAt_id' t).rpow_const (p := r) (Or.inl (hx'.trans ht.1).ne')
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t^r)
    (fun t ↦ r * t^(r-1)) h hc hf
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  have hsz := hh z (by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hy).2,hz.1,hz.2])
  have hs : (1-z^(r-1))^2 ≤ (1/100:ℝ) := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hsz 2
    rw [sq_abs] at hu
    linarith
  rw [← he,mul_assoc r,inv_mul_cancel_left₀ hr]
  convert mul_le_mul_of_nonneg_right hs (sq_nonneg (y-x)) using 1
  ring

private theorem point_even {a b : ℝ} (ha : |a-1| ≤ 1/10) (hb : |b-1| ≤ 1/10) :
    ((a-b) - (a^2-b^2)/2)^2 ≤ (1/100:ℝ)*(a-b)^2 := by
  have hn : |1 - (a+b)/2| ≤ 1/10 := by
    obtain ⟨_,_⟩ := abs_le.mp ha
    obtain ⟨_,_⟩ := abs_le.mp hb
    rw [abs_le]; constructor <;> linarith
  have hh : (1 - (a+b)/2)^2 ≤ 1/100 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs] at h; linarith
  rw [show (a-b) - (a^2-b^2)/2 = (1-(a+b)/2)*(a-b) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

set_option maxHeartbeats 1300000 in
theorem angular_gap (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {K L : ConvexBody (E (d+1))}, K.IsSmoothStrictlyConvex → L.IsSmoothStrictlyConvex →
      Near K δ → Near L δ → IsCenter (-((d+1:ℕ):ℝ)) K 0 → IsCenter (-((d+1:ℕ):ℝ)) L 0 →
      aligned (-((d+1:ℕ):ℝ)) K L →
      let w := fun u ↦ supportOnSphere K u-supportOnSphere L u
      ((d:ℝ) + (7/4:ℝ) * ((d:ℝ)+2)) * ms K L ≤
        avg (fun u ↦ w u * (-laplaceBeltrami (𝓡 d) w u)) := by
  let p := -((d+1:ℕ):ℝ)
  let r := p - 1
  have hr : r ≠ 0 := by unfold r p; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨δ,hδ,hd,hh⟩ := Linearization.radius (by norm_num : (0:ℝ) < 1/10) (2-r)
  have he (t : ℝ) (ht : |t-1| ≤ δ) : |t^(r-1)-1| ≤ 1/10 := by
    simpa only [show 1-(2-r) = r-1 by ring] using (hh t ht).1
  refine ⟨δ,hδ,?_⟩
  intro K L hK hL hk hl hk' hl' ha w
  let z := fun u ↦ (supportOnSphere K u ^ 2 - supportOnSphere L u ^ 2)/2
  let y := fun u ↦ r⁻¹ * (supportOnSphere K u ^ r - supportOnSphere L u ^ r)
  have hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w := (smooth_support hK).sub (smooth_support hL)
  have hz : Continuous z := (((continuous_supportOnSphere K).pow 2).sub
    ((continuous_supportOnSphere L).pow 2)).div_const _
  have hy : Continuous y := continuous_const.mul
    ((cont_power (K:=K) hk'.1 _).sub (cont_power (K:=L) hl'.1 _))
  have hs := fourier hw hz hy ha (weighted_first hk' hl')
  have hz' : avg (fun u ↦ (w u-z u)^2) ≤ (1/100:ℝ) * ms K L := by
    rw [ms,← avg_mul]
    exact avg_mono ((hw.continuous.sub hz).pow 2) (continuous_const.mul (hw.continuous.pow 2))
      (fun u ↦ point_even ((hk u).1.trans hd) ((hl u).1.trans hd))
  have hy' : avg (fun u ↦ (w u-y u)^2) ≤ (1/100:ℝ) * ms K L := by
    rw [ms,← avg_mul]
    exact avg_mono ((hw.continuous.sub hy).pow 2) (continuous_const.mul (hw.continuous.pow 2))
      (fun u ↦ point_first hr hd he (hk u).1 (hl u).1)
  have hnon := ms_nonneg K L
  have hs' := mul_le_mul_of_nonneg_left (add_le_add hz' hy')
    (by positivity : 0 ≤ 3*((d:ℝ)+2))
  change 3*((d:ℝ)+2) * ms K L ≤ _ at hs
  linarith only [hs,hs',hnon,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hnon]

end LpStability.LowModes


