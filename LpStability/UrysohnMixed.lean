import LpStability.Basic

/-!
# The second mixed volume and Urysohn's inequality

For a body of unit ball volume, the Aleksandrov–Fenchel inequalities
give the same lower bound for all the quermassintegrals. We use the
first two intrinsic volumes in the stability estimate.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter ConvexBody
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Urysohn

variable {n : ℕ} {K L : ConvexBody (E n)}


/-- The mean support function, normalized to be one for the unit ball. -/
def mean (K : ConvexBody (E n)) := avg (supportOnSphere K)

theorem mean_eq (hn : 2 ≤ n) (K : ConvexBody (E n)) :
    quermassintegralMixed (n-1) K = vol (unitBall n) * mean K := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB := vol_unitBall_pos n
  rw [quermassintegralMixed_pred_eq_integral (by omega),mean,avg,sphereMeasure_real_univ (by omega)]
  change (1 / (n:ℝ)) * (∫ x, supportOnSphere K x ∂sphereMeasure n) = _
  field_simp

theorem mean_nonneg (hn : 2 ≤ n) (K : ConvexBody (E n)) : 0 ≤ mean K := by
  have h := quermassintegralMixed_nonneg (n-1) K
  rw [mean_eq hn] at h
  exact nonneg_of_mul_nonneg_right h (vol_unitBall_pos n)

theorem mean_translate (hn : 2 ≤ n) (K : ConvexBody (E n)) (x : E n) :
    mean (translate K x) = mean K := by
  apply mul_left_cancel₀ (vol_unitBall_pos n).ne'
  rw [← mean_eq hn,← mean_eq hn,translate_eq_vadd,quermassintegralMixed_vadd]

theorem volume_le_mean_pow (hn : 2 ≤ n) (K : ConvexBody (E n)) :
    vol K ≤ vol (unitBall n) * mean K ^ n := by
  have h := urysohn_ineq hn K
  rw [mean_eq hn,mul_pow,show vol (unitBall n) ^ n =
      vol (unitBall n) * vol (unitBall n)^(n-1) by
        rw [← pow_succ',Nat.sub_add_cancel (by omega)],mul_right_comm] at h
  exact le_of_mul_le_mul_right h (pow_pos (vol_unitBall_pos n) _)

theorem one_le_mean (hn : 2 ≤ n) (hv : vol K = vol (unitBall n)) : 1 ≤ mean K := by
  have h := volume_le_mean_pow hn K
  rw [hv] at h
  apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (mean_nonneg hn K)
  rw [one_pow]
  apply le_of_mul_le_mul_left _ (vol_unitBall_pos n)
  rwa [mul_one]

private theorem pair_ball (k : ℕ) (K : ConvexBody (E n)) :
    mixedQuermassintegral k K (closedUnitBall (E n)) = quermassintegralMixed (k+1) K := by
  rw [mixedQuermassintegral_def,quermassintegralMixed_def]
  congr 1
  funext i
  split_ifs <;> first | rfl | omega

theorem second_lower (hn : 2 ≤ n) (hv : vol K = vol (unitBall n)) :
    vol (unitBall n) ≤ quermassintegralMixed (n-2) K := by
  suffices hh : ∀ i : ℕ, i ≤ n-2 → vol (unitBall n) ≤ quermassintegralMixed i K from
    hh _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [← vol_eq_quermassintegralMixed_zero (by omega),hv]
  | succ k ih =>
    intro hk
    have h := quermassintegralMixed_genMinkowski (n := n) (i := n-k)
      (by omega) (by omega) K (closedUnitBall (E n))
    rw [Nat.sub_sub_self (by omega),quermassintegralMixed_unitBall,
      ← vol_unitBall_eq_unitBallVol (by omega),pair_ball] at h
    apply le_of_pow_le_pow_left₀ (by omega : n-k ≠ 0) (quermassintegralMixed_nonneg _ _)
    refine le_trans ?_ h
    have he := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (vol_unitBall_pos n).le (ih (by omega)) (n-k-1)) (vol_unitBall_pos n).le
    rwa [← pow_succ,Nat.sub_add_cancel (by omega)] at he

theorem pair_comm (hn : 2 ≤ n) (K L : ConvexBody (E n)) :
    mixedQuermassintegral (n-2) K L = mixedQuermassintegral (n-2) L K := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  rw [mixedQuermassintegral_def,mixedQuermassintegral_def,
    ← mixedVolume_comp_perm _ (Equiv.swap i j)]
  congr 1
  funext k
  rw [Function.comp_apply]
  by_cases hk : k = i
  · rw [hk,Equiv.swap_apply_left]
    dsimp [i,j]
    split_ifs <;> first | rfl | omega
  by_cases hj : k = j
  · rw [hj,Equiv.swap_apply_right]
    dsimp [i,j]
    split_ifs <;> first | rfl | omega
  rw [Equiv.swap_apply_of_ne_of_ne hk hj]
  have hi : k.val ≠ 0 := fun h => hk (Fin.ext h)
  have hj' : k.val ≠ 1 := fun h => hj (Fin.ext h)
  split_ifs <;> first | rfl | omega

theorem second_add (hn : 2 ≤ n) (K L : ConvexBody (E n)) :
    quermassintegralMixed (n-2) (K+L) = quermassintegralMixed (n-2) K +
      2 * mixedQuermassintegral (n-2) K L + quermassintegralMixed (n-2) L := by
  have h : n-2 < n := by omega
  rw [← mixedQuermassintegral_self,mixedQuermassintegral_add_right h,
    pair_comm hn (K+L) K,pair_comm hn (K+L) L,mixedQuermassintegral_add_right h,
    mixedQuermassintegral_add_right h,mixedQuermassintegral_self,mixedQuermassintegral_self,
    pair_comm hn L K]
  ring

def deficit (K : ConvexBody (E n)) :=
  (sphereMeasure n).real univ * mean K ^ 2 - (n:ℝ) * quermassintegralMixed (n-2) K

theorem deficit_nonneg (hn : 2 ≤ n) (K : ConvexBody (E n)) : 0 ≤ deficit K := by
  have h := quermassintegralMixed_genMinkowski (le_refl 2) hn K (closedUnitBall (E n))
  rw [quermassintegralMixed_unitBall,← vol_unitBall_eq_unitBallVol (by omega),pair_ball,
    show n-2+1 = n-1 by omega,mean_eq hn] at h
  norm_num at h
  have he : quermassintegralMixed (n-2) K ≤ vol (unitBall n) * mean K ^ 2 := by
    apply le_of_mul_le_mul_right _ (vol_unitBall_pos n)
    exact h.trans_eq (by ring)
  rw [deficit,sub_nonneg,sphereMeasure_real_univ (by omega),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

private theorem pair_trace (hn : 2 ≤ n) (K : ConvexBody (E n)) (hL : L.IsC2Plus) :
    (n:ℝ) * mixedQuermassintegral (n-2) K L =
      ∫ x : Sphere n, supportOnSphere K x *
        ((1 / ((n:ℝ)-1)) * LinearMap.trace ℝ (ℝ ∙ x.val)ᗮ
          (tangentialHessian L.innerSupportFun x.val)) ∂sphereMeasure n := by
  let T : Fin n → ConvexBody (E n) :=
    fun r => if r.val = 0 then K else if r.val = 1 then L else closedUnitBall _
  have hn' : 1 ≤ n := by omega
  have hp : mixedQuermassintegral (n-2) K L = mixedVolume T := by
    rw [mixedQuermassintegral_def]
    congr 1
    funext r
    dsimp only [T]
    split_ifs <;> first | rfl | omega
  rw [hp,mixedVolume_eq_integral_of_isC2Plus hn' fun r hr => by
    dsimp only [T]
    split_ifs with h
    · exact (hr h).elim
    · exact hL
    · exact isC2Plus_closedUnitBall n]
  rw [← mul_assoc,mul_one_div_cancel (by exact_mod_cast (show n ≠ 0 by omega)),one_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [T]
  simp only [↓reduceIte,supportOnSphere_eq_innerSupportFun]
  have hdim := finrank_orth_span_sphere hn' x
  have hdim' : (Module.finrank ℝ (ℝ ∙ x.val)ᗮ : ℝ) = (n:ℝ)-1 := by
    rw [hdim,Nat.cast_sub hn',Nat.cast_one]
  rw [← hdim',← LinearMap.mixedDiscriminant_if_zero_id (by omega)]
  congr 2
  funext j
  have hj : (tailIdx hn' x j).val ≠ 0 := by rw [val_tailIdx]; omega
  simp only [hj,↓reduceIte]
  by_cases hj0 : j.val = 0 <;> simp [hj0,tangentialHessian_closedUnitBall]

/-- Every spherical harmonic of degree at least two can be removed from
a support function by adding a smooth body. Its mixed pairing has the
opposite sign, with a coefficient of magnitude at least one. -/
theorem harmonic_body_weighted {d : ℕ} {w : ℝ}
    (hw : w ≤ ((d:ℝ) * ((d:ℝ)+(n:ℝ)-2) - ((n:ℝ)-1)) / ((n:ℝ)-1))
    (hn : 2 ≤ n) (_hd : 2 ≤ d) {Y : C(Sphere n,ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d) :
    ∃ (L : ConvexBody (E n)) (a b : ℝ), w ≤ b ∧
      (∀ x, supportOnSphere L x = a - Y x) ∧
      ∀ K : ConvexBody (E n), (n:ℝ) * mixedQuermassintegral (n-2) K L =
        a * (∫ x, supportOnSphere K x ∂sphereMeasure n) +
        b * (∫ x, supportOnSphere K x * Y x ∂sphereMeasure n) := by
  obtain ⟨p,hp,rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  let G := MvPolynomial.homogPolyExt d p
  have hG : ContDiffOn ℝ 2 G {0}ᶜ := MvPolynomial.contDiffOn_homogPolyExt d p
  obtain ⟨δ,hδ,hex⟩ := exists_pos_isC2Plus_norm_add_smul hG
    (fun x _ hx => MvPolynomial.homogPolyExt_smul_of_nonneg
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1 x hx)
  obtain ⟨s,hs,hs'⟩ := exists_between hδ
  obtain ⟨D,hD,hDe⟩ := hex (-s) (by rwa [abs_neg,abs_of_pos hs])
  let L := s⁻¹ • D
  have hL : L.IsC2Plus := hD.smul (inv_pos.mpr hs)
  let B := closedUnitBall (E n)
  have he : L.innerSupportFun = fun x =>
      s⁻¹ * B.innerSupportFun x + (-1:ℝ) * G x := by
    funext x
    unfold L B G
    rw [innerSupportFun_smul (by positivity),hDe,innerSupportFun_closedUnitBall]
    field_simp
    ring
  let b := ((d:ℝ) * ((d:ℝ)+(n:ℝ)-2) - ((n:ℝ)-1)) / ((n:ℝ)-1)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨L,s⁻¹,b,hw,?_,?_⟩
  · intro x
    simp [supportOnSphere_eq_innerSupportFun,he,B,G,norm_eq_of_mem_sphere x,
      sub_eq_add_neg]
  · intro K
    have hB := isC2Plus_closedUnitBall n
    have ht (x : Sphere n) :
        (1 / ((n:ℝ)-1)) * LinearMap.trace ℝ (ℝ ∙ x.val)ᗮ
          (tangentialHessian L.innerSupportFun x.val) =
          s⁻¹ + b * MvPolynomial.sphereEval p x := by
      have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere x]; norm_num)
      rw [he,tangentialHessian_add_of_contDiffOn (contDiffOn_const.mul hB.1)
          (contDiffOn_const.mul hG) hx,
        tangentialHessian_const_mul_of_contDiffOn hB.1 _ hx,
        tangentialHessian_const_mul_of_contDiffOn hG _ hx,tangentialHessian_closedUnitBall,
        map_add,map_smul,map_smul,LinearMap.trace_id,
        MvPolynomial.trace_tangentialHessian_homogPolyExt hp,
        finrank_orth_span_sphere (show 1 ≤ n by omega),Nat.cast_sub (by omega),Nat.cast_one,
        smul_eq_mul,smul_eq_mul]
      unfold b
      field_simp [show (n:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [pair_trace hn K hL,← integral_const_mul,← integral_const_mul,← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ht]
      ring
    · exact (continuous_const.mul (continuous_supportOnSphere K)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul ((continuous_supportOnSphere K).mul
        (MvPolynomial.sphereEval p).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

theorem harmonic_body (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d) {Y : C(Sphere n,ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d) :
    ∃ (L : ConvexBody (E n)) (a b : ℝ), 1 ≤ b ∧
      (∀ x, supportOnSphere L x = a - Y x) ∧
      ∀ K : ConvexBody (E n), (n:ℝ) * mixedQuermassintegral (n-2) K L =
        a * (∫ x, supportOnSphere K x ∂sphereMeasure n) +
        b * (∫ x, supportOnSphere K x * Y x ∂sphereMeasure n) := by
  apply harmonic_body_weighted (d := d) _ hn hd hY
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem mean_mul_measure (hn : 2 ≤ n) (K : ConvexBody (E n)) :
    mean K * (sphereMeasure n).real univ = ∫ x, supportOnSphere K x ∂sphereMeasure n :=
  div_mul_cancel₀ _ (sphereMeasure_real_univ_pos (by omega)).ne'

theorem integral_add_harmonic (hn : 2 ≤ n)
    {Y : C(Sphere n,ℝ)} {a : ℝ} (hL : ∀ x, supportOnSphere L x = a - Y x)
    (hY : (∫ x, Y x ∂sphereMeasure n) = 0) :
    mean (K + L) = mean K + a := by
  have he (x : Sphere n) : supportOnSphere (K + L) x = supportOnSphere K x + (a - Y x) := by
    rw [← hL]
    exact innerSupportFun_add K L x.val
  have hi {g : Sphere n → ℝ} (hg : Continuous g) : Integrable g (sphereMeasure n) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := continuous_supportOnSphere K
  apply mul_right_cancel₀ (sphereMeasure_real_univ_pos (n := n) (by omega)).ne'
  rw [mean_mul_measure hn,add_mul,mean_mul_measure hn]
  simp only [he]
  rw [integral_add,integral_sub,hY,integral_const,smul_eq_mul,sub_zero,mul_comm a]
  all_goals exact hi (by fun_prop)

theorem deficit_harmonic_weighted {d : ℕ} {w : ℝ}
    (hw : w ≤ ((d:ℝ) * ((d:ℝ)+(n:ℝ)-2) - ((n:ℝ)-1)) / ((n:ℝ)-1))
    (hn : 2 ≤ n) (hd : 2 ≤ d) {Y : C(Sphere n,ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d)
    (hm : (∫ x, Y x ∂sphereMeasure n) = 0)
    (hp : (∫ x, supportOnSphere K x * Y x ∂sphereMeasure n) =
      ∫ x, Y x ^ 2 ∂sphereMeasure n) :
    ∃ (L : ConvexBody (E n)) (a : ℝ), (∀ x, supportOnSphere L x = a - Y x) ∧
      deficit (K+L) + w * (∫ x, Y x ^ 2 ∂sphereMeasure n) ≤ deficit K := by
  obtain ⟨L,a,b,hb,hL,hpair⟩ := harmonic_body_weighted hw hn hd hY
  refine ⟨L,a,hL,?_⟩
  have hi {g : Sphere n → ℝ} (hg : Continuous g) : Integrable g (sphereMeasure n) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, supportOnSphere L x ∂sphereMeasure n) =
      (sphereMeasure n).real univ * a := by
    simp only [hL]
    rw [integral_sub,hm,sub_zero,integral_const,smul_eq_mul]
    all_goals exact hi (by fun_prop)
  have he' : (∫ x, supportOnSphere L x * Y x ∂sphereMeasure n) =
      -(∫ x, Y x ^ 2 ∂sphereMeasure n) := by
    simp only [hL,sub_mul,← sq]
    rw [integral_sub,integral_const_mul,hm,mul_zero,zero_sub]
    all_goals exact hi (by fun_prop)
  have hk := hpair K
  have hl := hpair L
  rw [← mean_mul_measure hn K,hp] at hk
  rw [mixedQuermassintegral_self,he,he'] at hl
  have hnn : 0 ≤ (∫ x, Y x ^ 2 ∂sphereMeasure n) := integral_nonneg fun x => sq_nonneg _
  rw [deficit,deficit,integral_add_harmonic hn hL hm,second_add hn]
  linarith only [hk,hl,mul_le_mul_of_nonneg_right hb hnn]


theorem deficit_harmonic (hn : 2 ≤ n) {d : ℕ} (hd : 2 ≤ d) {Y : C(Sphere n,ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d)
    (hm : (∫ x, Y x ∂sphereMeasure n) = 0)
    (hp : (∫ x, supportOnSphere K x * Y x ∂sphereMeasure n) =
      ∫ x, Y x ^ 2 ∂sphereMeasure n) :
    ∃ (L : ConvexBody (E n)) (a : ℝ), (∀ x, supportOnSphere L x = a - Y x) ∧
      deficit (K+L) + (∫ x, Y x ^ 2 ∂sphereMeasure n) ≤ deficit K := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨L,a,he,hh⟩ := deficit_harmonic_weighted (w := 1) (by
    rw [le_div_iff₀ (by linarith)]
    nlinarith) hn hd hY hm hp
  exact ⟨L,a,he,by simpa using hh⟩

end LpStability.Urysohn



