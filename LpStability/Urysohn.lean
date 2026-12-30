import LpStability.UrysohnHarmonics
import LpStability.Average

/-!
# Theorem 3.2(1)

We prove the refinement of Urysohn's inequality cited in [23] by using
the second mixed volume to estimate the support function up to translation.
We apply Urysohn's inequality to the convex hull of the translated body
and the ball, whose support function is the maximum of the two.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter ConvexBody
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p ε : ℝ}

/-- Relative asymmetry with respect to the unit ball for a body normalized
to have the same volume. -/
def asymmetry (K : ConvexBody (E n)) : ℝ :=
  ⨅ z : E n, volume.real ((K : Set (E n)) ∆ (translate (unitBall n) z : Set (E n))) / vol K

theorem asymmetry_nonneg (K : ConvexBody (E n)) : 0 ≤ asymmetry K :=
  le_ciInf fun _ => div_nonneg measureReal_nonneg (vol_nonneg K)

namespace Urysohn

private theorem asymmetry_le (K : ConvexBody (E n)) (z : E n) :
    asymmetry K ≤
      volume.real ((K : Set (E n)) ∆ (translate (unitBall n) z : Set (E n))) / vol K :=
  ciInf_le ⟨0,forall_mem_range.mpr fun _ => div_nonneg measureReal_nonneg (vol_nonneg K)⟩ z

theorem asymmetry_le_two (hv : vol K = vol (unitBall n)) : asymmetry K ≤ 2 := by
  refine (asymmetry_le K 0).trans ?_
  rw [translate_zero,div_le_iff₀ (hv.symm ▸ vol_unitBall_pos n : 0 < vol K)]
  let B := unitBall n
  have hs : ((K : Set (E n)) ∆ (B : Set (E n))) ⊆ (K : Set (E n)) ∪ (B : Set (E n)) :=
    Set.symmDiff_subset_union
  refine (measureReal_mono hs (K.isCompact.union B.isCompact).measure_lt_top.ne).trans
    ((measureReal_union_le _ _).trans ?_)
  change vol K + vol (unitBall n) ≤ 2 * vol K
  rw [hv,two_mul]

private theorem join_ball (K : ConvexBody (E n)) :
    ∃ C : ConvexBody (E n), K ≤ C ∧ unitBall n ≤ C ∧
      ∀ x : Sphere n, supportOnSphere C x = max (supportOnSphere K x) 1 := by
  let B := unitBall n
  let h (x : E n) := max (K.innerSupportFun x) (B.innerSupportFun x)
  have he (x : E n) (c : ℝ) (hc : 0 ≤ c) : h (c • x) = c * h x := by
    unfold h
    rw [K.innerSupportFun_smul_of_nonneg x hc,B.innerSupportFun_smul_of_nonneg x hc,
      mul_max_of_nonneg _ _ hc]
  have hs (x y : E n) : h (x+y) ≤ h x + h y :=
    max_le ((K.innerSupportFun_add_le x y).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((B.innerSupportFun_add_le x y).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  let C := ofInnerSupportFun h he hs
  have hc (x : Sphere n) : supportOnSphere C x = max (supportOnSphere K x) 1 := by
    change C.innerSupportFun x.val = _
    rw [show C.innerSupportFun = h from innerSupportFun_ofInnerSupportFun _ _ _]
    exact congrArg (max (supportOnSphere K x)) (supportOnSphere_unitBall x)
  refine ⟨C,le_iff_supportOnSphere_le.mpr fun x => ?_,
    le_iff_supportOnSphere_le.mpr fun x => ?_,hc⟩
  · rw [hc]; exact le_max_left _ _
  · rw [hc,supportOnSphere_unitBall]; exact le_max_right _ _

private theorem asymmetry_enclosure (hv : vol K = vol (unitBall n))
    {z : E n} {C : ConvexBody (E n)} (hK : translate K (-z) ≤ C) (hB : unitBall n ≤ C) :
    asymmetry K * vol (unitBall n) ≤ 2 * (vol C - vol (unitBall n)) := by
  let T := translate (unitBall n) z
  let D := translate C z
  have hk : (K : Set (E n)) ⊆ (D : Set (E n)) := by
    intro x hx
    apply mem_translate.mpr
    apply hK
    rw [mem_translate,sub_neg_eq_add,sub_add_cancel]
    exact hx
  have ht : (T : Set (E n)) ⊆ (D : Set (E n)) :=
    fun _ hx => mem_translate.mpr (hB (mem_translate.mp hx))
  have hs : ((K : Set (E n)) ∆ (T : Set (E n))) ⊆
      ((D : Set (E n)) \ (K : Set (E n))) ∪ ((D : Set (E n)) \ (T : Set (E n))) := by
    rw [Set.symmDiff_def]
    exact fun _ h => h.elim (fun h => Or.inr ⟨hk h.1,h.2⟩) (fun h => Or.inl ⟨ht h.1,h.2⟩)
  have hf : volume (D : Set (E n)) ≠ ∞ := D.isCompact.measure_lt_top.ne
  have hi := measure_ne_top_of_subset
    (union_subset (sdiff_subset (s := (D : Set (E n))) (t := (K : Set (E n))))
      (sdiff_subset (s := (D : Set (E n))) (t := (T : Set (E n))))) hf
  have hb := (le_div_iff₀ (hv.symm ▸ vol_unitBall_pos n : 0 < vol K)).mp (asymmetry_le K z)
  rw [hv] at hb
  refine hb.trans ((measureReal_mono hs hi).trans ((measureReal_union_le _ _).trans ?_))
  rw [measureReal_sdiff hk K.isCompact.measurableSet hf,measureReal_sdiff ht
    T.isCompact.measurableSet hf]
  change vol (translate C z) - vol K + (vol (translate C z) - vol (translate (unitBall n) z)) ≤ _
  rw [vol_translate,vol_translate,hv,two_mul]

private theorem convex_power (hn : 2 ≤ n) (hp : 1 ≤ p) {f : Sphere n → ℝ}
    (hf : Continuous f) (hf' : ∀ x, 0 ≤ f x) :
    avg f ^ p ≤ avg (fun x => f x ^ p) := by
  have h0 := sphereMeasure_real_univ_pos (n := n) (by omega)
  have : NeZero (sphereMeasure n) := ⟨fun h => by simp [h] at h0⟩
  have hp' : 0 ≤ p := by linarith
  have hc : Continuous (fun t : ℝ => t ^ p) := continuous_id.rpow_const (fun _ => Or.inr hp')
  have h := (convexOn_rpow hp).map_average_le hc.continuousOn isClosed_Ici
    (f := f) (μ := sphereMeasure n) (Eventually.of_forall hf') (sphere_int hf)
    (sphere_int (hc.comp hf))
  simpa only [average_eq,smul_eq_mul,avg,div_eq_inv_mul,Function.comp_apply] using h

theorem mean_le_power_width (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hi : (interior (K : Set (E n))).Nonempty) : mean K ^ p ≤ width p K := by
  rw [width,ite_eq_left (Or.inl hp)]
  have : Nonempty (interior (K : Set (E n))) := hi.to_subtype
  refine le_ciInf fun z => ?_
  rw [← mean_translate hn K (-z.val)]
  exact convex_power hn hp (continuous_supportOnSphere _) fun x =>
    (supportOnSphere_pos_of_hasOriginInInterior
      (hasOriginInInterior_translate_neg z.property) x).le

theorem centered_support (hn : 2 ≤ n) (hv : vol K = vol (unitBall n))
    (hm : mean K ≤ 2) :
    ∃ z : E n, avg (fun x => (supportOnSphere (translate K (-z)) x - 1)^2) ≤
      4 * (mean K - 1) := by
  obtain ⟨z,hz⟩ := translated_variance hn K
  refine ⟨z,?_⟩
  let f (x : Sphere n) := supportOnSphere (translate K (-z)) x - mean K
  have hf : Continuous f := (continuous_supportOnSphere _).sub continuous_const
  have hf0 : avg f = 0 := by
    unfold f
    rw [avg_sub (continuous_supportOnSphere _) continuous_const,avg_const hn,
      ← mean,mean_translate hn,sub_self]
  have hsq : avg (fun x => f x ^ 2) ≤ mean K ^ 2 - 1 := by
    rw [avg,div_le_iff₀ (sphereMeasure_real_univ_pos (by omega))]
    apply hz.trans
    unfold deficit
    rw [sphereMeasure_real_univ (by omega)]
    linarith only [mul_le_mul_of_nonneg_left (second_lower hn hv) (Nat.cast_nonneg (α := ℝ) n)]
  have he (x : Sphere n) : (supportOnSphere (translate K (-z)) x - 1)^2 =
      f x ^ 2 + 2 * (mean K - 1) * f x + (mean K - 1)^2 := by
    unfold f
    ring
  simp only [he]
  rw [avg_add (by fun_prop) continuous_const,avg_const hn,avg_add (f := fun x => f x ^ 2)
    (g := fun x => 2 * (mean K - 1) * f x) (hf.pow 2) (continuous_const.mul hf),avg_mul,hf0,mul_zero,add_zero]
  nlinarith only [hsq,hm,one_le_mean hn hv]

theorem pow_bound {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    a ^ n - 1 ≤ (n:ℝ) * (a-1) * a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ a by linarith)
    have h' := mul_le_mul_of_nonneg_left (one_le_pow₀ ha (n := k+1))
      (show 0 ≤ a-1 by linarith)
    rw [pow_succ] at h'
    linarith only [h,h']

private theorem asymmetry_width (hn : 2 ≤ n) (hv : vol K = vol (unitBall n))
    {z : E n} {C : ConvexBody (E n)} (hK : translate K (-z) ≤ C) (hB : unitBall n ≤ C)
    (hc : 1 ≤ mean C) :
    asymmetry K ≤ 4 * (n:ℝ) * (mean C - 1) := by
  have ha := asymmetry_enclosure hv hK hB
  have hb : asymmetry K ≤ 2 * (mean C ^ n - 1) := by
    apply le_of_mul_le_mul_right _ (vol_unitBall_pos n)
    linarith only [ha,volume_le_mean_pow hn C]
  have hnn := sub_nonneg.mpr (one_le_pow₀ hc (n := n))
  have hh := mul_le_mul_of_nonneg_right (asymmetry_le_two hv) hnn
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < mean C by linarith only [hc]) n)
  linarith only [hb,hh,pow_bound hc n]

private theorem join_width (hn : 2 ≤ n) {C T : ConvexBody (E n)}
    (hc : ∀ x : Sphere n, supportOnSphere C x = max (supportOnSphere T x) 1) :
    1 ≤ mean C ∧ (mean C - 1) ^ 2 ≤ avg (fun x => (supportOnSphere T x - 1) ^ 2) := by
  have h1 (x : Sphere n) : 1 ≤ supportOnSphere C x := (le_max_right _ _).trans_eq (hc x).symm
  have ht := continuous_supportOnSphere T
  have hf : Continuous (fun x => supportOnSphere C x - 1) := (continuous_supportOnSphere C).sub (continuous_const (y := (1:ℝ)))
  have he : avg (fun x => supportOnSphere C x - 1) = mean C - 1 := by
    rw [avg_sub (continuous_supportOnSphere _) continuous_const,avg_const hn,mean]
  have h := convex_power hn (show (1:ℝ) ≤ 2 by norm_num) hf
    (fun x => sub_nonneg.mpr (h1 x))
  simp only [Real.rpow_two,he] at h
  refine ⟨sub_nonneg.mp (he ▸ avg_nn (f := fun x => supportOnSphere C x - 1)
    (fun x => sub_nonneg.mpr (h1 x))),h.trans ?_⟩
  apply avg_mono (f := fun x => (supportOnSphere C x - 1)^2) (hf.pow 2) (by fun_prop)
  intro x
  rw [hc]
  rcases le_total (supportOnSphere T x) 1 with hm | hm
  · rw [max_eq_right hm,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_left hm]

/-- The refinement of Urysohn's inequality used on p. 8. The argument
gives the bound with a factor n² before weakening it to n⁵. -/
theorem quantitative (hn : 2 ≤ n) (hv : vol K = vol (unitBall n)) :
    asymmetry K ^ 2 ≤ 64 * (n:ℝ)^2 * (mean K - 1) := by
  by_cases hm : mean K ≤ 2
  · obtain ⟨z,hz⟩ := centered_support hn hv hm
    obtain ⟨C,hK,hB,hC⟩ := join_ball (translate K (-z))
    obtain ⟨hc,hs⟩ := join_width hn hC
    calc
      _ ≤ (4 * (n:ℝ) * (mean C - 1))^2 :=
        pow_le_pow_left₀ (asymmetry_nonneg _) (asymmetry_width hn hv hK hB hc) 2
      _ = (4 * (n:ℝ))^2 * (mean C - 1)^2 := mul_pow _ _ _
      _ ≤ (4 * (n:ℝ))^2 * (4 * (mean K - 1)) :=
        mul_le_mul_of_nonneg_left (hs.trans hz) (sq_nonneg _)
      _ = _ := by ring
  · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h := mul_le_mul (one_le_pow₀ hn' (n := 2)) (show 1 ≤ mean K - 1 by linarith)
      zero_le_one (sq_nonneg _)
    linarith only [h,pow_le_pow_left₀ (asymmetry_nonneg _) (asymmetry_le_two hv) 2]

end Urysohn

/-- Theorem 3.2(1). The constant is independent of the dimension. -/
theorem theorem_3_2_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {p ε : ℝ}, 1 ≤ p →
      ∀ {K : ConvexBody (E n)}, vol K = vol (unitBall n) →
      (interior (K : Set (E n))).Nonempty → width p K ≤ 1 + ε →
      asymmetry K ^ 2 ≤ C * (n:ℝ)^5 * ((1+ε)^(1/p)-1) := by
  refine ⟨64,by norm_num,?_⟩
  intro n hn p ε hp K hv hi hw
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hm := Urysohn.one_le_mean hn hv
  have hmp := (Urysohn.mean_le_power_width hn hp hi).trans hw
  have ht := Real.rpow_le_rpow
    (Real.rpow_nonneg (Urysohn.mean_nonneg hn K) p) hmp
    (show 0 ≤ 1/p by positivity)
  rw [← Real.rpow_mul (Urysohn.mean_nonneg hn K),mul_one_div_cancel hp'.ne',
    Real.rpow_one] at ht
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine (Urysohn.quantitative hn hv).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hn' (by decide : 2 ≤ 5)) (by norm_num))
      (sub_le_sub ht le_rfl) (sub_nonneg.mpr hm) (by positivity)


end LpStability
