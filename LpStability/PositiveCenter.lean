import LpStability.Widths
import LpStability.UrysohnMixed

/-!
# Centers for p greater than one

A minimizer of the power integral over K lies in the interior.
At a boundary point we choose an inward direction opposite a normal
and pair each direction with its reflection in the normal hyperplane.
The derivative along the inward direction is strictly negative.

At p = 1 the mean is translation invariant.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ} {e s : E n}

namespace PositiveCenter

def h (K : ConvexBody (E n)) (e : E n) (u : Sphere n) :=
  supportOnSphere K u - ⟪e,u.val⟫

theorem h_cont (K : ConvexBody (E n)) (e : E n) : Continuous (h K e) :=
  (continuous_supportOnSphere K).sub (continuous_const.inner continuous_subtypeVal)

theorem pos_cont (K : ConvexBody (E n)) (hp : 1 < p) :
    ContinuousOn (posEnergy p K) (K : Set (E n)) := by
  have hc : Continuous (fun z : E n × Sphere n ↦ h K z.1 z.2 ^ p) :=
    (((continuous_supportOnSphere K).comp continuous_snd).sub
      (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd))).rpow_const
        fun _ ↦ Or.inr (by linarith)
  exact continuousOn_integral_of_compact_support (f := fun x u ↦ h K x u ^ p)
    isCompact_univ hc.continuousOn (fun _ _ _ hn ↦ (hn (mem_univ _)).elim)

def dir (K : ConvexBody (E n)) (e : E n) (p : ℝ) (ν u : Sphere n) :=
  h K e u ^ (p-1) * ⟪ν.val,u.val⟫

theorem dir_cont (K : ConvexBody (E n)) (e : E n) (hp : 1 < p) (ν : Sphere n) :
    Continuous (dir K e p ν) :=
  ((h_cont K e).rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hp.le))).mul
    (continuous_const.inner continuous_subtypeVal)

private def reflect (ν : Sphere n) :=
  sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.val)

private theorem reflect_inner (ν u : Sphere n) :
    ⟪ν.val,(reflect ν u).val⟫ = -⟪ν.val,u.val⟫ :=
  EuclideanGeometry.inner_orthReflection_self_right ν.val u.val

private theorem reflect_twice (ν u : Sphere n) : reflect ν (reflect ν u) = u :=
  Subtype.ext (EuclideanGeometry.orthReflection_orthReflection ν.val u.val)

private theorem reflect_le (ν : Sphere n) (hs : ∀ y ∈ K, ⟪y-e,ν.val⟫ ≤ 0)
    (u : Sphere n) (hu : 0 ≤ ⟪ν.val,u.val⟫) :
    h K e u ≤ h K e (reflect ν u) := by
  obtain ⟨x,hx,hxu⟩ := exists_mem_supportFn_eq K u.val
  have h0 := hs x hx
  have hi := inner_le_supportFn hx (reflect ν u).val
  unfold h supportOnSphere
  refine le_trans ?_ (sub_le_sub hi (le_refl ⟪e,(reflect ν u).val⟫))
  rw [← hxu,← inner_sub_left,← inner_sub_left]
  change ⟪x-e,u.val⟫ ≤ ⟪x-e,EuclideanGeometry.orthReflection ν.val u.val⟫
  rw [EuclideanGeometry.orthReflection_apply_of_norm_eq_one (norm_eq_of_mem_sphere ν),
    inner_sub_right,real_inner_smul_right]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ⟪ν.val,u.val⟫) h0]

private theorem pair_nonpos (hp : 1 < p) (he : e ∈ K)
    (ν : Sphere n) (hs : ∀ y ∈ K, ⟪y-e,ν.val⟫ ≤ 0) (u : Sphere n) :
    dir K e p ν u + dir K e p ν (reflect ν u) ≤ 0 := by
  have hp' : 0 ≤ p-1 := by linarith
  have hpos (v : Sphere n) : 0 ≤ h K e v := supportOnSphere_sub_inner_nonneg he v
  unfold dir
  rw [reflect_inner,mul_neg,← sub_eq_add_neg,← sub_mul]
  rcases le_total 0 ⟪ν.val,u.val⟫ with hu|hu
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.rpow_le_rpow (hpos u) (reflect_le ν hs u hu) hp')) hu
  · have hh := reflect_le ν hs (reflect ν u) (by rw [reflect_inner]; linarith)
    rw [reflect_twice] at hh
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Real.rpow_le_rpow (hpos _) hh hp')) hu

private theorem integral_neg_dir (hp : 1 < p) (he : e ∈ K) (ν : Sphere n)
    (hs : ∀ y ∈ K, ⟪y-e,ν.val⟫ ≤ 0) (hν : supportFn K ν.val = ⟪e,ν.val⟫)
    {t : ℝ} (ht : 0 < t) (hx : e - t • ν.val ∈ K) :
    (∫ u, dir K e p ν u ∂sphereMeasure n) < 0 := by
  let f := dir K e p ν
  let g := f ∘ reflect ν
  have hf : Continuous f := dir_cont K e hp ν
  have hg : Continuous g := hf.comp (reflect ν).continuous
  have hh : Continuous (fun u ↦ -(f u + g u)) := (hf.add hg).neg
  have hc : ∀ u, 0 ≤ -(f u + g u) := fun u ↦ neg_nonneg.mpr (pair_nonpos hp he ν hs u)
  have heq : h K e ν = 0 := sub_eq_zero.mpr hν
  have hu : ⟪ν.val,ν.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere ν,one_pow]
  have hi : 0 < h K e (reflect ν ν) := by
    have hm := inner_le_supportFn hx (reflect ν ν).val
    rw [inner_sub_left,real_inner_smul_left,reflect_inner,hu] at hm
    unfold h supportOnSphere
    linarith
  have hpos : 0 < -(f ν + g ν) := by
    simp only [g,f,Function.comp_apply,dir,heq,reflect_inner,hu,
      Real.zero_rpow (by linarith : p-1 ≠ 0)]
    linarith [Real.rpow_pos_of_pos hi (p-1)]
  have h' := integral_pos_of_integrable_nonneg_ne_zero hh (sphere_int hh) hc hpos.ne'
  have hmp := measurePreserving_sphere_of_linearIsometryEquiv (EuclideanGeometry.orthReflection ν.val)
  have he' : (∫ u, g u ∂sphereMeasure n) = ∫ u, f u ∂sphereMeasure n :=
    hmp.integral_comp (reflect ν).measurableEmbedding f
  rw [integral_neg,integral_add (sphere_int hf) (sphere_int hg),he'] at h'
  change (∫ u, f u ∂sphereMeasure n) < 0
  linarith

private theorem continuous_integral_derivative {F D : ℝ → Sphere n → ℝ}
    (hc : ∀ t, Continuous (F t)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ (u : Sphere n) (a : ℝ), HasDerivAt (fun t ↦ F t u) (D a u) a) :
    HasDerivAt (fun t ↦ ∫ u, F t u ∂sphereMeasure n) (∫ u, D 0 u ∂sphereMeasure n) 0 := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℝ) 1).prod isCompact_univ).bddAbove_image
    hD.norm.continuousOn
  have hb : ∀ᵐ u ∂sphereMeasure n, ∀ a ∈ closedBall (0:ℝ) 1, ‖D a u‖ ≤ B :=
    Eventually.of_forall fun u a ha ↦ hB (mem_image_of_mem _ (show (a,u) ∈
      closedBall (0:ℝ) 1 ×ˢ univ from ⟨ha,mem_univ _⟩))
  have hi : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereMeasure n) (F := F) (F' := D) (bound := fun _ ↦ B) (closedBall_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun a ↦ (hc a).aestronglyMeasurable)
    (sphere_int (hc 0)) hi.aestronglyMeasurable hb (integrable_const B)
    (Eventually.of_forall fun u a _ ↦ hd u a)).2

private theorem dir_diff (K : ConvexBody (E n)) (e : E n) (hp : 1 < p)
    (ν u : Sphere n) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ h K (e-t • ν.val) u ^ p) (p * dir K (e-a • ν.val) p ν u) a := by
  have hx : HasDerivAt (fun t : ℝ ↦ h K (e-t • ν.val) u) ⟪ν.val,u.val⟫ a := by
    simp only [h,inner_sub_left,real_inner_smul_left]
    simpa only [one_mul,neg_neg] using!
      ((((hasDerivAt_id' a).mul_const ⟪ν.val,u.val⟫).const_sub ⟪e,u.val⟫).const_sub
        (supportOnSphere K u))
  exact (hx.rpow_const (Or.inr hp.le)).congr_deriv (by unfold dir; ring)

private theorem dir_cont_param (K : ConvexBody (E n)) (e : E n) (hp : 1 < p) (ν : Sphere n) :
    Continuous (fun z : ℝ × Sphere n ↦ p * dir K (e-z.1 • ν.val) p ν z.2) := by
  have h1 : Continuous (fun z : ℝ × Sphere n ↦ h K (e-z.1 • ν.val) z.2) := by
    unfold h
    exact ((continuous_supportOnSphere K).comp continuous_snd).sub
      ((continuous_const.sub (continuous_fst.smul continuous_const)).inner
        (continuous_subtypeVal.comp continuous_snd))
  unfold dir
  exact continuous_const.mul
    ((h1.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hp.le))).mul
      (continuous_const.inner (continuous_subtypeVal.comp continuous_snd)))

private theorem directional_deriv (K : ConvexBody (E n)) (e : E n) (hp : 1 < p)
    (ν : Sphere n) :
    HasDerivAt (fun t : ℝ ↦ posEnergy p K (e-t • ν.val))
      (p * ∫ u, dir K e p ν u ∂sphereMeasure n) 0 := by
  have hc (t : ℝ) : Continuous (fun u ↦ h K (e-t • ν.val) u ^ p) :=
    (h_cont K (e-t • ν.val)).rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp.le)
  have hh := continuous_integral_derivative (F := fun t u ↦ h K (e-t • ν.val) u ^ p)
    (D := fun t u ↦ p * dir K (e-t • ν.val) p ν u) hc
    (dir_cont_param K e hp ν) (dir_diff K e hp ν)
  simp only [zero_smul,sub_zero,integral_const_mul] at hh
  exact hh

theorem interior_min (hp : 1 < p) (hi : (interior (K : Set (E n))).Nonempty)
    (he : e ∈ K) (hm : ∀ x ∈ K, posEnergy p K e ≤ posEnergy p K x) :
    e ∈ interior (K : Set (E n)) := by
  by_contra hb
  obtain ⟨ν,r,hr,hs,hν,hi⟩ := exists_outerNormal_inward_mem_interior hi he hb
  have hh := integral_neg_dir hp he ν hs hν (half_pos hr)
    (interior_subset (hi _ ⟨half_pos hr,half_lt_self hr⟩))
  have hd := (directional_deriv K e hp ν).tendsto_slope_zero_right
  have hnon : 0 ≤ p * ∫ u, dir K e p ν u ∂sphereMeasure n := ge_of_tendsto hd (by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    simp only [zero_add,zero_smul,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le)
      (sub_nonneg.mpr (hm _ (interior_subset (hi t ht)))))
  exact (mul_neg_of_pos_of_neg (zero_lt_one.trans hp) hh).not_ge hnon

theorem of_min (hn : 2 ≤ n) (hp : 1 < p) (he : e ∈ interior (K : Set (E n)))
    (hm : ∀ x ∈ interior (K : Set (E n)), posEnergy p K e ≤ posEnergy p K x) :
    IsCenter p K e := by
  refine ⟨he,satisfiesCentroidCond_of_isLocalExtremum_rpow (by omega)
    (zero_lt_one.trans hp).ne' (PosContSphere.one n) he (fun v ↦ Or.inl ?_)⟩
  have hc : Continuous (fun t : ℝ ↦ e+t • v) := by fun_prop
  have hmem : (0:ℝ) ∈ (fun t : ℝ ↦ e+t • v) ⁻¹' interior (K : Set (E n)) := by simpa
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [(isOpen_interior.preimage hc).mem_nhds hmem] with t ht
  simpa only [posEnergy,PosContSphere.one_apply,div_one,zero_smul,add_zero] using
    hm (e+t • v) ht

theorem exists_min (hn : 2 ≤ n) (hp : 1 < p)
    (hi : (interior (K : Set (E n))).Nonempty) :
    ∃ e, IsCenter p K e ∧ ∀ x ∈ K, posEnergy p K e ≤ posEnergy p K x := by
  obtain ⟨e,he,hm⟩ := K.isCompact.exists_isMinOn K.nonempty (pos_cont K hp)
  have hm' : ∀ x ∈ K, posEnergy p K e ≤ posEnergy p K x := fun _ hx ↦ hm hx
  have he' := interior_min hp hi he hm'
  exact ⟨e,of_min hn hp he' (fun _ hx ↦ hm (interior_subset hx)),hm'⟩

theorem value (p : ℝ) (K : ConvexBody (E n)) (x : E n) :
    powerMean p (translate K (-x)) = posEnergy p K x / (sphereMeasure n).real univ := by
  simp only [powerMean,avg,posEnergy,supportOnSphere_sub_inner_eq_translate]

end PositiveCenter

theorem exists_unique_center_gt_one (hn : 2 ≤ n) (hp : 1 < p)
    (hi : (interior (K : Set (E n))).Nonempty) :
    ∃! e, IsCenter p K e := by
  obtain ⟨e,he,_⟩ := PositiveCenter.exists_min hn hp hi
  exact ⟨e,he,fun _ h ↦ h.unique he hp.ne'⟩

theorem width_gt_one_eq (hn : 2 ≤ n) (hp : 1 < p) (he : IsCenter p K e) :
    width p K = powerMean p (translate K (-e)) := by
  obtain ⟨x,hx,hm⟩ := PositiveCenter.exists_min hn hp ⟨e,he.1⟩
  have hxe : x = e := hx.unique he hp.ne'
  subst x
  rw [width,ite_eq_left (Or.inl hp.le)]
  have : Nonempty (interior (K : Set (E n))) := ⟨⟨e,he.1⟩⟩
  have hmin : ∀ y : interior (K : Set (E n)),
      powerMean p (translate K (-e)) ≤ powerMean p (translate K (-y.val)) := by
    intro y
    rw [PositiveCenter.value,PositiveCenter.value]
    exact div_le_div_of_nonneg_right (hm _ (interior_subset y.property)) measureReal_nonneg
  exact le_antisymm (ciInf_le ⟨_,forall_mem_range.mpr hmin⟩ ⟨e,he.1⟩) (le_ciInf hmin)

theorem width_gt_one_iff (hn : 2 ≤ n) (hp : 1 < p)
    (he : e ∈ interior (K : Set (E n))) :
    width p K = powerMean p (translate K (-e)) ↔ IsCenter p K e := by
  refine ⟨fun h ↦ PositiveCenter.of_min hn hp he (fun x hx ↦ ?_),width_gt_one_eq hn hp⟩
  have hw : width p K ≤ powerMean p (translate K (-x)) := by
    rw [width,ite_eq_left (Or.inl hp.le)]
    refine ciInf_le (f := fun z : interior (K : Set (E n)) ↦ powerMean p (translate K (-z.val)))
      ⟨0,?_⟩ ⟨x,hx⟩
    exact forall_mem_range.mpr (fun z ↦ powerMean_nn (hasOriginInInterior_translate_neg z.property) _)
  rw [h,PositiveCenter.value,PositiveCenter.value] at hw
  exact (div_le_div_iff_of_pos_right (sphereMeasure_real_univ_pos (by omega))).mp hw

theorem mean_translate_one (hn : 2 ≤ n) (K : ConvexBody (E n)) (x : E n) :
    powerMean 1 (translate K (-x)) = avg (supportOnSphere K) := by
  simp only [powerMean,Real.rpow_one]
  exact Urysohn.mean_translate hn K (-x)

theorem width_one_eq (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) :
    width 1 K = avg (supportOnSphere K) := by
  have : Nonempty (interior (K : Set (E n))) := hi.to_subtype
  simp only [width,ite_eq_left (Or.inl le_rfl),mean_translate_one hn,ciInf_const]


/-- For p > 1, the infimum in Definition 2.1 is attained at exactly
one point of the interior of K. -/
theorem exists_unique_width_gt_one (hn : 2 ≤ n) (hp : 1 < p)
    (hi : (interior (K : Set (E n))).Nonempty) :
    ∃! e : E n, e ∈ interior (K : Set (E n)) ∧ width p K = powerMean p (translate K (-e)) := by
  obtain ⟨e,he,hu⟩ := exists_unique_center_gt_one hn hp hi
  refine ⟨e,⟨he.1,width_gt_one_eq hn hp he⟩,fun x hx ↦ ?_⟩
  exact hu x ((width_gt_one_iff hn hp hx.1).mp hx.2)

theorem width_one_translate (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (x : E n) : width 1 K = powerMean 1 (translate K (-x)) :=
  (width_one_eq hn hi).trans (mean_translate_one hn K x).symm

end LpStability

