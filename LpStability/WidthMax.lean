import LpStability.Widths

/-!
# Maximizers in Definition 2.1

At an interior maximum the first variation in each translation direction
vanishes. This yields the centroid equation for both the positive powers
less than one and the logarithmic functional.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ} {e : E n}

private theorem interior_variation (he : e ∈ interior (K : Set (E n))) (v : E n) :
    ∀ᶠ t : ℝ in 𝓝 0, e + t • v ∈ interior (K : Set (E n)) := by
  have hc : Continuous (fun t : ℝ ↦ e + t • v) := by fun_prop
  exact hc.continuousAt.eventually (isOpen_interior.eventually_mem (by simpa))

private theorem mean_le_sup {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (hf : MonotoneOn f (Ioi 0)) (he : e ∈ interior (K : Set (E n))) :
    avg (fun u ↦ f (supportOnSphere (translate K (-e)) u)) ≤
      ⨆ x : interior (K : Set (E n)), avg (fun u ↦ f (supportOnSphere (translate K (-x.val)) u)) := by
  refine le_ciSup (f := fun x : interior (K : Set (E n)) ↦
    avg (fun u ↦ f (supportOnSphere (translate K (-x.val)) u)))
    ⟨avg (fun _ : Sphere n ↦ f (diam (K : Set (E n)))),forall_mem_range.mpr ?_⟩ ⟨e,he⟩
  intro x
  have hx := supportOnSphere_pos_of_hasOriginInInterior (hasOriginInInterior_translate_neg x.property)
  refine avg_mono (hc.comp_continuous (continuous_supportOnSphere _) hx) continuous_const ?_
  intro u
  have h := Negative.support_le_diam (interior_subset x.property) u
  exact hf (hx u) ((hx u).trans_le h) h

theorem width_pos_iff (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (he : e ∈ interior (K : Set (E n))) :
    width p K = powerMean p (translate K (-e)) ↔ IsCenter p K e := by
  refine ⟨fun hw ↦ ⟨he,?_⟩,width_pos_eq hn hp hp'⟩
  refine satisfiesCentroidCond_of_isLocalExtremum_rpow (by omega) hp.ne' (PosContSphere.one n)
    he (fun v ↦ Or.inr ?_)
  rw [IsLocalMax,IsMaxFilter]
  filter_upwards [interior_variation he v] with t ht
  have h : powerMean p (translate K (-(e + t • v))) ≤ width p K := by
    simp only [width,not_le.mpr hp',not_lt.mpr hp.le,or_self,ite_false,hp.ne']
    exact mean_le_sup (f := fun x ↦ x^p) (Real.continuous_rpow_const hp.le).continuousOn
      (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow (le_of_lt hx) hxy hp.le) ht
  rw [hw,powerMean,powerMean,avg,avg,div_le_div_iff_of_pos_right
    (sphereMeasure_real_univ_pos (by omega))] at h
  simpa only [PosContSphere.one_apply,div_one,zero_smul,add_zero,
    supportOnSphere_sub_inner_eq_translate] using h

theorem width_zero_iff (hn : 2 ≤ n) (he : e ∈ interior (K : Set (E n))) :
    width 0 K = avg (fun u ↦ Real.log (supportOnSphere (translate K (-e)) u)) ↔
    IsCenter 0 K e := by
  refine ⟨fun hw ↦ ⟨he,?_⟩,width_zero_eq hn⟩
  refine satisfiesCentroidCond_of_isLocalMin_log he (fun v ↦ ?_)
  rw [IsLocalMin,IsMinFilter]
  filter_upwards [interior_variation he v] with t ht
  have h : avg (fun u ↦ Real.log (supportOnSphere (translate K (-(e + t • v))) u)) ≤
      width 0 K := by
    simp only [width,not_le.mpr zero_lt_one,lt_self_iff_false,or_self,ite_false,ite_true]
    have hc : ContinuousOn Real.log (Ioi 0) := fun x hx ↦
      (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt
    have hm : MonotoneOn Real.log (Ioi 0) := fun _ hx _ _ hxy ↦ Real.log_le_log hx hxy
    exact mean_le_sup hc hm ht
  rw [hw,avg,avg,div_le_div_iff_of_pos_right (sphereMeasure_real_univ_pos (by omega))] at h
  simpa only [zero_smul,add_zero,supportOnSphere_sub_inner_eq_translate,integral_neg,neg_le_neg_iff]
    using h

theorem exists_unique_width_pos (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hi : (interior (K : Set (E n))).Nonempty) :
    ∃! e : E n, e ∈ interior (K : Set (E n)) ∧ width p K = powerMean p (translate K (-e)) := by
  obtain ⟨e,he,hu⟩ := exists_unique_center hn hp' hi
  refine ⟨e,⟨he.1,width_pos_eq hn hp hp' he⟩,fun x hx ↦ ?_⟩
  exact hu x ((width_pos_iff hn hp hp' hx.1).mp hx.2)

theorem exists_unique_width_zero (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) :
    ∃! e : E n, e ∈ interior (K : Set (E n)) ∧
      width 0 K = avg (fun u ↦ Real.log (supportOnSphere (translate K (-e)) u)) := by
  obtain ⟨e,he,hu⟩ := exists_unique_center hn zero_lt_one hi
  refine ⟨e,⟨he.1,width_zero_eq hn he⟩,fun x hx ↦ ?_⟩
  exact hu x ((width_zero_iff hn hx.1).mp hx.2)

end LpStability

