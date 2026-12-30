import LpStability.Symmetric

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ}

/-- Theorem 1.2 in the generality of Remark 3.5. -/
theorem continuous_curvature_two (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p < 1)
    (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K) {f : PosContSphere n}
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hd : CurvatureBounds K f p m M) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ M/m ∧
      delta (normalized K) r ≤ diam (normalized K : Set (E n)) * Real.sqrt (1 - (M/m)⁻¹) ∧
      diam (normalized K : Set (E n)) ≤
        2 * ((1 + Real.sqrt (4 * omegaArea (n-1) / omegaArea n)) * (M/m))^3 := by
  obtain ⟨g,a,b,hg,ha,hab,hb,he⟩ := normalize_bounds hn h0 hf hd hm hmM
  have hv := normalized_vol hn h0
  have ho := normalized_origin h0
  have hs' := normalized_symm hs
  have hw := mean_inv_le_of_bounds hn ho hs' hv hg hb ha hab hp hp'
  rw [he] at hw
  have hr : 1 ≤ M/m := (one_le_div hm).mpr hmM
  have hr0 : 0 < M/m := zero_lt_one.trans_le hr
  have hε := inv_le_one_of_one_le₀ hr
  have hh := theorem_3_4 (ε := 1 - (M/m)⁻¹) hn ho hs' hv (by rwa [sub_sub_cancel])
    (sub_nonneg.mpr hε) (sub_lt_self _ (inv_pos.mpr hr0))
  rwa [sub_sub_cancel,inv_inv] at hh

theorem theorem_1_2 (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p < 1)
    (hK : K.IsSmoothStrictlyConvex) (hs : IsOriginSymmetric K) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ ratio p K ∧
      delta (normalized K) r ≤ diam (normalized K : Set (E n)) * Real.sqrt (1 - (ratio p K)⁻¹) ∧
      diam (normalized K : Set (E n)) ≤
        2 * ((1 + Real.sqrt (4 * omegaArea (n-1) / omegaArea n)) * ratio p K)^3 := by
  have h0 := hasOriginInInterior_of_symmetric hs
    (hK.isC2Plus.interior_nonempty (by simpa [E] using hn))
  obtain ⟨m,M,hm,hmM,hd,he⟩ := ratio_bounds hn hK h0 p
  rw [he]
  exact continuous_curvature_two hn hp hp' h0 hs (has_curvature hn hK.isC2Plus) hm hmM hd

end LpStability

