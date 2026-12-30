import LpStability.SharpEllipse

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology symmDiff

namespace LpStability.Sharp

variable {a b t s : ℝ} {K : ConvexBody (E 2)}

private def strip (s t : ℝ) :=
  translate (linearImage (diagonal (1/4) (t/8)) (unitBall 2))
    (WithLp.toLp 2 ![0,s*(1/2+t/4)])

private theorem strip_vol (s : ℝ) (ht : 0 < t) :
    vol (strip s t) = (t/32) * vol (unitBall 2) := by
  rw [strip,vol_translate,vol_linearImage,det_diag,abs_of_pos (by positivity)]
  ring

private theorem strip_subset (hs : s = 1 ∨ s = -1) (ht : 0 < t) (ht' : t ≤ 1/2)
    {x : E 2} (hx : x ∈ strip s t) :
    x ∈ unitBall 2 ∧ 1/2 ≤ s*x 1 ∧ s*x 1 < (1+t)/2 := by
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
  have hn : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have hsq := pow_le_pow_left₀ (norm_nonneg y) hn 2
  rw [norm_sq,one_pow] at hsq
  have h₀ : (y 0)^2 ≤ 1 := by linarith [sq_nonneg (y 1)]
  have hp : -1 ≤ y 1 := by nlinarith [sq_nonneg (y 0)]
  have hq : y 1 ≤ 1 := by nlinarith [sq_nonneg (y 0)]
  have hx : 1/2 ≤ s*(t/8 * y 1 + s*(1/2+t/4)) ∧ s*(t/8 * y 1 + s*(1/2+t/4)) < (1+t)/2 := by
    rcases hs with rfl|rfl <;> constructor <;> nlinarith
  refine ⟨?_,?_⟩
  · rw [show ∀ x : E 2, x ∈ unitBall 2 ↔ ‖x‖ ≤ 1 from fun _ ↦ mem_closedBall_zero_iff]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
    rw [norm_sq,one_pow]
    simp only [PiLp.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      diag₀,diag₁,add_zero]
    have hb : (t/8 * y 1 + s*(1/2+t/4))^2 ≤ (3/4:ℝ)^2 := by
      have hh := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1/2).trans hx.1)
        (hx.2.le.trans (by linarith : (1+t)/2 ≤ 3/4)) 2
      rw [mul_pow,show s^2 = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul] at hh
      exact hh
    linarith only [hb,h₀]
  · simpa only [PiLp.add_apply,Matrix.cons_val_one,Matrix.cons_val_zero,diag₁] using hx

private def cap (s a : ℝ) : Set (E 2) := {x | x ∈ unitBall 2 ∧ a/2 ≤ s*x 1}

private theorem cap_compact (s a : ℝ) : IsCompact (cap s a) :=
  (unitBall 2).isCompact.inter_right (isClosed_le (continuous_const (y := a/2))
    (show Continuous (fun x : E 2 ↦ s * x 1) by fun_prop))

private theorem cap_sub (hs : s = 1 ∨ s = -1) (ht : 0 < t) (ht' : t ≤ 1/2) (z : E 2)
    (hz : 0 ≤ s*z 1) :
    (fun x ↦ x+z) '' ((strip s t : Set (E 2)) ∪ cap s (1+t)) ⊆
      ((ellipse (1+t) : Set (E 2)) ∆ (translate (unitBall 2) z : Set (E 2))) ∪
        diagonal (1+t) (1+t)⁻¹ '' cap s (1+t) := by
  rintro _ ⟨x,hx,rfl⟩
  have hh : x ∈ unitBall 2 ∧ 1/2 ≤ s*x 1 := by
    rcases hx with h|h
    · have h' := strip_subset hs ht ht' h
      exact ⟨h'.1,h'.2.1⟩
    · exact ⟨h.1,(by linarith : (1:ℝ)/2 ≤ (1+t)/2).trans h.2⟩
  by_cases he : x+z ∈ ellipse (1+t)
  · obtain ⟨y,hy,he⟩ := he
    refine Or.inr ⟨y,⟨hy,?_⟩,he⟩
    have hh' : 1/2 ≤ s * (diagonal (1+t) (1+t)⁻¹ y 1) := by
      rw [he,PiLp.add_apply]
      linarith only [hh.2,hz]
    rw [diag₁,mul_left_comm,inv_mul_eq_div,le_div_iff₀ (by linarith : 0 < 1+t)] at hh'
    linarith
  · exact Or.inl (mem_symmDiff.mpr (Or.inr ⟨⟨x,hh.1,rfl⟩,he⟩))

private theorem shifted_bound (hs : s = 1 ∨ s = -1) (ht : 0 < t) (ht' : t ≤ 1/2) (z : E 2)
    (hz : 0 ≤ s*z 1) :
    t/32 ≤ volume.real ((ellipse (1+t) : Set (E 2)) ∆
      (translate (unitBall 2) z : Set (E 2))) / vol (ellipse (1+t)) := by
  have ha : 0 < 1+t := by positivity
  have hdis : Disjoint (strip s t : Set (E 2)) (cap s (1+t)) :=
    disjoint_left.mpr fun _ h h' ↦ (strip_subset hs ht ht' h).2.2.not_ge h'.2
  have hu := cap_compact s (1+t)
  let A := diagonal (1+t) (1+t)⁻¹
  have hA := hu.image A.continuous_of_finiteDimensional
  have hB := ((ellipse (1+t)).isCompact.union (translate (unitBall 2) z).isCompact).union hA
  have hb := measureReal_mono (μ := volume) (cap_sub hs ht ht' z hz)
    (measure_ne_top_of_subset (union_subset_union_left _ symmDiff_subset_union)
      hB.measure_lt_top.ne)
  have he : volume.real (A '' cap s (1+t)) = volume.real (cap s (1+t)) := by
    rw [measureReal_def,Measure.addHaar_image_linearMap,show LinearMap.det A = 1 from
      (det_diag _ _).trans (mul_inv_cancel₀ ha.ne'),abs_one,ENNReal.ofReal_one,one_mul]
    rfl
  have hi := hb.trans (measureReal_union_le _ _)
  rw [he,measureReal_def,Set.image_add_right,measure_preimage_add_right,← measureReal_def,
    measureReal_union hdis hu.measurableSet (strip s t).isCompact.measure_lt_top.ne
      hu.measure_lt_top.ne] at hi
  rw [ellipse_vol ha,le_div_iff₀ (vol_unitBall_pos 2),← strip_vol s ht]
  exact le_of_add_le_add_right hi

theorem ellipse_asymmetry (ht : 0 < t) (ht' : t ≤ 1/2) :
    t/32 ≤ asymmetry (ellipse (1+t)) := by
  refine le_ciInf fun z ↦ ?_
  rcases le_total 0 (z 1) with hz|hz
  · exact shifted_bound (Or.inl rfl) ht ht' z (by simpa)
  · exact shifted_bound (Or.inr rfl) ht ht' z (by simpa)

end LpStability.Sharp


