import LpStability.BanachMazur
import LpStability.Curvature

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability

variable {K : ConvexBody (E 2)} {m M : ℝ}

private theorem zero_min {F G : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (G t) t)
    (hs : ∀ t, 0 ≤ t * G t) (t : ℝ) : F 0 ≤ F t := by
  have hh : Differentiable ℝ F := fun s ↦ (hd s).differentiableAt
  rcases le_total t 0 with h|h
  · have hm : AntitoneOn F (Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _) hh.continuous.continuousOn
        hh.differentiableOn fun x hx ↦ ?_
      rw [(hd x).deriv]
      rw [interior_Iic] at hx
      exact nonpos_of_mul_nonneg_right (hs x) hx
    exact hm h (mem_Iic.mpr le_rfl) h
  · have hm : MonotoneOn F (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hh.continuous.continuousOn
        hh.differentiableOn fun x hx ↦ ?_
      rw [(hd x).deriv]
      rw [interior_Ici] at hx
      exact nonneg_of_mul_nonneg_right (hs x) hx
    exact hm (mem_Ici.mpr le_rfl) h h

private theorem sign_of_increasing {F G : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (G t) t)
    (hz : F 0 = 0) (hs : ∀ t, 0 ≤ G t) (t : ℝ) : 0 ≤ t * F t := by
  have hm := monotone_of_deriv_nonneg (f := F) (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv.symm ▸ hs s)
  rcases le_total t 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h ((hm h).trans_eq hz)
  · exact mul_nonneg h (hz.symm.le.trans (hm h))

/-- The comparison with a conic in a support chart. The derivative of
Y′² + c/Y² has the sign of Y′ (Y³Y″ − c). -/
theorem conic_comparison {Y V W : ℝ → ℝ} (hy : ∀ t, HasDerivAt Y (V t) t)
    (hv : ∀ t, HasDerivAt V (W t) t) (hp : ∀ t, 0 < Y t) (hz : V 0 = 0)
    (hw : ∀ t, 0 ≤ W t) (c s : ℝ) (hc : ∀ t, 0 ≤ s * (Y t ^ 3 * W t - c)) (t : ℝ) :
    0 ≤ s * (Y t ^ 2 - (Y 0 ^ 2 + c / (Y 0)^2 * t ^ 2)) := by
  have henergy (x : ℝ) : HasDerivAt (fun z ↦ s * (V z ^ 2 + c / Y z ^ 2))
      (2 * V x * (s * (Y x ^ 3 * W x - c)) / Y x ^ 3) x := by
    have hh := hp x
    convert (((hv x).pow 2).add ((hasDerivAt_const x c).div ((hy x).pow 2)
      (pow_ne_zero _ hh.ne'))).const_mul s using 1
    dsimp
    field_simp
    ring
  have hbound (x : ℝ) : 0 ≤ s * (V x ^ 2 + Y x * W x - c / Y 0 ^ 2) := by
    have h := zero_min henergy (fun z ↦ by
      rw [← mul_div_assoc,show z * (2 * V z * _) =
        2 * (z * V z) * (s * (Y z ^ 3 * W z - c)) by ring]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (sign_of_increasing hv hz hw z)) (hc z)) (pow_nonneg (hp z).le _)) x
    simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at h
    have he : s * (Y x * W x - c / Y x ^ 2) = s * (Y x ^ 3 * W x - c) / Y x ^ 2 := by
      have hh := hp x
      field_simp
    have hl := he.ge.trans' (div_nonneg (hc x) (pow_nonneg (hp x).le 2))
    linarith only [h,hl]
  have hfirst (x : ℝ) : HasDerivAt (fun z ↦ s * (Y z * V z - c / Y 0 ^ 2 * z))
      (s * (V x ^ 2 + Y x * W x - c / Y 0 ^ 2)) x := by
    convert (((hy x).mul (hv x)).sub
      ((hasDerivAt_id' x).const_mul (c / Y 0 ^ 2))).const_mul s using 1
    ring
  have hsecond (x : ℝ) : HasDerivAt (fun z ↦ s * (Y z ^ 2 - c / Y 0 ^ 2 * z ^ 2))
      (2 * (s * (Y x * V x - c / Y 0 ^ 2 * x))) x := by
    convert (((hy x).pow 2).sub
      (((hasDerivAt_id' x).pow 2).const_mul (c / Y 0 ^ 2))).const_mul s using 1
    dsimp
    ring
  have hend := zero_min hsecond (fun z ↦ by
    rw [mul_left_comm]
    exact mul_nonneg zero_le_two (sign_of_increasing hfirst (by simp [hz]) hbound z)) t
  linarith only [hend]

end LpStability
