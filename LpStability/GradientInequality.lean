import LpStability.Gradient
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace Gradient

theorem critical (hn : 2 ≤ n) (hL : L.IsSmoothStrictlyConvex)
    (hl : Near L (1/2)) {c : ℝ} (hc : ∀ u, density p L u = c) :
    avg (fun u ↦ defect p L u^2) = 0 := by
  have h0 := hl.origin le_rfl
  have hq := quotient_pos hn h0 p
  obtain ⟨hl',hu⟩ := quotient_bounds (p := p) (m := c) (M := c) hn h0 hL
    (fun u ↦ ⟨(hc u).ge,(hc u).le⟩)
  have he (u) : defect p L u = 0 := by
    rw [defect,hc u,le_antisymm hl' hu,div_self hq.ne',sub_self]
  simp only [he,zero_pow (by decide : (2:ℕ) ≠ 0),avg_const hn]

theorem two_sided (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K L : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → L.IsSmoothStrictlyConvex →
      Near K ρ → Near L ρ → aligned p K L → ∀ {c : ℝ}, (∀ u, density p L u = c) →
      powerMean p (normalized L) = 1 →
      |energy p K - 1| ≤ C * avg (fun u ↦ defect p K u^2) := by
  obtain ⟨A,ρ,hA,hρ,hρ',h⟩ := local_stability hn hp hp'
  let r := (n:ℝ)/p
  let D := (1/2:ℝ)^p * Variation.k p
  let H := |r| * ((4:ℝ)^p)^(r-1)
  have hd : 0 < D := mul_pos (by positivity) (Variation.k_pos hp')
  have hr : r < 0 := div_neg_of_pos_of_neg (by positivity) hp'
  have hh : 0 < H := mul_pos (abs_pos.mpr hr.ne) (by positivity)
  refine ⟨H * max (D*A) A,ρ,by positivity,hρ,hρ',?_⟩
  intro K L hK hL hk hl ha c hc he
  obtain ⟨hw,he'⟩ := h hK hL hk hl ha hc
  have hb := Variation.comparison hn hp' hL (hl.mono hρ') (hk.mono hρ')
  rw [critical hn hL (hl.mono hρ') hc,add_zero,he] at hb
  rw [he] at he'
  have heq : (fun u ↦ (supportOnSphere L u-supportOnSphere K u)^2) =
      fun u ↦ (supportOnSphere K u-supportOnSphere L u)^2 := by funext u; ring
  rw [heq] at hb
  have hg := avg_nn (fun u ↦ sq_nonneg (defect p K u))
  refine (power_lip hr (by positivity : 0 < (4:ℝ)^p)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hp'.le)
      (normalized_bounds (hk.mono hρ') hn hp').1).trans ?_
  rw [mul_assoc H]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [abs_le]
  constructor
  · have hh' := he'.trans (mul_le_mul_of_nonneg_right (le_max_right (D*A) A) hg)
    linarith only [hh']
  · refine (hb.trans (mul_le_mul_of_nonneg_left hw hd.le)).trans ?_
    rw [← mul_assoc D]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hg

/-- The squared Łojasiewicz inequality with exponent 1/2. The second bound
is the estimate of the gradient by the oscillation of the curvature. -/
theorem inequality (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0) :
    ∃ C D ρ : ℝ, 0 < C ∧ 0 < D ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K L : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → L.IsSmoothStrictlyConvex →
      Near K ρ → Near L ρ → aligned p K L → ∀ {c : ℝ}, (∀ u, density p L u = c) →
      powerMean p (normalized L) = 1 →
      |energy p K - 1| ≤ C * avg (fun u ↦ grad p K u^2) ∧
      avg (fun u ↦ grad p K u^2) ≤ D * avg (fun u ↦ defect p K u^2) := by
  obtain ⟨A,ρ,hA,hρ,hρ',h⟩ := two_sided hn hp hp'
  obtain ⟨a,b,ha,hb,hb'⟩ := compare hn hp'
  refine ⟨A/a,b,ρ,by positivity,hb,hρ,hρ',?_⟩
  intro K L hK hL hk hl ha' c hc he
  obtain ⟨hl',hu⟩ := hb' hK (hk.mono hρ')
  refine ⟨(h hK hL hk hl ha' hc he).trans ?_,hu⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_assoc,mul_comm _ a]
  exact mul_le_mul_of_nonneg_left hl' hA.le

theorem lower_bound {A x y : ℝ} (hn : 2 ≤ n) (hp : p < 0) (hx : 0 < x)
    (h : |x ^ ((n:ℝ)/p) - 1| ≤ A * y^2) :
    (1 + A * y^2) ^ (p/(n:ℝ)) ≤ x := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hu := (abs_le.mp h).2
  have he := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx ((n:ℝ)/p))
    (show x^((n:ℝ)/p) ≤ 1+A*y^2 by linarith) (div_neg_of_neg_of_pos hp hn').le
  rwa [← Real.rpow_mul hx.le,div_mul_div_cancel₀ hp.ne,div_self hn'.ne',Real.rpow_one] at he

theorem linear_bound {A x y : ℝ} (hn : 2 ≤ n) (hp : p < 0) (ha : 0 < A)
    (h : (1 + A * y^2) ^ (p/(n:ℝ)) ≤ x) :
    1-x ≤ (-(p/(n:ℝ))*A) * y^2 := by
  have ht := Variation.tangent (div_neg_of_neg_of_pos hp (by positivity : 0 < (n:ℝ)))
    (by positivity : 0 < 1 + A * y^2)
  linarith only [ht,h]

end Gradient
end LpStability

