import LpStability.Variation
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


/-- The factor left in the first variation after division by the nonzero
power and volume factors. -/
def gradientTerm (p : ℝ) (K : ConvexBody (E n)) (u : Sphere n) :=
  supportOnSphere K u ^ (p-1) * defect p K u

theorem gradientTerm_eq (h0 : HasOriginInInterior K) (p : ℝ) (u : Sphere n) :
    gradientTerm p K u = (K.gaussCurvature u)⁻¹ / quotient p K -
      supportOnSphere K u ^ (p-1) := by
  have hh := supportOnSphere_pos_of_hasOriginInInterior h0 u
  rw [gradientTerm,defect,density,mul_sub,mul_one,← mul_div_assoc,← mul_assoc,← Real.rpow_add hh,
    show p-1+(1-p) = 0 by ring,Real.rpow_zero,one_mul]

theorem defect_sq (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (p : ℝ) :
    avg (fun u ↦ defect p K u ^ 2) ≤ (ratio p K - 1)^2 := by
  have h : avg (fun u ↦ defect p K u^2) ≤ avg (fun _ : Sphere n ↦ (ratio p K - 1)^2) := by
    refine avg_mono ((defect_cont hn hK h0 p).pow _) continuous_const (fun u ↦ ?_)
    rw [← sq_abs (defect p K u)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((defect_le hn hK h0 p).2 u) 2
  rwa [avg_const hn] at h

theorem density_error (hn : 2 ≤ n) (hp : p < 0) (hk : Near K (1/2)) :
    avg (fun u ↦ (density p K u - quotient p K)^2) ≤
      ((2:ℝ)^n / (2:ℝ)^p)^2 * avg (fun u ↦ defect p K u^2) := by
  have hq := quotient_pos hn (hk.origin le_rfl) p
  have he : (fun u ↦ (density p K u - quotient p K)^2) =
      fun u ↦ quotient p K^2 * defect p K u^2 := by
    funext u
    rw [← mul_pow,defect,mul_sub,mul_div_cancel₀ _ hq.ne',mul_one]
  rw [he,avg_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le (hk.quotient_upper hn hp) 2)
    (avg_nn fun _ ↦ sq_nonneg _)

/-- The second gradient inequality on the slice through a constant-density
body. We use the squared form and retain the factor h^(1-p), which is
uniformly bounded above and below in this neighborhood. -/
theorem local_stability (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K L : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → L.IsSmoothStrictlyConvex →
      Near K ρ → Near L ρ → aligned p K L → ∀ {c : ℝ}, (∀ u, density p L u = c) →
      let G := avg (fun u ↦ defect p K u^2)
      avg (fun u ↦ (supportOnSphere K u-supportOnSphere L u)^2) ≤ C * G ∧
      powerMean p (normalized L) - powerMean p (normalized K) ≤ C * G := by
  obtain ⟨A,ρ,hA,hρ,hρ',hinv⟩ := inverse_estimate hn hp hp'
  let B := A * ((2:ℝ)^n / (2:ℝ)^p)^2
  let D := (1/2:ℝ)^p * Variation.k p
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < D := mul_pos (by positivity) (Variation.k_pos hp')
  refine ⟨max B (D * (B+1)),ρ,lt_max_of_lt_left hb,hρ,hρ',?_⟩
  intro K L hK hL hk hl ha c he G
  have hg : 0 ≤ G := avg_nn fun _ ↦ sq_nonneg _
  have hw : avg (fun u ↦ (supportOnSphere K u-supportOnSphere L u)^2) ≤ B * G := by
    refine (hinv hK hL hk hl ha he (quotient p K)).trans ?_
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (density_error hn hp' (hk.mono hρ')) hA.le
  refine ⟨hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg),?_⟩
  refine (Variation.comparison hn hp' hK (hk.mono hρ') (hl.mono hρ')).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hg)
  rw [mul_assoc D,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) hd.le

end LpStability

