import LpStability.FirstVariation
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace Gradient
open FirstVariation

/-- The functional on p. 12 divided by its value at the ball. -/
def energy (p : ℝ) (K : ConvexBody (E n)) :=
  powerMean p (normalized K) ^ ((n:ℝ)/p)

def factor (p : ℝ) (K : ConvexBody (E n)) (u : Sphere n) :=
  energy p K * supportOnSphere K u ^ (p-1) / (vol (unitBall n) * powerMean p K)

def grad (p : ℝ) (K : ConvexBody (E n)) (u : Sphere n) :=
  -(factor p K u * defect p K u)

theorem moment_bounds (hk : Near K (1/2)) (hn : 2 ≤ n) (hp : p < 0) :
    (2:ℝ)^p ≤ powerMean p K ∧ powerMean p K ≤ (1/2:ℝ)^p := by
  have h0 := hk.origin le_rfl
  have hm := cont_power h0 p
  constructor
  · exact (avg_const hn _).ge.trans (avg_mono continuous_const hm fun u ↦
      Real.rpow_le_rpow_of_nonpos (supportOnSphere_pos_of_hasOriginInInterior h0 u)
        (hk.bounds le_rfl u).2 hp.le)
  · exact (avg_mono hm continuous_const (fun u ↦
      Real.rpow_le_rpow_of_nonpos (by norm_num) (hk.bounds le_rfl u).1 hp.le)).trans
        (avg_const hn _).le

theorem normalized_bounds (hk : Near K (1/2)) (hn : 2 ≤ n) (hp : p < 0) :
    (4:ℝ)^p ≤ powerMean p (normalized K) ∧ powerMean p (normalized K) ≤ (1/4:ℝ)^p := by
  have h0 := hk.origin le_rfl
  have ha := moment_bounds hk hn hp
  have hb := hk.scales hn
  have hs := scale_pos h0
  rw [normalized_eq,powerMean_smul h0 (scale_pos h0),show (4:ℝ) = 2*2 by norm_num,
    show (1:ℝ)/(2*2) = 1/2*(1/2) by norm_num,Real.mul_rpow (by norm_num) (by norm_num),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  exact ⟨mul_le_mul (Real.rpow_le_rpow_of_nonpos (scale_pos h0) hb.2 hp.le) ha.1
    (by positivity) (by positivity),mul_le_mul (Real.rpow_le_rpow_of_nonpos
      (by norm_num) hb.1 hp.le) ha.2 ((show 0 < (2:ℝ)^p by positivity).le.trans ha.1)
        (by positivity)⟩

theorem factor_bounds (hn : 2 ≤ n) (hp : p < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {K : ConvexBody (E n)}, Near K (1/2) →
    ∀ u, a ≤ factor p K u ∧ factor p K u ≤ b := by
  have hv := vol_unitBall_pos n
  let r := (n:ℝ)/p
  have hr : r < 0 := div_neg_of_pos_of_neg (by positivity) hp
  refine ⟨((1/4:ℝ)^p)^r * (2:ℝ)^(p-1) / (vol (unitBall n) * (1/2:ℝ)^p),
    ((4:ℝ)^p)^r * (1/2:ℝ)^(p-1) / (vol (unitBall n) * (2:ℝ)^p),
    by positivity,by positivity,?_⟩
  intro K hk u
  obtain ⟨hm,hM⟩ := moment_bounds hk hn hp
  obtain ⟨ha,hb⟩ := normalized_bounds hk hn hp
  have hu := supportOnSphere_pos_of_hasOriginInInterior (hk.origin le_rfl) u
  have hp0 := (show 0 < (4:ℝ)^p by positivity).trans_le ha
  have hm0 := (show 0 < (2:ℝ)^p by positivity).trans_le hm
  obtain ⟨hl,hh⟩ := hk.bounds le_rfl u
  unfold factor energy
  exact ⟨div_le_div₀ (by positivity) (mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hp0 hb hr.le)
    (Real.rpow_le_rpow_of_nonpos hu hh (by linarith)) (by positivity) (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left hM hv.le),
    div_le_div₀ (by positivity) (mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (by positivity) ha hr.le)
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by linarith)) (by positivity) (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left hm hv.le)⟩

theorem compare (hn : 2 ≤ n) (hp : p < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex →
    Near K (1/2) →
    a * avg (fun u ↦ defect p K u^2) ≤ avg (fun u ↦ grad p K u^2) ∧
    avg (fun u ↦ grad p K u^2) ≤ b * avg (fun u ↦ defect p K u^2) := by
  obtain ⟨a,b,ha,hb,h⟩ := factor_bounds hn hp
  refine ⟨a^2,b^2,by positivity,by positivity,?_⟩
  intro K hK hk
  have h0 := hk.origin le_rfl
  have hc := defect_cont hn hK h0 p
  have hf : Continuous (factor p K) :=
    (continuous_const.mul (cont_power h0 (p-1))).div_const _
  have hg : Continuous (grad p K) := (hf.mul hc).neg
  rw [← avg_mul,← avg_mul]
  constructor
  · refine avg_mono (continuous_const.mul (hc.pow 2)) (hg.pow 2) fun u ↦ ?_
    rw [grad,neg_sq,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (h hk u).1 _) (sq_nonneg _)
  · refine avg_mono (hg.pow 2) (continuous_const.mul (hc.pow 2)) fun u ↦ ?_
    rw [grad,neg_sq,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.le.trans (h hk u).1)
      (h hk u).2 _) (sq_nonneg _)

theorem power_lip {r a x : ℝ} (hr : r < 0) (ha : 0 < a) (ha' : a ≤ 1) (hx : a ≤ x) :
    |x^r - 1| ≤ |r| * a^(r-1) * |x-1| := by
  have hderiv (t : ℝ) (ht : t ∈ Ici a) :
      HasDerivWithinAt (fun z : ℝ ↦ z^r) (r*t^(r-1)) (Ici a) t :=
    (Real.hasDerivAt_rpow_const (.inl (ha.trans_le (mem_Ici.mp ht)).ne')).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Ici a) : ‖r*t^(r-1)‖ ≤ |r| * a^(r-1) := by
    rw [mem_Ici] at ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (ha.trans_le ht) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht (by linarith))
      (abs_nonneg _)
  simpa only [Real.norm_eq_abs,Real.one_rpow] using
    (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hb (mem_Ici.mpr ha') (mem_Ici.mpr hx)

end Gradient
end LpStability

