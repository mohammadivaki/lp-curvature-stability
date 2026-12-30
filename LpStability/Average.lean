import LpStability.Basic
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

variable {f g : Sphere n → ℝ}

theorem sphere_int (hf : Continuous f) : Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem avg_mono (hf : Continuous f) (hg : Continuous g) (h : ∀ u, f u ≤ g u) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (integral_mono (sphere_int hf) (sphere_int hg) h) measureReal_nonneg

theorem avg_mul (a : ℝ) (f : Sphere n → ℝ) :
    avg (fun u ↦ a * f u) = a * avg f := by
  rw [avg, integral_const_mul, avg, mul_div_assoc]

theorem avg_add (hf : Continuous f) (hg : Continuous g) :
    avg (fun u ↦ f u + g u) = avg f + avg g := by
  rw [avg, integral_add (sphere_int hf) (sphere_int hg), add_div]; rfl

theorem avg_sub (hf : Continuous f) (hg : Continuous g) :
    avg (fun u ↦ f u - g u) = avg f - avg g := by
  rw [avg, integral_sub (sphere_int hf) (sphere_int hg), sub_div]; rfl

theorem avg_const (hn : 2 ≤ n) (a : ℝ) : avg (fun _ : Sphere n ↦ a) = a := by
  rw [avg, integral_const, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _
    (sphereMeasure_real_univ_pos (by omega)).ne']

theorem avg_nn (h : ∀ u, 0 ≤ f u) : 0 ≤ avg f :=
  div_nonneg (integral_nonneg h) measureReal_nonneg

theorem cont_power (h0 : HasOriginInInterior K) (q : ℝ) :
    Continuous (fun u ↦ supportOnSphere K u ^ q) :=
  (continuous_supportOnSphere K).rpow_const fun u ↦
    Or.inl (supportOnSphere_pos_of_hasOriginInInterior h0 u).ne'

theorem powerMean_nn (h0 : HasOriginInInterior K) (q : ℝ) : 0 ≤ powerMean q K :=
  avg_nn fun u ↦ Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior h0 u).le _

end LpStability

