import LpStability.Average
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace Variation

theorem tangent (hp : p < 0) {x : ℝ} (hx : 0 < x) : 1 + p*(x-1) ≤ x^p := by
  rw [Real.rpow_def_of_pos hx]
  linarith only [Real.add_one_le_exp (Real.log x * p),
    mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hx) hp.le]

private lemma tangent_at (hp : p < 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y^p - x^p ≤ p * y^(p-1) * (y-x) := by
  have h := mul_le_mul_of_nonneg_right (tangent hp (div_pos hx hy)) (Real.rpow_pos_of_pos hy p).le
  rw [Real.div_rpow hx.le hy.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy p).ne'] at h
  rw [Real.rpow_sub hy,Real.rpow_one]
  field_simp at h ⊢
  linarith

def lip (p : ℝ) := |p-1| * (1/2:ℝ)^((p-1)-1)

theorem lip_pos (hp : p < 0) : 0 < lip p :=
  mul_pos (abs_pos.mpr (by linarith)) (by positivity)

private lemma lipschitz (hp : p < 0) {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |y^(p-1) - x^(p-1)| ≤ lip p * |y-x| := by
  have hderiv (t : ℝ) (ht : t ∈ Ici (1/2:ℝ)) :
      HasDerivWithinAt (fun z : ℝ ↦ z^(p-1)) ((p-1)*t^((p-1)-1)) (Ici (1/2:ℝ)) t :=
    (Real.hasDerivAt_rpow_const (.inl (by rw [mem_Ici] at ht; linarith))).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Ici (1/2:ℝ)) : ‖(p-1)*t^((p-1)-1)‖ ≤ lip p := by
    rw [mem_Ici] at ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < t) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) ht (by linarith))
      (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using (convex_Ici (1/2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hb (mem_Ici.mpr hx) (mem_Ici.mpr hy)

def k (p : ℝ) := |p| * (lip p + (1/2:ℝ)^(p-1))

theorem k_pos (hp : p < 0) : 0 < k p :=
  mul_pos (abs_pos.mpr hp.ne) (add_pos (lip_pos hp) (by positivity))

theorem pointwise (hp : p < 0) {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y)
    (g : ℝ) :
    y^p - x^p - p * ((y-x) * (x^(p-1) * (1+g))) ≤
      k p * ((x-y)^2 + g^2) := by
  have hx' : 0 < x := by linarith
  have ht := tangent_at hp hx' (by linarith : 0 < y)
  have he : |(y^(p-1)-x^(p-1))*(y-x)| ≤ lip p * (x-y)^2 := by
    rw [abs_mul]
    convert mul_le_mul_of_nonneg_right (lipschitz hp hx hy) (abs_nonneg (y-x)) using 1
    rw [mul_assoc, ← sq, sq_abs]; ring
  have hf : |x^(p-1)*((y-x)*g)| ≤ (1/2:ℝ)^(p-1) * ((x-y)^2+g^2) := by
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx' _)]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith))
      ?_ (abs_nonneg _) (by positivity)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((x-y)+g),sq_nonneg ((x-y)-g)]
  have he' := (le_abs_self _).trans ((abs_mul p _).le.trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg p)))
  have hf' := (neg_le_abs _).trans ((abs_mul p _).le.trans
    (mul_le_mul_of_nonneg_left hf (abs_nonneg p)))
  unfold k
  linarith only [ht,he',hf',mul_nonneg (mul_nonneg (abs_nonneg p) (lip_pos hp).le) (sq_nonneg g)]

end Variation

end LpStability

