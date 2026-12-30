import LpStability.Bounds

/-!
# The radius in Theorem 3.4

The Cauchy–Schwarz identity of p. 10 compares the normalized reciprocal
support function with the constant one. Symmetry gives h ≤ D/2.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

namespace Symmetric

variable {n : ℕ} {K : ConvexBody (E n)} {ε : ℝ}


theorem support_half (hs : IsOriginSymmetric K) (u : Sphere n) :
    supportOnSphere K u ≤ diam (K : Set (E n)) / 2 := by
  obtain ⟨x,hx,hxu⟩ := exists_mem_supportFn_eq K u.val
  have hd := dist_le_diam_of_mem K.isCompact.isBounded hx (hs x hx)
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ x,norm_smul,
    Real.norm_of_nonneg (by norm_num)] at hd
  rw [supportOnSphere,← hxu]
  have h := real_inner_le_norm x u.val
  rw [norm_eq_of_mem_sphere u,mul_one] at h
  linarith

def reciprocal (K : ConvexBody (E n)) (u : Sphere n) := (supportOnSphere K u)⁻¹

theorem rec_cont (h0 : HasOriginInInterior K) : Continuous (reciprocal K) :=
  (continuous_supportOnSphere K).inv₀ (fun x =>
    (supportOnSphere_pos_of_hasOriginInInterior h0 x).ne')

theorem rec_avg (K : ConvexBody (E n)) :
    avg (reciprocal K) = powerMean (-1) K := by
  unfold reciprocal
  simp [powerMean,Real.rpow_neg_one]

theorem rec_sq (K : ConvexBody (E n)) :
    avg (fun x => reciprocal K x ^ 2) = powerMean (-2) K := by
  simp [reciprocal,powerMean,show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num,
    Real.rpow_neg_natCast,inv_pow]

theorem square_bound (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (hv : vol K = vol (unitBall n)) :
    avg (fun x => reciprocal K x ^ 2) ≤ 1 := by
  rw [rec_sq]
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  exact symm_neg hn h0 hs hv (by linarith) (by norm_num)

private theorem cauchy_identity (hn : 2 ≤ n) (h0 : HasOriginInInterior K) {r : ℝ}
    (hr : r^2 * avg (fun x => reciprocal K x ^ 2) = 1) :
    avg (fun x => (r * reciprocal K x - 1)^2) = 2 - 2 * r * avg (reciprocal K) := by
  have h := rec_cont h0
  have he (x : Sphere n) : (r * reciprocal K x - 1)^2 =
      r^2 * reciprocal K x ^ 2 - 2 * r * reciprocal K x + 1 := by ring
  simp only [he]
  rw [avg_add (by fun_prop) continuous_const,avg_const hn,
    avg_sub (f := fun x => r^2 * reciprocal K x ^ 2)
      (g := fun x => 2 * r * reciprocal K x) (by fun_prop) (by fun_prop),
    avg_mul,avg_mul,hr]
  ring


theorem radius (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (hv : vol K = vol (unitBall n)) (hw : 1 - ε ≤ powerMean (-1) K)
    (he : 0 ≤ ε) (he' : ε < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ (1-ε)⁻¹ ∧ delta K r ≤ diam (K : Set (E n)) * Real.sqrt ε := by
  let q := avg (fun x => reciprocal K x ^ 2)
  have hp : 0 < q := by
    unfold q
    rw [rec_sq]
    exact Negative.pos (by omega) (-2) h0
  have hq : q ≤ 1 := square_bound hn h0 hs hv
  let r := (Real.sqrt q)⁻¹
  have hr : r ^ 2 * q = 1 := by
    rw [show r = (Real.sqrt q)⁻¹ from rfl,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hr1 : 1 ≤ r :=
    one_le_inv₀ (Real.sqrt_pos.mpr hp) |>.mpr (Real.sqrt_le_one.mpr hq)
  have hcs := cauchy_identity hn h0 hr
  have hn0 := avg_nn (f := fun x => (r * reciprocal K x - 1)^2) (fun _ => sq_nonneg _)
  have hm : 1 - ε ≤ avg (reciprocal K) := (rec_avg K).symm ▸ hw
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ r by linarith)
  refine ⟨r, hr1, ?_, ?_⟩
  · rw [← one_div,le_div_iff₀ (by linarith)]
    linarith
  have hδ : avg (fun x => (r * reciprocal K x - 1)^2) ≤ 2 * ε := by
    nlinarith
  let D := diam (K : Set (E n))
  have hd : 0 ≤ D := diam_nonneg
  have hle : avg (fun x => (supportOnSphere K x - r)^2) ≤
      avg (fun x => (D/2)^2 * (r * reciprocal K x - 1)^2) := by
    have hc := continuous_supportOnSphere K
    have hc' := rec_cont h0
    refine avg_mono (by fun_prop) (by fun_prop) fun u => ?_
    have hu := supportOnSphere_pos_of_hasOriginInInterior h0 u
    have hu' : supportOnSphere K u ≤ D / 2 := support_half hs u
    calc
      _ = supportOnSphere K u ^ 2 * (r * reciprocal K u - 1)^2 := by
        unfold reciprocal
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hu' 2) (sq_nonneg _)
  rw [avg_mul] at hle
  change Real.sqrt _ ≤ D * Real.sqrt ε
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt he]
  exact ⟨by positivity, hle.trans ((mul_le_mul_of_nonneg_left hδ (sq_nonneg _)).trans
    (by nlinarith [mul_nonneg (sq_nonneg D) he]))⟩

end Symmetric
end LpStability
