import PaperLib.Geometry.Convex.MixedVolume.SmoothBilinear
import LpStability.Pair

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


open ConvexBody
namespace Mixed

variable {d : ℕ} {P Q : Body d}

def mass (P Q : Body d) (X : Fin d → Body d) : ℝ :=
  funMixedVolume (fun u ↦ (supportOnSphere P u - supportOnSphere Q u)^2)
    (Fin.cons (unitBall (d+2)) X) / vol (unitBall (d+2))

private theorem cs {f : Sphere n → ℝ} (hf : Continuous f)
    (X : Fin (n-1) → ConvexBody (E n)) :
    funMixedVolume f X ^ 2 ≤
      funMixedVolume (fun u ↦ f u ^ 2) X * funMixedVolume (fun _ ↦ 1) X := by
  let μ := mixedAreaMeasure X
  have hi {g : Sphere n → ℝ} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let a := ∫ u, f u ∂μ
  let b := ∫ _ : Sphere n, (1:ℝ) ∂μ
  have hb : 0 ≤ b := integral_nonneg fun _ ↦ zero_le_one
  have he : a^2 ≤ (∫ u, f u ^ 2 ∂μ) * b := by
    rcases hb.eq_or_lt with h|h
    · have hμ : μ = 0 := by
        rw [show b = μ.real univ by simp [b]] at h
        exact Measure.measure_univ_eq_zero.mp
          ((ENNReal.toReal_eq_zero_iff _).mp h.symm |>.resolve_right (measure_ne_top μ _))
      simp [a,b,hμ]
    have hn : 0 ≤ ∫ u, b^2 * f u^2 - (2*b*a) * f u + a^2 * 1 ∂μ :=
      integral_nonneg fun u ↦ by
        change 0 ≤ b^2 * f u^2 - 2*b*a * f u + a^2 * 1
        nlinarith only [sq_nonneg (b*f u-a)]
    have h1 : Integrable (fun u ↦ b^2 * f u^2) μ := hi (continuous_const.mul (hf.pow 2))
    have h2 : Integrable (fun u ↦ 2*b*a * f u) μ := hi (continuous_const.mul hf)
    have h3 : Integrable (fun u ↦ b^2 * f u^2 - 2*b*a * f u) μ := h1.sub h2
    rw [integral_add h3 (integrable_const _),integral_sub h1 h2,
      integral_const_mul,integral_const_mul,integral_const_mul] at hn
    apply le_of_mul_le_mul_left _ h
    change 0 ≤ b^2 * _ - 2*b*a*a + a^2*b at hn
    linarith
  simp only [funMixedVolume_def]
  convert mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ)⁻¹) using 1 <;> dsimp only [a,b,μ] <;> ring

private theorem mixed_comm (hP : P.IsC2Plus) (hQ : Q.IsC2Plus)
    (X : Fin d → Body d) : mixedVolume (Fin.cons P (Fin.cons Q X)) =
      mixedVolume (Fin.cons Q (Fin.cons P X)) := by
  let hn : 2 ≤ d+2 := by omega
  rw [← afTuple_eq_cons_cons,← afTuple_eq_cons_cons,
    ← mixedC2BilinForm_apply_innerSupportFun hn X hP hQ,
    ← mixedC2BilinForm_apply_innerSupportFun hn X hQ hP]
  exact (mixedC2BilinForm_isSymm hn X).eq _ _

private theorem mixed_bound (hp : Near P (1/2)) (X : Fin (d+1) → Body d) :
    mixedVolume (Fin.cons P X) ≤ 2 * mixedVolume (Fin.cons (unitBall (d+2)) X) := by
  rw [← consBody_eq_finCons,← funMixedVolume_innerSupportFun (by omega)]
  have he := funMixedVolume_mono (C := X)
    ((continuous_supportOnSphere P).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const (2:ℝ))
    (fun u ↦ (hp.bounds le_rfl u).2)
  rw [funMixedVolume_const (by omega),consBody_eq_finCons] at he
  exact he

private theorem diag_bound (hP : P.IsC2Plus) (hp : Near P (1/2)) (X : Fin d → Body d) :
    mixedVolume (Fin.cons P (Fin.cons P X)) ≤
      4 * mixedVolume (Fin.cons (unitBall (d+2)) (Fin.cons (unitBall (d+2)) X)) := by
  have hb : (unitBall (d+2)).IsC2Plus := isC2Plus_closedUnitBall _
  have h := mixed_bound hp (Fin.cons P X)
  rw [mixed_comm hb hP] at h
  linarith only [h,mixed_bound hp (Fin.cons (unitBall (d+2)) X)]

private theorem cons_tail (P : Body d) (X : Fin d → Body d) :
    consTail P X = Fin.cons P X := by
  ext i : 1
  cases i using Fin.cases with
  | zero => simp [consTail_def,Fin.cons_zero]
  | succ i =>
    simp [consTail_def,Fin.cons_succ]

theorem mass_nonneg (P Q : Body d) (X : Fin d → Body d) : 0 ≤ mass P Q X :=
  div_nonneg (funMixedVolume_nonneg _ (fun _ ↦ sq_nonneg _)) (vol_unitBall_pos _).le

/-- Aleksandrov--Fenchel and the Cauchy--Schwarz inequality give a
nonnegative quadratic form for every mixed tuple, including degenerate ones. -/
theorem pair_le_mass (hP : P.IsC2Plus) (hQ : Q.IsC2Plus)
    (hp : Near P (1/2)) (hq : Near Q (1/2)) (X : Fin d → Body d) :
    pair P Q X ≤ mass P Q X := by
  let B := unitBall (d+2)
  have hb : B.IsC2Plus := isC2Plus_closedUnitBall _
  let hn : 2 ≤ d+2 := by omega
  let w : homogC2Submodule (d+2) :=
    ⟨P.innerSupportFun-Q.innerSupportFun,sub_mem hP.innerSupportFun_mem_homogC2Submodule
      hQ.innerSupportFun_mem_homogC2Submodule⟩
  let M := mixedVolume (Fin.cons B (Fin.cons B X))
  have hm : 0 ≤ M := mixedVolume_nonneg _
  rcases hm.eq_or_lt with he|he
  · apply le_trans _ (mass_nonneg P Q X)
    apply div_nonpos_of_nonpos_of_nonneg _ (vol_unitBall_pos _).le
    unfold M B at he
    linarith only [he,diag_bound hP hp X,diag_bound hQ hq X,
      mixedVolume_nonneg (Fin.cons P (Fin.cons Q X))]
  have haf := mixedC2BilinForm_mul_self_le_sq_innerSupportFun hn X w hb
  rw [mixedC2BilinForm_apply_sub_sub hn X w w P Q P Q rfl rfl,
    mixedC2BilinForm_apply_innerSupportFun hn X hb hb,
    mixedC2BilinForm_apply_right_innerSupportFun hn X w hb,
    cons_tail] at haf
  simp only [afTuple_eq_cons_cons,mixed_comm hQ hP X] at haf
  have hw : Continuous (fun u : Sphere (d+2) ↦ w.val u.val) :=
    (continuous_supportOnSphere P).sub (continuous_supportOnSphere Q)
  have hc := cs hw (Fin.cons B X)
  rw [funMixedVolume_const (by omega),one_mul,consBody_eq_finCons] at hc
  apply div_le_div_of_nonneg_right _ (vol_unitBall_pos _).le
  apply le_of_mul_le_mul_right _ he
  convert haf.trans hc using 1
  · ring
  · rfl

end Mixed
end LpStability

