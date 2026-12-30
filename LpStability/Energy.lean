import LpStability.InverseEstimate
import LpStability.Bounds
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


def quotient (p : ℝ) (K : ConvexBody (E n)) :=
  (vol K / vol (unitBall n)) / powerMean p K

theorem quotient_pos (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (p : ℝ) :
    0 < quotient p K :=
  div_pos (div_pos (vol_pos_of_hasOriginInInterior h0) (vol_unitBall_pos n))
    (Negative.pos (by omega) _ h0)

theorem quotient_bounds (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    {m M : ℝ} (hd : ∀ u, m ≤ density p K u ∧ density p K u ≤ M) :
    m ≤ quotient p K ∧ quotient p K ≤ M := by
  have ha := Negative.pos (by omega) p h0
  rw [quotient,le_div_iff₀ ha,div_le_iff₀ ha]
  exact moment_bounds hn h0 (has_curvature hn hK.isC2Plus) hd

theorem powerMean_smul {t : ℝ} (h0 : HasOriginInInterior K) (ht : 0 < t) (p : ℝ) :
    powerMean p (t • K) = t^p * powerMean p K := by
  rw [powerMean,powerMean,← avg_mul]
  congr 1; funext u
  rw [supportOnSphere_smul_body _ ht.le, Real.mul_rpow ht.le
    (supportOnSphere_pos_of_hasOriginInInterior h0 u).le]

theorem scale_pow (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    scale K ^ n = vol (unitBall n) / vol K := by
  rw [scale,one_div,Real.rpow_inv_natCast_pow
    (div_pos (vol_unitBall_pos n) (vol_pos_of_hasOriginInInterior h0)).le (by omega)]

theorem Near.volumes (hk : Near K (1/2)) :
    (1/2:ℝ)^n * vol (unitBall n) ≤ vol K ∧ vol K ≤ (2:ℝ)^n * vol (unitBall n) := by
  rw [← vol_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    ← vol_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · apply vol_mono
    apply le_iff_supportOnSphere_le.mpr
    intro u
    rw [supportOnSphere_smul_body _ (by norm_num), supportOnSphere_unitBall,mul_one]
    exact (hk.bounds le_rfl u).1
  · apply vol_mono
    apply le_iff_supportOnSphere_le.mpr
    intro u
    rw [supportOnSphere_smul_body _ (by norm_num), supportOnSphere_unitBall,mul_one]
    exact (hk.bounds le_rfl u).2

theorem Near.scales (hk : Near K (1/2)) (hn : 2 ≤ n) : 1/2 ≤ scale K ∧ scale K ≤ 2 := by
  have h0 := hk.origin le_rfl
  have hv := vol_pos_of_hasOriginInInterior h0
  have ht := scale_pos h0
  constructor
  · apply le_of_pow_le_pow_left₀ (n := n) (by omega) ht.le
    rw [scale_pow hn h0,le_div_iff₀ hv]
    refine (mul_le_mul_of_nonneg_left hk.volumes.2 (by positivity : 0 ≤ (1/2:ℝ)^n)).trans ?_
    rw [← mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul]
  · apply le_of_pow_le_pow_left₀ (n := n) (by omega) (by norm_num)
    rw [scale_pow hn h0,div_le_iff₀ hv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk.volumes.1 (by positivity : 0 ≤ (2:ℝ)^n))
    rw [← mul_assoc,← mul_pow,one_div,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul]

theorem Near.diam_normalized (hk : Near K (1/2)) (hn : 2 ≤ n) :
    diam (normalized K : Set (E n)) ≤ 8 := by
  have ho := hk.origin le_rfl
  have h : (normalized K : Set (E n)) ⊆ closedBall 0 4 := by
    apply (subset_closedBall_iff_supportOnSphere_le (by norm_num : (0:ℝ) ≤ 4)).mpr
    intro u
    rw [normalized_eq,supportOnSphere_smul_body _ (scale_pos ho).le]
    exact (mul_le_mul (hk.scales hn).2 (hk.bounds le_rfl u).2
      (supportOnSphere_pos_of_hasOriginInInterior ho u).le (by norm_num)).trans (by norm_num)
  exact (diam_mono h isBounded_closedBall).trans
    ((diam_closedBall (by norm_num)).trans (by norm_num))

theorem Near.quotient_upper (hk : Near K (1/2)) (hn : 2 ≤ n) (hp : p < 0) :
    quotient p K ≤ (2:ℝ)^n / (2:ℝ)^p := by
  have h0 := hk.origin le_rfl
  have hA : (2:ℝ)^p ≤ powerMean p K := by
    have := avg_mono (continuous_const (y := (2:ℝ)^p)) (cont_power h0 p)
      (fun u ↦ Real.rpow_le_rpow_of_nonpos (supportOnSphere_pos_of_hasOriginInInterior h0 u)
        (hk.bounds le_rfl u).2 hp.le)
    rwa [avg_const hn] at this
  exact div_le_div₀ (by positivity) ((div_le_iff₀ (vol_unitBall_pos n)).mpr hk.volumes.2)
    (by positivity) hA

def defect (p : ℝ) (K : ConvexBody (E n)) (u : Sphere n) :=
  density p K u / quotient p K - 1

theorem defect_cont (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (p : ℝ) : Continuous (defect p K) :=
  ((density_cont hn hK.isC2Plus h0 p).div_const _).sub continuous_const

theorem defect_le (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (p : ℝ) : 1 ≤ ratio p K ∧ ∀ u, |defect p K u| ≤ ratio p K - 1 := by
  obtain ⟨m,M,hm,hmM,hd,he⟩ := ratio_bounds hn hK h0 p
  obtain ⟨hb,hb'⟩ := quotient_bounds hn h0 hK hd
  rw [he]
  refine ⟨(one_le_div hm).mpr hmM,fun u ↦ ?_⟩
  have hh : |density p K u - quotient p K| ≤ M-m := by
    rw [abs_le]
    constructor <;> linarith [(hd u).1,(hd u).2]
  have hq := quotient_pos hn h0 p
  rw [defect, div_sub_one hq.ne',abs_div,abs_of_pos hq,div_sub_one hm.ne']
  exact div_le_div₀ (sub_nonneg.mpr hmM) hh hm hb

end LpStability

