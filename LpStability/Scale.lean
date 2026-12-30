import LpStability.Curvature
import LpStability.Average
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

variable {f : PosContSphere n} {m M t : ℝ}

def CurvatureBounds (K : ConvexBody (E n)) (f : PosContSphere n) (p m M : ℝ) : Prop :=
  ∀ u, m ≤ supportOnSphere K u ^ (1-p) * f u ∧ supportOnSphere K u ^ (1-p) * f u ≤ M

def scale (K : ConvexBody (E n)) : ℝ := (vol (unitBall n) / vol K) ^ (1 / (n:ℝ))

theorem scale_pos (h0 : HasOriginInInterior K) : 0 < scale K :=
  Real.rpow_pos_of_pos (div_pos (vol_unitBall_pos n) (vol_pos_of_hasOriginInInterior h0)) _

theorem normalized_eq (K : ConvexBody (E n)) : normalized K = scale K • K := rfl

theorem normalized_vol (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    vol (normalized K) = vol (unitBall n) := by
  have h := vol_pos_of_hasOriginInInterior h0
  rw [normalized_eq,vol_smul_of_nonneg (scale_pos h0).le,scale,one_div,
    Real.rpow_inv_natCast_pow (div_pos (vol_unitBall_pos n) h).le (by omega),
    div_mul_cancel₀ _ h.ne']

theorem normalized_origin (h0 : HasOriginInInterior K) : HasOriginInInterior (normalized K) :=
  hasOriginInInterior_smul (scale_pos h0) h0

theorem normalized_symm (h : IsOriginSymmetric K) : IsOriginSymmetric (normalized K) := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨-y, h y hy, smul_neg _ _⟩

def rescaled (f : PosContSphere n) (ht : 0 < t) : PosContSphere n :=
  ⟨fun u ↦ t^(n-1) * f u, continuous_const.mul f.continuous,
    fun u ↦ mul_pos (pow_pos ht _) (f.pos u)⟩

theorem scale_curvature (hn : 2 ≤ n) (ht : 0 < t)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) :
    (mixedVolumeContext hn).HasCurvatureFn (t • K) (rescaled f ht) := by
  apply hasCurvatureFn_of_areaMeasure_eq hn
  rw [areaMeasure_top_smul (by omega) ht.le,areaMeasure_eq_withDensity_of_hasCurvatureFn hn hf,
    ← withDensity_smul _ f.continuous.measurable.ennreal_ofReal]
  congr 1; funext u
  exact (ENNReal.ofReal_mul (pow_pos ht (n-1)).le).symm

theorem normalize_bounds (hn : 2 ≤ n) (h0 : HasOriginInInterior K)
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) (h : CurvatureBounds K f p m M)
    (hm : 0 < m) (hmM : m ≤ M) :
    ∃ (g : PosContSphere n) (a b : ℝ),
      (mixedVolumeContext hn).HasCurvatureFn (normalized K) g ∧
      0 < a ∧ a ≤ b ∧ CurvatureBounds (normalized K) g p a b ∧ b/a = M/m := by
  have ht := scale_pos h0
  let c := scale K ^ (1-p) * scale K ^ (n-1)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos ht _) (pow_pos ht _)
  refine ⟨_,c*m,c*M,scale_curvature hn ht hf,mul_pos hc hm,
    mul_le_mul_of_nonneg_left hmM hc.le,?_,mul_div_mul_left _ _ hc.ne'⟩
  intro u
  rw [normalized_eq,supportOnSphere_smul_body _ ht.le,
    Real.mul_rpow ht.le (supportOnSphere_pos_of_hasOriginInInterior h0 u).le]
  change c*m ≤ _ * (scale K ^ (n-1) * f u) ∧ _ * (scale K ^ (n-1) * f u) ≤ c*M
  rw [mul_mul_mul_comm]
  exact ⟨mul_le_mul_of_nonneg_left (h u).1 hc.le,mul_le_mul_of_nonneg_left (h u).2 hc.le⟩

theorem symmetric_center (h0 : HasOriginInInterior K) (h : IsOriginSymmetric K) (p : ℝ) :
    IsCenter p K 0 := by
  refine ⟨h0,?_⟩
  rw [neg_zero, translate_zero]
  exact satisfiesCentroidCond_of_even_symmetric p (fun _ ↦ rfl) h

end LpStability

