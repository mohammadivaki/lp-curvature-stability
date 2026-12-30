import Papers.arxiv_2408_06172.Background
import LpStability.Basic
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

/-- The area density in the Gauss parametrization. -/
theorem continuous_reciprocal (hn : 2 ≤ n) (hK : K.IsC2Plus) :
    Continuous (fun u : Sphere n ↦ (K.gaussCurvature u)⁻¹) := by
  cases n with
  | zero => omega
  | succ d =>
    exact (Papers.arxiv_2408_06172.continuous_gaussCurvature hK).inv₀
      (fun u ↦ (hK.gaussCurvature_pos u).ne')

def curvatureFn (hn : 2 ≤ n) (hK : K.IsC2Plus) : PosContSphere n :=
  ⟨_,continuous_reciprocal hn hK,fun u ↦ inv_pos.mpr (hK.gaussCurvature_pos u)⟩

theorem has_curvature (hn : 2 ≤ n) (hK : K.IsC2Plus) :
    (mixedVolumeContext hn).HasCurvatureFn K (curvatureFn hn hK) := by
  apply hasCurvatureFn_of_areaMeasure_eq hn
  have ha : ConvexBody.areaMeasure (n - 1) K =
      ConvexBody.mixedAreaMeasure (fun _ : Fin (n - 1) => K) := by
    rw [ConvexBody.areaMeasure_def]
    congr 1; funext i; simp [i.isLt]
  rw [ha,ConvexBody.mixedAreaMeasure_eq_withDensity_of_isC2Plus (by omega) (fun _ ↦ hK)]
  change (sphereMeasure n).withDensity _ = _
  congr 1
  funext u
  change ENNReal.ofReal (LinearMap.mixedDiscriminant (fun _ ↦
    ConvexBody.tangentialHessian K.innerSupportFun u.val)) = ENNReal.ofReal (K.gaussCurvature u)⁻¹
  rw [LinearMap.mixedDiscriminant_const,ConvexBody.gaussCurvature_def,inv_inv]

theorem density_pos (hK : K.IsC2Plus) (h0 : HasOriginInInterior K) (p : ℝ) (u : Sphere n) :
    0 < density p K u :=
  mul_pos (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 u) _)
    (inv_pos.mpr (hK.gaussCurvature_pos u))

theorem density_cont (hn : 2 ≤ n) (hK : K.IsC2Plus) (h0 : HasOriginInInterior K) (p : ℝ) :
    Continuous (density p K) :=
  ((continuous_supportOnSphere K).rpow_const (fun u ↦
    Or.inl (supportOnSphere_pos_of_hasOriginInInterior h0 u).ne')).mul (continuous_reciprocal hn hK)

theorem sphere_nonempty (hn : 2 ≤ n) : Nonempty (Sphere n) := by
  let i : Fin n := ⟨0,by omega⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  exact ⟨⟨b i,mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 i)⟩⟩

theorem ratio_bounds (hn : 2 ≤ n) (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (p : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ (∀ u, m ≤ density p K u ∧ density p K u ≤ M) ∧
      ratio p K = M/m := by
  have := sphere_nonempty hn
  have hc := density_cont hn hK.isC2Plus h0 p
  obtain ⟨u,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨v,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have lo : ∀ x, density p K u ≤ density p K x := fun x ↦ hu.2 (mem_univ x)
  have hi : ∀ x, density p K x ≤ density p K v := fun x ↦ hv.2 (mem_univ x)
  refine ⟨_,_,density_pos hK.isC2Plus h0 p u,lo v,fun x ↦ ⟨lo x,hi x⟩,?_⟩
  rw [ratio,ciSup_eq_of_forall_le_of_forall_lt_exists_gt hi
    (fun _ h ↦ ⟨v,h⟩),ciInf_eq_of_forall_ge_of_forall_gt_exists_lt lo (fun _ h ↦ ⟨u,h⟩)]

end LpStability

