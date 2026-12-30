import LpStability.Pair
import LpStability.UrysohnMixed

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix
open Papers.arxiv_2408_06172 CurvatureImageIterations

namespace LpStability.LowModes

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n d : ℕ}

private theorem pair_trace {L : ConvexBody (E n)} (hn : 2 ≤ n) (K : ConvexBody (E n)) (hL : L.IsC2Plus) :
    (n:ℝ) * mixedQuermassintegral (n-2) K L =
      ∫ x : Sphere n, supportOnSphere K x *
        ((1 / ((n:ℝ)-1)) * LinearMap.trace ℝ (ℝ ∙ x.val)ᗮ
          (tangentialHessian L.innerSupportFun x.val)) ∂sphereMeasure n := by
  let T : Fin n → ConvexBody (E n) :=
    fun r => if r.val = 0 then K else if r.val = 1 then L else closedUnitBall _
  have hn' : 1 ≤ n := by omega
  have hp : mixedQuermassintegral (n-2) K L = mixedVolume T := by
    rw [mixedQuermassintegral_def]
    congr 1
    funext r
    dsimp only [T]
    split_ifs <;> first | rfl | omega
  rw [hp,mixedVolume_eq_integral_of_isC2Plus hn' fun r hr => by
    dsimp only [T]
    split_ifs with h
    · exact (hr h).elim
    · exact hL
    · exact isC2Plus_closedUnitBall n]
  rw [← mul_assoc,mul_one_div_cancel (by exact_mod_cast (show n ≠ 0 by omega)),one_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [T]
  simp only [↓reduceIte,supportOnSphere_eq_innerSupportFun]
  have hdim := finrank_orth_span_sphere hn' x
  have hdim' : (Module.finrank ℝ (ℝ ∙ x.val)ᗮ : ℝ) = (n:ℝ)-1 := by
    rw [hdim,Nat.cast_sub hn',Nat.cast_one]
  rw [← hdim',← LinearMap.mixedDiscriminant_if_zero_id (by omega)]
  congr 2
  funext j
  have hj : (tailIdx hn' x j).val ≠ 0 := by rw [val_tailIdx]; omega
  simp only [hj,↓reduceIte]
  by_cases hj0 : j.val = 0 <;> simp [hj0,tangentialHessian_closedUnitBall]


private theorem trace_formula {K : ConvexBody (E (n+1))} (hK : K.IsC2Plus)
    (x : Sphere (n+1)) :
    LinearMap.trace ℝ (ℝ ∙ x.val)ᗮ (tangentialHessian K.innerSupportFun x.val) =
      laplaceBeltrami (𝓡 n) (supportOnSphere K) x + (n:ℝ) * supportOnSphere K x := by
  have hdim_T : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    (TauCeti.sphereTangentEquiv x).toLinearEquiv.finrank_eq.trans
      (finrank_orth_span_sphere (Nat.le_add_left 1 n) x)
  let b0 : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) ℝ
      (TangentSpace (𝓡 n) x) := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) := b0.reindex (finCongr hdim_T)
  let b' : OrthonormalBasis (Fin n) ℝ (ℝ ∙ x.val)ᗮ := b.map (TauCeti.sphereTangentEquiv x)

  rw [LinearMap.trace_eq_matrix_trace _ b'.toBasis, Matrix.trace,
    laplaceBeltrami_eq_sum_hessian (𝓡 n) (supportOnSphere K) x b]
  have hs : ∀ i, (LinearMap.toMatrix b'.toBasis b'.toBasis
      (tangentialHessian K.innerSupportFun x.val)).diag i =
      hessian (𝓡 n) (supportOnSphere K) x (b i) (b i) + supportOnSphere K x := by
    intro i
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply, b'.coe_toBasis_repr_apply,
      b'.coe_toBasis,b'.repr_apply_apply]
    have h := hessian_innerSupportFun_add_mul_inner_eq hK x (b i) (b i)
    rw [orthonormal_iff_ite.mp b.orthonormal i i,ite_eq_left rfl,mul_one] at h
    exact h.symm
  simp only [hs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem tuple_ball (K L : Body d) :
    mixedVolume (Fin.cons K (Fin.cons L (fun _ : Fin d ↦ unitBall (d+2)))) =
      mixedQuermassintegral d K L := by
  rw [mixedQuermassintegral_def]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [Nat.add_comm 1 d]
  simp only [Fin.cons_succ, Fin.val_succ]
  split_ifs <;> first | rfl | omega

private def tau (K : Body d) (x : Sphere (d+2)) :=
  laplaceBeltrami (𝓡 (d+1)) (supportOnSphere K) x + ((d+1:ℕ):ℝ) * supportOnSphere K x

private theorem cont_tau {K : Body d} (hK : K.IsSmoothStrictlyConvex) : Continuous (tau K) :=
  (continuous_laplaceBeltrami ((smooth_support hK).of_le (by simp))).add
    (continuous_const.mul (continuous_supportOnSphere K))

private theorem avg_tau (K : Body d) {L : Body d} (hL : L.IsSmoothStrictlyConvex) :
    avg (fun u ↦ supportOnSphere K u * tau L u) =
      ((d+1:ℕ):ℝ) * mixedQuermassintegral d K L / vol (unitBall (d+2)) := by
  have hn : 2 ≤ d+2 := by omega
  have h := pair_trace hn K hL.isC2Plus
  have he (u : Sphere (d+2)) :
      supportOnSphere K u * ((1/(((d+2:ℕ):ℝ)-1)) *
        LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ (tangentialHessian L.innerSupportFun u.val)) =
      (1/((d+1:ℕ):ℝ)) * (supportOnSphere K u * tau L u) := by
    rw [trace_formula hL.isC2Plus u]
    unfold tau
    push_cast
    ring
  simp only [he,integral_const_mul, Nat.add_sub_cancel] at h
  rw [avg,sphereMeasure_real_univ (by omega)]
  apply (div_eq_iff (mul_pos (by positivity) (vol_unitBall_pos _)).ne').mpr
  rw [one_div, inv_mul_eq_div, eq_div_iff (by positivity)] at h
  rw [← h]
  have := vol_unitBall_pos (d+2)
  field_simp
theorem pair_formula {K L : Body d} (hK : K.IsSmoothStrictlyConvex)
    (hL : L.IsSmoothStrictlyConvex) :
    let w := fun u ↦ supportOnSphere K u - supportOnSphere L u
    ((d+1:ℕ):ℝ) * pair K L (fun _ ↦ unitBall (d+2)) =
      ((d+1:ℕ):ℝ) * ms K L - avg (fun u ↦ w u * (-laplaceBeltrami (𝓡 (d+1)) w u)) := by
  intro w
  have hw : ContMDiff (𝓡 (d+1)) 𝓘(ℝ) ∞ w := (smooth_support hK).sub (smooth_support hL)
  have hc : Continuous (fun u ↦ w u * (-laplaceBeltrami (𝓡 (d+1)) w u)) :=
    hw.continuous.mul (continuous_laplaceBeltrami (hw.of_le (by simp))).neg
  have ha (u : Sphere (d+2)) :
      ((d+1:ℕ):ℝ) * (w u)^2 - w u * (-laplaceBeltrami (𝓡 (d+1)) w u) =
      (supportOnSphere K u * tau K u + supportOnSphere L u * tau L u) -
      (supportOnSphere K u * tau L u + supportOnSphere L u * tau K u) := by
    have hl : laplaceBeltrami (𝓡 (d+1)) w u = laplaceBeltrami (𝓡 (d+1)) (supportOnSphere K) u -
        laplaceBeltrami (𝓡 (d+1)) (supportOnSphere L) u :=
      laplaceBeltrami_sub _ ((smooth_support hK).of_le (by simp)) ((smooth_support hL).of_le (by simp)) u
    rw [hl]
    dsimp [w,tau]
    ring
  have hf (A : Body d) {B : Body d} (hb : B.IsSmoothStrictlyConvex) :
      Continuous (fun u ↦ supportOnSphere A u * tau B u) :=
    (continuous_supportOnSphere A).mul (cont_tau hb)
  have hh (A C : Body d) {B D : Body d}
      (hb : B.IsSmoothStrictlyConvex) (hd : D.IsSmoothStrictlyConvex) :
      Continuous (fun u ↦ supportOnSphere A u * tau B u + supportOnSphere C u * tau D u) :=
    (hf A hb).add (hf C hd)
  rw [ms,← avg_mul,← avg_sub (f := fun u ↦ ((d+1:ℕ):ℝ) * w u ^ 2)
    (continuous_const.mul (hw.continuous.pow 2)) hc]
  simp only [ha]
  rw [avg_sub (hh K L hK hL) (hh K L hL hK),avg_add (hf K hK) (hf L hL),
    avg_add (hf K hL) (hf L hK),avg_tau K hK,avg_tau L hL,avg_tau K hL,avg_tau L hK,
    pair,tuple_ball K K,tuple_ball L L,tuple_ball K L]
  have hp := Urysohn.pair_comm (n := d+2) (by omega) K L
  rw [Nat.add_sub_cancel] at hp
  rw [hp]
  ring

end LpStability.LowModes


