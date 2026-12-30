/-
Adapted from SphereLinearized.lean (Hu and Ivaki, arXiv:2408.06172v2).
Copyright (c) 2026 Formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LpStability.MatrixEstimate

noncomputable section

open Papers.arxiv_2408_06172 CurvatureImageIterations
namespace LpStability.Linearization

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ}

def factor (n : ℕ) (p : ℝ) :=
  let k := (Nat.factorial n : ℝ) * (2 : ℝ) ^ n
  4 * (1 + (1 + |1-p|) * k + 2 * (n:ℝ) * (k + 1))^2 * (1 + (n:ℝ))

theorem factor_pos (n : ℕ) (p : ℝ) : 0 < factor n p := by
  unfold factor; dsimp; positivity

theorem radius {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ∀ t : ℝ, |t-1| ≤ ρ →
      |t^(1-p)-1| ≤ δ ∧ |(1-p)*t^((1-p)-1)-(1-p)| ≤ δ := by
  have ha : ContinuousAt (fun t : ℝ ↦ t^(1-p)) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have hb : ContinuousAt (fun t : ℝ ↦ (1-p)*t^((1-p)-1)) 1 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))
  obtain ⟨a,ha',h₁⟩ := Metric.continuousAt_iff.mp ha δ hδ
  obtain ⟨b,hb',h₂⟩ := Metric.continuousAt_iff.mp hb δ hδ
  refine ⟨min δ (min a b / 2),by positivity,min_le_left _ _,?_⟩
  intro t ht
  have ht' : dist t 1 < min a b := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (ht.trans (min_le_right _ _)) (half_lt_self (by positivity))
  constructor
  · simpa [Real.dist_eq] using (h₁ (lt_of_lt_of_le ht' (min_le_left _ _))).le
  · simpa only [Real.dist_eq,Real.one_rpow,mul_one] using (h₂ (lt_of_lt_of_le ht' (min_le_right _ _))).le

set_option maxHeartbeats 2600000 in
theorem pointwise
    {K₁ K₂ : ConvexBody (Euc n)} (hK₁ : K₁.IsC2Plus) (hK₂ : K₂.IsC2Plus)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (x : Sph n)
    {p ρ : ℝ} (hρδ : ρ ≤ δ)
    (hsmall : ∀ t : ℝ, |t-1| ≤ ρ →
      |t^(1-p)-1| ≤ δ ∧ |(1-p)*t^((1-p)-1)-(1-p)| ≤ δ)
    (h1_c0 : |K₁.innerSupportFun x.val - 1| ≤ ρ)
    (h1_c2 : ∀ v : (ℝ ∙ x.val)ᗮ,
      ‖tangentialHessian K₁.innerSupportFun x.val v - v‖ ≤ δ * ‖v‖)
    (h2_c0 : |K₂.innerSupportFun x.val - 1| ≤ ρ)
    (h2_c2 : ∀ v : (ℝ ∙ x.val)ᗮ,
      ‖tangentialHessian K₂.innerSupportFun x.val v - v‖ ≤ δ * ‖v‖) :
    let w : Sph n → ℝ := fun y ↦ K₁.innerSupportFun y.val - K₂.innerSupportFun y.val
    (Spectral.residual p (density p K₁ x - density p K₂ x) w x)^2 ≤
      factor n p * δ ^ 2 * (w x ^ 2 + hessianSqNorm (𝓡 n) w x) := by
  intro w
  let K_mat := (Nat.factorial n : ℝ) * (2 : ℝ) ^ n
  have hdim_T : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    (TauCeti.sphereTangentEquiv x).toLinearEquiv.finrank_eq.trans
      (finrank_orth_span_sphere (Nat.le_add_left 1 n) x)
  let b0 : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) ℝ
      (TangentSpace (𝓡 n) x) := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) := b0.reindex (finCongr hdim_T)
  let b' : OrthonormalBasis (Fin n) ℝ (ℝ ∙ x.val)ᗮ := b.map (TauCeti.sphereTangentEquiv x)
  let T₁ := tangentialHessian K₁.innerSupportFun x.val
  let T₂ := tangentialHessian K₂.innerSupportFun x.val
  let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪b' i, T₁ (b' j)⟫_ℝ
  let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪b' i, T₂ (b' j)⟫_ℝ
  let W : Matrix (Fin n) (Fin n) ℝ := M₁ - M₂
  have hM_det (K : ConvexBody (Euc n)) :
      (Matrix.of fun i j ↦ ⟪b' i, tangentialHessian K.innerSupportFun x.val (b' j)⟫_ℝ).det =
        LinearMap.det (tangentialHessian K.innerSupportFun x.val) := by
    rw [← LinearMap.det_toMatrix b'.toBasis]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, Matrix.of_apply, b'.coe_toBasis_repr_apply, b'.coe_toBasis,
      b'.repr_apply_apply]
  let ht (t : ℝ) : ℝ := (1 - t) * K₂.innerSupportFun x.val + t * K₁.innerSupportFun x.val
  let Mt (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := M₂ + t • W
  let q := 1-p
  let φ (t : ℝ) : ℝ := (ht t)^q * (Mt t).det
  have hclose (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : |ht t - 1| ≤ ρ := by
    have heq : ht t - 1 = (1-t) * (K₂.innerSupportFun x.val - 1) +
        t * (K₁.innerSupportFun x.val - 1) := by dsimp [ht]; ring
    rw [heq]
    exact convex_comb_abs_le h.1 h.2 h2_c0 h1_c0
  have hφ_deriv (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : HasDerivAt φ
      (w x * (q * ht t ^ (q-1)) * (Mt t).det + ht t ^ q * ((Mt t).adjugate * W).trace) t := by
    have hht : HasDerivAt ht (w x) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
        (K₂.innerSupportFun x.val)
      have h2 := (hasDerivAt_id t).mul_const (K₁.innerSupportFun x.val)
      exact (h1.add h2).congr_deriv (by dsimp only [w]; ring)
    have hMt : ∀ i j : Fin n, HasDerivAt (fun s ↦ Mt s i j) (W i j) t := fun i j ↦ by
      have h := (hasDerivAt_const t (M₂ i j)).add ((hasDerivAt_id t).mul_const (W i j))
      exact h.congr_deriv (by ring)

    have htpos : 0 < ht t := by linarith [(abs_le.mp (hclose t h)).1]
    convert (hht.rpow_const (p := q) (Or.inl htpos.ne')).mul (TauCeti.PDE.hasDerivAt_det_curve hMt) using 1
    ring
  have hφ01 : φ 1 - φ 0 = density p K₁ x - density p K₂ x := by
    have hM0 : Mt 0 = M₂ := by simp [Mt]
    have hM1 : Mt 1 = M₁ := by simp [Mt, W]
    have hh0 : ht 0 = K₂.innerSupportFun x.val := by simp [ht]
    have hh1 : ht 1 = K₁.innerSupportFun x.val := by simp [ht]

    dsimp only [φ]
    rw [hM0,hM1,hh0,hh1]
    have ha : M₁.det = (K₁.gaussCurvature x)⁻¹ := (hM_det K₁).trans
      (hK₁.det_tangentialHessian_eq_inv_gaussCurvature x)
    have hb : M₂.det = (K₂.gaussCurvature x)⁻¹ := (hM_det K₂).trans
      (hK₂.det_tangentialHessian_eq_inv_gaussCurvature x)
    rw [ha,hb]; rfl
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
    (fun t h ↦ (hφ_deriv t h).continuousAt.continuousWithinAt)
    (fun t h ↦ hφ_deriv t (Ioo_subset_Icc_self h))
  rw [hφ01,sub_zero,div_one] at ht₀_zero
  have hW_entry (i j : Fin n) :
      W i j = hessian (𝓡 n) w x (b i) (b j) + w x * (if i = j then 1 else 0) := by
    have h1 := hessian_innerSupportFun_add_mul_inner_eq hK₁ x (b i) (b j)
    have h2 := hessian_innerSupportFun_add_mul_inner_eq hK₂ x (b i) (b j)
    have hw_hess : hessian (𝓡 n) w x (b i) (b j) =
        hessian (𝓡 n) (K₁.innerSupportFun ∘ Subtype.val) x (b i) (b j) -
          hessian (𝓡 n) (K₂.innerSupportFun ∘ Subtype.val) x (b i) (b j) :=
      hessian_sub_at (𝓡 n) (contMDiff_innerSupportFun_sphere hK₁ x)
        (contMDiff_innerSupportFun_sphere hK₂ x) (b i) (b j)
    have hbij : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    have hW_sub : W i j = ⟪TauCeti.sphereTangentEquiv x (b i),
        tangentialHessian K₁.innerSupportFun x.val (TauCeti.sphereTangentEquiv x (b j))⟫_ℝ -
        ⟪TauCeti.sphereTangentEquiv x (b i),
          tangentialHessian K₂.innerSupportFun x.val
            (TauCeti.sphereTangentEquiv x (b j))⟫_ℝ := rfl
    rw [hW_sub, ← h1, ← h2, hw_hess, hbij]; dsimp only [w]; ring
  have htr_W : W.trace = laplaceBeltrami (𝓡 n) w x + (n : ℝ) * w x := by
    rw [Matrix.trace, laplaceBeltrami_eq_sum_hessian (𝓡 n) w x b]
    have hsum : ∑ i : Fin n, W.diag i = ∑ i : Fin n, (hessian (𝓡 n) w x (b i) (b i) + w x) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, hW_entry i i]; simp
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hW_sq : ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 ≤
      2 * hessianSqNorm (𝓡 n) w x + 2 * (n : ℝ) * w x ^ 2 :=
    frobenius_sq_W_le_hessianSqNorm hdim_T hW_entry
  have hMt₀_close (i j : Fin n) :
      |Mt t₀ i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ := by
    have heq : Mt t₀ i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j =
        (1 - t₀) * (M₂ i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
          t₀ * (M₁ i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
      dsimp only [Mt, W, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact convex_comb_abs_le ht₀_mem.1.le ht₀_mem.2.le
      (entry_sub_one_le_of_op_bound b' h2_c2 i j) (entry_sub_one_le_of_op_bound b' h1_c2 i j)

  obtain ⟨hht₀_close,hq⟩ := hsmall _ (hclose t₀ (Ioo_subset_Icc_self ht₀_mem))
  let a := q * (ht t₀)^(q-1)
  have haq : |a - q| ≤ δ := hq
  have ha : |a| ≤ 1 + |q| := by
    have := abs_sub_abs_le_abs_sub a q
    linarith
  have hdet_err : |(Mt t₀).det - 1| ≤ K_mat * δ :=
    det_sub_one_abs_le hδ0 (by linarith) hMt₀_close

  let B := 1 + (1 + |q|) * K_mat
  have hB : 0 ≤ B := by unfold B K_mat; positivity
  have hcoef : |q - a * (Mt t₀).det| ≤ B * δ := by
    calc |q - a * (Mt t₀).det|
        = |(q-a) - a * ((Mt t₀).det-1)| := by congr 1; ring
      _ ≤ |q-a| + |a| * |(Mt t₀).det-1| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ δ + (1+|q|) * (K_mat * δ) := add_le_add (by rwa [abs_sub_comm])
          (mul_le_mul ha hdet_err (abs_nonneg _) (by positivity))
      _ = B * δ := by unfold B; ring
  let E : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) - (ht t₀)^q • (Mt t₀).adjugate
  let F := Spectral.residual p (density p K₁ x - density p K₂ x) w x
  have hL0_eq : F = w x * (q - a * (Mt t₀).det) + (E * W).trace := by
    have htr_E : (E * W).trace = W.trace - ht t₀ ^ q * ((Mt t₀).adjugate * W).trace := by
      dsimp only [E]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul]
    rw [htr_E, htr_W]
    dsimp only [F, Spectral.residual, a, q] at *
    push_cast
    linarith only [ht₀_zero]
  set S_W : ℝ := ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2
  set A_c : ℝ := B + 2 * (n : ℝ) * (K_mat + 1)
  have hE_W_abs : |(E * W).trace| ≤ (2 * (n : ℝ) * (K_mat + 1) * δ) * Real.sqrt S_W := by
    have h := matrix_trace_error_abs_le (W := W) (C := 2 * (K_mat + 1) * δ) (by positivity)
      fun i j ↦ h_adjugate_sub_one_abs_le hδ0 (by linarith) hht₀_close hMt₀_close i j
    linarith [show (n : ℝ) * (2 * (K_mat + 1) * δ) * Real.sqrt S_W =
      (2 * (n : ℝ) * (K_mat + 1) * δ) * Real.sqrt S_W by ring]
  have hL0_abs' : |F| ≤
      (A_c * δ) * (|w x| + Real.sqrt S_W) := by
    have h1 : B * δ ≤ A_c * δ := mul_le_mul_of_nonneg_right
      (by
        have hpos : (0 : ℝ) ≤ 2 * (n : ℝ) * (K_mat + 1) := by positivity
        dsimp only [A_c]; linarith) hδ0
    have h2 : 2 * (n : ℝ) * (K_mat + 1) * δ ≤ A_c * δ := mul_le_mul_of_nonneg_right
      (by dsimp only [A_c]; linarith [hB]) hδ0
    rw [hL0_eq]
    calc |w x * (q - a * (Mt t₀).det) + (E * W).trace|
        ≤ |w x * (q - a * (Mt t₀).det)| + |(E * W).trace| := abs_add_le _ _
      _ = |q - a * (Mt t₀).det| * |w x| + |(E * W).trace| := by rw [abs_mul, mul_comm]
      _ ≤ (B * δ) * |w x| + (2 * (n : ℝ) * (K_mat + 1) * δ) * Real.sqrt S_W :=
          add_le_add (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)) hE_W_abs
      _ ≤ (A_c * δ) * |w x| + (A_c * δ) * Real.sqrt S_W :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
      _ = (A_c * δ) * (|w x| + Real.sqrt S_W) := by ring
  have hsq1 : (F) ^ 2 ≤
      (A_c * δ) ^ 2 * (|w x| + Real.sqrt S_W) ^ 2 := by
    rw [← sq_abs (F), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hL0_abs' 2
  have hsq2 : (|w x| + Real.sqrt S_W) ^ 2 ≤ 2 * w x ^ 2 + 2 * S_W := by
    have hS_nn : 0 ≤ S_W :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (|w x| + Real.sqrt S_W) ^ 2 ≤ 2 * |w x| ^ 2 + 2 * Real.sqrt S_W ^ 2 := by
      linarith [sq_nonneg (|w x| - Real.sqrt S_W)]
    rwa [sq_abs, Real.sq_sqrt hS_nn] at h1
  have hsq3 : 2 * w x ^ 2 + 2 * S_W ≤
      4 * (1 + (n : ℝ)) * (w x ^ 2 + hessianSqNorm (𝓡 n) w x) := by
    have hhn_nn : 0 ≤ hessianSqNorm (𝓡 n) w x := by
      rw [hessianSqNorm_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h4n_nn : 0 ≤ 4 * (n : ℝ) * hessianSqNorm (𝓡 n) w x := by positivity
    have hw2_nn : 0 ≤ w x ^ 2 := sq_nonneg _
    calc 2 * w x ^ 2 + 2 * S_W
        ≤ 2 * w x ^ 2 + 2 * (2 * hessianSqNorm (𝓡 n) w x + 2 * (n : ℝ) * w x ^ 2) := by
          linarith [hW_sq]
      _ ≤ 4 * (1 + (n : ℝ)) * (w x ^ 2 + hessianSqNorm (𝓡 n) w x) := by linarith
  calc (F) ^ 2
      ≤ (A_c * δ) ^ 2 * (4 * (1 + (n : ℝ)) * (w x ^ 2 + hessianSqNorm (𝓡 n) w x)) :=
        hsq1.trans (mul_le_mul_of_nonneg_left (hsq2.trans hsq3) (sq_nonneg _))
    _ = (4 * A_c ^ 2 * (1 + (n : ℝ))) * δ ^ 2 * (w x ^ 2 + hessianSqNorm (𝓡 n) w x) := by ring


end LpStability.Linearization

