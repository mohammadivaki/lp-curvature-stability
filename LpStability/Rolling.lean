import LpStability.Near

/-!
# Rolling balls for near-spherical bodies

The two differences of support functions have positive tangential
Hessians. They are themselves support functions.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise Gradient

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {δ : ℝ}

namespace Rolling

private theorem unit_ne_zero (u : Sphere n) : u.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; norm_num)

private theorem realize_sub (hn : 2 ≤ n) (hk : K.IsC2Plus) (hl : L.IsC2Plus)
    (h : ∀ u : Sphere n, ∀ v : (ℝ ∙ u.val)ᗮ, v ≠ 0 →
      ⟪tangentialHessian L.innerSupportFun u.val v,v⟫ <
      ⟪tangentialHessian K.innerSupportFun u.val v,v⟫) :
    ∃ X : ConvexBody (E n), K = L + X ∧ X.IsC2Plus := by
  let f := K.innerSupportFun - L.innerSupportFun
  have hc : ContDiffOn ℝ 2 f ({0}ᶜ : Set (E n)) := hk.1.sub hl.1
  have hm : ∀ x (c : ℝ), 0 ≤ c → f (c • x) = c * f x := by
    intro x c hc
    simp only [f,Pi.sub_apply,K.innerSupportFun_smul_of_nonneg x hc,
      L.innerSupportFun_smul_of_nonneg x hc,mul_sub]
  have hpos : ∀ u : Sphere n, ∀ v : (ℝ ∙ u.val)ᗮ, v ≠ 0 →
      0 < ⟪fderiv ℝ (gradient f) u.val (v : E n),(v : E n)⟫ := by
    intro u v hv
    have hh := tangentialHessian_add_of_contDiffOn hc hl.1 (unit_ne_zero u)
    rw [show (fun x ↦ f x + L.innerSupportFun x) = K.innerSupportFun by
      ext x; simp [f]] at hh
    have hi := h u v hv
    rw [hh,LinearMap.add_apply,inner_add_left,inner_tangentialHessian_eq f] at hi
    linarith only [hi]
  have hs := subadd_of_tangentialHessian_nonneg (by simpa [E] using hn :
    2 ≤ Module.finrank ℝ (E n)) hc hm (by
      intro u v
      by_cases hv : v = 0
      · simp [hv]
      exact (hpos u v hv).le)
  refine ⟨ofInnerSupportFun f hm hs,?_,?_⟩
  · apply ext_of_supportOnSphere_eq
    intro u
    rw [supportOnSphere_eq_innerSupportFun,supportOnSphere_eq_innerSupportFun,
      innerSupportFun_eq_supportFun_toDual,innerSupportFun_eq_supportFun_toDual,supportFun_add,
      ← innerSupportFun_eq_supportFun_toDual,← innerSupportFun_eq_supportFun_toDual,
      ← innerSupportFun_eq_supportFun_toDual,innerSupportFun_ofInnerSupportFun]
    simp [f]
  · rw [isC2Plus_iff,innerSupportFun_ofInnerSupportFun]
    exact ⟨hc,hpos⟩

private theorem ball_hessian {r : ℝ} (hr : 0 < r)
    (u : Sphere n) (v : (ℝ ∙ u.val)ᗮ) :
    ⟪tangentialHessian (r • unitBall n).innerSupportFun u.val v,v⟫ = r * ‖v‖^2 := by
  rw [unitBall_eq_closedUnitBall,show (r • ConvexBody.closedUnitBall (E n)).innerSupportFun =
    (fun x ↦ r * (ConvexBody.closedUnitBall (E n)).innerSupportFun x)
      from funext (innerSupportFun_smul hr.le _),
    tangentialHessian_const_mul_of_contDiffOn (isC2Plus_closedUnitBall n).1 r (unit_ne_zero u),
    tangentialHessian_closedUnitBall,LinearMap.smul_apply,LinearMap.id_apply,
    real_inner_smul_left,real_inner_self_eq_norm_sq]

theorem hessian_bounds (hd : 0 < δ) (hk : Near K (δ/2)) (u : Sphere n)
    (v : (ℝ ∙ u.val)ᗮ) (hv : v ≠ 0) :
    (1-δ) * ‖v‖^2 < ⟪tangentialHessian K.innerSupportFun u.val v,v⟫ ∧
    ⟪tangentialHessian K.innerSupportFun u.val v,v⟫ < (1+δ) * ‖v‖^2 := by
  have hh := (abs_real_inner_le_norm (tangentialHessian K.innerSupportFun u.val v-v) v).trans
    (mul_le_mul_of_nonneg_right ((hk u).2 v) (norm_nonneg v))
  rw [inner_sub_left,real_inner_self_eq_norm_sq,abs_le] at hh
  have hp := mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr hv))
  constructor <;> nlinarith

end Rolling

theorem rolling_smooth (hn : 2 ≤ n) (hK : K.IsC2Plus) (hk : Near K (δ/2))
    (hd : 0 < δ) (hd' : δ < 1) :
    ∃ X Y : ConvexBody (E n), K = (1-δ) • unitBall n + X ∧ (1+δ) • unitBall n = K + Y ∧
      X.IsC2Plus ∧ Y.IsC2Plus := by
  have hb : (unitBall n).IsC2Plus := by
    rw [unitBall_eq_closedUnitBall]
    exact isC2Plus_closedUnitBall n
  have h1 : 0 < 1-δ := by linarith
  have h2 : 0 < 1+δ := by linarith
  obtain ⟨X,hx,hX⟩ := Rolling.realize_sub hn hK (hb.smul h1) (by
    intro u v hv
    rw [Rolling.ball_hessian h1]
    exact (Rolling.hessian_bounds hd hk u v hv).1)
  obtain ⟨Y,hy,hY⟩ := Rolling.realize_sub hn (hb.smul h2) hK (by
    intro u v hv
    rw [Rolling.ball_hessian h2]
    exact (Rolling.hessian_bounds hd hk u v hv).2)
  exact ⟨X,Y,hx,hy,hX,hY⟩

theorem rolling (hn : 2 ≤ n) (hK : K.IsC2Plus) (hk : Near K (δ/2))
    (hd : 0 < δ) (hd' : δ < 1) :
    ∃ X Y : ConvexBody (E n), K = (1-δ) • unitBall n + X ∧ (1+δ) • unitBall n = K + Y := by
  obtain ⟨X,Y,hx,hy,_,_⟩ := rolling_smooth hn hK hk hd hd'
  exact ⟨X,Y,hx,hy⟩

end LpStability

