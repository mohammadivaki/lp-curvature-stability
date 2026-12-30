import CurvatureImageIterations.PDE.BCDUniqueness
import LpStability.Global
import LpStability.AffineScale
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


theorem ball_smooth (n : ℕ) : (unitBall n).IsSmoothStrictlyConvex := by
  constructor
  · rw [show (unitBall n).innerSupportFun = fun x ↦ ‖x‖ by
      funext x; rw [← supportFn_eq_innerSupportFun,supportFn_unitBall]]
    exact fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  · exact ConvexBody.IsC2Plus.closedBall 0 zero_lt_one

theorem density_ball (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (p : ℝ) (u : Sphere n) :
    density p (t • unitBall n) u = t^((n:ℝ)-p) := by
  rw [density_smul hn (ball_smooth n).isC2Plus (hasOriginInInterior_unitBall n) ht,
    density,supportOnSphere_unitBall,Real.one_rpow]
  have h : (unitBall n).gaussCurvature u = 1 :=
    ConvexBody.gaussCurvature_closedBall_one (0 : E n) u
  rw [h,inv_one,one_mul,mul_one,← Real.rpow_natCast,
    ← Real.rpow_add ht,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  congr 1; ring

/-- At p=n, the equation on page 2 leaves the radius undetermined. -/
theorem page_two_counterexample (hn : 2 ≤ n) :
    ∃ K : ConvexBody (E n), K.IsSmoothStrictlyConvex ∧ HasOriginInInterior K ∧
      (∀ u, density (n:ℝ) K u = 1) ∧ K ≠ unitBall n := by
  have ht : (0:ℝ) < 2 := by norm_num
  refine ⟨_,smooth_smul (ball_smooth n) ht,
    hasOriginInInterior_smul ht (hasOriginInInterior_unitBall n),?_,?_⟩
  · intro u; rw [density_ball hn ht,sub_self,Real.rpow_zero]
  · intro he
    obtain ⟨u⟩ := sphere_nonempty hn
    have := supportOnSphere_smul_body (unitBall n) ht.le u
    rw [he,supportOnSphere_unitBall] at this
    norm_num at this

private theorem unit_of_mean (hn : 2 ≤ n) (hp : 1 < p) (h0 : HasOriginInInterior K)
    (hv : vol K = vol (unitBall n)) (hm : powerMean p K ≤ 1) : K = unitBall n := by
  let f := fun u ↦ 1 + p*(supportOnSphere K u-1)
  let g := fun u ↦ supportOnSphere K u ^ p
  have hf : Continuous f :=
    continuous_const.add (continuous_const.mul ((continuous_supportOnSphere K).sub continuous_const))
  have hg : Continuous g := cont_power h0 p
  have hab (u : Sphere n) : f u ≤ g u := by
    have hu := supportOnSphere_pos_of_hasOriginInInterior h0 u
    simpa [f,g] using one_add_mul_self_le_rpow_one_add (s := supportOnSphere K u-1)
      (by linarith) hp.le
  have hfg : avg g ≤ avg f := by
    have hu : 1 ≤ avg (supportOnSphere K) := Urysohn.one_le_mean hn hv
    unfold f
    rw [avg_add (g := fun u ↦ p*(supportOnSphere K u-1)) continuous_const
      (continuous_const.mul ((continuous_supportOnSphere K).sub continuous_const)),
      avg_const hn,avg_mul,avg_sub (continuous_supportOnSphere K) continuous_const,avg_const hn]
    exact hm.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr hu)))
  have he := (avg_mono hf hg hab).antisymm hfg
  have hi := div_left_inj₀ (sphereMeasure_real_univ_pos (n:=n) (by omega)).ne' |>.mp he
  have heq : f = g := (hf.ae_eq_iff_eq (sphereMeasure n) hg).mp
    ((integral_eq_iff_of_ae_le (sphere_int hf) (sphere_int hg) (Eventually.of_forall hab)).mp hi)
  have he' (u : Sphere n) : supportOnSphere K u = 1 := by
    by_contra ht
    have hu := supportOnSphere_pos_of_hasOriginInInterior h0 u
    have h := one_add_mul_self_lt_rpow_one_add (s := supportOnSphere K u-1)
      (by linarith) (sub_ne_zero.mpr ht) hp
    rw [add_sub_cancel] at h
    exact h.ne (congrFun heq u)
  exact le_antisymm (le_iff_supportOnSphere_le.mpr fun u ↦ by rw [he',supportOnSphere_unitBall])
    (le_iff_supportOnSphere_le.mpr fun u ↦ by rw [he',supportOnSphere_unitBall])

theorem radius_of_constant {c : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (h0 : HasOriginInInterior K)
    (hK : K.IsSmoothStrictlyConvex) (hd : ∀ u, density p K u = c) :
    ∃ r : ℝ, 0 < r ∧ K = r • unitBall n := by
  obtain ⟨u⟩ := sphere_nonempty hn
  have hc := (density_pos hK.isC2Plus h0 p u).trans_eq (hd u)
  obtain ⟨g,a,b,hg,ha,_,hb,he⟩ := normalize_bounds (m := c) (M := c) (p := p) hn h0
    (has_curvature hn hK.isC2Plus) (fun u ↦ ⟨(hd u).ge,(hd u).le⟩) hc le_rfl
  have hv := normalized_vol hn h0
  have ho := normalized_origin h0
  have hm := mean_le_of_bounds hn ho hv hg hb ha hp.le
  rw [he,div_self hc.ne'] at hm
  have hh := unit_of_mean hn hp ho hv hm
  have ht := scale_pos h0
  refine ⟨_,inv_pos.mpr ht,?_⟩
  rw [← hh,normalized_eq,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]

private theorem bcd (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p < 1)
    (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hd : ∀ u, density p K u = 1) : K = unitBall n := by
  have he (u : Sphere n) : K.gaussCurvature u = K.innerSupportFun u.val ^ (1-p) := by
    have hu := hd u
    rw [density, ← div_eq_mul_inv,div_eq_iff (hK.isC2Plus.gaussCurvature_pos u).ne',one_mul] at hu
    exact hu.symm
  by_cases hn' : n = 2
  · subst n
    exact bcd_ball_uniqueness_unit_two (by simpa using hp) hp' h0 hK he
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  let α := (1-p)⁻¹
  have ha : 1 / ((m:ℝ)+2) < α := by
    rw [one_div,inv_lt_inv₀ (by positivity) (show 0 < 1-p by linarith)]
    push_cast at hp; linarith
  have he' (u : Sphere (m+1)) : K.gaussCurvature u = K.innerSupportFun u.val ^ α⁻¹ := by
    unfold α; rw [inv_inv]; exact he u
  rcases le_or_gt α (1/2) with h|h
  · exact bcd_uniqueness_unit_le_half (by omega) ha h h0 hK he'
  · exact bcd_uniqueness_unit_gt_half (by omega) h h0 hK he'

/-- The unnumbered theorem on p. 2 with the exceptional homogeneity excluded. -/
theorem rigidity (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p ≠ 1) (hpn : p ≠ n)
    (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hd : ∀ u, density p K u = 1) : K = unitBall n := by
  rcases lt_or_gt_of_ne hp' with h|h
  · exact bcd hn hp h h0 hK hd
  obtain ⟨r,hr,rfl⟩ := radius_of_constant hn h h0 hK hd
  obtain ⟨u⟩ := sphere_nonempty hn
  have he := hd u
  rw [density_ball hn hr] at he
  have hlog := congrArg Real.log he
  rw [Real.log_rpow hr,Real.log_one] at hlog
  have hlog0 := (mul_eq_zero.mp hlog).resolve_left (sub_ne_zero.mpr hpn.symm)
  have heq : r = 1 := Real.log_injOn_pos (mem_Ioi.mpr hr) (mem_Ioi.mpr (one_pos : (0:ℝ) < 1)) (by rwa [Real.log_one])
  rw [heq, one_smul]

/-- The constant need not be prescribed in the classification of balls. -/
theorem constant_curvature {c : ℝ} (hn : 2 ≤ n) (hp : -(n:ℝ) < p) (hp' : p ≠ 1)
    (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hd : ∀ u, density p K u = c) :
    ∃ r : ℝ, 0 < r ∧ K = r • unitBall n := by
  rcases lt_or_gt_of_ne hp' with h|h
  case inr => exact radius_of_constant hn h h0 hK hd
  obtain ⟨u⟩ := sphere_nonempty hn
  have hc := (density_pos hK.isC2Plus h0 p u).trans_eq (hd u)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : (n:ℝ)-p ≠ 0 := by linarith
  let t := c⁻¹ ^ (((n:ℝ)-p)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ^ ((n:ℝ)-p) = c⁻¹ := Real.rpow_inv_rpow (by positivity) hnp
  have hu : t • K = unitBall n := by
    refine bcd hn hp h (hasOriginInInterior_smul ht h0) (smooth_smul hK ht) (fun v ↦ ?_)
    rw [density_smul hn hK.isC2Plus h0 ht,hd,← Real.rpow_natCast,
      ← Real.rpow_add ht,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
      show 1-p+((n:ℝ)-1) = n-p by ring, ht',inv_mul_cancel₀ hc.ne']
  refine ⟨_,inv_pos.mpr ht,?_⟩
  rw [← hu,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]

end LpStability


