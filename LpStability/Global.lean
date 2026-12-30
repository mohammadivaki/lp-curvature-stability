import LpStability.Bounds
import LpStability.Urysohn
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}

theorem eq_2_1 (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hi : (interior (K : Set (E n))).Nonempty) (hv : vol K = vol (unitBall n)) :
    1 ≤ width p K :=
  (Real.one_le_rpow (Urysohn.one_le_mean hn hv) (zero_le_one.trans hp)).trans
    (Urysohn.mean_le_power_width hn hp hi)

/-- Theorem 1.1 in the generality of Remark 3.5. -/
theorem continuous_curvature_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (hn : 2 ≤ n) {p : ℝ}, 1 ≤ p →
      ∀ {K : ConvexBody (E n)}, HasOriginInInterior K → ∀ {f : PosContSphere n},
      (mixedVolumeContext hn).HasCurvatureFn K f → ∀ {m M : ℝ}, 0 < m → m ≤ M →
      CurvatureBounds K f p m M →
      asymmetry (normalized K) ≤ C * (n:ℝ)^(5/2:ℝ) * Real.sqrt ((M/m)^(1/p)-1) := by
  obtain ⟨C,hC,h⟩ := theorem_3_2_one
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro n hn p hp K h0 f hf m M hm hmM hd
  obtain ⟨g,a,b,hg,ha,_,hb,he⟩ := normalize_bounds hn h0 hf hd hm hmM
  have hv := normalized_vol hn h0
  have ho := normalized_origin h0
  have hw := (width_le_powerMean ho hp).trans (mean_le_of_bounds hn ho hv hg hb ha hp)
  rw [he] at hw
  have hh := h hn (ε := M/m - 1) hp hv ⟨0,ho⟩ (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hh
  have hr := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (asymmetry_nonneg _),Real.sqrt_mul (by positivity),
    Real.sqrt_mul hC.le,Real.sqrt_eq_rpow (↑n ^ 5),← Real.rpow_natCast_mul (by positivity)] at hr
  norm_num at hr
  convert hr using 1
  ring_nf

theorem theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → HasOriginInInterior K →
      asymmetry (normalized K) ≤ C * (n:ℝ)^(5/2:ℝ) * Real.sqrt ((ratio p K)^(1/p)-1) := by
  obtain ⟨C,hC,h⟩ := continuous_curvature_one
  refine ⟨C,hC,?_⟩
  intro n hn p hp K hK h0
  obtain ⟨m,M,hm,hmM,hd,he⟩ := ratio_bounds hn hK h0 p
  rw [he]
  exact h hn hp h0 (has_curvature hn hK.isC2Plus) hm hmM hd

theorem remark_3_6 (hn : 2 ≤ n) (hp : 0 ≤ p) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (hV : vol K = vol (unitBall n)) {f : PosContSphere n}
    (hf : (mixedVolumeContext hn).HasCurvatureFn K f) :
    ∃ u, supportOnSphere K u ^ (1-p) * f u = 1 := by
  let d := fun u ↦ supportOnSphere K u ^ (1-p) * f u
  have hc : Continuous d := (cont_power h0 _).mul f.continuous
  have := sphere_nonempty hn
  obtain ⟨x,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨y,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hb : CurvatureBounds K f p (d x) (d y) :=
    fun u ↦ ⟨hx.2 (mem_univ u),hy.2 (mem_univ u)⟩
  have hd (u) : 0 < d u := mul_pos
    (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior h0 _) _) (f.pos u)
  have hl : d x ≤ 1 := by
    rcases lt_or_ge p 1 with hp' | hp'
    · exact eq_3_9 hn h0 hs hV hf hb (hd x) hp hp'
    have h := (moment_bounds hn h0 hf hb).1
    rw [hV,div_self (vol_unitBall_pos n).ne'] at h
    exact (le_mul_of_one_le_right (hd x).le ((eq_2_1 hn hp' ⟨0,h0⟩ hV).trans
      (width_le_powerMean h0 hp'))).trans h
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := (eq_3_8 hn h0 hV hf hb hp).trans
    (mul_le_of_le_one_right (hd y).le (symm_neg hn h0 hs hV (by linarith) (by norm_num)))
  have : PreconnectedSpace (Sphere n) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simpa [E] using (show 1 < n by omega) : 1 < Module.finrank ℝ (E n))) _ _)
  exact intermediate_value_univ x y hc ⟨hl,hu⟩

end LpStability

