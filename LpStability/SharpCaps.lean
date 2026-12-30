import LpStability.SharpEllipse
import LpStability.Widths
import LpStability.PlanarSchneider

/-!
# Cutting opposite caps

We take the cap height t². Each removed cap is contained in an ellipse
of area 4πt³. Normalizing the area therefore changes the support by at
most a multiple of t³.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology symmDiff

namespace LpStability.Sharp

variable {a b t s : ℝ} {K : ConvexBody (E 2)}

open Papers.arxiv_2408_06172

private def cut (t : ℝ) (ht : t^2 ≤ 1/2) : ConvexBody (E 2) where
  carrier := (unitBall 2 : Set (E 2)) ∩ {x | |x 1| ≤ 1 - t^2}
  convex' := by
    refine (unitBall 2).convex.inter ?_
    have he : {x : E 2 | |x 1| ≤ 1 - t^2} =
        {x | x 1 ≤ 1-t^2} ∩ {x | -(1-t^2) ≤ x 1} := by
      ext; simp [abs_le,and_comm]
    rw [he]
    exact (convex_halfSpace_le (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)).isLinear _).inter
      (convex_halfSpace_ge (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)).isLinear _)
  isCompact' := (unitBall 2).isCompact.inter_right (isClosed_le (by fun_prop) continuous_const)
  nonempty' := ⟨0,mem_closedBall_self zero_le_one,by change |(0:ℝ)| ≤ 1 - t^2;rw [abs_zero];linarith⟩

private theorem cut_contains (ht : t^2 ≤ 1/2) :
    (1/2:ℝ) • unitBall 2 ≤ cut t ht := by
  rintro _ ⟨x,hx,rfl⟩
  have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hsq := pow_le_pow_left₀ (norm_nonneg x) hn 2
  rw [norm_sq,one_pow] at hsq
  have hu : |x 1| ≤ 1 := by rw [abs_le];constructor <;> nlinarith [sq_nonneg (x 0)]
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  · change |(1/2:ℝ)*x 1| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith

private theorem cut_origin (ht : t^2 ≤ 1/2) : HasOriginInInterior (cut t ht) := by
  apply hasOriginInInterior_of_pos_lower_bound (by norm_num : (0:ℝ) < 1/2)
  intro u
  have h := le_iff_supportOnSphere_le.mp (cut_contains ht) u
  rwa [supportOnSphere_smul_body _ (by norm_num),supportOnSphere_unitBall,mul_one] at h

private theorem cut_symm (ht : t^2 ≤ 1/2) : IsOriginSymmetric (cut t ht) := by
  intro x hx
  have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  refine ⟨mem_closedBall_zero_iff.mpr (by simpa),?_⟩
  change |-x 1| ≤ _
  rw [abs_neg]
  exact hx.2

private def cover (t s : ℝ) : ConvexBody (E 2) :=
  translate (linearImage (diagonal (2*t) (2*t^2)) (unitBall 2)) (WithLp.toLp 2 ![0,s])

private theorem cover_vol (ht : 0 < t) (s : ℝ) :
    vol (cover t s) = 4*t^3 * vol (unitBall 2) := by
  rw [cover,vol_translate,vol_linearImage,det_diag,abs_of_pos (by positivity)]
  ring

private theorem cover_mem (ht : 0 < t) {x : E 2} (hx : x 0 ^2 ≤ 2*t^2)
    (hy : |x 1-s| ≤ t^2) : x ∈ cover t s := by
  let y : E 2 := WithLp.toLp 2 ![x 0/(2*t),(x 1-s)/(2*t^2)]
  have h₀ : (y 0)^2 ≤ 1/2 := by
    change (x 0/(2*t))^2 ≤ _
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith
  have h₁ : (y 1)^2 ≤ 1/4 := by
    change ((x 1-s)/(2*t^2))^2 ≤ _
    rw [div_pow,div_le_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at h
    linarith
  refine ⟨_,⟨y,mem_closedBall_zero_iff.mpr ?_,rfl⟩,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
    rw [norm_sq,one_pow]; linarith
  · ext i
    fin_cases i <;> simp [y,diag₀,diag₁] <;> field_simp
    ring

private theorem cut_vol (ht : 0 < t) (ht' : t^2 ≤ 1/2) :
    1-8*t^3 ≤ vol (cut t ht') / vol (unitBall 2) := by
  have hs : (unitBall 2 : Set (E 2)) ⊆ (cut t ht' : Set (E 2)) ∪
      ((cover t 1 : Set (E 2)) ∪ (cover t (-1) : Set (E 2))) := by
    intro x hx
    by_cases h : |x 1| ≤ 1-t^2
    · exact Or.inl ⟨hx,h⟩
    have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hsq := pow_le_pow_left₀ (norm_nonneg x) hn 2
    rw [norm_sq,one_pow] at hsq
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1-t^2) (le_of_not_ge h) 2
    rw [sq_abs] at hh
    have ha : x 0 ^2 ≤ 2*t^2 := by nlinarith [sq_nonneg (t^2)]
    refine Or.inr ?_
    rcases lt_or_ge (x 1) 0 with hneg|hpos
    · rw [abs_of_neg hneg] at h
      exact Or.inr (cover_mem ht ha (by rw [abs_le];constructor <;> nlinarith [sq_nonneg (x 0)]))
    · rw [abs_of_nonneg hpos] at h
      exact Or.inl (cover_mem ht ha (by rw [abs_le];constructor <;> nlinarith [sq_nonneg (x 0)]))
  have hi := measureReal_mono (μ := volume) hs
    ((cut t ht').isCompact.union ((cover t 1).isCompact.union (cover t (-1)).isCompact)).measure_lt_top.ne
  have hu := (hi.trans (measureReal_union_le _ _)).trans (add_le_add le_rfl (measureReal_union_le _ _))
  change vol (unitBall 2) ≤ vol (cut t ht') + (vol (cover t 1) + vol (cover t (-1))) at hu
  rw [cover_vol ht,cover_vol ht] at hu
  rw [le_div_iff₀ (vol_unitBall_pos 2)]
  linarith

private theorem scale_cut (ht : 0 < t) (ht' : t^2 ≤ 1/2) :
    1-8*t^3 ≤ (scale (cut t ht'))⁻¹ := by
  have h := cut_origin ht'
  have hv := vol_pos_of_hasOriginInInterior h
  have hi : 0 < scale (cut t ht') := scale_pos h
  have hu : vol (cut t ht') ≤ vol (unitBall 2) := vol_mono (fun _ hx ↦ hx.1)
  have he : ((scale (cut t ht'))⁻¹)^2 = vol (cut t ht') / vol (unitBall 2) := by
    rw [inv_pow,scale,one_div,Real.rpow_inv_natCast_pow
      (div_pos (vol_unitBall_pos 2) hv).le (by decide),inv_div]
  have hs : (scale (cut t ht'))⁻¹ ≤ 1 :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
      (by rw [he,one_pow]; exact (div_le_one (vol_unitBall_pos 2)).mpr hu)
  exact (cut_vol ht ht').trans (he.ge.trans (by rw [sq];exact mul_le_of_le_one_left (inv_pos.mpr hi).le hs))

private theorem width_cut (ht : 0 < t) (ht' : t^2 ≤ 1/2) :
    1-8*t^3 ≤ width (-1) (normalized (cut t ht')) := by
  let L := cut t ht'
  have h := cut_origin ht'
  have he := symmetric_center (normalized_origin h) (normalized_symm (cut_symm ht')) (-1)
  rw [width_neg_eq le_rfl (by norm_num : (-1:ℝ) < 0) he,neg_zero,translate_zero,powerMean]
  refine (scale_cut ht ht').trans ?_
  conv_lhs => rw [← avg_const (n:=2) le_rfl (scale L)⁻¹]
  refine avg_mono continuous_const (cont_power (normalized_origin h) _) (fun u ↦ ?_)
  rw [Real.rpow_neg_one]
  refine inv_anti₀ (supportOnSphere_pos_of_hasOriginInInterior (normalized_origin h) u) ?_
  have hu := le_iff_supportOnSphere_le.mp (show L ≤ unitBall 2 from fun _ hx ↦ hx.1) u
  rw [supportOnSphere_unitBall] at hu
  rw [normalized_eq,supportOnSphere_smul_body _ (scale_pos h).le]
  exact mul_le_of_le_one_right (scale_pos h).le hu

private theorem cut_top (ht : 0 < t) (ht' : t^2 ≤ 1/2) (hs : t ≤ 1/16) :
    ∃ u : Sphere 2, supportOnSphere (normalized (cut t ht')) u ≤ 1 - t^2/2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let u : Sphere 2 := ⟨e 1,mem_sphere_zero_iff_norm.mpr (e.orthonormal.1 1)⟩
  have hh : supportOnSphere (cut t ht') u ≤ 1 - t^2 := by
    refine supportFn_le_iff.mpr (fun x hx ↦ ?_)
    have hu : ⟪x,u.val⟫ = x 1 := by simp [u,e]
    rw [hu]
    exact (le_abs_self _).trans hx.2
  have h0 := cut_origin ht'
  have hp := scale_pos h0
  refine ⟨u,?_⟩
  rw [normalized_eq,supportOnSphere_smul_body _ hp.le,← le_div_iff₀' hp,div_eq_mul_inv]
  refine hh.trans ?_
  have hi : 1 - t^2/2 ≤ (scale (cut t ht'))⁻¹ := by
    refine le_trans ?_ (scale_cut ht ht')
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg t)]
  exact le_trans (by nlinarith [sq_nonneg (t^2)])
    (mul_le_mul_of_nonneg_left hi (by linarith))

private theorem scaled_dev {r : ℝ} (hr : 1 ≤ r) (K : ConvexBody (E 2)) :
    Planar.dev (r⁻¹ • K) ≤ delta K r ^ 2 := by
  have hr' := zero_lt_one.trans_le hr
  rw [Planar.dev,delta,Real.sq_sqrt (avg_nn fun _ ↦ sq_nonneg _)]
  refine avg_mono (((continuous_supportOnSphere _).sub continuous_const).pow 2)
    (((continuous_supportOnSphere _).sub continuous_const).pow 2) (fun u ↦ ?_)
  rw [supportOnSphere_smul_body _ (inv_pos.mpr hr').le,
    show r⁻¹ * supportOnSphere K u - 1 = r⁻¹ * (supportOnSphere K u - r) by
      rw [mul_sub,inv_mul_cancel₀ hr'.ne'],mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    rw [sq]
    exact (mul_le_of_le_one_left (inv_pos.mpr hr').le (inv_le_one_of_one_le₀ hr)).trans
      (inv_le_one_of_one_le₀ hr))

theorem cap_example (ht : 0 < t) (hs : t ≤ 1/16) :
    ∃ K : ConvexBody (E 2), IsOriginSymmetric K ∧ HasOriginInInterior K ∧
      vol K = vol (unitBall 2) ∧ K ≤ (2:ℝ) • unitBall 2 ∧ 1 - 8*t^3 ≤ width (-1) K ∧
      ∀ r : ℝ, 1 ≤ r → Real.sqrt (schneiderAlpha 1 / 32) * t^3 ≤ delta K r := by
  have ht' : t^2 ≤ 1/2 := by nlinarith
  let K := normalized (cut t ht')
  have h0 := normalized_origin (cut_origin ht')
  refine ⟨K,normalized_symm (cut_symm ht'),h0,normalized_vol le_rfl (cut_origin ht'),?_,
    width_cut ht ht',?_⟩
  · have hs' : scale (cut t ht') ≤ 2 := by
      rw [← inv_le_inv₀ (by norm_num) (scale_pos (cut_origin ht'))]
      exact le_trans (by linarith [pow_le_pow_left₀ ht.le hs 3]) (scale_cut ht ht')
    apply le_iff_supportOnSphere_le.mpr
    intro u
    have hu := le_iff_supportOnSphere_le.mp (show cut t ht' ≤ unitBall 2 from fun _ hx ↦ hx.1) u
    rw [supportOnSphere_unitBall] at hu
    rw [show K = normalized (cut t ht') by rfl,normalized_eq,
      supportOnSphere_smul_body _ (scale_pos (cut_origin ht')).le,
      supportOnSphere_smul_body _ (by norm_num),supportOnSphere_unitBall,mul_one]
    exact (mul_le_of_le_one_right (scale_pos (cut_origin ht')).le hu).trans hs'
  intro r hr
  have hr' := zero_lt_one.trans_le hr
  let L := r⁻¹ • K
  obtain ⟨d,hd,h,he⟩ := Planar.planar_schneider L
  obtain ⟨u,hu⟩ := cut_top ht ht' hs
  have htop : supportOnSphere L u ≤ 1 - t^2/2 := by
    rw [show L = r⁻¹ • K by rfl,supportOnSphere_smul_body _ (inv_pos.mpr hr').le]
    exact (mul_le_of_le_one_left (supportOnSphere_pos_of_hasOriginInInterior h0 _).le
      (inv_le_one_of_one_le₀ hr)).trans hu
  have hd' : t^2/2 ≤ d := by linarith [(abs_le.mp (h u)).1]
  have ha := schneiderAlpha_pos (n:=1) le_rfl
  have hg : schneiderAlpha 1 * (t^2/2)^3 ≤ 4 * Planar.dev L := by
    by_cases hsmall : d ≤ 1
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' 3) ha.le).trans
        (he.trans (mul_le_mul_of_nonneg_right (by linarith) (Planar.dev_nonneg L)))
    · have hlarge : 1 ≤ d := (lt_of_not_ge hsmall).le
      have hh : schneiderAlpha 1 * d^2 ≤ 4 * Planar.dev L := by
        apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hlarge)
        linarith only [he,mul_le_mul_of_nonneg_right hlarge (Planar.dev_nonneg L)]
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ t^2/2) (by linarith : t^2/2 ≤ 1) 3
      exact (mul_le_mul_of_nonneg_left (by nlinarith : (t^2/2)^3 ≤ d^2) ha.le).trans hh
  have hdlt : 0 ≤ delta K r := Real.sqrt_nonneg _
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hdlt
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he' : Planar.dev L ≤ delta K r ^ 2 := scaled_dev hr K
  linarith only [hg,he']

end LpStability.Sharp




