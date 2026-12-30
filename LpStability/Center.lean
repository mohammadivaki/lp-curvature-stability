import LpStability.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import CurvatureImageIterations.ConvexGeometry.IsotropicEntropyAndOp

/-!
# Negative widths and the displacement of the center

For Lemma 3.1 parametrize the segment from e to s by e + t (s - e) for
0 ≤ t ≤ 1. Thus the spherical second moment includes the factor ‖s - e‖².
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ} {e s : E n}

def c₀ (n : ℕ) (p : ℝ) : ℝ := 2 * (n:ℝ) / (p * (p - 1))

def c₁ (n : ℕ) (p : ℝ) : ℝ := max ((n:ℝ) / (p + n)) (-(n:ℝ) / p)

namespace Negative

theorem int {F : Type*} [NormedAddCommGroup F] {f : Sphere n → F} (hf : Continuous f) : Integrable f (sphereMeasure n) := by
  let : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mono {f g : Sphere n → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ u, f u ≤ g u) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (integral_mono (int hf) (int hg) h) measureReal_nonneg

theorem const (hn : 0 < n) (a : ℝ) : avg (n := n) (fun _ ↦ a) = a := by
  rw [avg, integral_const, smul_eq_mul, mul_div_cancel_left₀ _ (sphereMeasure_real_univ_pos hn).ne']

theorem mul (a : ℝ) (f : Sphere n → ℝ) : avg (fun u ↦ a * f u) = a * avg f := by
  rw [avg, integral_const_mul, avg, mul_div_assoc]

theorem add {f g : Sphere n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u ↦ f u + g u) = avg f + avg g := by
  rw [avg, integral_add (int hf) (int hg), add_div]
  rfl

theorem sub {f g : Sphere n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun u ↦ f u - g u) = avg f - avg g := by
  rw [avg, integral_sub (int hf) (int hg), sub_div]
  rfl

theorem pos (hn : 0 < n) (p : ℝ) (hK : HasOriginInInterior K) : 0 < powerMean p K := by
  apply div_pos _ (sphereMeasure_real_univ_pos hn)
  simpa [lpSupportIntegral, PosContSphere.one_apply] using
    lpSupportIntegral_pos hn p (PosContSphere.one n) hK

theorem cont (p : ℝ) (hK : HasOriginInInterior K) :
    Continuous (fun u ↦ supportOnSphere K u ^ p) :=
  (continuous_supportOnSphere K).rpow_const fun u ↦ Or.inl
    (supportOnSphere_pos_of_hasOriginInInterior hK u).ne'

theorem second_moment (v : E n) :
    avg (fun u : Sphere n ↦ ⟪v,u.val⟫ ^ 2) = ‖v‖ ^ 2 / n := by
  have he := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure v v
  rw [TauCeti.Probability.uniformSphereMeasure_def,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_inv,real_inner_self_eq_norm_sq] at he
  simpa [avg,measureReal_def,sphereMeasure,sq,div_eq_inv_mul,E] using he

theorem support_le_diam (he : e ∈ (K : Set (E n))) (u : Sphere n) :
    supportOnSphere (translate K (-e)) u ≤ diam (K : Set (E n)) := by
  obtain ⟨x,hx,hxe⟩ := exists_mem_supportFn_eq K u.val
  have hd := dist_le_diam_of_mem K.isCompact.isBounded hx he
  rw [dist_eq_norm] at hd
  rw [← supportOnSphere_sub_inner_eq_translate, supportOnSphere, ← hxe, ← inner_sub_left]
  exact (real_inner_le_norm _ _).trans (by simpa [mem_sphere_zero_iff_norm.mp u.property] using hd)

private def pathH (K : ConvexBody (E n)) (e v : E n) (t : ℝ) (u : Sphere n) :=
  supportOnSphere K u - ⟪e + t • v,u.val⟫

private theorem pathH_eq (K : ConvexBody (E n)) (e v : E n) (t : ℝ) (u : Sphere n) :
    pathH K e v t u = supportOnSphere (translate K (-(e + t • v))) u :=
  supportOnSphere_sub_inner_eq_translate _ _ _

private theorem pathH_cont (K : ConvexBody (E n)) (e v : E n) (t : ℝ) :
    Continuous (pathH K e v t) :=
  (continuous_supportOnSphere K).sub (continuous_const.inner continuous_subtypeVal)

private theorem deriv_avg {F D : ℝ → Sphere n → ℝ} {t : ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hc : ∀ a ∈ closedBall t δ, Continuous (F a))
    (hD : ContinuousOn (Function.uncurry D) (closedBall t δ ×ˢ univ))
    (hd : ∀ u, ∀ a ∈ closedBall t δ, HasDerivAt (fun a ↦ F a u) (D a u) a) :
    HasDerivAt (fun a ↦ avg (F a)) (avg (D t)) t := by
  let : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t δ).prod isCompact_univ).bddAbove_image hD.norm
  have hmem : t ∈ closedBall t δ := mem_closedBall_self hδ.le
  have hi : Continuous (D t) := continuousOn_univ.mp (hD.uncurry_left t hmem)
  have hb : ∀ᵐ u ∂sphereMeasure n, ∀ a ∈ closedBall t δ, ‖D a u‖ ≤ B :=
    Eventually.of_forall fun u a ha ↦ hB (mem_image_of_mem _ (show (a,u) ∈
      closedBall t δ ×ˢ univ from ⟨ha,mem_univ _⟩))
  have hi' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereMeasure n) (F := F) (F' := D) (bound := fun _ ↦ B) (closedBall_mem_nhds t hδ)
    (eventually_of_mem (closedBall_mem_nhds t hδ) fun a ha ↦ (hc a ha).aestronglyMeasurable)
    (int (hc t hmem)) hi.aestronglyMeasurable hb (integrable_const B)
    (Eventually.of_forall hd)
  exact hi'.2.div_const ((sphereMeasure n).real univ)

private theorem pathH_pos {t : ℝ} (v : E n) (ht : e + t • v ∈ interior (K : Set (E n))) :
    ∃ δ > 0, ∀ a ∈ closedBall t δ, ∀ u, 0 < pathH K e v a u := by
  have hpath : Continuous (fun a : ℝ ↦ e + a • v) := by fun_prop
  have hopen : (fun a : ℝ ↦ e + a • v) ⁻¹' interior (K : Set (E n)) ∈ 𝓝 t :=
    hpath.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ht)
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hopen
  have hpos : ∀ a ∈ closedBall t δ, ∀ u, 0 < pathH K e v a u :=
    fun a ha ↦ supportOnSphere_sub_inner_pos (M := K) (x := e + a • v) (hsub ha)
  exact ⟨δ,hδ,hpos⟩

private theorem pathH_derive (K : ConvexBody (E n)) (e v : E n) (u : Sphere n) (a : ℝ) :
    HasDerivAt (fun b ↦ pathH K e v b u) (-⟪v,u.val⟫) a := by
  simp only [pathH,inner_add_left,real_inner_smul_left]
  simpa only [one_mul] using! (((hasDerivAt_id' a).mul_const ⟪v,u.val⟫).const_add
        ⟪e,u.val⟫).const_sub (supportOnSphere K u)

private theorem parametric_cont {p t δ : ℝ} {w c : Sphere n → ℝ} {H : ℝ → Sphere n → ℝ}
    (hw : Continuous w) (hc : Continuous c) (hp : Continuous (Function.uncurry H))
    (hpos : ∀ a ∈ closedBall t δ, ∀ u, 0 < H a u) :
    ContinuousOn (fun z : ℝ × Sphere n ↦ w z.2 * (c z.2 * H z.1 z.2 ^ (p-1)))
        (closedBall t δ ×ˢ univ) := by
  have hr : ContinuousOn (fun z : ℝ × Sphere n ↦ H z.1 z.2 ^ (p-1))
      (closedBall t δ ×ˢ univ) :=
    hp.continuousOn.rpow_const (fun z hz ↦ Or.inl (hpos z.1 hz.1 z.2).ne')
  exact (hw.comp continuous_snd).continuousOn.mul ((hc.comp continuous_snd).continuousOn.mul hr)

private theorem pathH_joint (K : ConvexBody (E n)) (e v : E n) :
    Continuous (Function.uncurry (pathH K e v)) := by
  unfold Function.uncurry pathH
  have hK := continuous_supportOnSphere K
  fun_prop

private theorem weighted_aux {t δ : ℝ} (p : ℝ) {H : ℝ → Sphere n → ℝ} {w c : Sphere n → ℝ}
    (hw : Continuous w) (hc : Continuous c) (hH : Continuous (Function.uncurry H))
    (hH' : ∀ a, Continuous (H a))
    (dh : ∀ u a, HasDerivAt (fun b ↦ H b u) (c u) a)
    (hδ : 0 < δ) (hpos : ∀ a ∈ closedBall t δ, ∀ u, 0 < H a u) :
    HasDerivAt (fun a ↦ avg (fun u ↦ w u * H a u ^ p))
      (avg (fun u ↦ w u * (c u * p * H t u ^ (p-1)))) t := by
  refine deriv_avg (F := fun a u ↦ w u * H a u ^ p)
    (D := fun a u ↦ w u * (c u * p * H a u ^ (p-1))) hδ ?_ ?_ ?_
  · exact fun a ha ↦ hw.mul ((hH' a).rpow_const fun u ↦ Or.inl (hpos a ha u).ne')
  · exact parametric_cont (p := p) (c := fun u ↦ c u * p)
      hw (hc.mul continuous_const) hH hpos
  · intro u a ha
    exact ((dh u a).rpow_const (p := p) (Or.inl (hpos a ha u).ne')).const_mul (w u)

private theorem deriv_weighted {t : ℝ} (p : ℝ) (v : E n)
    (ht : e + t • v ∈ interior (K : Set (E n))) {w : Sphere n → ℝ} (hw : Continuous w) :
    HasDerivAt (fun a ↦ avg (fun u ↦ w u * pathH K e v a u ^ p))
      (avg (fun u ↦ w u * (-⟪v,u.val⟫ * p * pathH K e v t u ^ (p-1)))) t := by
  obtain ⟨δ,hδ,hpos⟩ := pathH_pos v ht
  exact weighted_aux p (H := pathH K e v) (c := fun u ↦ -⟪v,u.val⟫) hw
    (continuous_const.inner continuous_subtypeVal).neg (pathH_joint K e v)
    (pathH_cont K e v) (pathH_derive K e v) hδ hpos

private theorem first_zero (he : IsCenter p K e) (v : E n) :
    avg (fun u ↦ (-⟪v,u.val⟫ * p) * pathH K e v 0 u ^ (p - 1)) = 0 := by
  let L := translate K (-e)
  have hL : HasOriginInInterior L := hasOriginInInterior_translate_neg he.1
  let g (u : Sphere n) := supportOnSphere L u ^ (p-1) • u.val
  have hc : Continuous g := (cont (p-1) hL).smul continuous_subtypeVal
  have hg : ∫ u, g u ∂sphereMeasure n = 0 := by
    have hh := he.2
    unfold SatisfiesCentroidCond at hh
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)) hh
    dsimp [g,L]
    rw [one_mul, ← Real.rpow_neg
      (supportOnSphere_pos_of_hasOriginInInterior hL u).le,neg_sub]
  have hI : ∫ u, ⟪v,g u⟫ ∂sphereMeasure n = 0 := by rw [integral_inner (𝕜 := ℝ) (int hc),hg,inner_zero_right]
  have heq : (fun u ↦ (-⟪v,u.val⟫ * p) * pathH K e v 0 u ^ (p - 1)) =
      (fun u ↦ (-p) * ⟪v,g u⟫) := by
    funext u
    simp only [pathH_eq,zero_smul,add_zero,g,L,real_inner_smul_right]
    ring
  rw [heq,mul,avg,hI,zero_div,mul_zero]

private theorem quadratic (f g h : ℝ → ℝ) (A : ℝ)
    (df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (hg : g 0 = 0) (hh : ∀ t ∈ Icc (0:ℝ) 1, 2 * A ≤ h t) :
    A ≤ f 1 - f 0 := by
  have mono_aux : ∀ (F G : ℝ → ℝ), (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (G t) t) →
      (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ G t) → MonotoneOn F (Icc 0 1) := by
    intro F G hd hp
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hp t (interior_subset ht))
  have hg' := mono_aux (fun t ↦ g t - 2*A*t) (fun t ↦ h t - 2*A)
    (fun t ht ↦ by simpa using! (dg t ht).sub ((hasDerivAt_id' t).const_mul (2*A)))
    (fun t ht ↦ sub_nonneg.mpr (hh t ht))
  have hf' := mono_aux (fun t ↦ f t - A*t^2) (fun t ↦ g t - 2*A*t)
    (fun t ht ↦ by
      convert (df t ht).sub (((hasDerivAt_id' t).pow 2).const_mul A) using 1
      norm_num
      ring)
    (fun t ht ↦ by simpa [hg] using hg' (left_mem_Icc.mpr zero_le_one) ht ht.1)
  have he := hf' (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp at he
  linarith


theorem c₀_pos (hn : 2 ≤ n) (hp : p < 0) : 0 < c₀ n p := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact div_pos (by positivity) (mul_pos_of_neg_of_neg hp (by linarith))

theorem diam_pos (hn : 2 ≤ n) (he : e ∈ interior (K : Set (E n))) :
    0 < diam (K : Set (E n)) := by
  let u : Sphere n := ⟨EuclideanSpace.single ⟨0,by omega⟩ (1:ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  exact (supportOnSphere_pos_of_hasOriginInInterior (hasOriginInInterior_translate_neg he) u).trans_le
    (support_le_diam (interior_subset he) u)

set_option maxHeartbeats 800000 in
theorem segment (hn : 2 ≤ n) (hp : p < 0) (he : IsCenter p K e)
    (hs : s ∈ interior (K : Set (E n))) :
    ‖e - s‖ ^ 2 ≤ c₀ n p *
      (powerMean p (translate K (-s)) - powerMean p (translate K (-e))) *
      diam (K : Set (E n)) ^ (2 - p) := by
  let v := s - e
  let D := diam (K : Set (E n))
  have hd : 0 < D := diam_pos hn he.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc := c₀_pos hn hp
  have hp' : 0 < p * (p - 1) := mul_pos_of_neg_of_neg hp (by linarith)
  have hs' : ∀ t ∈ Icc (0:ℝ) 1, e + t • v ∈ interior (K : Set (E n)) :=
    fun t ht ↦ K.convex.interior.add_smul_sub_mem he.1 hs ht
  let f (t : ℝ) := avg (fun u ↦ pathH K e v t u ^ p)
  let g (t : ℝ) := avg (fun u ↦ (-⟪v,u.val⟫ * p) * pathH K e v t u ^ (p-1))
  let h (t : ℝ) := avg (fun u ↦ (-⟪v,u.val⟫ * p) *
    (-⟪v,u.val⟫ * (p-1) * pathH K e v t u ^ (p-1-1)))
  have df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    simpa only [one_mul] using deriv_weighted p v (hs' t ht) (continuous_const (y := (1:ℝ)))
  have hvc : Continuous (fun u : Sphere n ↦ ⟪v,u.val⟫) := continuous_const.inner continuous_subtypeVal
  have dg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t :=
    fun t ht ↦ deriv_weighted (p-1) v (hs' t ht) (hvc.neg.mul continuous_const)
  let A := (p * (p-1) * D ^ (p-2)) * (‖v‖^2 / (n:ℝ)) / 2
  have hA : ∀ t ∈ Icc (0:ℝ) 1, 2 * A ≤ h t := by
    intro t ht
    have hh := hs' t ht
    have hpow : Continuous (fun u ↦ pathH K e v t u ^ (p-1-1)) :=
      (pathH_cont K e v t).rpow_const fun u ↦ Or.inl (supportOnSphere_sub_inner_pos hh u).ne'
    unfold A h
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← second_moment, ← mul]
    refine mono (continuous_const.mul (hvc.pow 2)) ((hvc.neg.mul continuous_const).mul
      ((hvc.neg.mul continuous_const).mul hpow)) (fun u ↦ ?_)
    have hle : pathH K e v t u ≤ D := by
      rw [pathH_eq]
      exact support_le_diam (interior_subset hh) u
    have hd' : D ^ (p-2) ≤ pathH K e v t u ^ (p-1-1) := by
      rw [show p-1-1 = p-2 by ring]
      exact Real.rpow_le_rpow_of_nonpos (supportOnSphere_sub_inner_pos hh u) hle (by linarith)
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hp'.le)
      (sq_nonneg ⟪v,u.val⟫) using 1
    ring
  have hq := quadratic f g h A df dg (first_zero he v) hA
  have h1 : f 1 = powerMean p (translate K (-s)) := by
    simp only [f,pathH_eq,v,powerMean,one_smul,show e + (s - e) = s by abel]
  have h0 : f 0 = powerMean p (translate K (-e)) := by
    simp [f,pathH_eq,powerMean]
  rw [h1,h0] at hq
  have hD : 0 < D ^ (2-p) := Real.rpow_pos_of_pos hd _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hc.le) hD.le)
  unfold A c₀
  rw [show p-2 = -(2-p) by ring,Real.rpow_neg hd.le, norm_sub_rev e s]
  dsimp only [v,D] at *
  apply le_of_eq
  field_simp [hp.ne, (show p-1 ≠ 0 by linarith)]

theorem center_min (hn : 2 ≤ n) (hp : p < 0) (he : IsCenter p K e)
    (hs : s ∈ interior (K : Set (E n))) :
    powerMean p (translate K (-e)) ≤ powerMean p (translate K (-s)) := by
  have hh := (sq_nonneg _).trans (segment hn hp he hs)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left hh (Real.rpow_pos_of_pos (diam_pos hn he.1) _))
    (c₀_pos hn hp))


theorem santalo (hn : 2 ≤ n) (hvol : vol K = vol (unitBall n))
    (hs : IsCenter (-(n:ℝ)) K s) : powerMean (-(n:ℝ)) (translate K (-s)) ≤ 1 := by
  let L := translate K (-s)
  have hL : HasOriginInInterior L := hasOriginInInterior_translate_neg hs.1
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hc : IsCenter (-(n:ℝ)) L 0 := by
    refine ⟨hL,?_⟩
    rw [neg_zero, translate_zero]
    exact hs.2
  obtain ⟨y,hy,hB⟩ := blaschke_santalo hn L hL
  have hmin := center_min hn (neg_neg_of_pos hnR) hc hy
  rw [neg_zero,translate_zero] at hmin
  refine hmin.trans ?_
  have hVL : vol L = vol (unitBall n) := (vol_translate K (-s)).trans hvol
  rw [hVL,sq,vol_polarBody hn'] at hB
  have hb := le_of_mul_le_mul_left hB (vol_unitBall_pos n)
  rw [one_div, inv_mul_le_iff₀ hnR] at hb
  rw [powerMean,avg,div_le_iff₀ (sphereMeasure_real_univ_pos hn'),one_mul,sphereMeasure_real_univ hn']
  exact hb

theorem santalo_power (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0)
    (hvol : vol K = vol (unitBall n)) (hs : IsCenter (-(n:ℝ)) K s) :
    powerMean p (translate K (-s)) ≤ 1 := by
  let L := translate K (-s)
  have hL : HasOriginInInterior L := hasOriginInInterior_translate_neg hs.1
  have hn' : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn'
  let a := -p / (n:ℝ)
  have ha : 0 ≤ a := (div_pos (neg_pos.mpr hp') hnR).le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_iff₀ hnR).mpr (by linarith))
  have hA := cont (-(n:ℝ)) hL
  calc powerMean p L
    _ ≤ avg (fun u ↦ a * supportOnSphere L u ^ (-(n:ℝ)) + (1-a)) := by
      refine mono (cont p hL) ((continuous_const.mul hA).add continuous_const) (fun u ↦ ?_)
      have hv := supportOnSphere_pos_of_hasOriginInInterior hL u
      have hh := Real.geom_mean_le_arith_mean2_weighted ha hb
        (Real.rpow_nonneg hv.le (-(n:ℝ))) zero_le_one (by ring)
      rw [Real.one_rpow,mul_one,mul_one,← Real.rpow_mul hv.le,
        show -(n:ℝ) * a = p by unfold a; field_simp] at hh
      exact hh
    _ = a * powerMean (-(n:ℝ)) L + (1-a) := by
      rw [add (f := fun u ↦ a * supportOnSphere L u ^ (-(n:ℝ))) (g := fun _ ↦ 1-a)
          (continuous_const.mul hA) continuous_const,mul,const hn']
      rfl
    _ ≤ 1 := by
      have he : powerMean (-(n:ℝ)) L ≤ 1 := santalo hn hvol hs
      nlinarith

end Negative

theorem center_bound (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0)
    (hvol : vol K = vol (unitBall n)) (he : IsCenter p K e) :
    powerMean p (translate K (-e)) ≤ 1 := by
  obtain ⟨s,hs,hc⟩ := exists_entropyPoint_isotropic hn (p := -(n:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) ⟨e,he.1⟩
  exact (Negative.center_min hn hp' he hs).trans (Negative.santalo_power hn hp hp' hvol ⟨hs,hc⟩)

/-- The displacement of the p-center from the Santaló point, Lemma 3.1. -/
theorem lemma_3_1 (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0)
    (hvol : vol K = vol (unitBall n)) (he : IsCenter p K e) (hs : IsCenter (-(n:ℝ)) K s) :
    ‖e - s‖ ^ 2 ≤ c₀ n p * (1 - powerMean p (translate K (-e))) *
      diam (K : Set (E n)) ^ (2 - p) :=
  (Negative.segment hn hp' he hs.1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub (Negative.santalo_power hn hp hp' hvol hs) le_rfl)
      (Negative.c₀_pos hn hp').le) (Real.rpow_nonneg diam_nonneg _))

end LpStability
