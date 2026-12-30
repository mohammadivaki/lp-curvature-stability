import LpStability.PlanarNormalize
import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection

/-!
# Width and mixed area in the plane

For a centrally symmetric body of mean support one we compare K and B
after adding the same segment to either body. The two planar Minkowski
inequalities give the pointwise estimate for both signs of h_K − 1.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace Pointwise

namespace LpStability.Planar

open Urysohn

variable {K L : ConvexBody (E 2)}

private def ontoLine (u : Sphere 2) : projectionGrassmannian (E 2) 1 :=
  ⟨(ℝ ∙ u.val).starProjection, starProjection_mem_projectionGrassmannian_iff.mpr
    (finrank_span_singleton (unit_ne u))⟩

private theorem along_line (hs : IsOriginSymmetric K) (u : Sphere 2) (t : ℝ) :
    supportFn K (t • u.val) = |t| * supportOnSphere K u := by
  rcases le_total 0 t with ht|ht
  · rw [supportFn_smul_vec K ht,abs_of_nonneg ht]
    rfl
  · rw [← supportFn_neg_of_symmetric hs,← neg_smul,supportFn_smul_vec K (neg_nonneg.mpr ht),
      abs_of_nonpos ht]
    rfl

private theorem projection_length (hs : IsOriginSymmetric K) (u : Sphere 2)
    (hu : 0 ≤ supportOnSphere K u) :
    K.projVol (ontoLine u) = 2 * supportOnSphere K u := by
  let P := (ontoLine u).val
  let h := supportOnSphere K u
  have hp : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (ontoLine u).property.1
  have he : linearImage P.toLinearMap K = linearImage P.toLinearMap (h • unitBall 2) := by
    apply ext_of_supportOnSphere_eq
    intro w
    have hl : P w.val = ⟪u.val,w.val⟫ • u.val :=
      Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere u) w.val
    rw [supportOnSphere,supportOnSphere,support_image,support_image,hp,hl,
      along_line hs,supportFn_smul_body _ hu,
      along_line (isOriginSymmetric_unitBall 2),supportOnSphere_unitBall,mul_one,mul_comm]
  have hi : P '' (K : Set (E 2)) = P '' (h • unitBall 2 : ConvexBody (E 2)) :=
    congrArg (fun A : ConvexBody (E 2) ↦ (A : Set (E 2))) he
  have hev : K.projVol (ontoLine u) = (h • unitBall 2).projVol (ontoLine u) := by
    rw [ConvexBody.projVol_def,ConvexBody.projVol_def]
    unfold P at hi
    rw [hi]
  have hB : (unitBall 2).projVol (ontoLine u) = 2 := ConvexBody.projVol_unitBall_two_one _
  rw [hev,ConvexBody.projVol_smul hu,pow_one,hB,mul_comm]

local instance : Fact (Module.finrank ℝ (E 2) = 2) := ⟨by simp⟩

private def normal (u : Sphere 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation u.val

private def transverse (u : Sphere 2) (t : ℝ) := t • ConvexBody.symmSegment (normal u)

private theorem add_transverse (hs : IsOriginSymmetric K) (u : Sphere 2)
    (hu : 0 ≤ supportOnSphere K u) {t : ℝ} (ht : 0 ≤ t) :
    vol (K + transverse u t) = vol K + 4*t*supportOnSphere K u := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  have hv : ‖normal u‖ = 1 := by rw [normal,LinearIsometryEquiv.norm_map,norm_eq_of_mem_sphere]
  have hp : (ontoLine u).val (normal u) = 0 := by
    change (ℝ ∙ u.val).starProjection (o.rightAngleRotation u.val) = 0
    rw [Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere u),
      real_inner_comm,Orientation.inner_rightAngleRotation_self,zero_smul]
  have h : vol (K + transverse u t) = vol K + 2*t*K.projVol (ontoLine u) :=
    ConvexBody.volume_real_add_smul_symmSegment K hv (P := ontoLine u) hp ht
  rw [h,projection_length hs u hu]
  ring


private theorem mixed_area (K L : ConvexBody (E 2)) :
    vol (K+L) = vol K + 2 * ConvexBody.mixedQuermassintegral 0 K L + vol L := by
  simp only [vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2)]
  exact second_add le_rfl _ _

private theorem planar_af {c : ℝ} (h : vol (K+L) = vol K + 2*c + vol L) :
    vol K * vol L ≤ c^2 := by
  have hc : c = ConvexBody.mixedQuermassintegral 0 K L := by linarith only [h,mixed_area K L]
  rw [hc,vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2),
    vol_eq_quermassintegralMixed_zero (by decide : 1 ≤ 2)]
  simpa using ConvexBody.quermassintegralMixed_genMinkowski le_rfl le_rfl K L

private theorem segment_bounds (hs : IsOriginSymmetric K) (hm : mean K = 1)
    (u : Sphere 2) (hu : 0 ≤ supportOnSphere K u) (s : ℝ) (hs' : 0 ≤ s) :
    vol K / vol (unitBall 2) + 2*s*supportOnSphere K u ≤ (1+s)^2 ∧
    vol K / vol (unitBall 2) * (1+2*s) ≤ (1+s*supportOnSphere K u)^2 := by
  let B := unitBall 2
  let a := vol B
  have ha : 0 < a := vol_unitBall_pos 2
  let t := a*s/2
  have ht : 0 ≤ t := by unfold t; positivity
  let S := transverse u t
  have hB : IsOriginSymmetric B := isOriginSymmetric_unitBall 2
  have hKB : IsOriginSymmetric (K+B) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨-x,hs _ hx,-y,hB _ hy,(neg_add x y).symm⟩
  have hb : supportOnSphere B u = 1 := supportOnSphere_unitBall u
  have hk : supportOnSphere (K+B) u = supportOnSphere K u + 1 := by
    rw [← hb]
    exact ConvexBody.innerSupportFun_add K B u.val
  have hv : vol (K+B) = vol K + 3*a := by
    dsimp only [a,B]
    rw [mixed_area,pair_mean,hm]
    ring
  have h₁ : vol (K+S) = vol K + 4*t*supportOnSphere K u := add_transverse hs u hu ht
  have h₂ : vol (B+S) = a + 4*t := by
    rw [show S = transverse u t by rfl,add_transverse hB u (by rw [hb];norm_num) ht,hb,mul_one]
  have h₃ : vol (K+B+S) = vol K + 3*a + 4*t*(supportOnSphere K u + 1) := by
    rw [show S = transverse u t by rfl,add_transverse hKB u (by rw [hk];positivity) ht,hk,hv]
  constructor
  · have hh : vol (K+S) * vol B ≤ (a+2*t)^2 := by
      apply planar_af
      rw [add_right_comm K S B,h₃,h₁]
      change _ = _ + a
      ring
    rw [h₁] at hh
    change vol K / a + _ ≤ _
    change (vol K + 4*t*supportOnSphere K u)*a ≤ _ at hh
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    convert hh using 1 <;> unfold t <;> field_simp
    ring
  · have hh : vol K * vol (B+S) ≤ (a+2*t*supportOnSphere K u)^2 := by
      apply planar_af
      rw [← add_assoc,h₃,h₂]
      ring
    rw [h₂] at hh
    change vol K / a * _ ≤ _
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    convert hh using 1 <;> unfold t <;> field_simp
    ring

private theorem optimize_segment {a h : ℝ} (hp : 0 < h)
    (hb : ∀ s : ℝ, 0 ≤ s → a + 2*s*h ≤ (1+s)^2 ∧ a * (1+2*s) ≤ (1+s*h)^2) :
    (h-1)^2 ≤ 1 - a := by
  rcases le_total 1 h with hu | hu
  · linarith only [(hb (h-1) (sub_nonneg.mpr hu)).1]
  · have hv := (hb ((1-h)/h) (div_nonneg (sub_nonneg.mpr hu) hp.le)).2
    rw [div_mul_cancel₀ _ hp.ne',show 1+2*((1-h)/h) = (2-h)/h by field_simp;ring,
      ← mul_div_assoc,div_le_iff₀ hp] at hv
    have he : a ≤ (2-h)*h := by
      apply le_of_mul_le_mul_right _ (show 0 < 2-h by linarith)
      linarith only [hv]
    linarith only [he]

/-- The isoperimetric deficit controls each width after normalization of
the mean support function. No regularity is needed. -/
theorem width_gap (h0 : HasOriginInInterior K) (hs : IsOriginSymmetric K)
    (hm : Urysohn.mean K = 1) (u : Sphere 2) :
    (supportOnSphere K u - 1)^2 ≤ 1 - vol K / vol (unitBall 2) :=
  optimize_segment (supportOnSphere_pos_of_hasOriginInInterior h0 u)
    (segment_bounds hs hm u (supportOnSphere_pos_of_hasOriginInInterior h0 u).le)

end LpStability.Planar


