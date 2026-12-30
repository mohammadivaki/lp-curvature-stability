import LpStability.Basic

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {a b c : ℝ}

/-- The sandwich in the definition on page 4, allowing two translations. -/
def IsFactor (K L : ConvexBody (E n)) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∃ (T : E n ≃ₗ[ℝ] E n) (x y : E n),
    translate K (-x) ≤ linearImage T.toLinearMap (translate L (-y)) ∧
    linearImage T.toLinearMap (translate L (-y)) ≤ c • translate K (-x)

def BanachMazur (K L : ConvexBody (E n)) : ℝ :=
  sInf {c | IsFactor K L c}

theorem IsFactor.bound (hc : IsFactor K L c) : BanachMazur K L ≤ c :=
  csInf_le ⟨1,fun _ h ↦ h.1⟩ hc

private theorem image_translate (T : E n ≃ₗ[ℝ] E n) (K : ConvexBody (E n)) (x : E n) :
    linearImage T.toLinearMap (translate K (-x)) =
      translate (linearImage T.toLinearMap K) (-T x) := by
  ext y
  simp only [SetLike.mem_coe,mem_translate,sub_neg_eq_add]
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z + x,?_,map_add T _ _⟩
    simpa only [SetLike.mem_coe,mem_translate,sub_neg_eq_add] using hz
  · rintro ⟨z,hz,he⟩
    refine ⟨z - x,?_,?_⟩
    · simpa only [SetLike.mem_coe,mem_translate,sub_neg_eq_add,sub_add_cancel] using hz
    · rw [map_sub,he]
      exact add_sub_cancel_right _ _

private theorem image_dilation (T : E n ≃ₗ[ℝ] E n) (K : ConvexBody (E n)) (c : ℝ) :
    linearImage T.toLinearMap (c • K) = c • linearImage T.toLinearMap K := by
  ext y
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨T z,⟨z,hz,rfl⟩,(map_smul T _ _).symm⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨c • z,⟨z,hz,rfl⟩,map_smul T _ _⟩

theorem IsFactor.linear (T : E n ≃ₗ[ℝ] E n) (hc : IsFactor K L c) :
    IsFactor (linearImage T.toLinearMap K) L c := by
  obtain ⟨h,A,x,y,hk,hl⟩ := hc
  refine ⟨h,A.trans T,T x,y,?_⟩
  have he : (A.trans T).toLinearMap = T.toLinearMap.comp A.toLinearMap := rfl
  rw [he,linearImage_comp,← image_translate T K x,← image_dilation]
  exact ⟨Set.image_mono hk,Set.image_mono hl⟩

theorem banachMazur_linearImage (T : E n ≃ₗ[ℝ] E n) (K L : ConvexBody (E n)) :
    BanachMazur (linearImage T.toLinearMap K) L = BanachMazur K L := by
  apply congrArg sInf
  ext c
  refine ⟨fun h ↦ ?_,IsFactor.linear T⟩
  have hh := IsFactor.linear T.symm h
  rwa [← linearImage_comp,T.symm_comp,linearImage_id] at hh


theorem factor_unitBall (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ u, a ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ b) :
    IsFactor K (unitBall n) (b/a) := by
  let T : E n ≃ₗ[ℝ] E n := LinearEquiv.smulOfUnit (Units.mk0 b (ha.trans_le hab).ne')
  have he : linearImage T.toLinearMap (unitBall n) = b • unitBall n := by
    ext x
    rfl
  refine ⟨(one_le_div ha).mpr hab,T,0,0,?_⟩
  rw [neg_zero,translate_zero,translate_zero,he,le_iff_supportOnSphere_le,
    le_iff_supportOnSphere_le]
  have hb := ha.trans_le hab
  constructor
  · intro u
    rw [supportOnSphere_smul_body _ hb.le,supportOnSphere_unitBall,mul_one]
    exact (hs u).2
  · intro u
    rw [supportOnSphere_smul_body _ hb.le,supportOnSphere_unitBall,mul_one,
      supportOnSphere_smul_body _ (div_pos hb ha).le]
    exact (div_mul_cancel₀ _ ha.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hs u).1 (div_pos hb ha).le)

theorem banachMazur_le_unitBall (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ u, a ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ b) :
    BanachMazur K (unitBall n) ≤ b/a :=
  (factor_unitBall ha hab hs).bound

theorem one_le_banachMazur_unitBall (h0 : HasOriginInInterior K) :
    1 ≤ BanachMazur K (unitBall n) := by
  obtain ⟨a,b,ha,hs⟩ := exists_bounds_supportOnSphere h0
  have hh := factor_unitBall ha (le_max_left a b)
    (K := K) (fun u ↦ ⟨(hs u).1,(hs u).2.trans (le_max_right _ _)⟩)
  exact le_csInf ⟨_,hh⟩ fun _ h ↦ h.1

end LpStability
