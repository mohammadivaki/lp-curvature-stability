import LpStability.BanachMazur

/-!
# Attainment in the definition of the Banach–Mazur distance

A bound on the dilation factor bounds the linear map on a ball in the
second body. The first inclusion prevents a singular limit. For a factor
greater than one the two translation points belong to the respective bodies.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set
open scoped RealInnerProductSpace Pointwise Topology

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {c C : ℝ}

namespace Attainment

private theorem factor_exists (hi : (interior (K : Set (E n))).Nonempty)
    (hj : (interior (L : Set (E n))).Nonempty) : ∃ c, IsFactor K L c := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  obtain ⟨a,A,ha,hA⟩ := exists_bounds_supportOnSphere (hasOriginInInterior_translate_neg hx)
  obtain ⟨b,B,hb,hB⟩ := exists_bounds_supportOnSphere (hasOriginInInterior_translate_neg hy)
  let r := min a b
  let R := max r (max A B)
  have hr : 0 < r := lt_min ha hb
  let q := R/r
  have hq : 1 ≤ q := (one_le_div hr).mpr (le_max_left _ _)
  have hq' := zero_lt_one.trans_le hq
  let T : E n ≃ₗ[ℝ] E n := LinearEquiv.smulOfUnit (Units.mk0 q hq'.ne')
  have hT : linearImage T.toLinearMap (translate L (-y)) = q • translate L (-y) := by
    ext z
    rfl
  refine ⟨q*q,one_le_mul_of_one_le_of_one_le hq hq,T,x,y,?_⟩
  rw [hT,le_iff_supportOnSphere_le,le_iff_supportOnSphere_le]
  have he : R = q*r := (div_mul_cancel₀ _ hr.ne').symm
  constructor
  · intro u
    rw [supportOnSphere_smul_body _ hq'.le]
    exact ((hA u).2.trans ((le_max_left A B).trans (le_max_right r _))).trans
      (he.le.trans (mul_le_mul_of_nonneg_left ((min_le_right a b).trans (hB u).1) hq'.le))
  · intro u
    rw [supportOnSphere_smul_body _ hq'.le,supportOnSphere_smul_body _ (mul_self_nonneg _),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (((hB u).2.trans ((le_max_right A B).trans (le_max_right r _))).trans
        (he.le.trans (mul_le_mul_of_nonneg_left ((min_le_left a b).trans (hA u).1) hq'.le))) hq'.le

private abbrev Data (n : ℕ) := ℝ × (E n →L[ℝ] E n) × E n × E n

private def sandwich (K L : ConvexBody (E n)) (d : Data n) : Prop :=
  (∀ k : (K : Set (E n)), ∃ l : (L : Set (E n)),
      d.2.1 (l.val - d.2.2.2) = k.val - d.2.2.1) ∧
  (∀ l : (L : Set (E n)), ∃ k : (K : Set (E n)),
      d.2.1 (l.val - d.2.2.2) = d.1 • (k.val - d.2.2.1))

private theorem closed_ex {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {p : X → Y → Prop}
    (h : IsClosed {z : X × Y | p z.1 z.2}) : IsClosed {x | ∃ y, p x y} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  simp

private theorem closed_sandwich (K L : ConvexBody (E n)) :
    IsClosed {d | sandwich K L d} := by
  let : CompactSpace (K : Set (E n)) := isCompact_iff_compactSpace.mp K.isCompact
  let : CompactSpace (L : Set (E n)) := isCompact_iff_compactSpace.mp L.isCompact
  unfold sandwich
  rw [ofPred_and,ofPred_forall,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun k ↦ ?_) (isClosed_iInter fun l ↦ ?_)
  · apply closed_ex
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · apply closed_ex
    exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem factor_of_sandwich (hi : (interior (K : Set (E n))).Nonempty)
    {d : Data n} (hc : 1 ≤ d.1) (hs : sandwich K L d) : IsFactor K L d.1 := by
  let T := d.2.1.toLinearMap
  obtain ⟨z,hz⟩ := hi
  have hr : (translate K (-z) : Set (E n)) ⊆ T.range := by
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨l,hl⟩ := hs.1 ⟨k,hk⟩
    obtain ⟨u,hu⟩ := hs.1 ⟨z,interior_subset hz⟩
    refine ⟨(l.val - d.2.2.2) - (u.val - d.2.2.2),?_⟩
    change d.2.1 _ = k - z
    rw [map_sub,hl,hu]
    dsimp
    abel
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp
    (T.range.eq_top_of_nonempty_interior' ⟨0,interior_mono hr (hasOriginInInterior_translate_neg hz)⟩)
  let e := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hsurj,hsurj⟩
  refine ⟨hc,e,d.2.2.1,d.2.2.2,?_,?_⟩
  · rintro _ ⟨k,hk,rfl⟩
    obtain ⟨l,hl⟩ := hs.1 ⟨k,hk⟩
    exact ⟨_,⟨l.val,l.property,rfl⟩,hl⟩
  · rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
    obtain ⟨k,hk⟩ := hs.2 ⟨l,hl⟩
    exact ⟨_,⟨k.val,k.property,rfl⟩,hk.symm⟩

private theorem sandwich_of_factor (hc : 1 < c) (h : IsFactor K L c) :
    ∃ (T : E n →L[ℝ] E n) (x y : E n), x ∈ K ∧ y ∈ L ∧ sandwich K L (c,T,x,y) := by
  obtain ⟨_,T,x,y,hl,hr⟩ := h
  have hz : (0 : E n) ∈ translate K (-x) := by
    have hh := le_iff_supportOnSphere_le.mp (hl.trans hr)
    have hball : closedBall (0 : E n) 0 ⊆ (translate K (-x) : Set (E n)) := by
      apply (closedBall_subset_iff_le_supportOnSphere le_rfl).mpr
      intro u
      have hh' := hh u
      rw [supportOnSphere_smul_body _ (zero_le_one.trans hc.le)] at hh'
      nlinarith
    exact hball (mem_closedBall_self le_rfl)
  obtain ⟨v,hv,hv0⟩ := hl hz
  have hzero : v = 0 := T.injective (hv0.trans (map_zero T).symm)
  subst v
  refine ⟨T.toLinearMap.toContinuousLinearMap,x,y,by simpa using hz,by simpa using hv,?_,?_⟩
  · intro k
    obtain ⟨_,⟨l,hl,rfl⟩,he⟩ := hl (show k.val - x ∈ translate K (-x) from
      ⟨k.val,k.property,rfl⟩)
    exact ⟨⟨l,hl⟩,he⟩
  · intro l
    obtain ⟨_,⟨k,hk,rfl⟩,he⟩ := hr
      (show T (l.val - y) ∈ linearImage T.toLinearMap (translate L (-y)) from
        ⟨l.val - y,⟨l.val,l.property,rfl⟩,rfl⟩)
    exact ⟨⟨k,hk⟩,he.symm⟩

private theorem bound {d : Data n} (hs : sandwich K L d)
    {r : ℝ} {z : E n} (hr : 0 < r) (hz : closedBall z r ⊆ (L : Set (E n)))
    (hc : 1 ≤ d.1) (hC : d.1 ≤ C) :
    ‖d.2.1‖ ≤ C * diam (K : Set (E n)) / r := by
  have hc' := zero_le_one.trans hc
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (div_nonneg (mul_nonneg (hc'.trans hC) diam_nonneg) hr.le)
  intro u hu
  have hz' : z + r • u ∈ L := hz (by
    simp [mem_closedBall,dist_eq_norm,norm_smul,hu,abs_of_pos hr])
  obtain ⟨k,hk⟩ := hs.2 ⟨z + r • u,hz'⟩
  obtain ⟨k',hk'⟩ := hs.2 ⟨z,hz (mem_closedBall_self hr.le)⟩
  have he : r • d.2.1 u = d.1 • (k.val - k'.val) := by
    calc
      _ = d.2.1 ((z + r • u - d.2.2.2) - (z - d.2.2.2)) := by
        rw [show (z + r • u - d.2.2.2) - (z - d.2.2.2) = r • u by abel,map_smul]
      _ = _ := by
        rw [map_sub,hk,hk',← smul_sub]
        congr 1
        abel
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm,← Real.norm_of_nonneg hr.le,← norm_smul,he,norm_smul,
    Real.norm_of_nonneg hc',← dist_eq_norm]
  exact mul_le_mul hC (dist_le_diam_of_mem K.isCompact.isBounded k.property k'.property)
    dist_nonneg (hc'.trans hC)

private theorem compact_factors (hi : (interior (K : Set (E n))).Nonempty)
    (hj : (interior (L : Set (E n))).Nonempty) (h1 : ¬ IsFactor K L 1) (C : ℝ) :
    IsCompact {c | IsFactor K L c ∧ c ≤ C} := by
  obtain ⟨z,hz⟩ := hj
  obtain ⟨r,hr,hz⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let M := C * diam (K : Set (E n)) / r
  let S : Set (Data n) := (Icc 1 C) ×ˢ (closedBall 0 M ×ˢ
    ((K : Set (E n)) ×ˢ (L : Set (E n))))
  have hS : IsCompact S := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (K.isCompact.prod L.isCompact))
  have he : {c | IsFactor K L c ∧ c ≤ C} = Prod.fst '' (S ∩ {d | sandwich K L d}) := by
    ext c
    constructor
    · rintro ⟨hc,hC⟩
      have hc' : 1 < c := hc.1.lt_of_ne (by rintro rfl; exact h1 hc)
      obtain ⟨T,x,y,hx,hy,h⟩ := sandwich_of_factor hc' hc
      have hT : ‖T‖ ≤ M := bound h hr hz hc.1 hC
      exact ⟨(c,T,x,y),⟨⟨⟨hc.1,hC⟩,by simpa only [mem_closedBall,dist_zero_right] using hT,
        hx,hy⟩,h⟩,rfl⟩
    · rintro ⟨d,⟨hm,hs⟩,rfl⟩
      exact ⟨factor_of_sandwich hi hm.1.1 hs,hm.1.2⟩
  rw [he]
  exact (hS.inter_right (closed_sandwich K L)).image continuous_fst

end Attainment

/-- The infimum of the factors in the two inclusions on page 4 is attained. -/
theorem banachMazur_attained (hi : (interior (K : Set (E n))).Nonempty)
    (hj : (interior (L : Set (E n))).Nonempty) : IsFactor K L (BanachMazur K L) := by
  by_cases h1 : IsFactor K L 1
  · have hm : IsLeast {c | IsFactor K L c} 1 := ⟨h1,fun _ h ↦ h.1⟩
    rwa [BanachMazur,hm.csInf_eq]
  obtain ⟨C,hC⟩ := Attainment.factor_exists hi hj
  obtain ⟨c,hc,hm⟩ := (Attainment.compact_factors hi hj h1 C).exists_isLeast
    ⟨C,hC,le_rfl⟩
  have he : IsLeast {a | IsFactor K L a} c := by
    refine ⟨hc.1,fun a ha ↦ ?_⟩
    rcases le_total a C with h | h
    · exact hm ⟨ha,h⟩
    · exact hc.2.trans h
  rw [BanachMazur,he.csInf_eq]
  exact hc.1

theorem banachMazur_isLeast (hi : (interior (K : Set (E n))).Nonempty)
    (hj : (interior (L : Set (E n))).Nonempty) :
    IsLeast {c | IsFactor K L c} (BanachMazur K L) :=
  ⟨banachMazur_attained hi hj,fun _ h ↦ IsFactor.bound h⟩

end LpStability

