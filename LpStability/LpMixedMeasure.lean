import LpStability.LpMixed

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Topology ENNReal

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p : ℝ}

namespace Mixed

private theorem lin_pos {g : Sphere n → ℝ} (hg : Continuous g) :
    ∃ δ > 0, ∀ t ∈ closedBall (0:ℝ) δ, ∀ u, 0 < 1+t*g u := by
  let f (z : ℝ × Sphere n) := 1+z.1*g z.2
  have hc : Continuous f := continuous_const.add (continuous_fst.mul (hg.comp continuous_snd))
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set (Sphere n)) ⊆ {z | 0 < f z} := by
    rintro ⟨t,u⟩ ⟨ht,_⟩
    change t = 0 at ht
    simp [f,ht]
  obtain ⟨I,W,hI,_,h1,h2,h3⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_lt continuous_const hc) hs
  obtain ⟨δ,hδ,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hI.mem_nhds (h1 (mem_singleton _)))
  exact ⟨δ,hδ,fun t ht u ↦ h3 (show (t,u) ∈ I ×ˢ W from ⟨hi ht,h2 (mem_univ _)⟩)⟩

set_option maxHeartbeats 600000 in
private theorem lin_deriv (μ : Measure (Sphere n)) [IsFiniteMeasure μ]
    {g : Sphere n → ℝ} (hg : Continuous g) (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u, (1+t*g u)^p ∂μ) (p * ∫ u, g u ∂μ) 0 := by
  obtain ⟨δ,hδ,hs⟩ := lin_pos hg
  let F (a : ℝ) (u : Sphere n) := (1+a*g u) ^ p
  let D (a : ℝ) (u : Sphere n) := g u * p * (1+a*g u) ^ (p-1)
  have hc (a : ℝ) (ha : a ∈ closedBall (0:ℝ) δ) : Continuous (F a) :=
    (show Continuous (fun u ↦ 1+a*g u) by fun_prop).rpow_const (fun u ↦ Or.inl (hs a ha u).ne')
  have hp : Continuous (fun z : ℝ × Sphere n ↦ 1+z.1*g z.2) := by fun_prop
  have hD : ContinuousOn (Function.uncurry D) (closedBall 0 δ ×ˢ univ) := by
    have hh : ContinuousOn (fun z : ℝ × Sphere n ↦ (1+z.1*g z.2) ^ (p-1))
        (closedBall 0 δ ×ˢ univ) :=
      hp.continuousOn.rpow_const (fun z hz ↦ Or.inl (hs z.1 hz.1 z.2).ne')
    exact ((hg.comp (show Continuous (fun z : ℝ × Sphere n ↦ z.2) from continuous_snd)).mul
      (continuous_const (y := p))).continuousOn.mul hh
  have hd (u : Sphere n) (a : ℝ) (ha : a ∈ closedBall (0:ℝ) δ) :
      HasDerivAt (fun a ↦ F a u) (D a u) a := by
    have hh : HasDerivAt (fun a ↦ 1+a*g u) (g u) a := by
      simpa only [one_mul] using! (((hasDerivAt_id' a).mul_const (g u)).const_add 1)
    exact hh.rpow_const (p := p) (Or.inl (hs a ha u).ne')
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℝ) δ).prod isCompact_univ).bddAbove_image hD.norm
  have hmem : (0:ℝ) ∈ closedBall 0 δ := mem_closedBall_self hδ.le
  have hi : Continuous (D 0) := continuousOn_univ.mp (hD.uncurry_left 0 hmem)
  have hb : ∀ᵐ u ∂μ, ∀ a ∈ closedBall (0:ℝ) δ, ‖D a u‖ ≤ B :=
    Eventually.of_forall fun u a ha ↦ hB (mem_image_of_mem _ (show (a,u) ∈
      closedBall (0:ℝ) δ ×ˢ univ from ⟨ha,mem_univ _⟩))
  have hi' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (bound := fun _ ↦ B) (closedBall_mem_nhds 0 hδ)
    (eventually_of_mem (closedBall_mem_nhds 0 hδ) fun a ha ↦ (hc a ha).aestronglyMeasurable)
    ((hc 0 hmem).integrable_of_hasCompactSupport (.of_compactSpace _))
    hi.aestronglyMeasurable hb (integrable_const B) (Eventually.of_forall hd)
  refine hi'.2.congr_deriv ?_
  simp only [D,zero_mul,add_zero,Real.one_rpow,mul_one,integral_mul_const,mul_comm p]

private theorem lin_supp {t : ℝ} (ht : 0 ≤ t) (L : ConvexBody (E n)) (u : Sphere n) :
    supportOnSphere (unitBall n + t • L) u = 1+t*supportOnSphere L u := by
  have hadd (A B : ConvexBody (E n)) :
      supportOnSphere (A+B) u = supportOnSphere A u + supportOnSphere B u := by
    simp only [supportOnSphere, supportFn_eq_innerSupportFun,
      ConvexBody.innerSupportFun_eq_supportFun_toDual,ConvexBody.supportFun_add]
  rw [hadd,supportOnSphere_unitBall,supportOnSphere_smul_body _ ht]

theorem measure_ext {μ ν : Measure (Sphere n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : p ≠ 0) (h : ∀ L : ConvexBody (E n), HasOriginInInterior L →
      (∫ u, supportOnSphere L u ^ p ∂μ) = ∫ u, supportOnSphere L u ^ p ∂ν) :
    μ = ν := by
  apply ConvexBody.measure_eq_of_integral_innerSupportFun_eq
  intro L
  let g := supportOnSphere L
  have hg := continuous_supportOnSphere L
  obtain ⟨δ,hδ,hs⟩ := lin_pos hg
  have he : (fun t : ℝ ↦ ∫ u, (1+t*g u)^p ∂μ) =ᶠ[𝓝[≥] 0]
      (fun t : ℝ ↦ ∫ u, (1+t*g u)^p ∂ν) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds (0:ℝ) hδ)] with t ht ht'
    have h0 : HasOriginInInterior (unitBall n + t • L) := by
      apply (unitBall n + t • L).zero_mem_interior_iff_forall_sphere_pos.mpr
      intro u
      change 0 < supportOnSphere (unitBall n + t • L) u
      rw [lin_supp ht]
      exact hs t ht' u
    simpa only [lin_supp ht] using h (unitBall n + t • L) h0
  have hμ := (lin_deriv μ hg p).hasDerivWithinAt (s := Ici 0)
  have hν := (lin_deriv ν hg p).hasDerivWithinAt (s := Ici 0)
  have hd := hμ.congr_of_eventuallyEq he.symm (he.symm.eq_of_nhdsWithin (mem_Ici.mpr le_rfl))
  exact mul_left_cancel₀ hp ((uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ hd hν)

end Mixed

/-- Characterization of the Lp-surface area measure by all mixed Lp-volumes. -/
theorem lpSurface_unique (hn : 2 ≤ n) (hp : 1 ≤ p) (hK : HasOriginInInterior K) :
    ∃! μ : Measure (Sphere n), ∀ L : ConvexBody (E n),
      HasOriginInInterior L → lpMixed p K L = 1 / (n:ℝ) * ∫ u, supportOnSphere L u ^ p ∂μ := by
  have : IsFiniteMeasure (Convex.lpSurfaceAreaMeasure p K) :=
    Convex.isFiniteMeasure_lpSurfaceAreaMeasure p K
  refine ⟨Convex.lpSurfaceAreaMeasure p K,fun L _ ↦ lpMixed_eq_integral hn hK L p,?_⟩
  intro μ he
  have hB := hasOriginInInterior_unitBall n
  have hpos : 0 < lpMixed p K (unitBall n) := by
    have hh : vol K ^ (1-p/(n:ℝ)) * vol (unitBall n) ^ (p/(n:ℝ)) ≤
        lpMixed p K (unitBall n) := by
      rcases hp.eq_or_lt with rfl|hp'
      · exact (minkowski_one hn ⟨0,hK⟩ ⟨0,hB⟩).1
      · exact (lp_minkowski hn hp' hK hB).1
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (vol_pos_of_hasOriginInInterior hK) _)
      (Real.rpow_pos_of_pos (vol_unitBall_pos n) _)) hh
  have hμ : IsFiniteMeasure μ := by
    constructor
    by_contra! h
    have ht : μ univ = ⊤ := top_unique h
    rw [he _ hB] at hpos
    simp [supportOnSphere_unitBall,integral_const,measureReal_def,ht] at hpos
  apply Mixed.measure_ext (p := p) (by linarith)
  intro L hL
  exact mul_left_cancel₀ (show 1/(n:ℝ) ≠ 0 by positivity)
    ((he L hL).symm.trans (lpMixed_eq_integral hn hK L p))


theorem lpSurface_rnDeriv (hn : 2 ≤ n) (hK : HasOriginInInterior K) (p : ℝ) :
    let S := ConvexBody.areaMeasure (n-1) K
    Convex.lpSurfaceAreaMeasure p K ≪ S ∧
    (Convex.lpSurfaceAreaMeasure p K).rnDeriv S =ᵐ[S]
      (fun u ↦ ENNReal.ofReal (supportOnSphere K u ^ (1-p))) := by
  dsimp only
  rw [Convex.lpSurfaceAreaMeasure_eq_withDensity_one p K hK,
    Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K hK]
  exact ⟨withDensity_absolutelyContinuous _ _,
    Measure.rnDeriv_withDensity _ (cont_power hK (1-p)).measurable.ennreal_ofReal⟩

end LpStability
