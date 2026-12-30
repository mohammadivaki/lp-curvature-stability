import LpStability.EllipsoidModes
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Ellipsoid

variable {n : ℕ}



open ConvexBody
open scoped ContDiff Gradient

def supQ (A : Sym n) (x : E n) : ℝ := Real.sqrt ⟪A x,x⟫

theorem supQ_id : supQ (1 : Sym n) = fun y ↦ ‖y‖ := by
  funext y
  change Real.sqrt ⟪y,y⟫ = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem grad_smooth (A : Sym n) (x : E n) (h : ⟪A x,x⟫ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Sym n × E n ↦ gradient (supQ z.1) z.2) (A,x) := by
  let f (z : Sym n × E n) := supQ z.1
  have hc : ContDiffAt ℝ ∞ (Function.uncurry f) ((A,x),x) := by
    change ContDiffAt ℝ ∞ (fun z : (Sym n × E n) × E n ↦ Real.sqrt ⟪z.1.1 z.2,z.2⟫) _
    have hh : ContDiffAt ℝ ∞ (fun z : (Sym n × E n) × E n ↦ ⟪z.1.1 z.2,z.2⟫) ((A,x),x) := by
      apply ContDiffAt.inner ℝ <;> fun_prop
    exact hh.sqrt h
  have hd : ContDiffAt ℝ ∞ (fun z : Sym n × E n ↦ fderiv ℝ (supQ z.1) z.2) (A,x) :=
    ContDiffAt.fderiv (g := Prod.snd) (f := f) hc contDiffAt_snd (by simp)
  exact (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.contDiffAt.comp (A,x) hd

def Hess (A : Sym n) (x : E n) := fderiv ℝ (gradient (supQ A)) x

set_option maxHeartbeats 850000 in
private theorem hess_cont (u : Sphere n) :
    ContinuousAt (fun z : Sym n × Sphere n ↦ Hess z.1 z.2.val) (1,u) := by
  let f (z : Sym n × E n) := gradient (supQ z.1)
  have he : ⟪(1 : Sym n) u.val,u.val⟫ ≠ 0 := by
    change ⟪u.val,u.val⟫ ≠ 0
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.property]
    norm_num
  have hc : ContDiffAt ℝ ∞ (Function.uncurry f) (((1:Sym n),u.val),u.val) :=
    (grad_smooth (1 : Sym n) u.val he).comp (((1:Sym n),u.val),u.val)
      (f := fun z : (Sym n × E n) × E n ↦ (z.1.1,z.2)) (by fun_prop)
  have hh : ContDiffAt ℝ ∞ (fun z : Sym n × E n ↦ Hess z.1 z.2) (1,u.val) :=
    ContDiffAt.fderiv (g := Prod.snd) (f := f) hc contDiffAt_snd (by simp)
  have hi : ContinuousAt (fun z : Sym n × Sphere n ↦ (z.1,z.2.val)) (1,u) := by fun_prop
  exact ContinuousAt.comp (f := fun z : Sym n × Sphere n ↦ (z.1,z.2.val)) (x := (1,u))
    (g := fun z : Sym n × E n ↦ Hess z.1 z.2) hh.continuousAt hi

set_option maxHeartbeats 850000 in
theorem close_hessian {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {A : Sym n}, ‖A-1‖ < η →
      ∀ u : Sphere n, |supQ A u.val - 1| < ε ∧ ‖Hess A u.val - Hess 1 u.val‖ < ε := by
  let S : Set (Sym n × Sphere n) := {z | |supQ z.1 z.2.val - 1| < ε ∧
    ‖Hess z.1 z.2.val - Hess 1 z.2.val‖ < ε}
  have hi : ({1} : Set (Sym n)) ×ˢ (univ : Set (Sphere n)) ⊆ interior S := by
    rintro ⟨A,u⟩ ⟨ha,_⟩
    change A = 1 at ha
    subst A
    have hc : ContinuousAt (fun z : Sym n × Sphere n ↦ |supQ z.1 z.2.val - 1|) (1,u) := by
      unfold supQ; fun_prop
    have h' : ContinuousAt (fun z : Sym n × Sphere n ↦ Hess 1 z.2.val) (1,u) :=
      ContinuousAt.comp (f := fun z : Sym n × Sphere n ↦ ((1:Sym n),z.2)) (x := (1,u))
        (g := fun z : Sym n × Sphere n ↦ Hess z.1 z.2.val) (hess_cont u) (by fun_prop)
    have h1 : |supQ 1 u.val - 1| < ε := by
      simpa only [supQ_id,mem_sphere_zero_iff_norm.mp u.property,sub_self,abs_zero] using hε
    have h2 : ‖Hess 1 u.val - Hess 1 u.val‖ < ε := by simpa using hε
    rw [mem_interior_iff_mem_nhds]
    exact (hc.eventually (gt_mem_nhds h1)).and
      (((hess_cont u).sub h').norm.eventually (gt_mem_nhds h2))
  obtain ⟨U,W,hU,_,h1,h2,h3⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior hi
  obtain ⟨η,hη,hηU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h1 (mem_singleton _)))
  refine ⟨η,hη,fun {A} ha u ↦ ?_⟩
  have haU : A ∈ U := hηU (by rwa [mem_ball,dist_eq_norm])
  exact interior_subset (h3 (show (A,u) ∈ U ×ˢ W from ⟨haU,h2 (mem_univ _)⟩))

end LpStability.Ellipsoid

