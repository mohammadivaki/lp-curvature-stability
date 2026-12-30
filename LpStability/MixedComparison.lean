import LpStability.MixedEnergy
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace Mixed

open ConvexBody Function

variable {d : ℕ} {P Q : Body d}

private def Positive (f : (Fin d → Body d) → ℝ) :=
  (∀ X, 0 ≤ f X) ∧ (∀ X i (A B : Body d), f (update X i (A+B)) =
    f (update X i A) + f (update X i B)) ∧ ∀ X i (A : Body d) (c : ℝ), 0 ≤ c →
    f (update X i (c • A)) = c * f (update X i A)

private theorem compare {f : (Fin d → Body d) → ℝ} (hf : Positive f)
    {X Y : Fin d → Body d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ∃ Z, Y i = c • X i + Z) :
    c^d * f X ≤ f Y := by
  classical
  let T (s : Finset (Fin d)) := fun i ↦ if i ∈ s then Y i else X i
  suffices hh : ∀ s, c^(Finset.card s) * f X ≤ f (T s) by simpa [T] using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [T]
  | @insert i s hi ih =>
    obtain ⟨Z,hz⟩ := h i
    have hu : T (insert i s) = update (T s) i (c • X i + Z) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [T,hz]
      · simp [T,hj]
    have hv : update (T s) i (X i) = T s := by
      simp [T,hi]
    rw [hu,hf.2.1,hf.2.2 _ _ _ _ hc,hv,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hc).trans (le_add_of_nonneg_right (hf.1 _))

private theorem scale_tuple {f : (Fin d → Body d) → ℝ} (hf : Positive f)
    (X : Fin d → Body d) {c : ℝ} (hc : 0 < c) : f (fun i ↦ c • X i) = c^d * f X := by
  apply le_antisymm
  · have h := compare (X := fun i ↦ c • X i) (Y := X) hf (inv_pos.mpr hc).le
      (fun i ↦ ⟨0,by simp [hc.ne']⟩)
    rwa [inv_pow,inv_mul_le_iff₀ (pow_pos hc d)] at h
  · exact compare hf hc.le fun _ ↦ ⟨0,(add_zero _).symm⟩

private theorem mass_pos (P Q : Body d) : Positive (mass P Q) := by
  have hw : Continuous (fun u ↦ (supportOnSphere P u - supportOnSphere Q u)^2) :=
    ((continuous_supportOnSphere P).sub (continuous_supportOnSphere Q)).pow _
  refine ⟨mass_nonneg P Q,?_,?_⟩
  · intro X i A B
    simp only [mass,Fin.cons_update,funMixedVolume_update_add hw,add_div]
  · intro X i A c hc
    simp only [mass,Fin.cons_update,funMixedVolume_update_smul _ _ _ hc,mul_div_assoc]

private theorem diff_pos (hP : P.IsC2Plus) (hQ : Q.IsC2Plus)
    (hp : Near P (1/2)) (hq : Near Q (1/2)) :
    Positive (fun X ↦ mass P Q X - pair P Q X) := by
  refine ⟨fun X ↦ sub_nonneg.mpr (pair_le_mass hP hQ hp hq X),?_,?_⟩
  · intro X i A B
    dsimp only
    rw [(mass_pos P Q).2.1]
    simp only [pair, Fin.cons_update,mixedVolume_update_add]
    ring
  · intro X i A c hc
    dsimp only
    rw [(mass_pos P Q).2.2 _ _ _ _ hc]
    simp only [pair,Fin.cons_update,mixedVolume_update_smul _ _ hc]
    ring

theorem mass_ball (P Q : Body d) : mass P Q (fun _ ↦ unitBall (d+2)) = ms P Q := by
  have hn : 1 ≤ d+2 := by omega
  have hh : Fin.cons (unitBall (d+2)) (fun _ : Fin d ↦ unitBall (d+2)) =
      (fun _ : Fin (d+1) ↦ unitBall (d+2)) := by
    funext j; cases j using Fin.cases <;> simp
  have hm : mixedAreaMeasure (fun _ : Fin (d+1) ↦ unitBall (d+2)) = sphereMeasure (d+2) := by
    have := areaMeasure_unitBall hn (d+1)
    rw [areaMeasure_def] at this
    simp only [ite_self] at this
    exact this
  rw [mass,ms,funMixedVolume_def,hh,hm,avg,sphereMeasure_real_univ (by omega),
    inv_mul_eq_div,div_div]

private theorem coefficients (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ((d:ℝ)+1) * (1+r)^d - (1-r)^d * ((d:ℝ)+1 + 7/4*((d:ℝ)+3))
      ≤ -(3/2)*((d:ℝ)+3) := by
  let f := fun r : ℝ ↦ ((d:ℝ)+1) * (1+r)^d - (1-r)^d * ((d:ℝ)+1 + 7/4*((d:ℝ)+3))
  have hf : Continuous f := by unfold f; fun_prop
  have h : f 0 < -(3/2)*((d:ℝ)+3) := by
    simp only [f,add_zero,sub_zero,one_pow,mul_one,one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 ∧ f r < -(3/2)*((d:ℝ)+3) :=
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((hf.continuousWithinAt).eventually (gt_mem_nhds h))
  obtain ⟨r,hp,hr,hf'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and hev).exists
  exact ⟨r,hp,hr,hf'.le⟩

theorem compare_all (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ {P Q : Body d}, P.IsC2Plus → Q.IsC2Plus →
    Near P (1/2) → Near Q (1/2) →
    ((d:ℝ)+1) * pair P Q (fun _ ↦ unitBall (d+2)) ≤ -(7/4)*((d:ℝ)+3)*ms P Q →
    ∀ X : Fin d → Body d,
    (∀ i, ∃ Z, X i = (1-r) • unitBall (d+2) + Z) →
    (∀ i, ∃ Z, (1+r) • unitBall (d+2) = X i + Z) →
    ((d:ℝ)+1) * pair P Q X ≤ -(3/2)*((d:ℝ)+3)*ms P Q := by
  obtain ⟨r,hr,hr',hc⟩ := coefficients d
  refine ⟨r,hr,hr',?_⟩
  intro P Q hP hQ hp hq hs X hL hU
  have hh := compare (X := fun _ ↦ unitBall (d+2)) (Y := X)
    (diff_pos hP hQ hp hq) (sub_nonneg.mpr hr'.le) hL
  have hu := compare (X := X) (Y := fun _ ↦ (1+r) • unitBall (d+2))
    (mass_pos P Q) (zero_le_one' ℝ) (by simpa using hU)
  rw [scale_tuple (mass_pos P Q) (fun _ ↦ unitBall (d+2)) (by positivity : 0 < 1+r),
    one_pow,one_mul,mass_ball] at hu
  rw [mass_ball] at hh
  have h1 := mul_le_mul_of_nonneg_left (show pair P Q X ≤
      (1+r)^d * ms P Q - (1-r)^d * (ms P Q - pair P Q (fun _ ↦ unitBall (d+2))) by
    linarith only [hu,hh]) (by positivity : 0 ≤ (d:ℝ)+1)
  have h2 := mul_le_mul_of_nonneg_left hs (pow_nonneg (sub_nonneg.mpr hr'.le) d)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hc (ms_nonneg P Q)]

end Mixed
end LpStability

