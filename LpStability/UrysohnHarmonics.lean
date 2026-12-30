import LpStability.UrysohnMixed
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation

/-!
# The support function after translation

We subtract the constant term and the degree-one spherical harmonic.
Adding convex bodies with support functions of the form a − Y eliminates
successive higher harmonics. The second mixed volume controls their
squared norms, and completeness gives the estimate for an arbitrary body.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter ConvexBody
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability.Urysohn

variable {n : ℕ} {K L : ConvexBody (E n)}


private theorem orthogonal {d e : ℕ} (hde : d ≠ e)
    {Y Z : C(Sphere n,ℝ)} (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d)
    (hZ : Z ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) e) :
    (∫ x, Y x * Z x ∂sphereMeasure n) = 0 := by
  obtain ⟨p,hp,rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  obtain ⟨q,hq,rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hZ
  exact MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hp hq hde

private theorem null_mean {d : ℕ} (hd : d ≠ 0) {Y : C(Sphere n,ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d) :
    (∫ x, Y x ∂sphereMeasure n) = 0 := by
  have he := orthogonal hd hY (MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero
    (σ := Fin n))
  simpa [MvPolynomial.sphereEval_apply] using he

private theorem toLp_inner (f g : C(Sphere n,ℝ)) :
    ⟪ContinuousMap.toLp 2 (sphereMeasure n) ℝ g,
      ContinuousMap.toLp 2 (sphereMeasure n) ℝ f⟫ =
        ∫ x, f x * g x ∂sphereMeasure n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure n) g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure n) f] with x hg hf
  rw [RCLike.inner_apply,conj_trivial,hg,hf]

private theorem projections (hn : 2 ≤ n) (f : C(Sphere n,ℝ)) :
    ∃ Y : ℕ → C(Sphere n,ℝ),
      (∀ d, Y d ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d) ∧
      (∀ d, ∀ Z ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d,
        (∫ x, f x * Z x ∂sphereMeasure n) = ∫ x, Y d x * Z x ∂sphereMeasure n) ∧
      HasSum (fun d => ∫ x, f x * Y d x ∂sphereMeasure n) (∫ x, f x ^ 2 ∂sphereMeasure n) := by
  let V := MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n)
  let τ := ContinuousMap.toLp (E := ℝ) 2 (volume : Measure (E n)).toSphere ℝ
  have h (d : ℕ) := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    ((V d).starProjection_apply_mem (τ f))
  choose Y hY hY' using h
  refine ⟨Y,hY,?_,?_⟩
  · intro d Z hZ
    have hz : τ Z ∈ V d :=
      MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr ⟨Z,hZ,rfl⟩
    rw [← toLp_inner,← toLp_inner]
    change ⟪τ Z,τ f⟫ = ⟪τ Z,τ (Y d)⟫
    have he : τ (Y d) = (V d).starProjection (τ f) := hY' d
    rw [he,← Submodule.inner_starProjection_left_eq_right,
      (V d).starProjection_eq_self_iff.mpr hz]
  · have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    have htop : (⨆ d, V d).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure]
      exact (Submodule.orthogonal_eq_top_iff _).mpr
        MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot
    have hs : HasSum (fun d => (V d).starProjection (τ f)) (τ f) :=
      MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule.hasSum_starProjection
        (by rw [htop]; exact Submodule.mem_top)
    have ht : Tendsto (fun s : Finset ℕ => ⟪∑ d ∈ s, (V d).starProjection (τ f),τ f⟫)
        atTop (𝓝 ⟪τ f,τ f⟫) := Filter.Tendsto.inner hs tendsto_const_nhds
    have he (d : ℕ) : ⟪(V d).starProjection (τ f),τ f⟫ =
        ∫ x, f x * Y d x ∂sphereMeasure n := by
      have hh : τ (Y d) = (V d).starProjection (τ f) := hY' d
      rw [← hh]
      exact toLp_inner f _
    simp only [sum_inner,he,show ⟪τ f,τ f⟫ = ∫ x, f x * f x ∂sphereMeasure n from
      toLp_inner f f,← sq] at ht
    exact ht

private theorem finite_deficit {k : ℕ} (hk : 2 ≤ k) {w : ℝ}
    (hw : ∀ d : ℕ, k ≤ d → w ≤ ((d:ℝ) * ((d:ℝ)+(n:ℝ)-2) - ((n:ℝ)-1)) / ((n:ℝ)-1))
    (hn : 2 ≤ n) {Y : ℕ → C(Sphere n,ℝ)}
    (hY : ∀ d, Y d ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d)
    (s : Finset ℕ) (hp : ∀ d ∈ s, 2 ≤ d → (∫ x, supportOnSphere K x * Y d x ∂sphereMeasure n) =
      ∫ x, Y d x ^ 2 ∂sphereMeasure n) (hs : ∀ d ∈ s, k ≤ d) :
    w * (∑ d ∈ s, ∫ x, Y d x ^ 2 ∂sphereMeasure n) ≤ deficit K := by
  induction s using Finset.induction_on generalizing K with
  | empty => simpa only [Finset.sum_empty,mul_zero] using deficit_nonneg hn K
  | @insert d s hd ih =>
    have hd' := hs d (Finset.mem_insert_self _ _)
    obtain ⟨L,a,hL,h⟩ := deficit_harmonic_weighted (hw d hd') hn (hk.trans hd') (hY d) (null_mean (by omega) (hY d))
      (hp d (Finset.mem_insert_self _ _) (hk.trans hd'))
    have hi {g : Sphere n → ℝ} (hg : Continuous g) : Integrable g (sphereMeasure n) :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hstep {e : ℕ} (hes : e ∈ s) (he : 2 ≤ e) (hde : d ≠ e) :
        (∫ x, supportOnSphere (K + L) x * Y e x ∂sphereMeasure n) =
          ∫ x, Y e x ^ 2 ∂sphereMeasure n := by
      have hh (x : Sphere n) : supportOnSphere (K+L) x =
          supportOnSphere K x + (a - Y d x) := by
        rw [← hL]
        exact innerSupportFun_add K L x.val
      have hc := continuous_supportOnSphere K
      simp only [hh,add_mul,sub_mul]
      rw [integral_add,integral_sub,integral_const_mul,
        orthogonal hde (hY d) (hY e),null_mean (by omega) (hY e),hp e (Finset.mem_insert_of_mem hes) he,
        mul_zero,sub_zero,add_zero]
      all_goals exact hi (by fun_prop)
    have hsub : w * (∑ e ∈ s, ∫ x, Y e x ^ 2 ∂sphereMeasure n) ≤ deficit (K+L) := by
      apply ih _ (fun e he => hs e (Finset.mem_insert_of_mem he))
      intro e hes he
      exact hstep hes he (fun h => hd (h.symm ▸ hes))
    rw [Finset.sum_insert hd,mul_add,add_comm]
    exact (add_le_add hsub le_rfl).trans h

private theorem spectral_estimate {k : ℕ} (hk : 2 ≤ k) {w : ℝ}
    (hw : ∀ d : ℕ, k ≤ d → w ≤ ((d:ℝ) * ((d:ℝ)+(n:ℝ)-2) - ((n:ℝ)-1)) / ((n:ℝ)-1))
    (hmid : ∀ d, 2 ≤ d → d < k → ∀ Z ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d,
      (∫ x, supportOnSphere K x * Z x ∂sphereMeasure n) = 0)
    (hn : 2 ≤ n) (f : C(Sphere n,ℝ))
    (hf : (∫ x, f x ∂sphereMeasure n) = 0)
    (h1 : ∀ Z ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) 1,
      (∫ x, f x * Z x ∂sphereMeasure n) = 0)
    (h2 : ∀ d, 2 ≤ d → ∀ Z ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d,
      (∫ x, f x * Z x ∂sphereMeasure n) =
        ∫ x, supportOnSphere K x * Z x ∂sphereMeasure n) :
    w * (∫ x, f x ^ 2 ∂sphereMeasure n) ≤ deficit K := by
  obtain ⟨Y,hY,hp,hs⟩ := projections hn f
  have he (d : ℕ) : (∫ x, f x * Y d x ∂sphereMeasure n) =
      ∫ x, Y d x ^ 2 ∂sphereMeasure n := by
    simpa only [sq] using hp d _ (hY d)
  have he0 : (∫ x, f x * Y 0 x ∂sphereMeasure n) = 0 := by
    obtain ⟨p,hp',he'⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hY 0)
    have hconst : p = MvPolynomial.C (p.coeff 0) := by
      exact (MvPolynomial.homogeneousComponent_eq_self
        (MvPolynomial.mem_harmonicSubmodule_iff.mp hp').1).symm.trans
          (MvPolynomial.homogeneousComponent_zero p)
    rw [← he']
    have hv (x : Sphere n) : MvPolynomial.sphereEval p x = p.coeff 0 := by
      conv_lhs => rw [hconst]
      simp
    simp only [hv,integral_mul_const,hf,zero_mul]
  refine le_of_tendsto (tendsto_const_nhds.mul (show Tendsto (fun s : Finset ℕ ↦ ∑ d ∈ s, ∫ x, f x * Y d x ∂sphereMeasure n) atTop (𝓝 (∫ x, f x ^ 2 ∂sphereMeasure n)) from hs)) (Eventually.of_forall fun s : Finset ℕ => ?_)
  let t := s.filter (fun d => k ≤ d)
  have ht : ∀ d ∈ t, k ≤ d := fun d hd => (Finset.mem_filter.mp hd).2
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hev (d : ℕ) (hd : d ∈ s) (hdt : d ∉ t) :
      (∫ x, f x * Y d x ∂sphereMeasure n) = 0 := by
    have hl : ¬k ≤ d := fun h => hdt (Finset.mem_filter.mpr ⟨hd,h⟩)
    by_cases hlt : 2 ≤ d
    · rw [h2 d hlt _ (hY d)]; exact hmid d hlt (by omega) _ (hY d)
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact he0
    exact h1 _ (hY 1)
  rw [← Finset.sum_subset hsub hev]
  simp only [he]
  refine finite_deficit hk hw hn hY t ?_ ht
  intro d _ hd
  rw [← h2 d hd _ (hY d),he]

/-- Translating by the degree-one component of the support function
leaves only higher spherical harmonics in its deviation from the mean. -/
theorem weighted_variance {k : ℕ} (hk : 2 ≤ k) {w : ℝ}
    (hw : ∀ d : ℕ, k ≤ d → w ≤ ((d:ℝ) * ((d:ℝ)+(n:ℝ)-2) - ((n:ℝ)-1)) / ((n:ℝ)-1))
    (hmid : ∀ d, 2 ≤ d → d < k → ∀ Z ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d,
      (∫ x, supportOnSphere K x * Z x ∂sphereMeasure n) = 0)
    (hn : 2 ≤ n) :
    ∃ z : E n, w * (∫ x, (supportOnSphere (translate K (-z)) x - mean K)^2 ∂sphereMeasure n)
      ≤ deficit K := by
  let h : C(Sphere n,ℝ) := ⟨supportOnSphere K,continuous_supportOnSphere K⟩
  obtain ⟨Y,hY,hp,_⟩ := projections hn h
  obtain ⟨z,hz⟩ := MvPolynomial.exists_inner_eq_of_integral_mul_sphericalHarmonic_eq_zero
    (n := n) (g := Y 1) (by omega) (fun d hd _ hZ => orthogonal hd.symm (hY 1) hZ)
  let f : C(Sphere n,ℝ) := h - Y 1 - ContinuousMap.const _ (mean K)
  have he (x : Sphere n) : f x = supportOnSphere (translate K (-z)) x - mean K := by
    change h x - Y 1 x - mean K = _
    rw [hz,translate_eq_vadd,supportOnSphere_eq_innerSupportFun,
      innerSupportFun_vadd,inner_neg_left]
    change h x - _ - mean K = -_ + h x - mean K
    ring
  have hh (x : Sphere n) : f x = h x - Y 1 x - mean K := rfl
  have hi {g : Sphere n → ℝ} (hg : Continuous g) : Integrable g (sphereMeasure n) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpair {d : ℕ} (hd : d ≠ 0) {Z : C(Sphere n,ℝ)}
      (hZ : Z ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) d) :
      (∫ x, f x * Z x ∂sphereMeasure n) =
        (∫ x, h x * Z x ∂sphereMeasure n) - (∫ x, Y 1 x * Z x ∂sphereMeasure n) := by
    simp only [hh,sub_mul]
    rw [integral_sub,integral_sub,integral_const_mul,null_mean hd hZ,mul_zero,sub_zero]
    all_goals exact hi (by fun_prop)
  refine ⟨z,?_⟩
  simp only [← he]
  apply spectral_estimate hk hw hmid hn
  · simp only [hh]
    rw [integral_sub,integral_sub,null_mean (by decide : 1 ≠ 0) (hY 1),integral_const,
      smul_eq_mul,sub_zero,mul_comm _ (mean K),mean_mul_measure hn]
    · exact sub_self _
    all_goals exact hi (by fun_prop)
  · intro Z hZ
    rw [hpair one_ne_zero hZ,hp 1 _ hZ,sub_self]
  · intro d hd Z hZ
    rw [hpair (by omega) hZ,orthogonal (by omega) (hY 1) hZ,sub_zero]
    rfl


theorem translated_variance (hn : 2 ≤ n) (K : ConvexBody (E n)) :
    ∃ z : E n, (∫ x, (supportOnSphere (translate K (-z)) x - mean K)^2 ∂sphereMeasure n)
      ≤ deficit K := by
  obtain ⟨z,hz⟩ := weighted_variance (K := K) (w := 1) le_rfl (by
    intro d hd
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    rw [le_div_iff₀ (by linarith)]
    nlinarith) (fun d hd hd' ↦ by omega) hn
  exact ⟨z,by simpa using hz⟩

end LpStability.Urysohn

