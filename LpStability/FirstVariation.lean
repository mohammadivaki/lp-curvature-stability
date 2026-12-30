import LpStability.Simon

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace ContDiff Pointwise Topology ENNReal

namespace LpStability

variable {n : ℕ} {K : ConvexBody (E n)} {p : ℝ} {g : Sphere n → ℝ}

namespace FirstVariation

def perturb (K : ConvexBody (E n)) (g : Sphere n → ℝ) (t : ℝ) (u : Sphere n) :=
  supportOnSphere K u + t * g u

def V (h : Sphere n → ℝ) : ℝ := volume.real (Convex.wulffShape h)

def moment (p : ℝ) (h : Sphere n → ℝ) : ℝ := avg (fun u ↦ h u ^ p)

def U (p : ℝ) (h : Sphere n → ℝ) : ℝ :=
  moment p h * (vol (unitBall n) / V h) ^ (p / (n:ℝ))

theorem perturb_zero (K : ConvexBody (E n)) (g : Sphere n → ℝ) :
    perturb K g 0 = supportOnSphere K := by ext; simp [perturb]

theorem V_support (K : ConvexBody (E n)) : V (supportOnSphere K) = vol K := by
  unfold V vol
  congr 1
  exact Convex.wulffShape_innerSupportFun_eq K

theorem V_deriv (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hg : Continuous g) :
    HasDerivAt (fun t ↦ V (perturb K g t))
      (∫ u, (K.gaussCurvature u)⁻¹ * g u ∂sphereMeasure n) 0 := by
  have hh := Convex.hasDerivAt_volumeReal_wulffShape K h0 hg
  rw [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K h0,
    areaMeasure_eq_withDensity_of_hasCurvatureFn hn (has_curvature hn hK.isC2Plus),
    integral_withDensity_eq_integral_toReal_smul
      (curvatureFn hn hK.isC2Plus).continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hh
  refine hh.congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal ((curvatureFn hn hK.isC2Plus).pos u).le]
  rfl

private theorem perturb_pos (h0 : HasOriginInInterior K) (hg : Continuous g) :
    ∃ δ > 0, ∀ t ∈ closedBall (0:ℝ) δ, ∀ u, 0 < perturb K g t u := by
  have hc : Continuous (Function.uncurry (perturb K g)) :=
    ((continuous_supportOnSphere K).comp continuous_snd).add
      (continuous_fst.mul (hg.comp continuous_snd))
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set (Sphere n)) ⊆
      {z | 0 < Function.uncurry (perturb K g) z} := by
    rintro ⟨t,u⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    change 0 < perturb K g 0 u
    rw [perturb_zero]; exact supportOnSphere_pos_of_hasOriginInInterior h0 _
  obtain ⟨I,W,hI,_,h1,h2,h3⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_lt continuous_const hc) hs
  obtain ⟨δ,hδ,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hI.mem_nhds (h1 (mem_singleton _)))
  exact ⟨δ,hδ,fun t ht u ↦ h3 (show (t,u) ∈ I ×ˢ W from ⟨hi ht,h2 (mem_univ _)⟩)⟩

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
    (sphere_int (hc t hmem)) hi.aestronglyMeasurable hb (integrable_const B)
    (Eventually.of_forall hd)
  exact hi'.2.div_const ((sphereMeasure n).real univ)

set_option maxHeartbeats 600000 in
theorem moment_deriv (h0 : HasOriginInInterior K) (hg : Continuous g) (p : ℝ) :
    HasDerivAt (fun t ↦ moment p (perturb K g t))
      (p * avg (fun u ↦ supportOnSphere K u ^ (p-1) * g u)) 0 := by
  obtain ⟨δ,hδ,hs⟩ := perturb_pos h0 hg
  let F (a : ℝ) (u : Sphere n) := perturb K g a u ^ p
  let D (a : ℝ) (u : Sphere n) := g u * p * perturb K g a u ^ (p-1)
  have hc (a : ℝ) (ha : a ∈ closedBall (0:ℝ) δ) : Continuous (F a) :=
    (show Continuous (perturb K g a) from (continuous_supportOnSphere K).add
      ((continuous_const (y := a)).mul hg)).rpow_const (fun u ↦ Or.inl (hs a ha u).ne')
  have hp : Continuous (Function.uncurry (perturb K g)) :=
    ((continuous_supportOnSphere K).comp continuous_snd).add
      (continuous_fst.mul (hg.comp continuous_snd))
  have hD : ContinuousOn (Function.uncurry D) (closedBall 0 δ ×ˢ univ) := by
    have hh : ContinuousOn (fun z : ℝ × Sphere n ↦ perturb K g z.1 z.2 ^ (p-1))
        (closedBall 0 δ ×ˢ univ) :=
      hp.continuousOn.rpow_const (fun z hz ↦ Or.inl (hs z.1 hz.1 z.2).ne')
    exact ((hg.comp (show Continuous (fun z : ℝ × Sphere n ↦ z.2) from continuous_snd)).mul
      (continuous_const (y := p))).continuousOn.mul hh
  have hd (u : Sphere n) (a : ℝ) (ha : a ∈ closedBall (0:ℝ) δ) :
      HasDerivAt (fun a ↦ F a u) (D a u) a := by
    have hh : HasDerivAt (fun a ↦ perturb K g a u) (g u) a := by
      simpa only [one_mul] using! (((hasDerivAt_id' a).mul_const (g u)).const_add (supportOnSphere K u))
    exact hh.rpow_const (p := p) (Or.inl (hs a ha u).ne')
  refine (deriv_avg (F := F) (D := D) hδ hc hD hd).congr_deriv ?_
  rw [← avg_mul]
  congr 1; funext u; unfold D
  rw [perturb_zero]
  ring

theorem scale_rpow (h0 : HasOriginInInterior K) (p : ℝ) :
    (vol (unitBall n) / vol K) ^ (p / (n:ℝ)) = scale K ^ p := by
  rw [scale,← Real.rpow_mul (div_pos (vol_unitBall_pos n) (vol_pos_of_hasOriginInInterior h0)).le]
  ring_nf

theorem U_support (h0 : HasOriginInInterior K) (p : ℝ) :
    U p (supportOnSphere K) = powerMean p (normalized K) := by
  rw [U,V_support,scale_rpow h0, normalized_eq,powerMean_smul h0 (scale_pos h0),mul_comm]
  rfl

theorem gradient_avg (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hg : Continuous g) (p : ℝ) :
    avg (fun u ↦ gradientTerm p K u * g u) =
      (∫ u, (K.gaussCurvature u)⁻¹ * g u ∂sphereMeasure n) * powerMean p K / ((n:ℝ) * vol K)
        - avg (fun u ↦ supportOnSphere K u ^ (p-1) * g u) := by
  have hc : Continuous (fun u ↦ (K.gaussCurvature u)⁻¹ * g u) :=
    (continuous_reciprocal hn hK.isC2Plus).mul hg
  have hd : Continuous (fun u ↦ supportOnSphere K u ^ (p-1) * g u) :=
    (cont_power h0 (p-1)).mul hg
  have he (u) : gradientTerm p K u * g u =
      (quotient p K)⁻¹ * ((K.gaussCurvature u)⁻¹ * g u) - supportOnSphere K u ^ (p-1) * g u := by
    rw [gradientTerm_eq h0]
    ring
  simp only [he]
  rw [avg_sub (f := fun u ↦ (quotient p K)⁻¹ * ((K.gaussCurvature u)⁻¹ * g u))
    (continuous_const.mul hc) hd, avg_mul]
  congr 1
  rw [avg,sphereMeasure_real_univ (by omega),quotient]
  have hv := vol_pos_of_hasOriginInInterior h0
  have hb := vol_unitBall_pos n
  have hm := Negative.pos (by omega) p h0
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp

/-- First variation of the volume-normalized power moment. At a support
function this is the power moment of the normalized body. -/
theorem U_deriv (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hg : Continuous g) (p : ℝ) :
    HasDerivAt (fun t ↦ U p (perturb K g t))
      (-p * scale K^p * avg (fun u ↦ gradientTerm p K u * g u)) 0 := by
  have hv := vol_pos_of_hasOriginInInterior h0
  have hb := vol_unitBall_pos n
  have hn' : 0 < (n:ℝ) := by positivity
  have hw : V (perturb K g 0) = vol K := by rw [perturb_zero,V_support]
  have hm : moment p (perturb K g 0) = powerMean p K := by rw [perturb_zero]; rfl
  have hd := (hasDerivAt_const (0:ℝ) (vol (unitBall n))).div (V_deriv hn h0 hK hg)
    (by rw [hw]; exact hv.ne')
  have hp := hd.rpow_const (p := p / (n:ℝ)) (Or.inl (by rw [Pi.div_apply,hw]; exact (div_pos hb hv).ne'))
  refine ((moment_deriv h0 hg p).mul hp).congr_deriv ?_
  rw [Pi.div_apply,hw,hm, gradient_avg hn h0 hK hg, ← scale_rpow h0, Real.rpow_sub (div_pos hb hv),
    Real.rpow_one]
  field_simp
  ring

def I (p : ℝ) (h : Sphere n → ℝ) : ℝ := ∫ u, h u ^ p ∂sphereMeasure n

theorem I_support (hn : 2 ≤ n) (p : ℝ) (K : ConvexBody (E n)) :
    I p (supportOnSphere K) = (n:ℝ) * vol (unitBall n) * powerMean p K := by
  have hb := vol_unitBall_pos n
  have hn' : 0 < (n:ℝ) := by positivity
  rw [I,powerMean,avg,sphereMeasure_real_univ (by omega),mul_div_cancel₀ _ (by positivity)]

theorem I_deriv (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hg : Continuous g) (p : ℝ) :
    HasDerivAt (fun t ↦ I p (perturb K g t))
      (p * ∫ u, supportOnSphere K u ^ (p-1) * g u ∂sphereMeasure n) 0 := by
  have hm := (moment_deriv h0 hg p).mul_const ((sphereMeasure n).real univ)
  have he (f : Sphere n → ℝ) : avg f * (sphereMeasure n).real univ =
      ∫ u, f u ∂sphereMeasure n := div_mul_cancel₀ _ (sphereMeasure_real_univ_pos (by omega)).ne'
  simp only [moment,mul_assoc,he] at hm
  exact hm

def paperEnergy (p : ℝ) (h : Sphere n → ℝ) := I p h ^ ((n:ℝ)/p) / V h

def paperGradient (p : ℝ) (K : ConvexBody (E n)) (u : Sphere n) :=
  supportOnSphere K u ^ (p-1) * I p (supportOnSphere K) ^ ((n:ℝ)/p) / vol K^2 *
    ((n:ℝ) * vol K / I p (supportOnSphere K) - density p K u)

private theorem paper_integral (h0 : HasOriginInInterior K)
    (hK : K.IsSmoothStrictlyConvex) (hn : 2 ≤ n) (hg : Continuous g) (p : ℝ) :
    (∫ u, paperGradient p K u * g u ∂sphereMeasure n) =
    I p (supportOnSphere K) ^ ((n:ℝ)/p) / vol K^2 *
      ((n:ℝ) * vol K / I p (supportOnSphere K) *
        (∫ u, supportOnSphere K u ^ (p-1) * g u ∂sphereMeasure n) -
        ∫ u, (K.gaussCurvature u)⁻¹ * g u ∂sphereMeasure n) := by
  let a := (n:ℝ) * vol K / I p (supportOnSphere K)
  let b := I p (supportOnSphere K) ^ ((n:ℝ)/p) / vol K^2
  have he (u) : paperGradient p K u * g u =
      b * (a * (supportOnSphere K u ^ (p-1) * g u) - (K.gaussCurvature u)⁻¹ * g u) := by
    have hu : supportOnSphere K u ^ (p-1) * density p K u = (K.gaussCurvature u)⁻¹ := by
      rw [density, ← mul_assoc, ← Real.rpow_add (supportOnSphere_pos_of_hasOriginInInterior h0 u),
        show p-1+(1-p) = 0 by ring,Real.rpow_zero,one_mul]
    conv_rhs => rw [← hu]
    unfold paperGradient a b
    ring
  have hc : Continuous (fun u ↦ a * (supportOnSphere K u ^ (p-1) * g u)) :=
    continuous_const.mul ((cont_power h0 _).mul hg)
  have hd : Continuous (fun u ↦ (K.gaussCurvature u)⁻¹ * g u) :=
    (continuous_reciprocal hn hK.isC2Plus).mul hg
  simp only [he]
  rw [integral_const_mul,integral_sub (sphere_int hc) (sphere_int hd),integral_const_mul]

/-- First variation of the functional in the proof of Theorem 1.3. -/
theorem paper_deriv (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hg : Continuous g) (hp : p ≠ 0) :
    HasDerivAt (fun t ↦ paperEnergy p (perturb K g t))
      (∫ u, paperGradient p K u * g u ∂sphereMeasure n) 0 := by
  have hv := vol_pos_of_hasOriginInInterior h0
  have hb := vol_unitBall_pos n
  have hm := Negative.pos (by omega) p h0
  have hi : 0 < I p (supportOnSphere K) := by rw [I_support hn]; positivity
  have hw : V (perturb K g 0) = vol K := by rw [perturb_zero,V_support]
  have h := (I_deriv hn h0 hg p).rpow_const (p := (n:ℝ)/p) (Or.inl (by rw [perturb_zero]; exact hi.ne'))
  refine (h.div (V_deriv hn h0 hK hg) (by rw [hw]; exact hv.ne')).congr_deriv ?_
  rw [hw,perturb_zero, paper_integral h0 hK hn hg,Real.rpow_sub hi,Real.rpow_one]
  field_simp

/-- Reciprocal volume product, extended along Wulff perturbations. -/
def P (h : Sphere n → ℝ) : ℝ := (V h * (I (-(n:ℝ)) h / n))⁻¹

theorem polar_integral (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    I (-(n:ℝ)) (supportOnSphere K) / n = vol (polarBody K h0) := by
  rw [vol_polarBody (by omega), I]
  ring

theorem P_support (hn : 2 ≤ n) (h0 : HasOriginInInterior K) :
    P (supportOnSphere K) = (vol K * vol (polarBody K h0))⁻¹ := by
  rw [P, V_support, polar_integral hn h0]

def PGradient (K : ConvexBody (E n)) (h0 : HasOriginInInterior K) (u : Sphere n) :=
  P (supportOnSphere K)^2 * (vol K / supportOnSphere K u ^ (n+1)
    - vol (polarBody K h0) * (K.gaussCurvature u)⁻¹)

theorem PGradient_eq (h0 : HasOriginInInterior K) (u : Sphere n) :
    PGradient K h0 u =
      vol (polarBody K h0) * P (supportOnSphere K)^2 / supportOnSphere K u ^ (n+1) *
      (vol K / vol (polarBody K h0) - density (-(n:ℝ)) K u) := by
  have hh := supportOnSphere_pos_of_hasOriginInInterior h0 u
  have hv := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  rw [PGradient,density,sub_neg_eq_add, add_comm 1 (n:ℝ), ← Nat.cast_add_one,Real.rpow_natCast]
  field_simp

private theorem P_integral (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hn : 2 ≤ n) (hg : Continuous g) :
    (∫ u, PGradient K h0 u * g u ∂sphereMeasure n) =
      P (supportOnSphere K)^2 *
        (vol K * (∫ u, supportOnSphere K u ^ (-(n:ℝ)-1) * g u ∂sphereMeasure n)
        - vol (polarBody K h0) * (∫ u, (K.gaussCurvature u)⁻¹ * g u ∂sphereMeasure n)) := by
  have he (u) : PGradient K h0 u * g u =
      P (supportOnSphere K)^2 *
        (vol K * (supportOnSphere K u ^ (-(n:ℝ)-1) * g u)
        - vol (polarBody K h0) * ((K.gaussCurvature u)⁻¹ * g u)) := by
    rw [PGradient, show -(n:ℝ)-1 = -((n+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (supportOnSphere_pos_of_hasOriginInInterior h0 u).le,
      Real.rpow_natCast]
    ring
  have hc : Continuous (fun u ↦ vol K * (supportOnSphere K u ^ (-(n:ℝ)-1) * g u)) :=
    continuous_const.mul ((cont_power h0 _).mul hg)
  have hd : Continuous (fun u ↦ vol (polarBody K h0) * ((K.gaussCurvature u)⁻¹ * g u)) :=
    continuous_const.mul ((continuous_reciprocal hn hK.isC2Plus).mul hg)
  simp only [he]
  rw [integral_const_mul,integral_sub (sphere_int hc) (sphere_int hd),
    integral_const_mul,integral_const_mul]

/-- Equation (3.11) tested against any continuous variation of the support. -/
theorem P_deriv (hn : 2 ≤ n) (h0 : HasOriginInInterior K) (hK : K.IsSmoothStrictlyConvex)
    (hg : Continuous g) :
    HasDerivAt (fun t ↦ P (perturb K g t))
      (∫ u, PGradient K h0 u * g u ∂sphereMeasure n) 0 := by
  have hv := vol_pos_of_hasOriginInInterior h0
  have hv' := vol_pos_of_hasOriginInInterior (hasOriginInInterior_polarBody h0)
  have hn' : 0 < (n:ℝ) := by positivity
  have hw := (V_deriv hn h0 hK hg).mul ((I_deriv hn h0 hg (-(n:ℝ))).div_const (n:ℝ))
  refine (hw.inv (by
    simp only [Pi.mul_apply,perturb_zero,V_support,polar_integral hn h0]
    exact (mul_pos hv hv').ne')).congr_deriv ?_
  simp only [Pi.mul_apply,perturb_zero,V_support,polar_integral hn h0,
    P_integral h0 hK hn hg, P_support hn h0]
  field_simp
  ring

end FirstVariation

end LpStability
