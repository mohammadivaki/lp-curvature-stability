import LpStability.Basic
import PaperLib.Geometry.Sphere.CapMeasure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# The equatorial band in Theorem 3.4

We use polar angle θ with respect to the maximizing direction. The
substitution z = cos θ in the density of a spherical coordinate gives
the factor sin^(n−2) θ, including the case n = 2.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter TauCeti.Probability
open ProbabilityTheory Real
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal

namespace LpStability

def omegaArea (n : ℕ) := (sphereMeasure n).real univ

namespace Symmetric

variable {n : ℕ} {t : ℝ}

theorem area_pos (hn : 0 < n) : 0 < omegaArea n := sphereMeasure_real_univ_pos hn

private theorem area_gamma (hn : 0 < n) :
    omegaArea n = 2 * π ^ ((n:ℝ) / 2) / Gamma ((n:ℝ) / 2) := by
  rw [omegaArea,measureReal_def,sphereMeasure,TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin,ENNReal.toReal_ofReal]
  exact div_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le

private theorem area_beta (hn : 2 ≤ n) :
    1 / ProbabilityTheory.beta (1/2) (((n:ℝ)-1)/2) = omegaArea (n-1) / omegaArea n := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := Gamma_pos_of_pos (show 0 < ((n:ℝ)-1)/2 by linarith)
  have h2 := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by positivity)
  have h3 := Real.rpow_pos_of_pos Real.pi_pos (((n:ℝ)-1)/2)
  have h4 := Real.sqrt_pos_of_pos Real.pi_pos
  have he : π ^ ((n:ℝ)/2) = Real.sqrt π * π ^ (((n:ℝ)-1)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add Real.pi_pos]
    ring_nf
  rw [area_gamma (show 0 < n-1 by omega),area_gamma (show 0 < n by omega),
    Nat.cast_sub (by omega),Nat.cast_one,ProbabilityTheory.beta,Gamma_one_half_eq,
    show 1 / 2 + ((n:ℝ)-1)/2 = (n:ℝ)/2 by ring,he]
  field_simp

theorem arccos_bound (ht : 0 ≤ t) (ht' : t ≤ 1) : π / 2 - arccos t ≤ 2*t := by
  have h := (arcsin_le_iff_le_sin (x := t) ⟨by linarith,ht'⟩
    (y := π / 2 * t) ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩).mpr (le_sin_mul ht ht')
  rw [Real.arccos,sub_sub_cancel]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) ht)

private def coordDensity (n : ℕ) (z : ℝ) :=
  (1-z^2) ^ ((((n:ℝ)-1)/2)-1) / ProbabilityTheory.beta (1/2) (((n:ℝ)-1)/2)

private theorem polar_integral (hn : 2 ≤ n) (ht : 0 ≤ t) (ht' : t < 1) :
    (∫ z in Ioc (0:ℝ) t, coordDensity n z) =
      omegaArea (n-1) / omegaArea n *
      (∫ θ in arccos t..π/2, sin θ ^ (n-2)) := by
  have hθ : arccos t ≤ π/2 := arccos_le_pi_div_two.mpr ht
  have hp (θ : ℝ) (h : θ ∈ uIcc (arccos t) (π/2)) : 0 < sin θ := by
    rw [uIcc_of_le hθ] at h
    exact sin_pos_of_pos_of_lt_pi ((arccos_pos.mpr ht').trans_le h.1)
      (h.2.trans_lt (by linarith [pi_pos]))
  have hc : ContinuousOn (coordDensity n) (cos '' uIcc (arccos t) (π/2)) := by
    unfold coordDensity
    refine ContinuousOn.div_const (ContinuousOn.rpow_const (by fun_prop) ?_) _
    rintro _ ⟨θ,hθ',rfl⟩
    exact Or.inl (by rw [← Real.sin_sq]; exact (sq_pos_of_pos (hp θ hθ')).ne')
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_cos x) ((Real.continuous_sin.neg).continuousOn) hc
  rw [cos_arccos (by linarith : -1 ≤ t) ht'.le,cos_pi_div_two,
    intervalIntegral.integral_symm 0 t,intervalIntegral.integral_of_le ht] at hsub
  apply neg_injective
  rw [← hsub,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ' => ?_
  have hs := hp θ hθ'
  have hex : 2 * ((((n:ℝ)-1)/2)-1) + 1 = ((n-2:ℕ):ℝ) := by
    rw [Nat.cast_sub hn,Nat.cast_ofNat]; ring
  dsimp only [Function.comp_apply,coordDensity]
  rw [← Real.sin_sq,← Real.rpow_natCast_mul hs.le,← area_beta hn]
  push_cast
  have hm := Real.rpow_add hs (2 * ((((n:ℝ)-1)/2)-1)) 1
  rw [hex,Real.rpow_natCast,Real.rpow_one] at hm
  rw [hm]
  ring

def halfBand (v : E n) (t : ℝ) :=
  {x : Sphere n | 0 < ⟪v,x.val⟫ ∧ ⟪v,x.val⟫ ≤ t}

theorem halfBand_measure (hn : 2 ≤ n) {v : E n} (hv : ‖v‖ = 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (uniformSphereMeasure (E n)).real (halfBand v t) =
      omegaArea (n-1) / omegaArea n *
      (∫ θ in arccos t..π/2, sin θ ^ (n-2)) := by
  let a := ((n:ℝ)-1)/2
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by unfold a; linarith
  have hm : Measurable (fun x : Sphere n => ⟪v,x.val⟫) := by fun_prop
  have hlaw : (uniformSphereMeasure (E n)).map (fun x : Sphere n => ⟪v,x.val⟫) =
      (betaMeasure a a).map (fun z => -1+2*z) := by
    rw [map_inner_uniformSphereMeasure (by rw [finrank_euclideanSpace_fin]; exact hn) v,hv]
    simp only [one_mul,a,finrank_euclideanSpace_fin,E]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] coordDensity n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    change 0 ≤ coordDensity n z
    exact div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1,hz.2]) _)
      (ProbabilityTheory.beta_pos (by norm_num) ha).le
  have hsm : AEStronglyMeasurable (coordDensity n) (volume.restrict (Ioc 0 t)) := by
    unfold coordDensity
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  rw [← polar_integral hn ht ht',measureReal_def]
  change ((uniformSphereMeasure (E n))
    ((fun x : Sphere n => ⟪v,x.val⟫) ⁻¹' Ioc 0 t)).toReal = _
  rw [← Measure.map_apply hm measurableSet_Ioc,hlaw,betaMeasure_map_centered_eq_withDensity,
    withDensity_apply _ measurableSet_Ioc,integral_eq_lintegral_of_nonneg_ae hnn hsm]
  refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [indicator_of_mem (show z ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hz.1],hz.2.trans_lt ht'⟩)]
  rfl

private theorem halfBand_bound (hn : 2 ≤ n) {v : E n} (hv : ‖v‖ = 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (uniformSphereMeasure (E n)).real (halfBand v t) ≤
      omegaArea (n-1) / omegaArea n * (2*t) := by
  rw [halfBand_measure hn hv ht ht']
  have hθ : arccos t ≤ π/2 := arccos_le_pi_div_two.mpr ht
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (area_pos (by omega)).le (area_pos (by omega)).le)
  calc
    _ ≤ (∫ _ : ℝ in arccos t..π/2, (1:ℝ)) := by
      refine intervalIntegral.integral_mono_on hθ
        ((continuous_sin.pow _).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      intro θ h
      exact pow_le_one₀
        (sin_nonneg_of_nonneg_of_le_pi ((arccos_nonneg t).trans h.1)
          (h.2.trans (by linarith [pi_pos]))) (sin_le_one _)
    _ = π/2 - arccos t := by simp
    _ ≤ 2*t := arccos_bound ht ht'.le

theorem band_measure (hn : 2 ≤ n) {v : E n} (hv : ‖v‖ = 1)
    (ht : 0 ≤ t) (ht' : t < 1) {S : Set (Sphere n)}
    (hS : ∀ x ∈ S, |⟪v,x.val⟫| ≤ t) :
    (sphereMeasure n).real S / omegaArea n ≤
      (4 * omegaArea (n-1) / omegaArea n) * t := by
  let Z := {x : Sphere n | ⟪v,x.val⟫ = 0}
  let μ := uniformSphereMeasure (E n)
  have he : μ.real S = (sphereMeasure n).real S / omegaArea n := by
    rw [measureReal_def,omegaArea,measureReal_def,measureReal_def]
    unfold μ sphereMeasure
    rw [uniformSphereMeasure_def,_root_.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_inv,div_eq_inv_mul]
  have hZ : μ.real Z = 0 := by
    rw [measureReal_def,show μ Z = 0 from uniformSphereMeasure_inner_eq_zero
      (by rw [finrank_euclideanSpace_fin]; exact hn)
        (norm_ne_zero_iff.mp (by rw [hv]; norm_num)), ENNReal.toReal_zero]
  have hsub : S ⊆ Z ∪ (halfBand v t ∪ halfBand (-v) t) := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp (hS x hx)
    rcases lt_trichotomy ⟪v,x.val⟫ 0 with h | h | h
    · exact Or.inr (Or.inr (by simp [halfBand,inner_neg_left,h,show -⟪v,x.val⟫ ≤ t by linarith]))
    · exact Or.inl h
    exact Or.inr (Or.inl ⟨h,hu⟩)
  have : Nontrivial (E n) := nontrivial_E_of_pos (by omega)
  rw [← he]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hZ,zero_add]
  refine (measureReal_union_le _ _).trans ((add_le_add (halfBand_bound hn hv ht ht')
    (halfBand_bound hn (v := -v) (by rwa [norm_neg]) ht ht')).trans_eq ?_)
  ring


end Symmetric
end LpStability
