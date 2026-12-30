/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The two auxiliary identities on the sphere and the basis representation
are adapted from PaperLib.Geometry.Riemannian.SphereMoments.
-/
import LpStability.Average
import LpStability.Near
import Papers.arxiv_2408_06172.SphereC2
import Papers.arxiv_2408_06172.SphereMoments

noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory Metric Module MvPolynomial Set
open TauCeti TauCeti.Manifold TauCeti.Probability PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold
open CurvatureImageIterations

namespace LpStability.Spectral

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma inner_toLp_uniformSphere_eq_integral {d : ℕ}
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ f,
        ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g⟫_ℝ =
      ∫ u, f u * g u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (uniformSphereMeasure _),
    g.coeFn_toAEEqFun (uniformSphereMeasure _)] with u h₁ h₂
  simp [h₁, h₂, mul_comm]

private lemma integral_sphereEval_mul_neg_laplaceBeltrami_uniformSphere {d ℓ : ℕ}
    {u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hu2 : ContMDiff (𝓡 d) 𝓘(ℝ) 2 u)
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    ∫ x, MvPolynomial.sphereEval P x * (-laplaceBeltrami (𝓡 d) u x)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      ((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) *
        ∫ x, MvPolynomial.sphereEval P x * u x
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hVpos : 0 < riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    riemannianTotalVolume_sphere_pos (d := d)
  refine mul_left_cancel₀ hVpos.ne' ?_
  have hsymm := integral_mul_laplaceBeltrami_right_eq_left
    (contMDiff_sphereEval (k := 2) P) (HasCompactSupport.of_compactSpace _) hu2
  have heig (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      laplaceBeltrami (𝓡 d) (MvPolynomial.sphereEval P) x =
        -((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * MvPolynomial.sphereEval P x := by
    rw [← neg_mul]
    simpa only [MvPolynomial.harmonicSphereRestriction_coe] using
      laplaceBeltrami_harmonicSphereRestriction (m := d) ℓ ⟨P, hP⟩ x
  simp_rw [heig] at hsymm
  rw [← smul_eq_mul, ← integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    mul_left_comm, ← smul_eq_mul (riemannianTotalVolume (𝓡 d) _),
    ← integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,

    show (fun x ↦ MvPolynomial.sphereEval P x * (-laplaceBeltrami (𝓡 d) u x)) =
      fun x ↦ -(MvPolynomial.sphereEval P x * laplaceBeltrami (𝓡 d) u x) from
      funext fun _ ↦ by ring, integral_neg, hsymm,
    show (fun x ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * MvPolynomial.sphereEval P x * u x) =
      fun x ↦ -(((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * (MvPolynomial.sphereEval P x * u x)) from
      funext fun _ ↦ by ring, integral_neg, neg_neg, integral_const_mul]

variable {d : ℕ}

theorem uniform_eq_avg {n : ℕ} (f : Sphere n → ℝ) :
    ∫ u, f u ∂uniformSphereMeasure (E n) = avg f := by
  rw [uniformSphereMeasure_def,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
  simp [avg,measureReal_def,sphereMeasure,div_eq_inv_mul]

def gap (n : ℕ) (p : ℝ) : ℝ := if p = -(n:ℝ) then 1 else min 1 ((n:ℝ)+p)

lemma gap_pos {n : ℕ} {p : ℝ} (hp : -(n:ℝ) ≤ p) : 0 < gap n p := by
  unfold gap
  split_ifs with h
  · exact one_pos
  · exact lt_min one_pos (by linarith [lt_of_le_of_ne hp (Ne.symm h)])

lemma scalar {p : ℝ} (hp : -((d+1:ℕ):ℝ) ≤ p) (hp' : p < 0)
    (ℓ : ℕ) (w y z b : ℝ)
    (hy : y = ((ℓ:ℝ) * (ℓ + (d:ℝ) - 1)) * w)
    (hb : ℓ ≠ 0 → b = 0)
    (hz : ℓ = 0 ∨ p = -((d+1:ℕ):ℝ) ∧ ℓ = 2 → z = 0) :
    let a := ((d+1:ℕ):ℝ) - p
    let g := gap (d+1) p
    g^2 * (w*w) ≤ (a*w-y-b)*(a*w-y-b) + g^2 * ((w-z)*(w-z)) ∧
    y*y ≤ 2 * ((a*w-y-b)*(a*w-y-b)) + 2 * a^2 * (w*w) := by
  intro a g
  have hg : 0 < g := gap_pos hp
  have hg1 : g ≤ 1 := by unfold g gap; split <;> simp
  by_cases h : ℓ = 0
  · rw [hz (.inl h), hy, h]
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    constructor <;> nlinarith [sq_nonneg (a*w-b),sq_nonneg (a*w)]
  rw [hb h, sub_zero]
  refine ⟨?_,by nlinarith [sq_nonneg (2*a*w-y)]⟩
  by_cases he : p = -((d+1:ℕ):ℝ) ∧ ℓ = 2
  · rw [hz (.inr he),sub_zero]
    nlinarith [sq_nonneg (a*w-y)]
  have hgap : g ≤ |a - (ℓ:ℝ) * (ℓ + (d:ℝ) - 1)| := by
    rcases (show ℓ = 1 ∨ 1 < ℓ by omega) with h1|h1
    · refine le_trans hg1 ((show 1 ≤ a - (ℓ:ℝ) * (ℓ + (d:ℝ) - 1) from ?_).trans (le_abs_self _))
      rw [h1]; unfold a; push_cast; linarith
    refine le_trans ?_ (neg_le_abs _)
    rcases eq_or_lt_of_le (show 2 ≤ ℓ by omega) with heq|hlt
    · have hpne : p ≠ -((d+1:ℕ):ℝ) := fun h' ↦ he ⟨h', heq.symm⟩
      unfold g gap a
      rw [ite_eq_right hpne,← heq]
      refine le_trans (min_le_right _ _) ?_
      push_cast; linarith
    · have hl3 : (3:ℝ) ≤ ℓ := by exact_mod_cast (show 3 ≤ ℓ by omega)
      refine hg1.trans ?_
      unfold a; push_cast at *
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine le_add_of_le_of_nonneg ?_ (by nlinarith [sq_nonneg (g*(w-z))])
  have hsq := pow_le_pow_left₀ hg.le hgap 2
  rw [sq_abs] at hsq
  rw [hy]
  convert mul_le_mul_of_nonneg_right hsq (sq_nonneg w) using 1 <;> ring

abbrev Index (n : ℕ) := Σ ℓ : ℕ, Fin (Module.finrank ℝ
  (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) ℓ))

private lemma repr_harmonic (idx : Index (d+1)) :
    ∃ P ∈ harmonicSubmodule (Fin (d + 1)) ℝ idx.1,
      ContinuousMap.toLp 2 (uniformSphereMeasure (E (d+1))) ℝ (sphereEval P) =
        sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) idx := by
  rcases mem_sphericalHarmonicLpSubmodule_iff.mp
    (sphericalHarmonicHilbertBasis_mem (σ := Fin (d + 1)) idx) with ⟨Y, hY, hYb⟩
  rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨P, hP, hPY⟩
  exact ⟨P, hP, hPY.symm ▸ hYb⟩

private def Y (i : Index (d+1)) := sphereEval (repr_harmonic i).choose

private def coeff (f : Sphere (d+1) → ℝ) (i : Index (d+1)) :=
  avg (fun u ↦ Y i u * f u)

private lemma parseval {f : Sphere (d+1) → ℝ} (hf : Continuous f) :
    HasSum (fun i ↦ coeff f i * coeff f i) (avg (fun x ↦ f x ^ 2)) := by
  let μ := uniformSphereMeasure (E (d+1))
  let x := ContinuousMap.toLp 2 μ ℝ (⟨f,hf⟩ : C(Sphere (d+1), ℝ))
  have h := (sphericalHarmonicHilbertBasis (σ := Fin (d+1))).hasSum_inner_mul_inner x x
  convert h using 1
  · funext i
    rw [← real_inner_comm x, ← (repr_harmonic i).choose_spec.2]
    unfold x μ
    rw [inner_toLp_uniformSphere_eq_integral,uniform_eq_avg]
    rfl
  · unfold x μ
    rw [inner_toLp_uniformSphere_eq_integral,uniform_eq_avg]
    simp [sq]

private lemma coeff_neg_lap {w : Sphere (d+1) → ℝ} (hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w)
    (i : Index (d+1)) :
    coeff (fun u ↦ -laplaceBeltrami (𝓡 d) w u) i =
      ((i.1 : ℝ) * ((i.1 : ℝ) + (d : ℝ) - 1)) * coeff w i := by
  have h := integral_sphereEval_mul_neg_laplaceBeltrami_uniformSphere
    (hw.of_le (by simp)) (repr_harmonic i).choose_spec.1
  rw [uniform_eq_avg, uniform_eq_avg] at h
  exact h

private lemma coeff_sub {w z : Sphere (d+1) → ℝ} (hw : Continuous w)
    (hz : Continuous z) (i : Index (d+1)) :
    coeff (fun u ↦ w u - z u) i = coeff w i - coeff z i := by
  simp only [coeff, mul_sub]
  exact avg_sub ((Y i).continuous.mul hw) ((Y i).continuous.mul hz)

private lemma coeff_mul (w : Sphere (d+1) → ℝ) (a : ℝ) (i : Index (d+1)) :
    coeff (fun u ↦ a * w u) i = a * coeff w i := by
  simp only [coeff,mul_left_comm (Y i _ : ℝ) a,avg_mul]

private lemma coeff_const (hd : 1 ≤ d) (b : ℝ) (i : Index (d+1)) (h : i.1 ≠ 0) :
    coeff (fun _ ↦ b) i = 0 := by
  have he := coeff_neg_lap (w := fun _ ↦ b) contMDiff_const i
  simp only [laplaceBeltrami_const,neg_zero] at he
  have hl : 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h0 : 0 < (i.1 : ℝ) + (d : ℝ) - 1 := by
    have : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  apply (mul_eq_zero.mp _).resolve_left (mul_pos (by linarith : 0 < (i.1:ℝ)) h0).ne'
  rw [← he]
  simp [coeff,avg]

def residual (p b : ℝ) (w : Sphere (d+1) → ℝ) (u : Sphere (d+1)) :=
  (((d+1:ℕ):ℝ) - p) * w u - (-laplaceBeltrami (𝓡 d) w u) - b

theorem residual_cont {w : Sphere (d+1) → ℝ} (hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w) (p b : ℝ) :
    Continuous (residual p b w) :=
  ((continuous_const.mul hw.continuous).sub
    (continuous_laplaceBeltrami (hw.of_le (by simp))).neg).sub continuous_const

private lemma mode_estimates (hd : 1 ≤ d) {p : ℝ}
    (hp : -((d+1:ℕ):ℝ) ≤ p) (hp' : p < 0)
    {w z : Sphere (d+1) → ℝ} (hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w)
    (hz : Continuous z) (ho : ModeFree p z) (b : ℝ) :
    let a := ((d+1:ℕ):ℝ) - p
    let g := gap (d+1) p
    let W := avg (fun u ↦ w u ^ 2)
    let L := avg (fun u ↦ (-laplaceBeltrami (𝓡 d) w u)^2)
    let R := avg (fun u ↦ residual p b w u ^ 2)
    g^2 * W ≤ R + g^2 * avg (fun u ↦ (w u-z u)^2) ∧ L ≤ 2*R + 2*a^2*W := by
  intro a g W L R
  let y := fun u ↦ -laplaceBeltrami (𝓡 d) w u
  have hc := hw.continuous
  have hy : Continuous y := (continuous_laplaceBeltrami (hw.of_le (by simp))).neg
  have hr := residual_cont hw p b
  have h (i : Index (d+1)) := scalar hp hp' i.1 (coeff w i) (coeff y i) (coeff z i)
    (coeff (fun _ ↦ b) i) (coeff_neg_lap hw i) (coeff_const hd b i)
    (fun h ↦ ho _ h _ (repr_harmonic i).choose_spec.1)
  have he (i : Index (d+1)) : coeff (residual p b w) i =
      a * coeff w i - coeff y i - coeff (fun _ ↦ b) i := by
    unfold residual
    rw [coeff_sub (show Continuous (fun u ↦ a*w u - y u) from
        (continuous_const.mul hc).sub hy) continuous_const,
        coeff_sub (show Continuous (fun u ↦ a*w u) from continuous_const.mul hc) hy,coeff_mul]
  constructor
  · refine hasSum_le (fun i ↦ ?_) ((parseval hc).mul_left (g^2))
      ((parseval hr).add ((parseval (show Continuous (fun u ↦ w u-z u) from hc.sub hz)).mul_left (g^2)))
    rw [he i,coeff_sub hc hz]
    exact (h i).1
  · refine hasSum_le (fun i ↦ ?_) (parseval hy)
      (((parseval hr).mul_left 2).add ((parseval hc).mul_left (2*a^2)))
    rw [he i]
    exact (h i).2

theorem bochner (hd : 1 ≤ d) {w : Sphere (d+1) → ℝ} (hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w) :
    avg (fun u ↦ hessianSqNorm (𝓡 d) w u) ≤
    avg (fun u ↦ (-laplaceBeltrami (𝓡 d) w u)^2) := by
  have h := Papers.arxiv_2408_06172.integral_hessianSqNorm_le_integral_laplaceBeltrami_sq hd hw
  rw [integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure, smul_eq_mul, smul_eq_mul,
    uniform_eq_avg, uniform_eq_avg] at h
  simp only [neg_sq]
  exact le_of_mul_le_mul_left h (riemannianTotalVolume_sphere_pos (d := d))

def constant (n : ℕ) (p : ℝ) : ℝ :=
  2 + (1 + 2 * ((n:ℝ)-p)^2) * (2 / gap n p ^ 2)

theorem constant_pos {n : ℕ} (p : ℝ) : 0 < constant n p := by
  unfold constant; positivity

set_option maxHeartbeats 1400000 in
/-- Coercivity of the linearized operator on the complement of the scale
and, at the endpoint, the degree-two modes. The error allows us to impose
the orthogonality conditions on the difference of the squared supports. -/
theorem coercivity (hd : 1 ≤ d) {p : ℝ}
    (hp : -((d+1:ℕ):ℝ) ≤ p) (hp' : p < 0)
    {w z : Sphere (d+1) → ℝ} (hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w)
    (hz : Continuous z) (ho : ModeFree p z)
    (he : ∀ u, (w u-z u)^2 ≤ (1/2:ℝ) * w u^2) (b : ℝ) :
    avg (fun u ↦ w u ^ 2 + hessianSqNorm (𝓡 d) w u) ≤
      constant (d+1) p * avg (fun u ↦ residual p b w u ^ 2) := by
  have hess := RiemannianGeometry.continuous_hessianSqNorm (𝓡 d) (hw.of_le (by simp))
  rw [avg_add (f := fun u ↦ w u ^ 2) (hw.continuous.pow 2) hess]
  obtain ⟨hl,hu⟩ := mode_estimates hd hp hp' hw hz ho b
  have herr := avg_mono (f := fun u ↦ (w u-z u)^2) (g := fun u ↦ (1/2:ℝ) * w u^2) (((hw.continuous.sub hz).pow 2))
    (continuous_const.mul (hw.continuous.pow 2)) he
  change avg (fun u ↦ (w u-z u)^2) ≤ avg (fun u ↦ (1/2:ℝ) * w u^2) at herr
  rw [avg_mul] at herr
  have hg := gap_pos hp
  have hw' : avg (fun u ↦ w u ^ 2) ≤ (2 / gap (d+1) p ^ 2) *
      avg (fun u ↦ residual p b w u ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hl,mul_le_mul_of_nonneg_left herr (sq_nonneg (gap (d+1) p))]
  unfold constant
  linarith only [hu,bochner hd hw, mul_le_mul_of_nonneg_left hw'
    (show 0 ≤ 1 + 2 * (((d+1:ℕ):ℝ)-p)^2 by positivity)]

end LpStability.Spectral
