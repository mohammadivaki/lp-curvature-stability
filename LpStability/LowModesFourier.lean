/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The two auxiliary identities on the sphere and the basis representation
are adapted from PaperLib.Geometry.Riemannian.SphereMoments.
-/
import LpStability.Pair

noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory Metric Module MvPolynomial Set
open TauCeti TauCeti.Manifold TauCeti.Probability PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold
open CurvatureImageIterations

namespace LpStability.LowModes
open Spectral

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


private lemma cross {f g : Sphere (d+1) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun i ↦ coeff f i * coeff g i) (avg (fun x ↦ f x * g x)) := by
  let μ := uniformSphereMeasure (E (d+1))
  let x := ContinuousMap.toLp 2 μ ℝ (⟨f,hf⟩ : C(Sphere (d+1), ℝ))
  let y := ContinuousMap.toLp 2 μ ℝ (⟨g,hg⟩ : C(Sphere (d+1), ℝ))
  have h := (sphericalHarmonicHilbertBasis (σ := Fin (d+1))).hasSum_inner_mul_inner x y
  convert h using 1
  · funext i
    rw [← real_inner_comm x, ← (repr_harmonic i).choose_spec.2]
    unfold x y μ
    rw [inner_toLp_uniformSphere_eq_integral,inner_toLp_uniformSphere_eq_integral,
      uniform_eq_avg,uniform_eq_avg]
    rfl
  · unfold x y μ
    rw [inner_toLp_uniformSphere_eq_integral,uniform_eq_avg]
    rfl

private lemma parseval {f : Sphere (d+1) → ℝ} (hf : Continuous f) :
    HasSum (fun i ↦ coeff f i * coeff f i) (avg (fun x ↦ f x ^ 2)) := by
  simpa only [sq] using cross hf hf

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


def FirstFree {n : ℕ} (f : Sphere n → ℝ) :=
  ∀ P ∈ harmonicSubmodule (Fin n) ℝ 1, avg (fun u ↦ sphereEval P u * f u) = 0

/-- The gap above the quadratic harmonics, with separate errors in the
even and the linear moments. -/
theorem fourier {w z y : Sphere (d+1) → ℝ} (hw : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w)
    (hz : Continuous z) (hy : Continuous y)
    (he : ModeFree (-((d+1:ℕ):ℝ)) z) (ho : FirstFree y) :
    3*((d:ℝ)+2) * avg (fun u ↦ w u ^ 2) ≤
      avg (fun u ↦ w u * (-laplaceBeltrami (𝓡 d) w u)) +
      3*((d:ℝ)+2) * (avg (fun u ↦ (w u-z u)^2) + avg (fun u ↦ (w u-y u)^2)) := by
  let c := 3*((d:ℝ)+2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hwc := hw.continuous
  have hlap : Continuous (fun u ↦ -laplaceBeltrami (𝓡 d) w u) :=
    (continuous_laplaceBeltrami (hw.of_le (by simp))).neg
  have h1 : Continuous (fun u ↦ w u-z u) := hwc.sub hz
  have h2 : Continuous (fun u ↦ w u-y u) := hwc.sub hy
  refine hasSum_le (fun i ↦ ?_) ((parseval hwc).mul_left c)
    ((cross hwc hlap).add (((parseval h1).add (parseval h2)).mul_left c))
  rw [coeff_neg_lap hw, coeff_sub hwc hz, coeff_sub hwc hy]
  let lam := (i.1 : ℝ) * ((i.1 : ℝ) + (d : ℝ) - 1)
  have hlam : 0 ≤ lam := by
    unfold lam
    by_cases h0 : i.1 = 0
    · simp [h0]
    have h : (1:ℝ) ≤ i.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  rw [mul_left_comm (coeff w i) lam]
  by_cases h : 3 ≤ i.1
  · have hl : c ≤ lam := by
      have hh : (3:ℝ) ≤ i.1 := by exact_mod_cast h
      unfold c lam
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact (mul_le_mul_of_nonneg_right hl (mul_self_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hc (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))))
  · refine le_add_of_nonneg_of_le (mul_nonneg hlam (mul_self_nonneg _)) ?_
    apply mul_le_mul_of_nonneg_left _ hc
    by_cases h1' : i.1 = 1
    · have hyo : coeff y i = 0 := ho (repr_harmonic i).choose
        (by simpa only [h1'] using (repr_harmonic i).choose_spec.1)
      rw [hyo,sub_zero]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    · have hzo : coeff z i = 0 :=
        he i.1 (by by_cases hi : i.1 = 0; exact Or.inl hi; exact Or.inr ⟨rfl,by omega⟩)
          _ (repr_harmonic i).choose_spec.1
      rw [hzo,sub_zero]
      exact le_add_of_nonneg_right (mul_self_nonneg _)

end LpStability.LowModes





