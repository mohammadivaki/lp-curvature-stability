/- Matrix and spherical Hessian estimates adapted from SphereLinearized.lean.
   Adapted (AI-generated Lean 4 formalization) from: Yingxiang Hu, Mohammad N. Ivaki,
   "Stability of the cone-volume measure with near constant density", arXiv:2408.06172v2,
   https://arxiv.org/abs/2408.06172, DOI: https://doi.org/10.1093/imrn/rnaf062. Original paper
   copyright (c) 2024–2025 the author(s). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

/-
Copyright (c) 2026 Formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalization contributors
-/
import LpStability.Spectral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC1
import PaperLib.Geometry.Riemannian.HessianBochnerIdentities
import Papers.arxiv_2408_06172.SphereMoments
noncomputable section

open Papers.arxiv_2408_06172
namespace LpStability.Linearization

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

/-! ### Perturbations of the determinant and adjugate at $I$ -/

section MatrixPerturbation

lemma prod_abs_le_two_pow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ 2) :
    ∏ i ∈ s, |f i| ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact mul_le_mul (hf i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

lemma prod_sub_one_abs_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : ∀ i ∈ s, |a i - 1| ≤ δ) :
    |(∏ i ∈ s, a i) - 1| ≤ (2 : ℝ) ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hδ0]
  | insert i t hi ih =>
    have ha_t : ∀ j ∈ t, |a j - 1| ≤ δ := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hih := ih ha_t
    have hai : |a i - 1| ≤ δ := ha i (Finset.mem_insert_self i t)
    have hprod_le : |∏ j ∈ t, a j| ≤ (2 : ℝ) ^ t.card := by
      rw [Finset.abs_prod]
      exact prod_abs_le_two_pow t fun j hj ↦ by
        have := abs_le.mp (ha_t j hj); rw [abs_le]; constructor <;> linarith
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hsplit : a i * (∏ j ∈ t, a j) - 1 =
        (a i - 1) * (∏ j ∈ t, a j) + ((∏ j ∈ t, a j) - 1) := by ring
    rw [hsplit]
    calc |(a i - 1) * (∏ j ∈ t, a j) + ((∏ j ∈ t, a j) - 1)|
        ≤ |(a i - 1) * (∏ j ∈ t, a j)| + |(∏ j ∈ t, a j) - 1| := abs_add_le _ _
      _ = |a i - 1| * |∏ j ∈ t, a j| + |(∏ j ∈ t, a j) - 1| := by rw [abs_mul]
      _ ≤ δ * (2 : ℝ) ^ t.card + (2 : ℝ) ^ t.card * δ :=
          add_le_add (mul_le_mul hai hprod_le (abs_nonneg _) hδ0) hih
      _ = (2 : ℝ) ^ t.card * 2 * δ := by ring

lemma det_sub_one_abs_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ i j, |M i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ) :
    |M.det - 1| ≤ ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) * δ := by
  have hM_le2 (i j : Fin n) : |M i j| ≤ 2 := by
    have h := abs_le.mp (hM i j)
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq] at h; rw [abs_le]; constructor <;> linarith
    · simp only [Matrix.one_apply_ne hij] at h; rw [abs_le]; constructor <;> linarith
  rw [Matrix.det_apply]
  have hsplit : (∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) - 1 =
      ((∏ i : Fin n, M i i) - 1) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
    simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]; ring
  rw [hsplit]
  have hdiag : |(∏ i : Fin n, M i i) - 1| ≤ (2 : ℝ) ^ n * δ := by
    have h := prod_sub_one_abs_le (Finset.univ : Finset (Fin n)) hδ0 hδ1 fun i _ ↦ by
      simpa [Matrix.one_apply_eq] using hM i i
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hoff : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| ≤ (2 : ℝ) ^ n * δ := fun σ hσ ↦ by
    have hne : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsign : |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| =
        |∏ i : Fin n, M (σ i) i| := by
      rw [Units.smul_def, zsmul_eq_mul, abs_mul]
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
    rw [hsign, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have h0 : |M (σ i₀) i₀| ≤ δ := by
      simpa [Matrix.one_apply_ne hi₀] using hM (σ i₀) i₀
    have hrest : ∏ i ∈ Finset.univ.erase i₀, |M (σ i) i| ≤ (2 : ℝ) ^ (n - 1) := by
      have h := prod_abs_le_two_pow (Finset.univ.erase i₀) (f := fun i ↦ M (σ i) i)
        fun i _ ↦ hM_le2 (σ i) i
      simpa only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin] using h
    have h2n : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le n 1)
    calc |M (σ i₀) i₀| * ∏ i ∈ Finset.univ.erase i₀, |M (σ i) i|
        ≤ δ * (2 : ℝ) ^ (n - 1) :=
          mul_le_mul h0 hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hδ0
      _ ≤ δ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2n hδ0
      _ = (2 : ℝ) ^ n * δ := mul_comm _ _
  have hsum_off : |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| ≤
      ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) * ((2 : ℝ) ^ n * δ) := by
    calc |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i|
        ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), ((2 : ℝ) ^ n * δ) :=
          Finset.sum_le_sum hoff
      _ = ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) * ((2 : ℝ) ^ n * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) + 1 =
      (Nat.factorial n : ℝ) := by
    have h1 : (Finset.univ.erase (1 : Equiv.Perm (Fin n))).card + 1 =
        Fintype.card (Equiv.Perm (Fin n)) := by
      rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
    rw [Fintype.card_perm, Fintype.card_fin] at h1
    exact_mod_cast h1
  calc |((∏ i : Fin n, M i i) - 1) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i|
      ≤ |(∏ i : Fin n, M i i) - 1| +
          |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ n * δ +
          ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) * ((2 : ℝ) ^ n * δ) :=
        add_le_add hdiag hsum_off
    _ = (((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) + 1) * ((2 : ℝ) ^ n * δ) := by
        ring
    _ = ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) * δ := by rw [hcard]; ring

lemma adjugate_sub_one_abs_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : ∀ i j, |M i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ) (i j : Fin n) :
    |M.adjugate i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤
      ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) * δ := by
  rw [Matrix.adjugate_apply]
  set M' : Matrix (Fin n) (Fin n) ℝ := M.updateRow j (Pi.single i 1)
  have hM'_le2 (r c : Fin n) : |M' r c| ≤ 2 := by
    dsimp only [M']
    by_cases hr : r = j
    · subst hr
      rw [Matrix.updateRow_self]
      by_cases hc : c = i <;> simp [hc]
    · rw [Matrix.updateRow_ne hr]
      have h := abs_le.mp (hM r c)
      by_cases hrc : r = c
      · subst hrc; simp only [Matrix.one_apply_eq] at h; rw [abs_le]; constructor <;> linarith
      · simp only [Matrix.one_apply_ne hrc] at h; rw [abs_le]; constructor <;> linarith
  by_cases hij : i = j
  · rcases hij with rfl
    rw [Matrix.one_apply_eq]
    refine det_sub_one_abs_le hδ0 hδ1 fun r c ↦ ?_
    dsimp only [M']
    by_cases hr : r = i
    · rcases hr with rfl
      rw [Matrix.updateRow_self]
      by_cases hc : c = r
      · rcases hc with rfl
        rw [Pi.single_eq_same, Matrix.one_apply_eq, sub_self, abs_zero]; exact hδ0
      · rw [Pi.single_eq_of_ne hc, Matrix.one_apply_ne (Ne.symm hc), sub_self, abs_zero]
        exact hδ0
    · rw [Matrix.updateRow_ne hr]; exact hM r c
  · rw [Matrix.one_apply_ne hij, sub_zero, ← Matrix.det_transpose, Matrix.det_apply]
    have hterm (σ : Equiv.Perm (Fin n)) :
        |Equiv.Perm.sign σ • ∏ r : Fin n, M' r (σ r)| ≤ (2 : ℝ) ^ n * δ := by
      have hsign : |Equiv.Perm.sign σ • ∏ r : Fin n, M' r (σ r)| =
          |∏ r : Fin n, M' r (σ r)| := by
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
      rw [hsign]
      by_cases hσj : σ j = i
      · have hex : ∃ r₀ : Fin n, r₀ ≠ j ∧ σ r₀ ≠ r₀ := by
          by_contra hall
          push Not at hall
          have hσi : σ i = i := hall i hij
          exact hij (σ.injective (hσi.trans hσj.symm))
        obtain ⟨r₀, hr₀j, hσr₀⟩ := hex
        rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
        have h0 : |M' r₀ (σ r₀)| ≤ δ := by
          dsimp only [M']
          rw [Matrix.updateRow_ne hr₀j]
          simpa [Matrix.one_apply_ne hσr₀.symm] using hM r₀ (σ r₀)
        have hrest : ∏ r ∈ Finset.univ.erase r₀, |M' r (σ r)| ≤ (2 : ℝ) ^ (n - 1) := by
          have h := prod_abs_le_two_pow (Finset.univ.erase r₀) (f := fun r ↦ M' r (σ r))
            fun r _ ↦ hM'_le2 r (σ r)
          simpa only [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
            Fintype.card_fin] using h
        have h2n : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le n 1)
        calc |M' r₀ (σ r₀)| * ∏ r ∈ Finset.univ.erase r₀, |M' r (σ r)|
            ≤ δ * (2 : ℝ) ^ (n - 1) :=
              mul_le_mul h0 hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hδ0
          _ ≤ δ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2n hδ0
          _ = (2 : ℝ) ^ n * δ := mul_comm _ _
      · have hzero : M' j (σ j) = 0 := by
          dsimp only [M']
          rw [Matrix.updateRow_self, Pi.single_eq_of_ne hσj]
        have hprod0 : ∏ r : Fin n, M' r (σ r) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hzero
        rw [hprod0, abs_zero]
        positivity
    have htr_eq :
        (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ r : Fin n, M'ᵀ (σ r) r) =
        ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ r : Fin n, M' r (σ r) := by
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun r _ ↦ ?_)
      rfl
    rw [htr_eq]
    calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ r : Fin n, M' r (σ r)|
        ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ r : Fin n, M' r (σ r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), ((2 : ℝ) ^ n * δ) :=
          Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]; ring

lemma matrix_trace_error_abs_le {n : ℕ} {E W : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hE : ∀ i j, |E i j| ≤ C) :
    |(E * W).trace| ≤ (n : ℝ) * C * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) := by
  rw [Matrix.trace]
  have htr_sum : ∑ i : Fin n, (E * W).diag i = ∑ i : Fin n, ∑ j : Fin n, E i j * W j i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [htr_sum]
  have h1 : |∑ i : Fin n, ∑ j : Fin n, E i j * W j i| ≤
      C * ∑ i : Fin n, ∑ j : Fin n, |W j i| := by
    calc |∑ i : Fin n, ∑ j : Fin n, E i j * W j i|
        ≤ ∑ i : Fin n, |∑ j : Fin n, E i j * W j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |E i j * W j i| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (C * |W j i|) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
      _ = C * ∑ i : Fin n, ∑ j : Fin n, |W j i| := by simp_rw [← Finset.mul_sum]
  have hcs_sum : (∑ i : Fin n, ∑ j : Fin n, |W j i|) ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 := by
    have hpair : ∑ i : Fin n, ∑ j : Fin n, |W j i| =
        ∑ p : Fin n × Fin n, |W p.2 p.1| :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ |W p.2 p.1|)).symm
    have hpair2 : ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 =
        ∑ p : Fin n × Fin n, |W p.2 p.1| ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
    rw [hpair, hpair2]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p ↦ |W p.2 p.1|)
    have hcard : ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rwa [hcard] at h
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, |W j i| ≤
      (n : ℝ) * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) := by
    have hrt := Real.sqrt_le_sqrt hcs_sum
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)] at hrt
    exact hrt
  calc |∑ i : Fin n, ∑ j : Fin n, E i j * W j i|
      ≤ C * ∑ i : Fin n, ∑ j : Fin n, |W j i| := h1
    _ ≤ C * ((n : ℝ) * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le hC
    _ = (n : ℝ) * C * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, W i j ^ 2) := by ring

lemma h_adjugate_sub_one_abs_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {h δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : |h - 1| ≤ δ)
    (hM : ∀ i j, |M i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ) (i j : Fin n) :
    |(1 - h • M.adjugate) i j| ≤ 2 * ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n + 1) * δ := by
  let K_mat : ℝ := (Nat.factorial n : ℝ) * (2 : ℝ) ^ n
  have h1 := adjugate_sub_one_abs_le hδ0 hδ1 hM i j
  have hh_le : |h| ≤ 2 := by
    have := abs_le.mp hh; rw [abs_le]; constructor <;> linarith
  have h1_le : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
    by_cases hij : i = j
    · rcases hij with rfl; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  have hsplit : h * M.adjugate i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j =
      h * (M.adjugate i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
        (h - 1) * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by ring
  rw [Matrix.sub_apply, abs_sub_comm]
  change |h * M.adjugate i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 2 * (K_mat + 1) * δ
  rw [hsplit]
  calc |h * (M.adjugate i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
          (h - 1) * (1 : Matrix (Fin n) (Fin n) ℝ) i j|
      ≤ |h * (M.adjugate i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)| +
          |(h - 1) * (1 : Matrix (Fin n) (Fin n) ℝ) i j| := abs_add_le _ _
    _ = |h| * |M.adjugate i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| +
          |h - 1| * |(1 : Matrix (Fin n) (Fin n) ℝ) i j| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * (K_mat * δ) + δ * 1 :=
        add_le_add (mul_le_mul hh_le h1 (abs_nonneg _) (by norm_num))
          (mul_le_mul hh h1_le (abs_nonneg _) hδ0)
    _ ≤ 2 * (K_mat + 1) * δ := by linarith

end MatrixPerturbation

/-! ### Linearization under $C^2(\mathbb{S}^n)$ closeness -/

section LocalUniqueness

variable {n : ℕ}

lemma entry_sub_one_le_of_op_bound {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b' : OrthonormalBasis (Fin n) ℝ V) {T : V →ₗ[ℝ] V} {δ : ℝ}
    (hT : ∀ v : V, ‖T v - v‖ ≤ δ * ‖v‖) (i j : Fin n) :
    |⟪b' i, T (b' j)⟫_ℝ - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ := by
  have h1 : ⟪b' i, T (b' j)⟫_ℝ - (1 : Matrix (Fin n) (Fin n) ℝ) i j =
      ⟪b' i, T (b' j) - b' j⟫_ℝ := by
    rw [inner_sub_right, orthonormal_iff_ite.mp b'.orthonormal i j]
    by_cases hij : i = j
    · rcases hij with rfl; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij, hij]
  rw [h1]
  calc |⟪b' i, T (b' j) - b' j⟫_ℝ|
      ≤ ‖b' i‖ * ‖T (b' j) - b' j‖ := abs_real_inner_le_norm _ _
    _ = ‖T (b' j) - b' j‖ := by rw [b'.orthonormal.1 i, one_mul]
    _ ≤ δ * ‖b' j‖ := hT (b' j)
    _ = δ := by rw [b'.orthonormal.1 j, mul_one]

lemma convex_comb_abs_le {a b t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) : |(1 - t) * a + t * b| ≤ δ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc |(1 - t) * a + t * b| ≤ |(1 - t) * a| + |t * b| := abs_add_le _ _
    _ = (1 - t) * |a| + t * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
    _ ≤ (1 - t) * δ + t * δ :=
        add_le_add (mul_le_mul_of_nonneg_left ha h1t) (mul_le_mul_of_nonneg_left hb ht0)
    _ = δ := by ring

lemma frobenius_sq_W_le_hessianSqNorm {n : ℕ} {w : Sph n → ℝ} {x : Sph n}
    (hdim_T : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n)
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hW_entry : ∀ i j : Fin n,
      let b0 := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
      let b := b0.reindex (finCongr hdim_T)
      W i j = hessian (𝓡 n) w x (b i) (b j) + w x * (if i = j then 1 else 0)) :
    ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2 ≤
      2 * hessianSqNorm (𝓡 n) w x + 2 * (n : ℝ) * w x ^ 2 := by
  let b0 := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  let e := finCongr hdim_T
  let b := b0.reindex e
  have hhess_b : ∑ i : Fin n, ∑ j : Fin n, hessian (𝓡 n) w x (b i) (b j) ^ 2 =
      hessianSqNorm (𝓡 n) w x := by
    rw [hessianSqNorm_def]
    have hre : ∑ i : Fin n, ∑ j : Fin n,
          hessian (𝓡 n) w x (b0 (e.symm i)) (b0 (e.symm j)) ^ 2 =
        ∑ i, ∑ j, hessian (𝓡 n) w x (b0 i) (b0 j) ^ 2 := by
      rw [Equiv.sum_comp e.symm (fun i ↦
        ∑ j : Fin n, hessian (𝓡 n) w x (b0 i) (b0 (e.symm j)) ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Equiv.sum_comp e.symm (fun j ↦ hessian (𝓡 n) w x (b0 i) (b0 j) ^ 2)
    simpa only [b, OrthonormalBasis.coe_reindex, Function.comp_apply, b0] using hre
  have hpt (i j : Fin n) : W i j ^ 2 ≤
      2 * hessian (𝓡 n) w x (b i) (b j) ^ 2 + 2 * (w x * (if i = j then 1 else 0)) ^ 2 := by
    rw [hW_entry i j]
    nlinarith [sq_nonneg (hessian (𝓡 n) w x (b i) (b j) - w x * (if i = j then 1 else 0))]
  have hdiag_sum : ∑ i : Fin n, ∑ j : Fin n, (w x * (if i = j then 1 else 0)) ^ 2 =
      (n : ℝ) * w x ^ 2 := by
    have hinner (i : Fin n) : ∑ j : Fin n, (w x * (if i = j then 1 else 0)) ^ 2 = w x ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∑ i : Fin n, ∑ j : Fin n, W i j ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          (2 * hessian (𝓡 n) w x (b i) (b j) ^ 2 +
            2 * (w x * (if i = j then 1 else 0)) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    _ = 2 * (∑ i : Fin n, ∑ j : Fin n, hessian (𝓡 n) w x (b i) (b j) ^ 2) +
          2 * (∑ i : Fin n, ∑ j : Fin n, (w x * (if i = j then 1 else 0)) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * hessianSqNorm (𝓡 n) w x + 2 * (n : ℝ) * w x ^ 2 := by
        rw [hhess_b, hdiag_sum]; ring


end LocalUniqueness

end LpStability.Linearization
