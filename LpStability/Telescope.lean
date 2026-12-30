import LpStability.Pair

/-!
# Discrete second differences of the mixed volumes

Let F(k) be the mixed volume of k copies of K and n−k copies of L.
The second difference of F is the mixed-volume pairing of K−L with
itself. Summing twice gives the coefficient n(n−1)/2.
-/

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise Gradient

namespace LpStability

variable {d : ℕ} {K L : Body d} {b : ℝ}

namespace Telescope

def pieces (K L : Body d) (k : ℕ) {m : ℕ} (i : Fin m) : Body d :=
  if i.val < k then K else L

def F (K L : Body d) (k : ℕ) : ℝ :=
  mixedVolume (pieces K L k)

private theorem next (K L : Body d) (k m : ℕ) :
    (pieces K L (k+1) : Fin (m+1) → Body d) = Fin.cons K (pieces K L k) := by
  ext1 i
  cases i using Fin.cases with
  | zero => simp [pieces]
  | succ i => simp [pieces]

private theorem move (K L : Body d) {m k : ℕ} (hk : k ≤ m) :
    ∃ σ : Equiv.Perm (Fin (m+1)), (pieces K L k) ∘ σ = Fin.cons L (pieces K L k) := by
  let j : Fin (m+1) := ⟨k,by omega⟩
  refine ⟨Equiv.swap 0 j,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => simp [pieces,j]
  | succ i =>
    rw [Function.comp_apply, Fin.cons_succ]
    by_cases h : i.succ = j
    · rw [h, Equiv.swap_apply_right]
      have h' : i.val + 1 = k := congrArg Fin.val h
      simp [pieces,← h']
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) h]
      have h' : i.val + 1 ≠ k := fun he ↦ h (Fin.ext he)
      simp only [pieces,Fin.val_succ]
      split_ifs <;> first | rfl | omega

private theorem tail_move (A K L : Body d) {k : ℕ} (hk : k ≤ d) :
    mixedVolume (Fin.cons A (Fin.cons L (pieces K L k))) =
      mixedVolume (Fin.cons A (pieces K L k)) := by
  obtain ⟨σ,hσ⟩ := move K L hk
  let τ : Equiv.Perm (Fin (d+2)) := Equiv.Perm.decomposeFin.symm (0,σ)
  have he : Fin.cons A (Fin.cons L (pieces K L k)) =
      (Fin.cons A (pieces K L k) : Fin (d+2) → Body d) ∘ τ := by
    funext i
    cases i using Fin.cases with
    | zero => simp [τ]
    | succ i =>
      rw [← hσ]
      simp [τ,Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [he,mixedVolume_comp_perm]

theorem second (K L : Body d) {k : ℕ} (hk : k ≤ d) :
    F K L (k+2) + F K L k - 2*F K L (k+1) =
      pair K L (pieces K L k) * vol (unitBall (d+2)) := by
  obtain ⟨σ,hσ⟩ := move K L (show k ≤ d+1 by omega)
  rw [pair,div_mul_cancel₀ _ (vol_unitBall_pos _).ne',tail_move L K L hk,
    tail_move K K L hk,← hσ,mixedVolume_comp_perm]
  unfold F
  rw [next K L (k+1) (d+1),next K L k d,next K L k (d+1)]

theorem ends (K L : Body d) :
    F K L 0 = vol L ∧
    F K L 1 = mixedVolume (Fin.cons K (fun _ ↦ L)) ∧
    F K L (d+2) = vol K := by
  have hz {m : ℕ} : (pieces K L 0 : Fin m → Body d) = fun _ ↦ L := by
    funext i; simp [pieces]
  have hi : (pieces K L (d+2) : Fin (d+2) → Body d) = fun _ ↦ K := by
    funext i; simp [pieces,i.isLt]
  unfold F
  have h1 : (pieces K L 1 : Fin (d+2) → Body d) = Fin.cons K (pieces K L 0) :=
    next K L 0 (d+1)
  rw [h1,hz,hz,hi,
    mixedVolume_const (by omega : 1 ≤ d+2),mixedVolume_const (by omega : 1 ≤ d+2)]
  exact ⟨rfl,rfl,rfl⟩


private theorem sum_twice {f : ℕ → ℝ} {a : ℝ} {d : ℕ}
    (h : ∀ k ≤ d, f (k+2)+f k-2*f (k+1) ≤ a) :
    f (d+2) - f 0 - ((d+2:ℕ):ℝ) * (f 1 - f 0) ≤
      ((d+2:ℕ):ℝ) * (((d+2:ℕ):ℝ)-1) / 2 * a := by
  have h1 (k : ℕ) (hk : k ≤ d+1) :
      f (k+1)-f k ≤ f 1-f 0 + (k:ℝ) * a := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hcur := h k (by omega)
      push_cast
      linarith
  have h2 (k : ℕ) (hk : k ≤ d+2) :
      f k - f 0 - (k:ℝ) * (f 1-f 0) ≤ (k:ℝ) * (k-1:ℝ) / 2 * a := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hcur := h1 k (by omega)
      push_cast
      linarith
  exact h2 _ le_rfl

end Telescope

theorem telescope (h : ∀ X : Fin d → Body d, (∀ i, X i = K ∨ X i = L) → pair K L X ≤ b) :
    vol K - vol L - ((d+2:ℕ):ℝ) * (mixedVolume (Fin.cons K (fun _ ↦ L)) - vol L) ≤
      ((d+2:ℕ):ℝ) * (((d+2:ℕ):ℝ)-1) / 2 * vol (unitBall (d+2)) * b := by
  obtain ⟨hl,hm,hk⟩ := Telescope.ends K L
  rw [← hk,← hl,← hm,mul_assoc _ (vol (unitBall (d+2))) b,mul_comm (vol (unitBall (d+2))) b]
  refine Telescope.sum_twice fun k hkd ↦ ?_
  rw [Telescope.second K L hkd]
  refine mul_le_mul_of_nonneg_right (h _ fun i ↦ ?_) (vol_unitBall_pos _).le
  unfold Telescope.pieces
  split <;> simp

end LpStability

