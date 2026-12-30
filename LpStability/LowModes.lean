import LpStability.LowModesTrace
import LpStability.LowModesMoments

noncomputable section

open CurvatureImageIterations

namespace LpStability

/-- The second mixed volume controls the squared support difference once
the Santaló points coincide with the origin and the squared supports
have matching constant and quadratic terms. -/
theorem low_modes_ball (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {K L : Body d}, K.IsSmoothStrictlyConvex → L.IsSmoothStrictlyConvex →
      Near K δ → Near L δ → IsCenter (-((d+2:ℕ):ℝ)) K 0 → IsCenter (-((d+2:ℕ):ℝ)) L 0 →
      aligned (-((d+2:ℕ):ℝ)) K L →
      (((d+2:ℕ):ℝ)-1) * pair K L (fun _ ↦ unitBall (d+2)) ≤
        -(7/4:ℝ) * (((d+2:ℕ):ℝ)+1) * ms K L := by
  obtain ⟨δ,hδ,ha⟩ := LowModes.angular_gap (d+1)
  refine ⟨δ,hδ,?_⟩
  intro K L hK hL hk hl he hf hz
  have hh := ha hK hL hk hl he hf hz
  have hp := LowModes.pair_formula hK hL
  dsimp only at hh hp
  rw [show (((d+2:ℕ):ℝ)-1) = ((d+1:ℕ):ℝ) by push_cast; ring,
    show (((d+2:ℕ):ℝ)+1) = ((d+1:ℕ):ℝ)+2 by push_cast; ring,hp]
  linarith

end LpStability


