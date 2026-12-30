import LpStability.MixedComparison
import LpStability.PolarTaylor
import LpStability.Rolling
import LpStability.Telescope
import LpStability.Endpoint
noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


namespace Product

open ConvexBody

private lemma product_difference {x y a b c r : ℝ} (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc' : c ≤ 1.1) (hr : 0 ≤ r)
    (hy : y = c*b) (hu : y*b = 1) (h : x + c*a + 0.54*r ≤ 2*y) :
    r ≤ 10*(1-x*a) := by
  have hb' : 1/2 ≤ b := by
    by_contra! hsmall
    rw [hy] at hu
    nlinarith only [hu,mul_le_mul_of_nonneg_right hc' (sq_nonneg b), hb, hsmall,
      mul_lt_mul_of_pos_left hsmall hb]
  have hpos : 0 ≤ x + c*a := by positivity
  have hpos' : 0 ≤ y := by rw [hy]; positivity
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*y + (x+c*a) by positivity)
  have h2 := mul_nonneg hr hpos
  have h3 : y^2 = c := by rw [sq,hy]; rw [hy] at hu; linear_combination c * hu
  have h4 : 1/2 * c ≤ y := by rw [hy,mul_comm]; exact mul_le_mul_of_nonneg_left hb' hc.le
  apply le_of_mul_le_mul_left _ hc
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right h4 hr, sq_nonneg (x-c*a),mul_nonneg hc.le hr]

private lemma combine {v u B V a b c N r : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hc' : c ≤ 1.1) (hN : 2 ≤ N) (hr : 0 ≤ r) (hu : u / B = c * b)
    (hv : v - u - N * (V-u) ≤ -(3/4) * N*(N+1)*B*r)
    (ha : a - b + N * (V-u)/(c*B) ≤ 0.6*N*(N+1)*r) :
    v / B + c*a + 0.54*r ≤ 2*(u/B) := by
  have h0 := (div_eq_iff hB.ne').mp hu
  have h1 := mul_le_mul_of_nonneg_right ha (mul_pos hc hB).le
  rw [add_mul,div_mul_cancel₀ _ (mul_pos hc hB).ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ N*(N+1)*B*r)
  have h3 := mul_le_mul_of_nonneg_right (show 6 ≤ N*(N+1) by nlinarith) (mul_pos hB one_pos).le
  have h4 := mul_le_mul_of_nonneg_right h3 hr
  field_simp
  linarith only [hv,h0,h1,h2,h4]

variable {d : ℕ} {K L : Body d}

private theorem volume_concavity (h : ∀ X : Fin d → Body d, (∀ i, X i = K ∨ X i = L) →
    ((d:ℝ)+1) * pair K L X ≤ -(3/2)*((d:ℝ)+3)*ms K L) :
    let N := ((d+2:ℕ):ℝ)
    vol K - vol L - N * (mixedVolume (Fin.cons K (fun _ : Fin (d+1) ↦ L)) - vol L) ≤
      -(3/4) * N*(N+1)*vol (unitBall (d+2))*ms K L := by
  intro N
  have hd : 0 < (d:ℝ)+1 := by positivity
  have hh := telescope (K := K) (L := L) (b := -(3/2)*((d:ℝ)+3)*ms K L/((d:ℝ)+1))
    (fun X hX ↦ by rw [le_div_iff₀ hd,mul_comm]; exact h X hX)
  refine hh.trans (le_of_eq ?_)
  dsimp only [N]
  push_cast
  field_simp
  ring

theorem volume_second (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ {K L : Body d}, K.IsC2Plus → L.IsC2Plus → Near K δ → Near L δ →
    ((d:ℝ)+1) * pair K L (fun _ ↦ unitBall (d+2)) ≤ -(7/4)*((d:ℝ)+3)*ms K L →
    let N := ((d+2:ℕ):ℝ)
    vol K - vol L - N * (mixedVolume (Fin.cons K (fun _ : Fin (d+1) ↦ L)) - vol L) ≤
      -(3/4)*N*(N+1)*vol (unitBall (d+2))*ms K L := by
  obtain ⟨r,hr,hr',hh⟩ := Mixed.compare_all d
  have hd : r/2 ≤ 1/2 := by linarith
  refine ⟨r/2,by positivity,hd,?_⟩
  intro K L hK hL hk hl hs
  obtain ⟨A,B,hA,hB⟩ := rolling (by omega) hK hk hr hr'
  obtain ⟨C,D,hC,hD⟩ := rolling (by omega) hL hl hr hr'
  apply volume_concavity
  intro X hx
  refine hh hK hL (hk.mono hd) (hl.mono hd) hs X ?_ ?_
  · intro i
    rcases hx i with he|he
    · exact ⟨A,he.trans hA⟩
    · exact ⟨C,he.trans hC⟩
  · intro i
    rcases hx i with he|he
    · rw [he]; exact ⟨B,hB⟩
    · rw [he]; exact ⟨D,hD⟩

theorem combined (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ {K L : Body d}, K.IsC2Plus → L.IsC2Plus → Near K δ → Near L δ →
    ((d:ℝ)+1) * pair K L (fun _ ↦ unitBall (d+2)) ≤ -(7/4)*((d:ℝ)+3)*ms K L →
    ∀ {c : ℝ}, (∀ u, density (-((d+2:ℕ):ℝ)) L u = c) →
    powerMean (-((d+2:ℕ):ℝ)) (normalized L) = 1 →
    ms K L ≤ 10*(1-powerMean (-((d+2:ℕ):ℝ)) (normalized K)) := by
  obtain ⟨ε,hε,hε',ht⟩ := PolarTaylor.estimate d
  obtain ⟨ρ,hρ,hρ',hv⟩ := volume_second d
  have hd := (min_le_left ε ρ).trans hε'
  refine ⟨min ε ρ,lt_min hε hρ,hd,?_⟩
  intro K L hK hL hk hl hs c he hu
  have hn : 2 ≤ d+2 := by omega
  have hk0 := hk.origin hd
  have hl0 := hl.origin hd
  obtain ⟨hc,hc',hL',ha⟩ := ht hL (hk.mono (min_le_left _ _)) (hl.mono (min_le_left _ _)) he
  have h := hv hK hL (hk.mono (min_le_right _ _)) (hl.mono (min_le_right _ _)) hs
  rw [normalized_mean hn hl0] at hu
  rw [normalized_mean hn hk0]
  have hb := vol_unitBall_pos (d+2)
  exact product_difference (div_pos (vol_pos_of_hasOriginInInterior hk0) hb)
    (Negative.pos (by omega) _ hk0) (Negative.pos (by omega) _ hl0) hc hc' (ms_nonneg K L) hL' hu
    (combine hb hc hc' (by exact_mod_cast hn) (ms_nonneg K L) hL' h ha)

end Product
end LpStability

