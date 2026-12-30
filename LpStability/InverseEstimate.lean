import LpStability.Linearization

noncomputable section

open CurvatureImageIterations MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal symmDiff

namespace LpStability

variable {n : ℕ} {K L : ConvexBody (E n)} {p q : ℝ} {e : E n}


open Bundle Manifold Module TauCeti TauCeti.Manifold
open scoped ContDiff Manifold
open Linearization

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

theorem Near.origin {δ : ℝ} (h : Near K δ) (hd : δ ≤ 1/2) : HasOriginInInterior K := by
  apply K.zero_mem_interior_iff_forall_sphere_pos.mpr
  intro u
  linarith [(abs_le.mp (h u).1).1]

theorem Near.bounds {δ : ℝ} (h : Near K δ) (hd : δ ≤ 1/2) (u : Sphere n) :
    1/2 ≤ supportOnSphere K u ∧ supportOnSphere K u ≤ 2 := by
  change 1/2 ≤ K.innerSupportFun u.val ∧ K.innerSupportFun u.val ≤ 2
  obtain ⟨hl,hu⟩ := abs_le.mp (h u).1
  constructor <;> linarith

def aligned (p : ℝ) (K L : ConvexBody (E n)) :=
  Spectral.ModeFree p (fun u ↦ (supportOnSphere K u ^ 2 - supportOnSphere L u ^ 2) / 2)

private lemma align_error {a b : ℝ} (ha : |a-1| ≤ 1/2) (hb : |b-1| ≤ 1/2) :
    ((a-b) - (a^2-b^2)/2)^2 ≤ (1/2:ℝ)*(a-b)^2 := by
  have hn : |1 - (a+b)/2| ≤ 1/2 := by
    obtain ⟨_,_⟩ := abs_le.mp ha
    obtain ⟨_,_⟩ := abs_le.mp hb
    rw [abs_le]; constructor <;> linarith
  have hh : (1 - (a+b)/2)^2 ≤ 1/2 := by nlinarith [sq_abs (1-(a+b)/2),abs_nonneg (1-(a+b)/2)]
  rw [show (a-b) - (a^2-b^2)/2 = (1-(a+b)/2)*(a-b) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem smooth_support {K : ConvexBody (E (n+1))} (hK : K.IsSmoothStrictlyConvex) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (supportOnSphere K) := by
  intro u
  have hu : u.val ∈ ({0}ᶜ : Set (E (n+1))) := by
    exact (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; norm_num))
  exact (hK.1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).contMDiffAt.comp u
    (contMDiff_coe_sphere u)

private theorem small_factor (n : ℕ) (p : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      2 * Spectral.constant (n+1) p * factor n p * δ^2 ≤ 1/2 := by
  let c := Spectral.constant (n+1) p
  let f := factor n p
  have hc : 0 < c := Spectral.constant_pos _
  have hf : 0 < f := factor_pos _ _
  let δ := min (1/2:ℝ) (Real.sqrt (1/(4*c*f)))
  refine ⟨δ,by unfold δ; positivity,min_le_left _ _,?_⟩
  have h := pow_le_pow_left₀ (by unfold δ; positivity : 0 ≤ δ) (min_le_right _ _) 2
  rw [Real.sq_sqrt (by positivity)] at h
  change 2*c*f*δ^2 ≤ 1/2
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*c*f by positivity)).trans
  exact le_of_eq (by field_simp; ring)

private theorem absorption {e c f δ r g : ℝ}
    (hc : 0 < c) (he : 0 ≤ e)
    (h1 : e ≤ c * r) (h2 : r ≤ 2 * (f * δ^2 * e) + 2 * g)
    (hs : 2*c*f*δ^2 ≤ 1/2) : e ≤ 4*c*g := by
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_right hs he]

set_option maxHeartbeats 2400000 in
/-- Local L² inverse estimate, with the scale and the infinitesimal ellipsoids
removed. Here b is arbitrary, in particular it can be n V(K)/∫h^p. -/
theorem inverse_estimate (hn : 2 ≤ n) (hp : -(n:ℝ) ≤ p) (hp' : p < 0) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ {K L : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → L.IsSmoothStrictlyConvex →
      Near K ρ → Near L ρ → aligned p K L → ∀ {c : ℝ}, (∀ u, density p L u = c) →
      ∀ b : ℝ, avg (fun u ↦ (supportOnSphere K u-supportOnSphere L u)^2) ≤
        C * avg (fun u ↦ (density p K u-b)^2) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨δ,hδ,hδ',hs⟩ := small_factor n p
    obtain ⟨ρ,hρ,hle,hsmall⟩ := radius hδ p
    have hc : 0 < Spectral.constant (n+1) p := Spectral.constant_pos _
    have hr := hle.trans hδ'
    refine ⟨4*Spectral.constant (n+1) p,ρ,by positivity,hρ,hr,?_⟩
    intro K L hK hL hk hl ha c hconst b
    let w := fun u ↦ supportOnSphere K u - supportOnSphere L u
    let z := fun u ↦ (supportOnSphere K u ^2 - supportOnSphere L u ^2) / 2
    let H := fun u ↦ w u ^ 2 + hessianSqNorm (𝓡 n) w u
    let G := fun u ↦ (density p K u - b)^2
    let R := fun u ↦ (Spectral.residual p (b-c) w u)^2
    have hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w := (smooth_support hK).sub (smooth_support hL)
    have hz : Continuous z := (((continuous_supportOnSphere K).pow 2).sub
      ((continuous_supportOnSphere L).pow 2)).div_const _
    have hess := RiemannianGeometry.continuous_hessianSqNorm (𝓡 n) (hw.of_le (by simp))
    have hH : Continuous H := (hw.continuous.pow 2).add hess
    have hG : Continuous G := ((density_cont hn hK.isC2Plus (hk.origin hr) p).sub
      continuous_const).pow 2
    have hR : Continuous R := (Spectral.residual_cont hw _ _).pow 2
    have hnn (u : Sphere (n+1)) : 0 ≤ hessianSqNorm (𝓡 n) w u := by
      rw [hessianSqNorm_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hh : avg (fun u ↦ w u ^ 2) ≤ avg H :=
      avg_mono (hw.continuous.pow 2) hH fun u ↦ le_add_of_nonneg_right (hnn u)
    have he (u) : (w u-z u)^2 ≤ (1/2:ℝ)*w u^2 :=
      align_error ((hk u).1.trans hr) ((hl u).1.trans hr)
    have h1 : avg H ≤ Spectral.constant (n+1) p * avg R :=
      Spectral.coercivity (by omega) hp hp' hw hz ha he (b-c)
    refine hh.trans (absorption hc ((avg_nn (fun _ ↦ sq_nonneg _)).trans hh) h1 ?_ hs)
    have hpt (u) : R u ≤ 2 * (factor n p * δ^2 * H u) + 2 * G u := by
      have h := pointwise hK.isC2Plus hL.isC2Plus hδ.le hδ' u hle hsmall (hk u).1
        ((hk.mono hle) u).2 (hl u).1 ((hl.mono hle) u).2
      rw [hconst u] at h
      change (Spectral.residual p (density p K u - c) w u)^2 ≤ factor n p * δ^2 * H u at h
      have hid : Spectral.residual p (b-c) w u =
          Spectral.residual p (density p K u-c) w u + (density p K u-b) := by
        unfold Spectral.residual; ring
      unfold R G
      rw [hid]
      nlinarith only [h, sq_nonneg (Spectral.residual p (density p K u - c) w u - (density p K u-b))]
    have hsum : avg R ≤ avg (fun u ↦ 2*(factor n p * δ^2 * H u) + 2*G u) :=
      avg_mono hR ((continuous_const.mul (continuous_const.mul hH)).add (continuous_const.mul hG)) hpt
    rw [avg_add (f := fun u ↦ 2*(factor n p * δ^2 * H u)) (g := fun u ↦ 2*G u)
      (continuous_const.mul (continuous_const.mul hH)) (continuous_const.mul hG),
      avg_mul,avg_mul,avg_mul] at hsum
    exact hsum

end LpStability

