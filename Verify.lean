import LpStability

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `LpStability`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "LpStability.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `LpStability
  for path in (← System.FilePath.walkDir "LpStability") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`LpStability).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def routes : List (Name × List Name) := [
  (`LpStability.theorem_1_1, [
    `LpStability.continuous_curvature_one,
    `LpStability.normalize_bounds,
    `LpStability.mean_le_of_bounds,
    `LpStability.lp_minkowski_ball,
    `LpStability.theorem_3_2_one,
    `LpStability.Urysohn.quantitative]),
  (`LpStability.theorem_1_2, [
    `LpStability.continuous_curvature_two,
    `LpStability.eq_3_8,
    `LpStability.eq_3_9,
    `LpStability.mean_product,
    `LpStability.theorem_3_4,
    `LpStability.Symmetric.radius,
    `LpStability.Symmetric.arccos_bound,
    `LpStability.Symmetric.cauchy_schwarz]),
  (`LpStability.theorem_1_3, [
    `LpStability.local_three,
    `LpStability.local_power_bound,
    `LpStability.exists_reference_ball,
    `LpStability.local_stability,
    `LpStability.delta_of_width,
    `LpStability.theorem_3_2_two_width,
    `LpStability.lemma_3_1,
    `LpStability.Negative.eq_3_5,
    `LpStability.Negative.eq_3_7,
    `LpStability.local_energy,
    `LpStability.Gradient.paper_inequality,
    `LpStability.Gradient.paper_grad,
    `LpStability.Gradient.inequality,
    `LpStability.Gradient.lower_bound]),
  (`LpStability.theorem_1_5, [
    `LpStability.Planar.stability_ratio,
    `LpStability.Planar.area_bounds,
    `LpStability.Planar.affine_holder,
    `LpStability.Planar.polar_identity,
    `LpStability.Planar.planar_stability,
    `LpStability.Planar.symmetric,
    `LpStability.Planar.andrews_lemma_10,
    `LpStability.Planar.scaled_attainment,
    `LpStability.Planar.eq_3_10,
    `LpStability.Planar.area_bounds_of_attainment,
    `LpStability.Planar.ratio_product,
    `LpStability.Planar.ratio_product_santalo,
    `LpStability.Planar.santalo_bound_iff,
    `LpStability.Planar.ivaki_2015,
    `LpStability.Planar.corollary_4]),
  (`LpStability.Planar.stability_ratio, [
    `LpStability.Planar.ivaki_2015,
    `LpStability.Planar.ratio_product,
    `LpStability.Planar.ratio_product_santalo]),
  (`LpStability.Planar.ivaki_2015, [
    `LpStability.Planar.near_of_product,
    `LpStability.Planar.exists_sandwich,
    `LpStability.Planar.product_limit,
    `LpStability.Planar.planar_stability,
    `LpStability.Planar.width_gap]),
  (`LpStability.Planar.corollary_4, [
    `LpStability.Planar.affine_support_eq,
    `LpStability.Planar.ellipse_factor]),
  (`LpStability.Planar.planar_linear, [
    `LpStability.Planar.ellipse_pair,
    `LpStability.Planar.ellipse_factor]),
  (`LpStability.theorem_1_6, [
    `LpStability.center_linearImage,
    `LpStability.ratio_linearImage,
    `LpStability.banachMazur_linearImage,
    `LpStability.local_product,
    `LpStability.exists_ellipsoid,
    `LpStability.local_stability,
    `LpStability.ProductGradient.eq_3_12,
    `LpStability.ProductGradient.squared,
    `LpStability.FirstVariation.PGradient_eq,
    `LpStability.Gradient.inequality,
    `LpStability.eq_3_14,
    `LpStability.eq_3_13,
    `LpStability.local_boroczky,
    `LpStability.product_stability,
    `LpStability.Product.combined,
    `LpStability.low_modes_ball,
    `LpStability.PolarTaylor.estimate]),
  (`LpStability.local_stability, [
    `LpStability.inverse_estimate,
    `LpStability.Spectral.coercivity,
    `LpStability.Linearization.pointwise,
    `LpStability.Variation.comparison]),
  (`LpStability.lemma_3_1, [
    `LpStability.Negative.segment,
    `LpStability.Negative.second_moment,
    `LpStability.Negative.santalo_power]),
  (`LpStability.theorem_3_2_two_symmetric, [
    `LpStability.Negative.eq_3_5,
    `LpStability.Negative.eq_3_7]),
  (`LpStability.remark_3_6, [
    `LpStability.eq_3_8,
    `LpStability.eq_3_9,
    `LpStability.eq_2_1]),
  (`LpStability.rigidity, [
    `LpStability.radius_of_constant,
    `LpStability.density_ball]),
  (`LpStability.FirstVariation.paper_deriv, [
    `LpStability.FirstVariation.V_deriv,
    `LpStability.FirstVariation.I_deriv]),
  (`LpStability.FirstVariation.P_deriv, [
    `LpStability.FirstVariation.V_deriv,
    `LpStability.FirstVariation.I_deriv]),
  (`LpStability.remark_3_3_one, [
    `LpStability.Sharp.ellipse_asymmetry,
    `LpStability.Sharp.width_bound]),
  (`LpStability.remark_3_3_two, [
    `LpStability.Sharp.cap_example]),
  (`LpStability.remark_3_3_normalized, [
    `LpStability.Hausdorff.schneider,
    `LpStability.Hausdorff.centroid,
    `LpStability.Urysohn.centered_support]),
  (`LpStability.theorem_3_4_normalized, [
    `LpStability.theorem_3_4,
    `LpStability.symmetric_center,
    `LpStability.width_neg_eq]),
  (`LpStability.banachMazur_isLeast, [
    `LpStability.banachMazur_attained]),
  (`LpStability.eq_1_1, [
    `LpStability.density_linearImage,
    `LpStability.Affine.direction_inverse]),
  (`LpStability.santalo_iff, [
    `LpStability.width_neg_iff,
    `LpStability.Negative.center_min,
    `LpStability.powerMean_polar]),
  (`LpStability.blaschke_santalo_equality, [
    `LpStability.santalo_iff,
    `LpStability.santalo_product_eq_iff,
    `LpStability.product_ellipsoid]),
  (`LpStability.pogorelov, [
    `LpStability.affine_image_of_constant]),
  (`LpStability.lpMixed_limit, [
    `LpStability.lpMixed_first_variation]),
  (`LpStability.lpSurface_unique, [
    `LpStability.lpMixed_eq_integral,
    `LpStability.Mixed.measure_ext]),
  (`LpStability.remark_3_6_bounds, [
    `LpStability.remark_3_6,
    `LpStability.scale_curvature])]

run_cmd do
  let env ← getEnv
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    if used.contains `LpStability.Planar.planar_linear && result != `LpStability.Planar.planar_linear then
      logError m!"{result} depends on the separate linear estimate"
    if result == `LpStability.Planar.stability_ratio || result == `LpStability.Planar.ivaki_2015 then
      for step in [`LpStability.Planar.ellipse_factor, `LpStability.Planar.ellipse_pair] do
        if used.contains step then logError m!"{result} depends on {step}"
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
      if used.contains step then logInfo m!"{result} uses {step}"


/- Statement checks using the width at e = 0 and the defining minimization
of the polar volume. These also check that the constants precede the
choice of body, and for Theorem 1.1 the choice of dimension and exponent. -/

open LpStability CurvatureImageIterations Metric
open scoped Pointwise

example : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 1 ≤ p →
    ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → HasOriginInInterior K →
    asymmetry (normalized K) ≤ C * (n:ℝ)^(5/2:ℝ) * Real.sqrt (ratio p K ^ (1/p) - 1) :=
  theorem_1_1

example {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    {K : ConvexBody (E n)} (hK : K.IsSmoothStrictlyConvex) (hs : IsOriginSymmetric K) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ ratio p K ∧
      delta (normalized K) r ≤ diam (normalized K : Set (E n)) * Real.sqrt (1 - (ratio p K)⁻¹) ∧
      diam (normalized K : Set (E n)) ≤
        2 * ((1 + Real.sqrt (4 * omegaArea (n-1) / omegaArea n)) * ratio p K)^3 :=
  theorem_1_2 hn hp hp' hK hs

example {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : -(n:ℝ) < p) (hp' : p < 0) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → HasOriginInInterior K →
      width p K = powerMean p K → (∃ t : ℝ, 0 < t ∧ C3Close (t • K) ρ) →
      delta (normalized K) 1 ≤ γ * (ratio p K - 1) := by
  obtain ⟨γ,ρ,hγ,hρ,h⟩ := theorem_1_3 hn hp hp'
  refine ⟨γ,ρ,hγ,hρ,?_⟩
  intro K hK h0 hw
  apply h hK
  rw [← width_neg_iff hn hp' h0,neg_zero,translate_zero]
  exact hw

/- Theorem of [15, p. 452] for general planar convex bodies. -/
example : ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
    ∀ {K : ConvexBody (E 2)} {s : E 2} {ε : ℝ} (hs : IsSantaloPoint K s),
      0 < ε → ε < δ →
      Real.pi^2 / (1+ε) ≤ vol K * vol (polarBody (translate K (-s))
        (hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1)) →
      BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/4 : ℝ) ∧
      (IsOriginSymmetric K → BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/2 : ℝ)) := by
  obtain ⟨γ,δ,hγ,hδ,h⟩ := Planar.ivaki_2015
  exact ⟨γ,δ,hγ,hδ,fun hs he he' ↦ h hs he.le he'.le⟩

example {K : ConvexBody (E 2)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) : BanachMazur K (unitBall 2) ≤ ratio (-2) K :=
  Planar.planar_linear hK h0

example : ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
    ∀ K : ConvexBody (E 2), K.IsSmoothStrictlyConvex → HasOriginInInterior K →
      (ratio (-2) K ≤ 1 + ρ →
        (BanachMazur K (unitBall 2) - 1)^4 ≤ γ * (ratio (-2) K - 1) ∧
        (IsSantaloPoint K 0 →
          (BanachMazur K (unitBall 2) - 1)^4 ≤ γ * (Real.sqrt (ratio (-2) K) - 1))) ∧
      (IsOriginSymmetric K → BanachMazur K (unitBall 2) ≤ Real.sqrt (ratio (-2) K)) := by
  simp only [santalo_iff (n := 2) le_rfl, Nat.cast_ofNat]
  exact theorem_1_5

example {n : ℕ} (hn : 2 ≤ n) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
      ∀ {K : ConvexBody (E n)}, K.IsSmoothStrictlyConvex → IsSantaloPoint K 0 →
      (∃ T : E n ≃ₗ[ℝ] E n, C3Close (linearImage T.toLinearMap K) ρ) →
      BanachMazur K (unitBall n) ≤ γ * (ratio (-(n:ℝ)) K - 1)^(1/(3*((n:ℝ)+1))) + 1 := by
  simp only [santalo_iff hn]
  exact theorem_1_6 hn
