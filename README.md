# Formalization of `doi:10.1016/j.jfa.2022.109684`

> **Version formalized** · The [journal article](https://doi.org/10.1016/j.jfa.2022.109684) (2022), pp. 1–16. Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *On the stability of the L<sub>p</sub>-curvature* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *On the stability of the L<sub>p</sub>-curvature*
- **Author** · Mohammad N. Ivaki
- **Source** · *Journal of Functional Analysis* **283** (2022), 109684 · [DOI 10.1016/j.jfa.2022.109684](https://doi.org/10.1016/j.jfa.2022.109684)
- **Copyright** · © 2022 The Author(s).
- **Source paper license** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The formalization uses [cone-volume-stability](https://github.com/mohammadivaki/cone-volume-stability/tree/e7c36e7320b202a7af70021c4215a3cd4e34b837) and its dependencies.
- **Formalization license** · The code adapted from `SphereLinearized.lean` and PaperLib is covered by the [Apache License 2.0](LICENSE). The corresponding files carry the attribution notices. The project has no repository-wide license.

## Architecture

[Theorem 1.1](LpStability/Global.lean) and [Theorem 1.2](LpStability/GlobalTwo.lean) follow from stability estimates for the $L_p$-widths. [Theorem 1.3](LpStability/LocalTheorems.lean) combines the second Łojasiewicz–Simon gradient inequality with Theorem 3.2(2). [Theorem 1.5](LpStability/Planar.lean) and [Theorem 1.6](LpStability/LocalTheorems.lean) concern the Banach–Mazur distance to the ball in the plane and in a neighborhood of the ball, respectively.

## Source Correspondence

[LpStability.lean](LpStability.lean) imports the project. The declarations belong to the namespace `LpStability`. We write $n$ for the ambient dimension and use the spherical average in the squared $L^2$-norm. Questions 1–3 are not assertions of the paper.

<details>
<summary>Statements and proofs</summary>

- **§1** · We define the [curvature ratio and the volume normalization](LpStability/Basic.lean), prove the [rigidity theorem](LpStability/Rigidity.lean) and the [classification](LpStability/ConstantOne.lean) for $p=1$. We derive [(1.1)](LpStability/SantaloPoint.lean) from the [transformation law](LpStability/AffineCenter.lean). We prove [Pogorelov’s characterization of ellipsoids](LpStability/Pogorelov.lean). The [minimum](LpStability/BanachAttainment.lean) in the definition of the Banach–Mazur distance is attained.
- **§2** · We compute the [first variation under Firey addition](LpStability/LpMixedVariation.lean), identify the $L_p$-[surface area measure](LpStability/LpMixedMeasure.lean) and prove the $L_p$-[Minkowski inequality and its equality cases](LpStability/LpMixed.lean). The [centroid equation](LpStability/SantaloPoint.lean) for $p=-n$ characterizes the Santaló point. We also prove the [equality case of the Blaschke–Santaló inequality](LpStability/SantaloEquality.lean).
- **Definition 2.1** · We prove [(2.1)](LpStability/Global.lean) and [(2.2)–(2.4)](LpStability/Widths.lean). We prove uniqueness of the [maximizers](LpStability/WidthMax.lean) for $0\leq p\lt 1$, the [minimizers](LpStability/SantaloPoint.lean) for negative $p$, and the [minimizers](LpStability/PositiveCenter.lean) for $p\gt 1$. At $p=1$ the [mean support function](LpStability/PositiveCenter.lean) is independent of the translation.
- **Lemma 3.1** · We differentiate the [integral along the segment](LpStability/Center.lean) from $e_p(K)$ to $s(K)$ twice and apply the Blaschke–Santaló inequality.
- **Theorem 3.2** · For $p\geq 1$ we use the [quantitative Urysohn inequality](LpStability/Urysohn.lean). For $-n\lt p\lt 0$ we apply the [refinement of Hölder’s inequality](LpStability/Negative.lean) to the translate by the Santaló point. Lemma 3.1 estimates the error in replacing this point by $e_p(K)$.
- **Remark 3.3** · [Area-preserving ellipses and the disk with two opposite caps removed](LpStability/Sharp.lean) yield the obstructions to improving the exponents in the uniform estimates. We also prove the [Hausdorff estimate](LpStability/Centroid.lean) after translation by the centroid.
- **Theorem 3.4** · We use the [Cauchy–Schwarz inequality](LpStability/SymmetricDelta.lean) and estimate the [spherical measure of the slab](LpStability/SymmetricSlab.lean) to obtain the [diameter bound](LpStability/Symmetric.lean). The [normalized statements](LpStability/Normalized.lean) apply to bodies of arbitrary volume.
- **Theorems 1.1 and 1.2** · We apply the $L_p$-[Minkowski inequality with the ball](LpStability/Minkowski.lean) and Theorem 3.2(1). For $0\leq p\lt 1$ we take $q=p+1$ in the $L_q$-Minkowski inequality and use [(3.8) and (3.9)](LpStability/Bounds.lean) in Theorem 3.4.
- **Remarks 3.5 and 3.6** · The proofs of [Theorem 1.1](LpStability/Global.lean) and [Theorem 1.2](LpStability/GlobalTwo.lean) apply to a positive continuous curvature function. For an origin-symmetric body of unit ball volume, the $L_p$-curvature [assumes the value one](LpStability/Attainment.lean) for $p\geq 0$.
- **Theorem 1.3** · We compute the [first variation](LpStability/FirstVariation.lean) and prove the [gradient inequality](LpStability/PaperEnergy.lean) used on p. 13. The [two estimates for the width](LpStability/Local.lean) and [Theorem 3.2(2)](LpStability/Delta.lean) yield the conclusion.
- **Theorem 1.5** · We apply [Andrews’ lemma](LpStability/PlanarAttainment.lean) after normalizing the area to $\pi$ and obtain (3.10) by rescaling. We estimate the [volume product](LpStability/PlanarProduct.lean) by Hölder’s inequality and, in Santaló position, by polarity. We then apply the [theorem on p. 452](LpStability/PlanarStability.lean) of [Ivaki (2015)](https://doi.org/10.1007/s00605-014-0651-1) with $\varepsilon=R_{-2}(K)-1$ and $\varepsilon=\sqrt{R_{-2}(K)}-1$, respectively. For origin-symmetric bodies we apply [Corollary 4 of the same paper](LpStability/PlanarCorollary.lean).
- **Theorem 1.6** · After a [linear change of coordinates](LpStability/AffineCenter.lean), we use [(3.11)](LpStability/FirstVariation.lean), [(3.12)](LpStability/ProductGradient.lean) and [(3.13)–(3.14)](LpStability/ProductEstimates.lean). The [volume product estimate](LpStability/LocalTheorems.lean) and the [local case of Böröczky’s theorem](LpStability/Boroczky.lean) yield the result.

The Lean proof of the theorem in [15] uses [compactness](LpStability/PlanarCompact.lean) and [mixed areas](LpStability/PlanarLocal.lean). A separate [ellipse comparison](LpStability/PlanarLinear.lean) yields

<div align="center">

$\displaystyle d_{\mathrm{BM}}(K,B)\leq R_{-2}(K)$

</div>

for every $K\in\mathcal{F}_0^2$.

For the two local theorems we use the $C^3$ [norm of the homogeneous extension](LpStability/C3.lean) on the unit sphere. We prove the cases of the Łojasiewicz–Simon inequality used in the paper by [linearizing the curvature](LpStability/Linearization.lean) and estimating the [remainder](LpStability/Variation.lean). We remove the constant spherical harmonic by choosing a [reference ball](LpStability/ReferenceBall.lean). At $p=-n$ we also remove the harmonics of degree two by choosing a [reference ellipsoid](LpStability/Ellipsoid.lean).

</details>

## Formalization Notes

### 1. Uniqueness theorem, p. 2

For the uniqueness of smooth strictly convex solutions to $h_K^{1-p}/\mathcal{K}_K=1$, assume $p\neq 1,n$.

### 2. Lemma 3.1, p. 7

In the formula for $c_0$, take $v$ to be a unit vector, as in the proof. For arbitrary $v$ the [spherical average](LpStability/Center.lean) of $(u\cdot v)^2$ is $\lVert v\rVert^2/n$.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks that the project imports all its source modules, rejects incomplete proofs and project axioms, and permits only `propext`, `Classical.choice` and `Quot.sound`. It checks the five main statements and traces the intermediate results used in their proofs. In particular, it checks that Theorem 1.5 uses [15] and is independent of the separate linear estimate.

[Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import LpStability
open LpStability

#check theorem_1_1
#check theorem_1_2
#check theorem_1_3
#check theorem_1_5
#check theorem_1_6

#print axioms theorem_1_1
#print axioms theorem_1_2
#print axioms theorem_1_3
#print axioms theorem_1_5
#print axioms theorem_1_6
```

</details>
