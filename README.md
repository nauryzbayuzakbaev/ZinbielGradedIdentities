# ZinbielGradedIdentities

[![Build and audit](https://github.com/nauryzbayuzakbaev/ZinbielGradedIdentities/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/nauryzbayuzakbaev/ZinbielGradedIdentities/actions/workflows/lean_action_ci.yml)

A Lean 4 / Mathlib formalization of the graded identities of null-filiform Zinbiel algebras and superalgebras.

It accompanies the paper

> Lucio Centrone, Ivan Kaygorodov, Naurizbay Uzakbaev,
> *Graded identities of null-filiform Zinbiel algebras and superalgebras*.

## What is formalized

All 48 numbered statements of the paper: 47 of them are defined or proved, and Conjecture 18 is formalized as a
statement only. The unnumbered claims made between the statements and in the proofs, examples and remarks are covered
as well. [Audit.lean](Audit.lean) lists 822 declarations.

- The free `G`-graded Zinbiel superalgebra with its universal property and its basis of right-normed monomials, graded
  identities, `T_G`-ideals and the Specht property.
- The integral model `tℂ[t]`, `f·g = ∫₀ᵗ f′g`, of the infinite-dimensional null-filiform Zinbiel algebra; the integrals
  over simplices are taken with respect to the Lebesgue measure of Mathlib.
- Generators of the graded identities and bases of the relatively free algebras for the `ℤ`-gradings of `NF_n` and
  `NF^s_n`; the moment criterion for the cyclic gradings of `NF_n`; all gradings of `NF_∞` and `NF^s_∞`.
- The ordinary identities of `NF_n` and the `ℤ₂`-graded identities of `NF^s_n`, with minimal bases for small `n`.
- The images of multilinear, multihomogeneous and one-variable polynomials and superpolynomials.

The results are stated over `ℂ`; many of them are proved over more general fields.

The project contains no `sorry` and declares no axioms; the proofs use only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. No external result is assumed: the basis of the free Zinbiel algebra, the
multilinearization in characteristic zero and the classification of the gradings are proved here, and the
Stone–Weierstrass theorem is taken from Mathlib.

**Conjecture 18 is not proved.** `Codim.CodimensionConjecture` is a proposition; no theorem of this project uses it.
The cases listed in the table are proved.

The results of other authors that the paper mentions only as background are not formalized.

## Results

Labels such as `thm:NFZ` are the labels in the LaTeX source of the paper; they are also used in the docstrings. All
names are in the namespace `ZinbielGradedIdentities`. The table lists the main declarations of every statement.

### 1. Preliminaries

| Result | Label | Lean name | File |
|---|---|---|---|
| Zinbiel superalgebras: the form `(xy)z = x(y⋆z)`, right-normed products span | Section 1.1 | `isZinbielSuperalgebra_iff_star`, `product_mem_span_rnorm`, `leftPow_eq_span_rnorm`, `leftPow_mul_leftPow_le` | [Basic.lean](ZinbielGradedIdentities/Basic.lean) |
| Definition 1: `NF_n` and `NF^s_n`, `1 ≤ n ≤ ∞` | `def:nf` | `NF.e_mul_e`, `NF.isZinbiel`, `NFs.e_mul_e`, `NFs.isZinbielSuperalgebra` | [NullFiliform.lean](ZinbielGradedIdentities/NullFiliform.lean) |
| `NF_n` and `NF^s_n` are null-filiform and unique; quotients of `NF_∞`, `NF^s_∞` | Section 1.1 | `NF.isNullFiliform`, `NF.unique`, `NF.exists_quotient_iso`, `NFs.isNullFiliform`, `NFs.unique`, `NFs.exists_quotient_iso` | [NullFiliform.lean](ZinbielGradedIdentities/NullFiliform.lean), [Gradings.lean](ZinbielGradedIdentities/Gradings.lean) |
| Classification of the gradings of `NF_n` and `NF^s_n` by abelian groups, `1 ≤ n ≤ ∞` | Section 1.2 | `NF.gradings_classification_all`, `NFs.gradings_classification_all` | [GradingsInfinite.lean](ZinbielGradedIdentities/GradingsInfinite.lean) |
| It suffices to consider the gradings `Γ(d)` and `Γ^s(d)` | Introduction | `NF.reduction`, `NFs.reduction` | [Reduction.lean](ZinbielGradedIdentities/Reduction.lean) |
| The free `G`-graded Zinbiel superalgebra: universal property, basis of right-normed monomials, `dim P_m = m!` | Section 1.3 | `Labels.exists_unique_graded_hom`, `FreeZ.basis_eq_rnorm`, `FreeZ.finrank_multilin`, `FreeZ.exists_reducedTensor_equiv` | [FreeZinbiel.lean](ZinbielGradedIdentities/FreeZinbiel.lean) |
| Graded identities and `T_G`-ideals; multihomogeneous and multilinear identities | Section 1.3 | `Labels.mem_TG_iff_hom`, `Labels.isTIdeal_TG`, `Labels.IsTIdeal.eq_span_multihomogeneous`, `Labels.IsTIdeal.eq_tIdeal_multilinear` | [GradedIdentities.lean](ZinbielGradedIdentities/GradedIdentities.lean) |
| Lemma 2: nilpotent algebras | `lem:nilp` | `Labels.TG_eq_tIdeal_nilp`, `Labels.rnorm_mem_TG` | [Specht.lean](ZinbielGradedIdentities/Specht.lean) |
| Lemma 3: equivalent gradings | `lem:equiv` | `Labels.exists_supp_equiv`, `Labels.mem_TG_iff_rename`, `Labels.TG_eq_tIdeal_supp` | [Specht.lean](ZinbielGradedIdentities/Specht.lean) |
| Definition 4 and Proposition 5: the Specht property | `prop:specht` | `Labels.HasSpechtProperty`, `hasSpechtProperty_of_nilpotent`, `NF.hasSpechtProperty`, `NFs.hasSpechtProperty` | [Specht.lean](ZinbielGradedIdentities/Specht.lean) |
| Proposition 6: the integral model | `prop:model` | `IntegralModel.PModel.isZinbiel`, `IntegralModel.exists_iso_NF`, `IntegralModel.exists_quotient_iso_NF` | [IntegralModel.lean](ZinbielGradedIdentities/IntegralModel.lean) |
| Proposition 7: integrals over simplices | `prop:coef` | `IntegralModel.prop_coef_a`, `IntegralModel.prop_coef_b`, `IntegralModel.rnorm_e_eq`, `IntegralModel.cw_eq_cExplicit` | [Simplex.lean](ZinbielGradedIdentities/Simplex.lean), [IntegralModel.lean](ZinbielGradedIdentities/IntegralModel.lean) |

### 2. Graded identities of `NF_n` and `NF_∞`

| Result | Label | Lean name | File |
|---|---|---|---|
| Lemma 8 | `lem:prop` | `NFZ.lem_prop` | [NFZ.lean](ZinbielGradedIdentities/NFZ.lean) |
| **Theorem 9**: the `ℤ`-grading of `NF_n`; (A) generators, (B) minimality, (C) basis | `thm:NFZ` | `NFZ.thmA`, `NFZ.thmB`, `NFZ.thmC`, `NFZ.thmC_any` | [NFZ.lean](ZinbielGradedIdentities/NFZ.lean) |
| Theorem 9 over an infinite field of characteristic `p > n` | Introduction | `NFZ.thmA_charP`, `NFZ.thmB_charP`, `NFZ.thmC_charP` | [NFZ.lean](ZinbielGradedIdentities/NFZ.lean) |
| Corollary 10 | `cor:NFZcod` | `NFZ.cor_dim`, `NFZ.cor_ratio` | [NFZ.lean](ZinbielGradedIdentities/NFZ.lean) |
| Example 11: `n = 3` | Section 2.1 | `NFZ.example_n3`, `NFZ.example_n3_id` | [NFZ.lean](ZinbielGradedIdentities/NFZ.lean) |
| **Proposition 12**: the moment criterion | `prop:moment` | `Cyc.moment`, `Cyc.moment_orthogonal`, `Cyc.codim_eq_rank` | [Cyclic.lean](ZinbielGradedIdentities/Cyclic.lean) |
| Corollary 13: monomial identities | `cor:mono` | `Cyc.mono_mem_T_iff` | [Cyclic.lean](ZinbielGradedIdentities/Cyclic.lean) |
| Proposition 14: maximal weight | `prop:top` | `Cyc.top_codim`, `Cyc.top_equiv`, `Cyc.top_trivial` | [Cyclic.lean](ZinbielGradedIdentities/Cyclic.lean) |
| Proposition 15: identities of degree two | `prop:deg2` | `Cyc.deg2_A`, `Cyc.deg2_B`, `Cyc.deg2_C` | [Cyclic.lean](ZinbielGradedIdentities/Cyclic.lean) |
| Lemma 16: generalized Vandermonde determinants | `lem:vdm` | `Std.vdm_ne_zero`, `Std.vdm_sign` | [Standard.lean](ZinbielGradedIdentities/Standard.lean) |
| **Theorem 17**: standard polynomials | `thm:St` | `Std.thm_St`, `Std.thm_St_trivial` | [Standard.lean](ZinbielGradedIdentities/Standard.lean) |
| Conjecture 18: **stated only**, not proved; the special cases `m = n`, `m = n - 1`, `m ≤ 3` and `(m, n) = (4, 5), (4, 6)` | `conj:cod` | `Codim.CodimensionConjecture`, `Codim.conjecture_self`, `Codim.conjecture_le_three`, `Der.thmB_conjecture`, `Codim.conjecture_four_five`, `Codim.conjecture_four_six` | [Codimension.lean](ZinbielGradedIdentities/Codimension.lean), [Derivation.lean](ZinbielGradedIdentities/Derivation.lean) |
| **Theorem 19**: `NF_∞`; (A) cyclic gradings, (B) the `ℤ`-grading | `thm:NFinf` | `NFInf.thmA`, `NFInf.thmA_ordinary`, `NFInf.generates_variety`, `NFInf.thmB_gen`, `NFInf.thmB_minimal`, `NFInf.thmB_basis` | [NFInf.lean](ZinbielGradedIdentities/NFInf.lean) |

### 3. Graded identities of `NF^s_n` and `NF^s_∞`

| Result | Label | Lean name | File |
|---|---|---|---|
| Lemma 20: admissible monomials | `lem:adm` | `Sup.lem_adm_A_mem_TG`, `Sup.lem_adm_A_mem`, `Sup.lem_adm_B` | [SuperAdmissible.lean](ZinbielGradedIdentities/SuperAdmissible.lean) |
| Lemma 21: the identities (S1)–(S5) | `lem:S` | `Sup.lem_S` | [SuperAdmissible.lean](ZinbielGradedIdentities/SuperAdmissible.lean) |
| Lemma 22 | `lem:propS` | `Sup.lem_propS` | [NFsZ.lean](ZinbielGradedIdentities/NFsZ.lean) |
| **Theorem 23**: the `ℤ`-grading of `NF^s_n`; (A) generators, (B) basis, (C) degree three | `thm:NFsZ` | `Sup.thmA`, `Sup.thmB_basis`, `Sup.thmC`, `Sup.thmC_not_mem` | [NFsZ.lean](ZinbielGradedIdentities/NFsZ.lean) |
| Theorem 23 over an infinite field of characteristic `p > n` | Introduction | `Sup.thmA_charP`, `Sup.thmB_basis_charP` | [NFsZ.lean](ZinbielGradedIdentities/NFsZ.lean) |
| Example 24: `n = 3` | Section 3.1 | `Sup.example_supp`, `Sup.example_T3`, `Sup.example_products` | [NFsZ.lean](ZinbielGradedIdentities/NFsZ.lean) |
| Proposition 25: cyclic gradings | `prop:supercyc` | `SCyc.supercyc_A`, `SCyc.supercyc_B`, `SCyc.supercyc_C_subspaces`, `SCyc.supercyc_C_identities` | [SuperCyclic.lean](ZinbielGradedIdentities/SuperCyclic.lean) |
| Proposition 26: the model of `NF^s_∞` | `prop:supermodel` | `SMod.prop_supermodel` | [SuperModel.lean](ZinbielGradedIdentities/SuperModel.lean) |
| Lemma 27: blocks | `lem:blocks` | `SMod.lem_blocks`, `SMod.lem_blocks_lead`, `SMod.blocks_unique` | [SuperModel.lean](ZinbielGradedIdentities/SuperModel.lean) |
| Proposition 28: values of admissible monomials | `prop:blockvalue` | `SMod.prop_blockvalue` | [SuperModel.lean](ZinbielGradedIdentities/SuperModel.lean) |
| **Theorem 29**: `NF^s_∞`; (A) cyclic gradings, (B) block structures, (C) the `ℤ`-grading | `thm:NFsinf` | `SInf.thmA`, `SInf.thmB_iff`, `SInf.thmB_basis`, `SInf.thmC` | [NFsInf.lean](ZinbielGradedIdentities/NFsInf.lean) |
| Remark 30 | Section 3.3 | `SInf.remark_one`, `SInf.remark_degree_two`, `SInf.remark_contrast` | [NFsInf.lean](ZinbielGradedIdentities/NFsInf.lean) |

### 4. Identities and images of polynomials on `NF_n`

| Result | Label | Lean name | File |
|---|---|---|---|
| Lemma 31: a derivation of `NF_∞` | `lem:der` | `Der.D_e`, `Der.D_mul`, `Der.level_eq`, `Der.vanish_pred` | [Derivation.lean](ZinbielGradedIdentities/Derivation.lean) |
| **Theorem 32**: ordinary identities; (A), (B) criteria and codimensions, (C) `n ≤ 3` | `thm:ordinary` | `Der.thmA_iff`, `Der.thmA_rank`, `Der.thmB_iff`, `Der.thmB_codim`, `Small.T_one`, `Small.T_two`, `Small.T_three`, `Small.minimal_two`, `Small.minimal_three`, `Small.comm_nilp`, `Small.assoc_nilp` | [Derivation.lean](ZinbielGradedIdentities/Derivation.lean), [OrdinarySmall.lean](ZinbielGradedIdentities/OrdinarySmall.lean) |
| **Theorem 33**: (A), (B) generators of degree `≤ n`, (C) the identities of `NF_4` | `thm:basis` | `Small.thmA`, `Small.thmB_gen`, `Small.thmB_multilinear`, `Small.thmB_nilp`, `NF4.thmC_gen`, `NF4.thmC_minimal` | [OrdinarySmall.lean](ZinbielGradedIdentities/OrdinarySmall.lean), [NF4.lean](ZinbielGradedIdentities/NF4.lean) |
| Corollary 34: relatively free algebras | `cor:relfree` | `RF.corA_zero`, `RF.corA_one`, `RF.corA_two`, `RF.corB_dim`, `RF.corC_component`, `RF.corC_dim`, `RF.corD`, `RF.corE` | [RelFree.lean](ZinbielGradedIdentities/RelFree.lean), [RelFreeRankOne.lean](ZinbielGradedIdentities/RelFreeRankOne.lean) |
| Corollary 35: `NF_∞` | `cor:NFinfcod` | `RF.inf_no_identities`, `RF.inf_free`, `RF.inf_codim` | [RelFreeRankOne.lean](ZinbielGradedIdentities/RelFreeRankOne.lean) |
| Lemma 36: orbits of the automorphism group | `lem:orbits` | `Im.orbits`, `Im.orbits_partition` | [Orbits.lean](ZinbielGradedIdentities/Orbits.lean) |
| **Theorem 37**: images; (A) all, (B) multilinear, (C) one variable | `thm:images` | `Im.thmA`, `Im.thmA_space`, `Im.thmA_ideal`, `Im.thmB`, `Im.thmB_image`, `Im.thmB_space`, `Im.thmC`, `Im.thmC_space` | [Images.lean](ZinbielGradedIdentities/Images.lean) |
| The image of every multilinear polynomial is an ideal `NF_n^N` | Introduction | `Im.multilinear_ideal` | [Reduction.lean](ZinbielGradedIdentities/Reduction.lean) |
| Example 38 | Section 4.2 | `Im.ex_word`, `Im.ex_comm`, `Im.ex_St`, `Im.ex_square` | [Images.lean](ZinbielGradedIdentities/Images.lean) |
| **Theorem 39**: multihomogeneous polynomials | `thm:mhimages` | `Im.mhA`, `Im.mhB`, `Im.mhC`, `Im.mhD` | [MultihomImages.lean](ZinbielGradedIdentities/MultihomImages.lean) |
| Example 40 | `ex:mh` | `Im.ex1_S`, `Im.ex1_img`, `Im.ex2_value`, `Im.ex2_N`, `Im.linear_not_space` | [MultihomImages.lean](ZinbielGradedIdentities/MultihomImages.lean) |
| Proposition 41: `NF_∞` and its completion | `prop:imagesinf` | `Inf.orbits`, `Inf.thmA`, `Inf.thmB`, `Inf.thmC`, `Inf.mhA`, `Inf.mhB`, `Inf.mhC`, `Inf.mhD`, `Inf.B_span`, `Inf.B_dense`, `Inf.B_equal` | [ImagesInf.lean](ZinbielGradedIdentities/ImagesInf.lean) |

### 5. Identities and images of superpolynomials on `NF^s_n`

| Result | Label | Lean name | File |
|---|---|---|---|
| Lemma 42: an even derivation of `NF^s_∞` | `lem:superder` | `SDer.D_basis`, `SDer.D_even`, `SDer.D_mul`, `SDer.level_eq`, `SDer.van_pred` | [SuperDerivation.lean](ZinbielGradedIdentities/SuperDerivation.lean) |
| **Theorem 43**: identities of the `ℤ₂`-graded `NF^s_n` | `thm:superord` | `SDer.thmA`, `SDer.thmA_rank`, `SDer.thmB`, `SDer.thmC`, `SDer.thmC_finite`, `SDer.thmD` | [SuperDerivation.lean](ZinbielGradedIdentities/SuperDerivation.lean) |
| **Theorem 44**: minimal bases for `n ≤ 3` | `thm:supersmall` | `SSm.thmA_gen`, `SSm.thmA_min`, `SSm.thmB_gen`, `SSm.thmB_min`, `SSm.thmC_gen`, `SSm.thmC_min` | [SuperSmall.lean](ZinbielGradedIdentities/SuperSmall.lean) |
| Lemma 45: orbits | `lem:superorbits` | `SIm.orbits`, `SIm.orbits_partition` | [SuperImages.lean](ZinbielGradedIdentities/SuperImages.lean) |
| **Theorem 46**: images; (A) all, (B) multilinear, (C) one even variable, (D) one odd variable | `thm:superimages` | `SIm.thmA`, `SIm.thmA_space`, `SIm.thmB`, `SIm.thmB_image`, `SIm.thmC`, `SIm.thmC_space`, `SIm.thmD`, `SIm.thmD_space` | [SuperImages.lean](ZinbielGradedIdentities/SuperImages.lean) |
| The image of every multilinear superpolynomial is `⟨e_N, e_{N+2}, …⟩` | Introduction | `SIm.multilinear_space` | [Reduction.lean](ZinbielGradedIdentities/Reduction.lean) |
| Example 47 | Section 5.2 | `SIm.ex_mult`, `SIm.ex_odd`, `SIm.ex_even` | [SuperImages.lean](ZinbielGradedIdentities/SuperImages.lean) |
| Proposition 48: `NF^s_∞` and its completion | `prop:superimagesinf` | `SHat.orbits`, `SHat.thmA`, `SHat.thmB_image`, `SHat.thmC`, `SHat.thmD`, `SHat.B_span`, `SHat.B_dense` | [SuperImagesInf.lean](ZinbielGradedIdentities/SuperImagesInf.lean) |

## Build

The project uses Lean `v4.37.0-rc2` and Mathlib `v4.37.0-rc2`. With [elan](https://github.com/leanprover/elan)
installed, run in the folder of the project:

```
lake exe cache get
lake build
```

If the memory is limited, set the environment variable `LEAN_NUM_THREADS=2` before `lake build`.

## Check it yourself

After the build,

```
lake env lean Audit.lean
```

prints the axioms used by each of the 822 declarations. The expected output is in
[axioms_audit.txt](axioms_audit.txt): 820 of them use `propext`, `Classical.choice`, `Quot.sound`, and two use only
`propext`. The same comparison, together with a search for `sorry`, `admit` and `axiom` in the sources, is made by the
[continuous integration](.github/workflows/lean_action_ci.yml).

To see the exact statement of a result, open the file given in the table, or run Lean on

```lean
import ZinbielGradedIdentities
#check @ZinbielGradedIdentities.NFZ.thmA
#print axioms ZinbielGradedIdentities.NFZ.thmA
```

## Check by sections

One module and everything it depends on can be built separately:

| Section | Command |
|---|---|
| 1.1–1.2 Algebras and gradings | `lake build ZinbielGradedIdentities.GradingsInfinite` |
| 1.3 Free superalgebra, identities, Specht property | `lake build ZinbielGradedIdentities.Specht` |
| 1.4 Integral model | `lake build ZinbielGradedIdentities.Simplex` |
| 2.1 The `ℤ`-grading of `NF_n` | `lake build ZinbielGradedIdentities.NFZ` |
| 2.2 Cyclic gradings, standard polynomials, codimensions | `lake build ZinbielGradedIdentities.Codimension` |
| 2.3 `NF_∞` | `lake build ZinbielGradedIdentities.NFInf` |
| 3.1 The `ℤ`-grading of `NF^s_n` | `lake build ZinbielGradedIdentities.NFsZ` |
| 3.2 Cyclic gradings of `NF^s_n` | `lake build ZinbielGradedIdentities.SuperCyclic` |
| 3.3 `NF^s_∞` | `lake build ZinbielGradedIdentities.NFsInf` |
| 4.1 Ordinary identities of `NF_n` | `lake build ZinbielGradedIdentities.NF4 ZinbielGradedIdentities.RelFreeRankOne` |
| 4.2 Images on `NF_n` | `lake build ZinbielGradedIdentities.MultihomImages` |
| 4.3 Images on `NF_∞` | `lake build ZinbielGradedIdentities.ImagesInf` |
| 5.1 Identities of `NF^s_n` | `lake build ZinbielGradedIdentities.SuperSmall` |
| 5.2 Images on `NF^s_n` | `lake build ZinbielGradedIdentities.SuperImages` |
| 5.3 Images on `NF^s_∞` | `lake build ZinbielGradedIdentities.SuperImagesInf` |
| Introduction: the reduction | `lake build ZinbielGradedIdentities.Reduction` |

## Sources

The files in [ZinbielGradedIdentities/Ukt](ZinbielGradedIdentities/Ukt) (null-filiform algebras and the classification
of their gradings for finite `n`) are taken from the project ZinbielGradings, the formalization of the paper

> Ivan Kaygorodov, Liming Tang, Naurizbay Uzakbaev,
> *Abelian group gradings of (null)-filiform Zinbiel algebras and superalgebras*.

Labels such as `g:thm:NF` in these files refer to that paper.

## License

Apache License 2.0, see [LICENSE](LICENSE). Copyright 2026 L. Centrone, I. Kaygorodov, N. Uzakbaev; for the files in
`ZinbielGradedIdentities/Ukt`: Copyright 2026 I. Kaygorodov, L. Tang, N. Uzakbaev.
