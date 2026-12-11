[English](README.md) | [中文](README_zh.md)

[![Lean 4 Pure-Kernel Build](https://github.com/Troto2/mds-conjecture-lean4-release/actions/workflows/lean_build.yml/badge.svg)](https://github.com/Troto2/mds-conjecture-lean4-release/actions/workflows/lean_build.yml)
![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)
![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green)

# FiniteFieldFermat: Lean 4 Formalization of the MDS Conjecture, Twisted Veronese Rigidity, and the Characteristic-3 Boundary

A pure-kernel **Lean 4** (`v4.36.0` + Mathlib) formalization of classical and modern MDS coding theory, $\sigma$-twisted Veronese geometry, and the exterior-lifting boundary for the MDS conjecture in odd characteristic.

- **80 Lean modules** | **77,751 lines of Lean 4** | **1,120 verified theorems/lemmas** | **313 definitions**
- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom `axiom`**, **zero `unsafe`**, **zero warnings**
- **Standard axioms only**: `[propext, Classical.choice, Quot.sound]`
- **Self-contained & parallel CI**: Bundles `PermSlices.WeightedFermatBounds` directly and builds across 4 parallel GitHub Actions runners via a 3-phase DAG pipeline.

---

## Highlights & Current Frontier

This repository contains two tightly integrated tracks:

### Track 1 — Original Research (Stages 3–59)

- **Frobenius–Schur Dimension Jump** (`MDSFrobeniusRigidity`, `FrobeniusSchurObstruction`): Unconditional bound $2d + 1 \le \dim(C \odot C^{(p^m)})$ for $d \ge 4$ and $p^m \ge 5$.
- **Low-Dimensional Elementary MDS Closures** (`Stage14OddQP3MDSClosure`, `Stage48Char3Dim5MDSClosure`): Standalone elementary proofs of the MDS bound in $\mathbb{P}^3(\mathbb{F}_q)$ for odd $q$ and in characteristic 3 at $k = 5$ and $q = 3^h \ge 27$ (note: $k = 5 \le B(3, 3^h)$ lies inside Fan's range; Stage 48 provides a self-contained elementary alternative proof).
- **Twisted Veronese, Hasse–Schmidt & Lucas Duality** (`Stage15`–`Stage47`): $\sigma$-twisted Veronese-2 rigidity, sharp $2r+2$ support bounds, Glynn–Frobenius families, all-order Lucas–Hasse duality tower, high-dimensional $(1,\sigma)$-hypersurface elimination, and mod-$p$ Ball-weight slice rigidity.
- **Characteristic-3 Fan Boundary — Link 2 (T₁) Closure** (`Stage49Char3T1Closure`, `Stage50Char3GeneralRT1Closure`, `Stage51GeneralRAbstractSKVanishing`):
  - Unconditional closure of Link 2 ($T_1$) at $r = 3$ and $r = 4$, plus general-$r$ reduction to star-form matching kernels.
  - Characteristic-free abstract $S_k$-vanishing in dimension 3 and all-$r$ abstract $T_2$-vanishing under $\binom{r+1}{2} \ne 0$, identifying the sharp obstruction $\binom{6}{2} = 15 \equiv 0 \pmod 3$ at $r = 5$ in characteristic 3.
- **Characteristic-3 Fan Boundary — Link 2 (T₂) Reduction through Stage 59** (`Stage52`–`Stage59`):
  - **9-Arc Veronese Dichotomy** (`Stage52`, `Stage56`): A 9-arc in $\mathbb{P}^3$ lies on a rational normal twisted cubic iff $\operatorname{rk}(\operatorname{Ver}_2) = 7$; otherwise $\operatorname{rk}(\operatorname{Ver}_2) \in \{8, 9\}$.
  - **8-Arc S₂ Rigidity** (`Stage55`, `Stage56`): Over any field of characteristic $\ne 2$, $S_2(A) \ne 0$ on an 8-arc $A \subset \mathbb{P}^3$ iff $\operatorname{Ver}_2(A)$ is linearly dependent.
  - **9-Arc Pair-Scalar Collapse & Small-Support Exclusion** (`Stage57`): Collapses all $36 \times 105 = 3,780$ matching-difference equations of the char-3 $D_3^{(2)}$ system to 36 pair-scalar equations and excludes all solutions of support $\le 8$ at $\operatorname{rk}(\operatorname{Ver}_2) = 8$.
  - **Route 2a Step 2 Closure** (`Stage58`): Quadric-pairing rigidity excludes all parallel-$S_2$ solutions at $\operatorname{rk}(\operatorname{Ver}_2) = 9$ and identifies them with the 1D Veronese-2 dependence at $\operatorname{rk}(\operatorname{Ver}_2) = 8$.
  - **Route 2b Exclusion (`supp = 9`)** (`Stage59`): Unconditionally excludes full-support ($\operatorname{supp} = 9$) non-parallel solutions at $\operatorname{rk}(\operatorname{Ver}_2) = 8$ via 5-point normalization (`Norm5`), parameter collapse (`AlgParams.t_eq_zero`), and three linearly independent quadrics (`qTriples_linearIndependent`).

> [!IMPORTANT]
> **Current Open Frontier**
> - **General Stage 4 Reduction**: `Stage4FanBoundary.mds_conjecture_char3_B_plus_one_from_43B` reduces the infinite characteristic-3 boundary $k = B(3, 3^h) + 1 = 3^{h-1} + 3$ ($h \ge 3$) to `Conjecture43B_BoundaryKerVanishing` at parameters $(r, e, |X_1|) = (3^{h-1}, 3^{h-1}-1, 3^h)$ ($r \ge 9$).
> - **$r = 3$ Link 2 ($T_2$) Reduction**: Independently, `Stage59Char3NineArcRoute2bExclusion.char3_dim3_T2_from_parallelS2` reduces characteristic-3 $r = 3$ ($\mathbb{P}^3$ 9-arc) Link 2 ($T_2$) strictly to `IsParallelS2` (Route 2a Step 1).
> - **Honest Scope**: The open MDS upper-bound record beyond Fan (2026) is **not yet surpassed** — two gates remain open: proving `IsParallelS2` at $r = 3$, and bridging from $r = 3$ to general $r = 3^{h-1} \ge 9$ (both general-$r$ `T₁` past the $r = 5$ obstruction and general-$r$ `T₂` / dimension descent).

### Track 2 — Formalized Literature Foundations

- **Segre (1955)**: Segre's lemma of tangents and the odd-$q$ conic theorem (`SegreTangents`, `SegreConicMDS`).
- **Ball (2012) & Ball–De Beule (2012)**: MDS duality, Ball's lemma, prime-field MDS conjecture, and non-prime-field bounds (`MDSDualAndBallLemma`, `BallMDSConjecture`, `BallDeBeuleMDS`).
- **Xiang Fan (2026)** ([arXiv:2610.03740](https://arxiv.org/abs/2610.03740)): Inclusion-ballot combinatorics, exterior matching descent, exterior lifting complex, local matching theorem, and the odd-characteristic linear-range MDS bound $2 \le k \le B(p,q)$ and its dual (`InclusionBallot`, `ExteriorMatchingDescent`, `ExteriorLiftingComplex`, `ExteriorLiftingTheorems`, `LocalMatchingTheorem`, `LinearRangeMDS`).
- **Schur-Product & Coding-Theoretic Rigidity**: GRS inverse theorem, Schur-product Singleton bounds, alternant Schur defects, Goppa isotropy, and Gabidulin rigidity (`GRSInverseTheorem`, `MDSProductSingleton`, `AlternantSchurDefect`, `GoppaIsotropy`, `GabidulinRigidity`). *(Note: even-characteristic MDS results such as Chen–Huang 2026 are cited only as literature context and are not formalized in this repository.)*

---

## Repository Structure

| Category | Modules | Lines | Public Theorems |
| --- | ---: | ---: | ---: |
| 1. Classic MDS Closures (Segre, Ball, Ball–De Beule, Fan) | 12 | 15,453 | 221 |
| 2. Twisted Veronese & $G_2$ Gluing | 10 | 5,770 | 110 |
| 3. Twisted Curves & Cubic Rigidity | 4 | 3,063 | 67 |
| 4. Segre–Hasse, Lucas Tower & $G_4$ | 8 | 5,690 | 99 |
| 5. Glynn & Twisted Families | 3 | 1,579 | 27 |
| 6. Fan Boundary, Star-Tensor, $T_1$ & $T_2$ (Stages 4, 49–59) | 16 | 19,570 | 226 |
| 7. Early Stages (Dim-3, Dim-4, Dim-5, Syzygy) | 6 | 5,950 | 100 |
| 8. Coding Theory & Algebraic Foundations | 21 | 20,676 | 270 |
| **Total** | **80** | **77,751** | **1,120** |

All 80 active Lean 4 modules are documented across our bilingual (English & Chinese) research papers and technical audit report (consolidating all earlier split manuscripts) in [`paper/`](paper/):

| Document | Scope (Lean 4 Modules) | English | Chinese |
| :--- | :--- | :--- | :--- |
| **Char-3 Fan Boundary Derivation** | All Stage 4, 48, 49–55, 57–59 (17 mods) | [`char3_mds_boundary_derivation.pdf`](paper/char3_mds_boundary_derivation.pdf) ([`.tex`](paper/char3_mds_boundary_derivation.tex)) | [`char3_mds_boundary_derivation_zh.pdf`](paper/char3_mds_boundary_derivation_zh.pdf) ([`.tex`](paper/char3_mds_boundary_derivation_zh.tex)) |
| **Twisted Veronese, Glynn & Lucas–Hasse Paper** | Coding Foundations + Stages 14–47 (44 mods) | [`twisted_veronese_lucas_hasse_mds.pdf`](paper/twisted_veronese_lucas_hasse_mds.pdf) ([`.tex`](paper/twisted_veronese_lucas_hasse_mds.tex)) | [`twisted_veronese_lucas_hasse_mds_zh.pdf`](paper/twisted_veronese_lucas_hasse_mds_zh.pdf) ([`.tex`](paper/twisted_veronese_lucas_hasse_mds_zh.tex)) |
| **Pure-Kernel Verification & Audit Report** | Track 2 Literature SOTA (10 mods) + Stages 5–7, 10–13, 56 + 80-module audit | [`lean4_verification_report.pdf`](paper/lean4_verification_report.pdf) ([`.tex`](paper/lean4_verification_report.tex)) | [`lean4_verification_report_zh.pdf`](paper/lean4_verification_report_zh.pdf) ([`.tex`](paper/lean4_verification_report_zh.tex)) |

---

## Building & Verifying

### Prerequisites

- [elan](https://github.com/leanprover/elan) (Lean version manager)
- Toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.36.0`

### Local Build

```bash
lake exe cache get   # fetch prebuilt Mathlib oleans (recommended)
lake build           # build PermSlices and all 80 modules in FiniteFieldFermat
```

> [!NOTE]
> Do **not** pass `-j` to `lake build` (`lake` does not accept a `-j` flag; parallelism is managed automatically by Lake).

### GitHub Actions Multi-Runner Parallel CI

`.github/workflows/lean_build.yml` runs a 3-phase DAG build automatically on push/PR:

1. **Phase 1 (`build_base`)**: Builds `PermSlices.WeightedFermatBounds`, `LiteratureFormalizations`, and `OriginalResearch` once and uploads `.lake/build`.
2. **Phase 2 (`build_branches`, 4 parallel runners)**: Concurrently builds `twisted-lifts`, `lucas-hasse-tower`, `char3-dim5-and-t1`, and `char3-fan-boundary-t2`.
3. **Phase 3 (`verify_all`)**: Merges all `.lake/build` artifacts, verifies `lake build FiniteFieldFermat`, prints axiom footprints, and audits all Lean source files for zero forbidden tokens.

### Verify a Specific Milestone (e.g. Stage 59)

```bash
lake build FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion
```

To audit the exact axiom footprint of the master reduction theorem:

```bash
lake env lean --stdin << 'EOF'
import FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion
#print axioms FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion.char3_dim3_T2_from_parallelS2
EOF
```

which reports only `[propext, Classical.choice, Quot.sound]`.

---

## References

1. B. Segre, <em>Ovals in a finite projective plane</em>, Canad. J. Math. **7** (1955), 414–416.
2. S. Ball, <em>On sets of vectors of a finite vector space in which every subset of basis size is a basis</em>, J. Eur. Math. Soc. **14** (2012), 733–748.
3. S. Ball and J. De Beule, <em>On sets of vectors of a finite vector space in which every subset of basis size is a basis II</em>, Des. Codes Cryptogr. **65** (2012), no. 1–2, 5–14.
4. X. Fan, <em>A linear-in-$q$ range of dimensions for the MDS conjecture over $\mathbb{F}_q$ in odd characteristic</em>, [arXiv:2610.03740](https://arxiv.org/abs/2610.03740) (2026).
5. B. Chen and J. Huang, <em>On the MDS conjecture in even characteristic</em>, [arXiv:2610.28208](https://arxiv.org/abs/2610.28208) (2026) *(literature context only; not formalized here)*.
