[English](README.md) | [中文](README_zh.md)

[![Lean 4 Pure-Kernel Build](https://github.com/Troto2/mds-conjecture-lean4-release/actions/workflows/lean_build.yml/badge.svg)](https://github.com/Troto2/mds-conjecture-lean4-release/actions/workflows/lean_build.yml)
![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)
![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green)

# FiniteFieldFermat：MDS 猜想、扭曲 Veronese 刚性与特征 3 边界的 Lean 4 形式化

本项目是一个纯内核验证的 **Lean 4**（`v4.36.0` + Mathlib）形式化数学库，聚焦有限域上的 MDS 编码理论、$\sigma$-扭曲 Veronese 几何，以及奇特征下基于外提升复形（exterior lifting complex）的 MDS 猜想边界推进。

- **80 个 Lean 模块** | **77,751 行 Lean 4 代码** | **1,120 个已验证定理/引理** | **313 个公开定义**
- **0 `sorry`**、**0 `admit`**、**0 `native_decide`**、**0 自定义 `axiom`**、**0 `unsafe`**、**0 编译警告**
- **严格仅依赖标准公理**：`[propext, Classical.choice, Quot.sound]`
- **完全自包含 & 多机并行 CI**：已内置唯一外部依赖 `PermSlices.WeightedFermatBounds`，并配置 GitHub Actions 三阶段 4 路多机并行构建流水线。

---

## 核心成果与当前前沿

本仓库包含两条紧密耦合的研究与形式化主线：

### 主线一：原创研究成果（Stages 3–59）

- **Frobenius–Schur 维数跳变**（`MDSFrobeniusRigidity`、`FrobeniusSchurObstruction`）：在 $d \ge 4$ 且 $p^m \ge 5$ 下无条件证明 $2d + 1 \le \dim(C \odot C^{(p^m)})$ 。
- **低维 MDS 猜想初等证明**（`Stage14OddQP3MDSClosure`、`Stage48Char3Dim5MDSClosure`）：给出奇 $q$ 下 $\mathbb{P}^3(\mathbb{F}_q)$ 以及特征 3 下 $k = 5,\; q = 3^h \ge 27$ 的独立初等证明（注： $k = 5 \le B(3, 3^h)$ 位于 Fan 界内部，Stage 48 为不依赖外提升复形的初等新证法）。
- **扭曲 Veronese、Hasse–Schmidt 与 Lucas 对偶体系**（`Stage15`–`Stage47`）：建立 $\sigma$-扭曲 Veronese-2 刚性、紧致 $2r+2$ 支撑界、Glynn–Frobenius 族、全阶 Lucas–Hasse 对偶塔、高维 $(1,\sigma)$-超曲面消去以及模 $p$ Ball 权切片刚性。
- **特征 3 Fan 边界 —— Link 2 (T₁) 闭合**（`Stage49Char3T1Closure`、`Stage50Char3GeneralRT1Closure`、`Stage51GeneralRAbstractSKVanishing`）：
  - 无条件闭合特征 3 下 $r = 3$ 与 $r = 4$ 的 Link 2 ( $T_1$ )，并建立一般 $r \ge 2$ 到星型张量匹配核的归约。
  - 证明维数 3 的全特征抽象 $S_k$ 消失，以及在 $\binom{r+1}{2} \ne 0$ 条件下的一般 $r$ 抽象 $T_2$ 消失，同时刻画了特征 3 下 $r = 5$ 的尖锐障碍 $\binom{6}{2} = 15 \equiv 0 \pmod 3$ 。
- **特征 3 Fan 边界 —— Link 2 (T₂) 归约至 Stage 59**（`Stage52`–`Stage59`）：
  - **9-Arc Veronese 二分定理**（`Stage52`、`Stage56`）： $\mathbb{P}^3$ 中的 9-arc 落在有理正规三次曲线（twisted cubic）上当且仅当 $\operatorname{rk}(\operatorname{Ver}_2) = 7$ ；否则必有 $\operatorname{rk}(\operatorname{Ver}_2) \in \{8, 9\}$ 。
  - **8-Arc S₂ 刚性**（`Stage55`、`Stage56`）：在任意 $\operatorname{char}(F) \ne 2$ 域上， $\mathbb{P}^3$ 中 8-arc 满足 $S_2(A) \ne 0$ 当且仅当其 Veronese-2 向量线性相关。
  - **9-Arc 对标量坍缩与小支撑排除**（`Stage57`）：将特征 3 下 $D_3^{(2)}$ 的全部 $36 \times 105 = 3,780$ 条匹配差分方程坍缩为 36 条对标量方程，并排除 $\operatorname{rk}(\operatorname{Ver}_2) = 8$ 处所有支撑大小 $\le 8$ 的解。
  - **Route 2a Step 2 闭合**（`Stage58`）：利用二次型配对刚性，排除 $\operatorname{rk}(\operatorname{Ver}_2) = 9$ 处所有平行 $S_2$ 解，并在 $\operatorname{rk}(\operatorname{Ver}_2) = 8$ 处将其精确刻画为一维 Veronese-2 线性相关空间。
  - **Route 2b (`supp = 9`) 无条件排除**（`Stage59`）：通过五点正规化（`Norm5`）、特征 3 参数坍缩（`AlgParams.t_eq_zero`）与三个线性无关二次型（`qTriples_linearIndependent`），无条件排除 $\operatorname{rk}(\operatorname{Ver}_2) = 8$ 处全支撑非平行解。

> [!IMPORTANT]
> **当前开放前沿**
> - **Stage 4 一般归约**：`Stage4FanBoundary.mds_conjecture_char3_B_plus_one_from_43B` 将 $k = B(3, 3^h) + 1 = 3^{h-1} + 3$ （ $h \ge 3$ ）归约为一般参数 $(r, e, |X_1|) = (3^{h-1}, 3^{h-1}-1, 3^h)$ （ $r \ge 9$ ）下的 `Conjecture43B_BoundaryKerVanishing`。
> - **$r = 3$ 情形 Link 2 ($T_2$) 完整归约**：独立地，`Stage59Char3NineArcRoute2bExclusion.char3_dim3_T2_from_parallelS2` 将特征 3 下 $r = 3$ （ $\mathbb{P}^3$ 9-arc）的 Link 2 ( $T_2$ ) 严格归约为 `IsParallelS2`（Route 2a Step 1）。
> - **严格定位**：本库**尚未刷新** Fan (2026) 之后的 MDS 猜想开放上界纪录——仍有两道门未闭合： $r = 3$ 处的 `IsParallelS2`，以及从 $r = 3$ 跨越到一般 $r = 3^{h-1} \ge 9$ （含绕过 $r = 5$ 障碍的一般 $r$ 的 $T_1$ 与一般 $r$ 的 $T_2$ / 降维桥梁）。本库的核心贡献在于纯内核形式化文献 SOTA、系统化几何代数工具箱以及特征 3 边界上的最深局部归约。

### 主线二：经典与前沿文献形式化

- **Segre (1955)**：Segre 切线引理与奇 $q$ 二次曲线定理（`SegreTangents`、`SegreConicMDS`）。
- **Ball (2012) 与 Ball–De Beule (2012)**：MDS 对偶、Ball 引理、素数域 MDS 猜想完整证明与非素数域界（`MDSDualAndBallLemma`、`BallMDSConjecture`、`BallDeBeuleMDS`）。
- **Xiang Fan (2026)**（[arXiv:2610.03740](https://arxiv.org/abs/2610.03740)）：包含选票组合学、外匹配下降、外提升复形、局部匹配定理以及奇特征线性范围 MDS 界 $2 \le k \le B(p,q)$ 及其对偶（`InclusionBallot`、`ExteriorMatchingDescent`、`ExteriorLiftingComplex`、`ExteriorLiftingTheorems`、`LocalMatchingTheorem`、`LinearRangeMDS`）。
- **Schur 积与编码刚性**：GRS 逆定理、Schur 积 Singleton 界、Alternant Schur 亏格、Goppa 各向同性与 Gabidulin 刚性（`GRSInverseTheorem`、`MDSProductSingleton`、`AlternantSchurDefect`、`GoppaIsotropy`、`GabidulinRigidity`）。（注：偶特征方向的 Chen–Huang (2026) 仅作文献背景提及，本仓库未形式化偶特征 MDS 主定理。）

---

## 仓库结构

| 模块分类 | 模块数 | 代码行数 | 公开定理数 |
| --- | ---: | ---: | ---: |
| 1. 经典与前沿 MDS 闭合（Segre, Ball, Ball–De Beule, Fan） | 12 | 15,453 | 221 |
| 2. 扭曲 Veronese 与 $G_2$ 粘合 | 10 | 5,770 | 110 |
| 3. 扭曲曲线与三次刚性 | 4 | 3,063 | 67 |
| 4. Segre–Hasse、Lucas 塔与 $G_4$ | 8 | 5,690 | 99 |
| 5. Glynn 与扭曲族 | 3 | 1,579 | 27 |
| 6. Fan 边界、星型张量、 $T_1$ 与 $T_2$ （Stages 4, 49–59） | 16 | 19,570 | 226 |
| 7. 早期阶段（3 维、4 维、5 维与合冲） | 6 | 5,950 | 100 |
| 8. 编码理论与代数基础 | 21 | 20,676 | 270 |
| **合计** | **80** | **77,751** | **1,120** |

仓库内全部 80 个活跃 Lean 4 模块均在 [`paper/`](paper/) 目录下配备了三套整合后的中英文学术论文与技术审计报告（已完整吸收早期拆分稿与总稿）：

| 论文 / 报告 | 覆盖范围（Lean 4 模块） | 英文版 | 中文版 |
| :--- | :--- | :--- | :--- |
| **特征 3 Fan 边界推导论文** | 全部 Stage 4、48 及 49–59（17 模块） | [`char3_mds_boundary_derivation.pdf`](paper/char3_mds_boundary_derivation.pdf) ([`.tex`](paper/char3_mds_boundary_derivation.tex)) | [`char3_mds_boundary_derivation_zh.pdf`](paper/char3_mds_boundary_derivation_zh.pdf) ([`.tex`](paper/char3_mds_boundary_derivation_zh.tex)) |
| **扭曲 Veronese、Glynn 与 Lucas–Hasse 原创论文** | 编码基础（21 模块）+ Stages 14–47（23 模块，共 44 模块） | [`twisted_veronese_lucas_hasse_mds.pdf`](paper/twisted_veronese_lucas_hasse_mds.pdf) ([`.tex`](paper/twisted_veronese_lucas_hasse_mds.tex)) | [`twisted_veronese_lucas_hasse_mds_zh.pdf`](paper/twisted_veronese_lucas_hasse_mds_zh.pdf) ([`.tex`](paper/twisted_veronese_lucas_hasse_mds_zh.tex)) |
| **Lean 4 纯核验证与跨轨审计技术报告** | Track 2 经典文献 SOTA（10 模块）+ Stages 5–7, 10–13, 56 + 80 模块总审计 | [`lean4_verification_report.pdf`](paper/lean4_verification_report.pdf) ([`.tex`](paper/lean4_verification_report.tex)) | [`lean4_verification_report_zh.pdf`](paper/lean4_verification_report_zh.pdf) ([`.tex`](paper/lean4_verification_report_zh.tex)) |

---

## 本地构建与多机并行 CI

### 环境要求

- [elan](https://github.com/leanprover/elan)（Lean 版本管理工具）
- `lean-toolchain` 固定版本：`leanprover/lean4:v4.36.0`

### 本地完整构建

```bash
lake exe cache get   # 拉取 Mathlib 预编译 olean 缓存（强烈推荐）
lake build           # 构建 PermSlices 与 FiniteFieldFermat 全部 80 个模块
```

> [!NOTE]
> 请**不要**给 `lake build` 传递 `-j` 参数（`lake` 不支持 `-j`，并行调度由 Lake 自动处理）。

### GitHub Actions 三阶段多机并行构建

`.github/workflows/lean_build.yml` 已配置三阶段多机并行流水线：

1. **Phase 1 (`build_base`)**：单机一次性编译公共底座（`PermSlices.WeightedFermatBounds`、`LiteratureFormalizations`、`OriginalResearch`）并上传 `.lake/build`。
2. **Phase 2 (`build_branches`，4 台机并行)**：同时在 4 个 runner 上并行构建 `twisted-lifts`、`lucas-hasse-tower`、`char3-dim5-and-t1` 与 `char3-fan-boundary-t2`。
3. **Phase 3 (`verify_all`)**：合并各分支 `.lake/build` 产物，验证 `lake build FiniteFieldFermat`，并执行全量 `#print axioms` 与去注释纯内核禁用词审计。

### 验证单个核心里程碑（如 Stage 59）

```bash
lake build FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion
```

审计主归约定理的公理依赖：

```bash
lake env lean --stdin << 'EOF'
import FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion
#print axioms FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion.char3_dim3_T2_from_parallelS2
EOF
```

输出结果严格为 `[propext, Classical.choice, Quot.sound]`。

---

## 参考文献

1. B. Segre, <em>Ovals in a finite projective plane</em>, Canad. J. Math. **7** (1955), 414–416.
2. S. Ball, <em>On sets of vectors of a finite vector space in which every subset of basis size is a basis</em>, J. Eur. Math. Soc. **14** (2012), 733–748.
3. S. Ball and J. De Beule, <em>On sets of vectors of a finite vector space in which every subset of basis size is a basis II</em>, Des. Codes Cryptogr. **65** (2012), no. 1–2, 5–14.
4. X. Fan, <em>A linear-in-$q$ range of dimensions for the MDS conjecture over $\mathbb{F}_q$ in odd characteristic</em>, [arXiv:2610.03740](https://arxiv.org/abs/2610.03740) (2026).
5. B. Chen and J. Huang, <em>On the MDS conjecture in even characteristic</em>, [arXiv:2610.28208](https://arxiv.org/abs/2610.28208) (2026)（仅作文献背景参考，未在本库形式化）。
