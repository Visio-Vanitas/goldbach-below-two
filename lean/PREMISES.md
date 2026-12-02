# 前提清单（v4，2026-12-03）

三条主定理都以显式前提 structure 为参数，**不使用 `axiom`**；
`lake env lean AxiomsCheck.lean` 对全部 72 条检查定理只显示 `propext, Classical.choice, Quot.sound`。
形式化模式与 Our-Proof、k2 一致：外部文献结果写成显式前提并注明出处；重数值在 Lean 内核中验证（`decide +kernel`，绝不使用 `native_decide`），其余作为可复现的数值证书。详细交接与缺口清单见 [`HANDOFF.md`](HANDOFF.md)。

**全部 C 类解析步骤与顶层筛法接线已闭合（C 类剩余 0 项）**，剩余前提仅分两类：
* **A 类：文献外部**。已发表文献结果及其最小颗粒度显式前提结构。
* **B 类：数值证书**。有限计算/数据表实例，脚本可逐字节复现。

## 主定理入口

| 定理 | 文件 | 前提入口 |
|---|---|---|
| 1+1.70 显式门槛 `signed_pointwise_complete` | `Main/SignedThresholdComplete.lean` | GRH + `DusartBounds` + `MertensRSPremise` + B 类数值证书（`RowIntegralCert`/`Rows170PPRealization`/`MicroSubintervalCert`/`Pos170ReplayCert`/`ChanOrderedSieveCert`） |
| 全偶数 1.9996 `all_even_ourProof` | `External/OurProof/Bridges.lean` | GRH + `OurProofPremises` + `AllEvenCellPremises(Fine)` + 4·10¹⁸ 验证 |
| 移位 2 `shift_two` | `Main/ShiftTwo.lean` | `ShiftTwoPremises` |

## A 类：文献外部

| 前提 | 来源 | 用在 |
|---|---|---|
| `DirichletLNonvanishingRightOfHalf`（GRH） | lsernau/grh-lean，Sutherland 核查 | `signed_pointwise_complete`、`TransferPPDeepPremise`、`RoughSWLemma`；Our-Proof 的 GRH 类已由它**证出**（`grh_of_nonvanishing`） |
| `DusartBounds`、`DusartMertensPremise`、`DusartThetaPremise`、`RosserSchoenfeld`、`LeeNosal` | Dusart 2018、Rosser–Schoenfeld 1962、Lee–Nosal | 角计数、v(z)、截断、全偶数排除项（**Dusart 2018 常数凭记忆转写，需对照原文核对**） |
| `MertensRSPremise` | Rosser–Schoenfeld 1962 | `signed_pointwise_complete`、`TransferEulerDeepPremise`、`Lower170`、`Upper170` |
| `WeilKloostermanBound`、`SpectralData`、`DeshouillersIwaniecBesselPlusPremise`、`DispersionKernelReductionPremise` | Drappeau (2015)、Deshouillers–Iwaniec (1982) §2 / Pascadi、Fouvry–Iwaniec / BFI / Chan Appendix A | 独立闭合 `DistLocalPremise`（`distLocal_of_lit`；注：`signed_pointwise_complete` 仅需 GRH 即可闭合 `TransferPPDeepPremise`） |
| `BSLemma3Premise` | Bordignon–Starichkova (arXiv 2211.08844v1) Lemma 3 / Schoenfeld 1976 | 保留陈述于 `Distribution/Statements.lean`（`signed_pointwise_complete` 不依赖） |
| `goldbach_verified` | Oliveira e Silva–Herzog–Pardi 2014，4·10¹⁸ | 全偶数 |
| `wu_lower`、`wei_upper` | Wu, Acta Arith. 114 (2004) Thm 4 的 1.104；Wei 的 3.27 | 移位 2 |
| Li–Shen 每格下界 `avail_lower`、`bridge_lower` | Li–Shen 论文 | 全偶数 |
| `OurProofPremises.section_two` | Our-Proof Lean 4.35 `section_two_under_grh` | 全偶数首格：Lean 已证，但在 4.35 上游工程中 |
| `OurProofPremises.section_three_sharp` | 我们的上游补丁 `upstream/ourproof-sharp`（4.35，已构建，axioms 干净） | 全偶数半直线（系数 0.0127） |

## B 类：数值证书

| 前提 | 内核中已验证的部分 | 仍需具体数据实例的部分 |
|---|---|---|
| 1+1.70 正部 | 15,629 个正模式 cost 汇总 = positiveCost；20 个子区间 = microCharge；**全部 32,044 个角模式完备性及 `rest_upper`（`RestUpperKernel` + `RestUpper`）已无前提完整证出** | `Pos170ReplayCert`（15,629 组 `(Kc, mass)` 与筛法实现）；`MicroSubintervalCert`（20 子区间密度/质量与 `PPChart` 实现） |
| 1+1.70 排除项 | `Bad170` 8 层整数算术重放与 `badPrice_eq`；`ExcludedSieve` 8 层有序上筛组合框架 | `ChanOrderedSieveCert`（Chan 8 层 `OrderedExcludedSieve` 具体实例） |
| 1+1.70 190 行与 `roughCount` | 190 行汇总 = R、全量 5 类分类、`amp` 汇总 `≤ 740`、`eRow ≤ eRowBudget` 预算不等式 | `RowIntegralCert`（190 行多重积分包络与理想积分值）；`Rows170PPRealization`（6 类预筛权重张量原子实现） |
| 全偶数 `v_band` | 其余 1,686 格的 v(z) 下界 | 218 个格，log z ∈ [12.875, 18] |
| 全偶数 `den_table` | (ae:den) 闭式下界 | 16 个 G_*(n) 表值，n ≤ 1.5·10⁶ |

## C 类：解析步骤进度（已全部闭合）

| 前提 | 状态 |
|---|---|
| 小模 RoughSW：`RoughSWLemma` | **已完整证出**（`Distribution/RoughSWProof/Perron/`） |
| dist-local：`SpectralToKernelPremise`、`DispersionMajorantPremise`、`DistLocalPremise` | **已完整闭合**（`External/Spectral/R1b/Complete.lean`、`Distribution/R2/Complete.lean` `distLocal_of_lit`） |
| transfer-pp：`TransferPPDeepPremise` | **已仅由 GRH 无条件完整证出**（`Distribution/TransferPP/{FineGrid..Complete}.lean`） |
| transfer-euler：`TransferEulerDeepPremise` / `ScalarSlackPremise` | **已完整证出**（`Distribution/TransferEuler/Close/DeepTower.lean`） |
| 截断：T5、T6、T10 | **已完整证出**（`Distribution/WP57/{T10,T56}.lean`） |
| 角计数 `angle_field_170`（含 `hL`） | **已完整证出**（`Upper170/AngleSum/Final.lean`） |
| 正部非正模式 `Pos170Premises.rest_upper` | **已无外部前提完整证出**（`Upper170/RestUpperKernel` + `Upper170/RestUpper.lean`） |
| 全偶数排除项：`exclusion`、`selberg_square`、`bridge_exclusion`、`halfline_exclusion` | **已完整证出**（`AllEvenExcl/{LengthSums,Bridge,HalfLine,FiniteCells,SpecialCells}.lean`） |
| 190 行与正部/排除项顶层接线：`signed_pointwise_complete` | **已完整闭合**（`Lower170/Wire/Complete.lean`、`Upper170/Pos170Complete.lean`、`Main/SignedThresholdComplete.lean`） |
