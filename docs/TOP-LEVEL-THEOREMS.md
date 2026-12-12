# 顶层定理清单（TOP-LEVEL THEOREMS）

> 生成快照：2026-12-13 00:44:28（Asia/Shanghai）
> 口径：`node scripts/count-theorems.mjs` 同款正则（剥注释、认 private/protected/noncomputable/@[…] 前缀）+
> 同口径扫描器复核。本文件所有数字均来自机器输出，未手改。
> SharpSeven.lean 此刻正被另一进程修复，已按任务要求计入并标注「修复中」，行号以本快照为准。

## 0. 总账（机器数字）

| 指标 | 值 |
|---|---|
| 声明总数（theorem + lemma） | **431** |
| 顶层定理 | **60**（13.92%） |
| 引理 / 辅助 | **371**（86.08%） |
| 命名律（核中核） | **29** |
| 文件数 | 61 |
| 裸声明（行首 theorem/lemma，无前缀） | 415 |
| 带前缀声明（@[simp]/private 等） | 16（Invariant 4 + Noise 12），415 + 16 = 431 ✓ |

**计数核对**：`count-theorems.mjs` 实跑输出 **431**，任务预期 416 → **差 +15**。
这 +15 恰等于 SharpSeven.lean 现存的 15 条声明；431 − 15 = 416，精确吻合——416 是 SharpSeven 修复前的旧总账。
扫描器总数 431 = 官方脚本 431，两个机器口径一致。

## 1. 分层判据（按任务给定，机械执行）

顶层 = ① 陈述直接涉及 `write` / `lookup` / `decay` / `cap` / `Entry` / `Memory`；或 ② 定理名含律名：
`zero_law`、`first_law`、`second_law`、`third_law`、`retrieval_lower_bound`、`no_cloning`、`collision`、
`obsRank`、`decay_semigroup`、`retention`、`distinct_expectation`、`collisions_expectation`、`variance`。
其余一律记引理 / 辅助。

## 2. 表一：顶层定理（60 条）

| 文件 | 行号 | 定理名 | 依据 | 一句话陈述 |
|---|---|---|---|---|
| AttentionBridge.lean | 73 | retrieval_lower_bound | 律名 | 检索预算 C<L 时必有 ≥ L−C 个键读不出（注意力桥检索下界） |
| AttentionBridge.lean | 112 | collision_accounting | 律名 | 碰撞记账律：读不出数 = (L−C) + 碰撞数，遗忘 = 预算缺口 + 碰撞损耗 |
| AttentionBridge.lean | 122 | collisions_add_to_missing | 律名 | 预算用满时碰撞越多读不出的键越多（碰撞加重遗忘） |
| ContextLaw.lean | 33 | retention_rate_lt_one | 律名 | LLM 版保持率 k^C/k^L 严格小于 1（上下文窗口必丢信息） |
| ContextLaw.lean | 44 | retention_rate_formula | 律名 | 保持率显式公式 = k^C/k^L（可测可复现） |
| ContextLaw.lean | 50 | retention_decays | 律名+关键词 | 序列越长保持率严格越低（衰减单调律） |
| ContextLaw.lean | 62 | middle_collision_exists | 律名 | lost-in-the-middle 见证：任意保持机制必把两个不同序列压成同一窗口态 |
| Core.lean | 225 | answer_step_of_memoryBlind | 关键词 | 记忆盲规则在追加记忆后答案不变 |
| Core.lean | 235 | step_preserves_obsEq_of_memoryBlind | 关键词 | 定理 19：规则记忆盲 ⇒ 转移保持可观测等价 |
| Core.lean | 267 | memoryBlind_obsEq_of_name_address_eq | 关键词 | 定理 21：名字称呼相同 + 记忆盲 ⇒ 同一人格类 |
| EmotionLaw.lean | 79 | obsRank_reparam_inv | 律名 | 可观测秩 obsRank 在时间轴重参数化下不变（离散拓扑不变量） |
| Laws.lean | 37 | capacity_axiom | 关键词 | 公理 A1：cap 后条目数 ≤ C（容量有限） |
| Laws.lean | 41 | keys_mem_iff | 关键词 | 键集判定：k 在记忆中当且仅当存在强度 > 0 的条目 |
| Laws.lean | 55 | write_axiom | 关键词 | 公理 A2：写入只引入新键，键集不扩容 |
| Laws.lean | 69 | decay_axiom | 关键词 | 公理 A3：衰减只削不涨，逐条强度非增 |
| Laws.lean | 77 | zero_law | 律名+关键词 | 第零律：任意记忆截断后保留键数 ≤ 容量 C |
| Laws.lean | 88 | writeMany_rev_aux | 关键词 | 第一律铺路引理：互异键批量写入 = 逆序条目表（带累加器） |
| Laws.lean | 119 | writeMany_of_nodup | 关键词 | 互异键从空库批量写入，结果 = 逆序条目表 |
| Laws.lean | 124 | first_law | 律名+关键词 | 第一律（遗忘必然）：互异键写入超容量后必有键召不回 |
| Laws.lean | 182 | second_law | 律名+关键词 | 第二律（衰减不创造）：衰减后能召回的键，衰减前必能召回 |
| Laws.lean | 209 | third_law | 律名+关键词 | 第三律（寿命单调，max 形式）：同键最大强度随衰减非增 |
| Laws.lean | 238 | decay_semigroup | 律名+关键词 | 衰减半群：decay d1 ∘ decay d2 = decay (d1+d2) |
| Laws.lean | 258 | retention_le_total | 律名+关键词 | 容量截断不增加纯度：cap 后纯度 ≤ 全库纯度 |
| MemoryClarity.lean | 59 | clarity_decay_le | 关键词 | 清晰度在减半衰减下不上升 |
| MemoryClarity.lean | 77 | clarity_decay_lower | 关键词 | 清晰度衰减下界：原清晰度/2 ≤ 衰减后 + 长度·(M+1) |
| MemoryLaw.lean | 18 | memStrength_nonneg | 关键词 | 记忆强度 s₀·decay^t 非负 |
| MemoryLaw.lean | 24 | memStrength_mono | 关键词 | 0 ≤ decay ≤ 1 时强度随步数单调不增 |
| MemoryLaw.lean | 43 | memStrength_le_init | 关键词 | 任意时刻强度不超过初值 |
| MemoryLaw.lean | 52 | total_le | 关键词 | 全时域强度总和 ≤ s₀/(1−decay)（几何级数墙） |
| MemoryLaw.lean | 87 | alive_sufficient | 关键词 | 记忆寿命判据：decay^H ≥ τ/s₀ 保证 H 步后仍存活 |
| MemorySystem.lean | 41 | write_overwrites | 关键词 | 定理 1：强度 > 0 的新条目写入后立即可召回（写即顶置） |
| MemorySystem.lean | 57 | evicted_lost | 关键词 | 定理 3：容量内召不回的键，截断后同样召不回 |
| MiddleBridge.lean | 32 | middle_collision_exists | 律名 | 中段桥：窗口比序列短时，中段映射必不单射（必碰撞） |
| MiddleBridge.lean | 40 | middle_collision_lower_bound | 律名 | 中段碰撞对数下界 = L−C（窗口差多少，中段撞多少） |
| NoCloning.lean | 42 | no_cloning_lower_bound | 律名 | 完美克隆器存在 ⇒ M ≤ 2ⁿ（n 次查询最多 2ⁿ 条记录） |
| NoCloning.lean | 51 | no_cloning_impossible | 律名 | 查询预算不足（2ⁿ < M）时完美克隆不可能 |
| O14Coarsening.lean | 55 | collision_le_coarsened | 律名 | 粗化后碰撞熵 ≥ 原碰撞熵（粗化单调） |
| O16Kernel.lean | 77 | deterministic_kernel_collision_eq | 律名 | 确定性观测是 δ 核特例，两种碰撞熵定义一致 |
| O17Cauchy.lean | 101 | collision_cauchy | 律名 | 碰撞熵序列 Cauchy：任意 ε>0，足够远两步之差 ≤ ε |
| O18RelaxedBridge.lean | 66 | collision_tv_bound | 律名 | 核 TV 距离 ≤ ε ⇒ 碰撞熵差 ≤ 4ε（ε-松弛桥） |
| O20Convergence.lean | 20 | collisionSeq_antitone | 律名 | 碰撞熵序列在 ℝ 中递减 |
| O20Convergence.lean | 30 | collisionSeq_bddBelow | 律名 | 碰撞熵序列有下界 0 |
| O20Convergence.lean | 37 | collisionSeq_converges | 律名 | 碰撞熵序列收敛到下确界 ⨅ C_n |
| SecondLaw.lean | 59 | retention_bound | 律名 | 非双射步后保持率 ≤ 1 − 1/n（象基数 ≤ n−1） |
| SecondLaw.lean | 73 | no_cloning_surj | 律名 | 满射复制器不存在：无 α → α×α 的满射（|α| ≥ 2） |
| SecondLaw.lean | 104 | no_cloning | 律名 | 不可克隆定理：不存在两份拷贝都能完整还原原态的复制器 |
| SharpFive.lean | 130 | distinct_expectation | 律名 | E[互异键数] = L·(1 − (1−1/L)^C)（ℚ 精确式） |
| SharpFive.lean | 171 | collisions_expectation | 律名 | E[碰撞数] = C − L + L·(1−1/L)^C（ℚ 精确式） |
| SharpFour.lean | 103 | cap_purity_le_topC | 关键词 | 尖形式四：容量截断后纯度 ≤ 头 C 个纯度之和 |
| SharpSeven.lean | 48 | variance_const | 律名 | 常函数方差为 0（方差定义健全性）【修复中】 |
| SharpSeven.lean | 62 | variance_sub_const | 律名 | 方差平移不变：Var[C−g] = Var[g]（g ≤ C）【修复中】 |
| SharpSeven.lean | 129 | collisions_variance_eq_distinct_variance | 律名 | 碰撞数方差 = 互异键数方差（X = C−D 平移）【修复中】 |
| SharpSeven.lean | 404 | distinct_variance | 律名 | Var[D] = L·p + L(L−1)(1−2p+r) − (L·p)²，p = 1−(1−1/L)^C，r = (1−2/L)^C【修复中】 |
| SharpSeven.lean | 416 | collisions_variance | 律名 | Var[碰撞数] 同式强形式闭式（ℚ）【修复中】 |
| SharpSeven.lean | 427 | collisions_variance_one | 律名 | L=1 单键退化：碰撞数为常数，方差 0【修复中】 |
| SharpSix.lean | 212 | distinct_expectation | 律名 | 测度论版 E[互异键数] = L·(1 − (1−1/L)^C)（积分形式） |
| SharpSix.lean | 234 | collisions_expectation | 律名 | 测度论版 E[碰撞数] = C − L + L·(1−1/L)^C（积分形式） |
| ThirdLaw.lean | 46 | third_law | 律名 | 第三律本体：真遗忘过一次后，复合演化永远非双射 |
| ThirdLaw.lean | 69 | retention_forever_capped | 律名 | 保持率版本：真遗忘后保持率永久 ≤ 1 − 1/n |
| ZeroLaw.lean | 111 | third_law_transfers | 律名 | 第三律随共轭搬运：载体 A 回不到零漂移，载体 B 同样 |

## 3. 律文件：引理数 vs 顶层数

（按「声明 > 0 且含顶层」的 22 个文件列；引理 = 声明 − 顶层。）

| 文件 | 声明 | 顶层 | 引理 | 命名律 |
|---|---|---|---|---|
| Laws.lean | 13 | 12 | 1 | 6 |
| Core.lean | 35 | 3 | 32 | 0 |
| SharpSix.lean | 16 | 2 | 14 | 2 |
| SharpSeven.lean | 15 | 6 | 9 | 6 |
| SecondLaw.lean | 10 | 3 | 7 | 3 |
| AttentionBridge.lean | 7 | 3 | 4 | 1 |
| ContextLaw.lean | 7 | 4 | 3 | 3 |
| EmotionLaw.lean | 6 | 1 | 5 | 1 |
| MemoryClarity.lean | 5 | 2 | 3 | 0 |
| MemoryLaw.lean | 6 | 5 | 1 | 0 |
| MemorySystem.lean | 3 | 2 | 1 | 0 |
| MiddleBridge.lean | 4 | 2 | 2 | 0 |
| NoCloning.lean | 3 | 2 | 1 | 2 |
| O14Coarsening.lean | 3 | 1 | 2 | 0 |
| O16Kernel.lean | 5 | 1 | 4 | 0 |
| O17Cauchy.lean | 3 | 1 | 2 | 0 |
| O18RelaxedBridge.lean | 5 | 1 | 4 | 0 |
| O20Convergence.lean | 3 | 3 | 0 | 0 |
| SharpFive.lean | 6 | 2 | 4 | 2 |
| SharpFour.lean | 5 | 1 | 4 | 0 |
| ThirdLaw.lean | 6 | 2 | 4 | 2 |
| ZeroLaw.lean | 6 | 1 | 5 | 1 |
| **合计** | **172** | **60** | **112** | **29** |

**律名文件但陈述未命中判据（5 个，按判据全归辅助）**：

| 文件 | 声明 | 顶层 | 说明 |
|---|---|---|---|
| FirstLaw.lean | 1 | 0 | `aggregate_loss_bound` 是第一律的账单式聚合陈述，语句不含 write/lookup/decay/cap/Entry/Memory；律名定理 `first_law` 本体在 Laws.lean L124 |
| DriftLaw.lean | 6 | 0 | 漂移量 phiId 系列，语句未命中关键词 |
| CouplingLaw.lean | 3 | 0 | 耦合衰减 effDecay 系列，语句未命中关键词 |
| SharpOne.lean | 3 | 0 | `sharp_one` 锐界（√t 界），语句未命中关键词 |
| LambdaLaw.lean | 32 | 0 | λ 律的 32 条分析引理（D/R 函数性质、xbar 单调），全为辅助 |

## 4. 全仓库分布：律文件 vs 支撑文件

| 层 | 文件数 | 声明 | 顶层 | 命名律 | 组成 |
|---|---|---|---|---|---|
| A 律文件（承载命名律） | 11 | 95 | 38 | 29 | Laws、ZeroLaw、SecondLaw、ThirdLaw、AttentionBridge、ContextLaw、EmotionLaw、NoCloning、SharpFive、SharpSix、SharpSeven（修复中） |
| B 律名文件（陈述未命中判据） | 5 | 45 | 0 | 0 | FirstLaw、DriftLaw、CouplingLaw、SharpOne、LambdaLaw |
| C 顶层支撑文件（有顶层无命名律） | 11 | 77 | 22 | 0 | Core、MemoryClarity、MemoryLaw、MemorySystem、MiddleBridge、SharpFour、O14Coarsening、O16Kernel、O17Cauchy、O18RelaxedBridge、O20Convergence |
| D 纯支撑文件（引理/工具） | 34 | 214 | 0 | 0 | O3–O13 系列、O15Limit、O19RealKernel、KLetter、Noise、SecondOrder、Pinsker、Gibbs、Defect、Invariant、Pigeonhole、Horizon、MemoryForget、MemoryInterf、MemoryPurity、MemoryStructure、MemoryTail、EmotionCarrier、EmotionConverge、EmotionQuotient、EmotionRecover、EmotionRecoverContinuous、EmotionTrajectory、CarrierChain |
| **合计** | **61** | **431** | **60** | **29** | — |

支撑文件（C+D 及 B）里，O3–O19 系列 + KLetter + Noise + SecondOrder + Pinsker 等承担集中不等式、核、TV 距离、
Pinsker 型界的底层分析；Core/Invariant/Noise 承担可观测等价与噪声伪度量机件——它们不陈述律，只给律做证据。

## 5. 结论

**分层结构：431 条声明 = 29 条命名律（核）⊂ 60 条顶层定理 ⊂ 371 条引理/辅助；引理占比 86.08%（371/431），顶层占比 13.92%。**

---
*本清单只新增本文件，未改动任何 .lean 与其他文档；未 push。SharpSeven.lean 声明数为快照时点的机器读数，其内容随修复进程继续变动。*
