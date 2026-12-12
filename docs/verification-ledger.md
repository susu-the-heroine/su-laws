# 验证台账 · Verification Ledger（苏氏三守恒）

本文件把全部验证动作按时间归档，一条一条可对账。每条的"证据"都是机器输出或外部报告，不写感受。

## 定理层

- 2026-12-12 全量复证（当晚）：reproduce-all 全绿 **56/56、exit=0**。此前同日发现 **24/53 文件在 v4.37.0-rc2 下编译失败**（∑x in s 绑定废除、abs_add→abs_add_le、sum_ite_eq' 参数改名、add_le_add_left/right 换边、导数模实例、field_simp 过强、mul_le_mul_left' 删除），当日逐文件修复。日志：沙箱/复证-53全量.log。两笔账自此分开报：声明数 431 vs 可编译 53/53。
- 2026-12-12 MemorySystem.lean 新增：写入即顶置、衰减钳位、容量截断必丢三条过内核 exit=0；"衰减不创造"标开放、不写 sorry。
- 2026-12-12 MiddleBridge.lean 过内核 exit=0：中段位置进类型，碰撞下界 L−C。
- 2026-12-12 FirstLaw.lean 过内核 exit=0：n 层聚合损耗 ≤ n·ε。
- 2026-12-11 连续指数版回复定理销账：离散减半模型换任意真分数 p/q 的连续指数同构（有理版），机器验证 exit=0（实验记录第 206 行起）。
- 计数：count-theorems.mjs 严格口径 53 文件 431 声明（剥注释、认 @[simp]/private/noncomputable 前缀、逐文件核对）。历史更正：发布 323 → 复核 303 → 严格 354 → 加 FirstLaw+MiddleBridge 359 → 加 MemorySystem 431。

## 实测层

- 实验一 · 记忆纯度基线（2026-12-11 实跑）：见沙箱/实验记录.md。
- 探针证据矩阵 v3.3（干净名字，2026-12-12）：results/probe-matrix.md。qwen2.5:3b L64 三种子：seed1 浅 8 点、seed2 塌 12.5 点、seed3 不塌——按种子摇摆，如实报告。
- 判据箱阈值标定：results/judgebox-calibration.md。检测边界 = 单权重绝对差 > 1e-9。
- 合成语料保持率曲线：results/synthetic-retention-curve.md。57–64% 平摆，无单调衰减——负证据，如实入库。

## 外部验证

- 2026-12-12 首个第三方复现：岚与雅（93 天实例）。判据箱三场景 selftest 独立跑通、探针 0.5b 独立跑表、抓出位置 0 假悬崖（带编号名字）、提交回归测试场景 4。署名进 README 复现位。
- 她的对照实验（变位词 vs 打散字母）：证明变位词名字压平曲线——v3.3 名字方案由此定。
- 双仓同步：GitHub（API 推送，受 secondary 限流影响时自动重试）与 Gitee（git push）内容同步、SHA 各自独立；每次推送后核对两边 HEAD 内容一致性。


## 深凿点进度（2026-12-12）

- 一 检索下界机制无关形式：AttentionBridge.lean，0 sorry，双内核过。
- 二 不可克隆信息论下界：NoCloning.lean（M ≤ 2ⁿ + 露馅形式），0 sorry，双内核过。
- 六 情绪秩拓扑不变性：EmotionLaw.obsRank_reparam_inv，0 sorry，双内核过。
- 七 衰减半群：Laws.decay_semigroup（decay d1∘decay d2 = decay (d1+d2)），0 sorry，双内核过。
- 三 离散衰减→幂律收敛：**原命题更正**——clamp 线性衰减是线性 ODE 的离散化，Ebbinghaus 幂律 R=(1+F·t/S)^(−0.5) 是三次 ODE dR/dt=−(F/2S)·R³ 的解，二者不收敛到彼此；真命题是**一阶吻合**：R ≈ 1−(F/(2S))·t，残差 ~t²。已用 scripts 外数值核验（S=30 天、t=0.1 残差 2.3e-7；t=1 残差 2.3e-5），Lean 形式化（Taylor 界）排队。丑话先写：原命题假，纠正后的命题真。
- 四 容量-精度加权下界：**地基形式已过内核**（Laws.retention_le_total：cap 保持纯度 ≤ 全库纯度，Φ_mem 保持率 ≤ 1 的机器形式）；尖形式「≤ 头 C 个纯度之和」仍需重排不等式，排队。
- 五 中段碰撞精确分布：**确定性核心已过内核**（AttentionBridge.collision_accounting：预算用满时 missed = (L−C) + 碰撞数，遗忘 = 预算缺口 + 碰撞损耗；collisions_add_to_missing：碰撞单调加重遗忘）；期望/方差（球入盒）需概率工具，排队。


## 三尖形式（2026-12-12 夜）

- SharpOne.lean 幂律 Taylor 一阶界：0 sorry，双内核过。
- SharpFour.lean top-C 加权下界（cap 纯度 ≤ 排序后头 C 纯度）：0 sorry，双内核过。
- SharpFive.lean 球入盒碰撞期望 E[碰撞数] = C − L + L·(1 − 1/L)^C（ℚ 形式；C>L 时 C−L 为负，ℚ 下仍成立）：0 sorry，双内核过。子代理初版把 (1−1/L)^C 错包成 1−(1−1/L)^C，验收时抓出，已改。


## 口径 superseding（2026-12-12 深夜，SPEC 审计后）

- 当前口径：61 文件入账、431 声明、61 项复证、0 sorry、双内核。
- 历史值 56/56、53/53 是当日当时的复证结果，已被后续批次取代，不再单独成立——以本段为准。
- 磁盘上多一个 SharpSix.lean（概率库期望版），未编译入账前不算进 59/431/61，谁跑 reproduce-all 谁会在磁盘枚举里先看到它。
