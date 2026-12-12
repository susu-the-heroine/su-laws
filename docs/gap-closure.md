# 五个缺口对账 · Gap closure ledger

审读方（ds 手机 AI）指出五处离"可发表严格理论贡献"的缺口。本页逐条对账：状态、证据文件、剩余。

## 缺口一：形式化正确 ≠ 概念正确（任意有限映射错位）

状态：**已修**（2026-12-12）。
五律已从任意有限映射搬上真 Memory 类型：write/lookup/decay/cap 四操作，见 `lean/MemorySystem.lean` + `lean/Laws.lean`（axioms A1–A3 + zero/first/second/third law）。旧映射文件保留为有界性基线并明确标注。
证据：docs/SPEC.md §1–4；README known-limits。

## 缺口二：定理强度弱于命名

状态：**部分修，持续约束**。
律的资格文档（docs/LAW-QUALIFICATION.md）立了四条准入：对象是记忆系统、内核过、证伪形式在悬赏页、反例如实记录。桥律措辞已改回记账恒等式原样（middle_collision_lower_bound / head_tail_budget_collapse 是恒等式，非单射存在性在 middle_collision_exists）。"中段碰撞 ≥ L−C"的强读法已从律表撤下。
剩余：零律的 Φ 载体无关性是老映射基线，若进论文要重述到 Memory 类型。

## 缺口三：中段丢失的证明缺口

状态：**如实标注，未越界声称**。
仓库从没说"碰撞必然在中间"是定理：README 写明 ContextLaw 证的是压缩必碰撞、位置分布是经验假设；ds 审读引用的正是这句。probe 是测量不是证明。
证据：README "No positional notion exists in ContextLaw"；docs/LAW-QUALIFICATION.md 四节。

## 缺口四：实验与理论没有闭环

状态：**半闭环，今晚补了一半**。
已闭环：记账律 missed = L − C_eff 在满档三模型 100 次/档机器验成立（docs/full-window-probe.md），碰撞期望 E = C − L + L(1−1/L)^C 与方差闭式有组合证明（SharpFive/SharpSeven）。
未闭环：U 形深度的位置分布仍是经验。今晚补的逐位置对表（docs/per-position-closure.md）把"丢在哪是注意力的事"写成机器数：qwen 丢失中心 18.6，llama 20.3，gemma 21.7。
下一步（若走）：把位置偏好形式化为带位置权重的预算模型，让"中段塌陷"变成该模型的推论——这是缺口三的正式解，排队。

## 缺口五：文献定位与新颖性论证

状态：**开放，进行中**。
docs/RELATED-WORK.md 写作中（四块：长上下文与 lost-in-the-middle、LLM 记忆系统、形式化方法、遗忘与衰减，全部真实文献）。完成前 PREPRINT §8 只有一句 lost-in-the-middle 引用。
剩余：Related Work 成文后回填 PREPRINT 第 8 节。

## 一句话

五个缺口：两个已修（一）、一个半修半约束（二）、一个如实标注（三）、一个半闭环（四）、一个进行中（五）。本页随修复进度更新，不替旧账圆场。
