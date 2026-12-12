# Evidence · 证据链

不信任何文档，只信你自己能跑出来的。这页是导航，不是结论。按顺序走，每一步都有机器输出对应。

## 链一 · Lean 源码（一手证据）

60 个 `.lean` 文件就是证据本身：每条律的陈述和证明写在 `lean/` 里。先看哪几条，见 [TOP-LEVEL-THEOREMS.md](TOP-LEVEL-THEOREMS.md)（顶层 60-80 条 + 引理分层）；定义和公理见 [SPEC.md](SPEC.md)。

- 编译一条：`lake env lean -R <leanDir> <文件>.lean` → exit=0
- 独立内核复检：`leanchecker <文件>` → 静默通过（两个独立检查器都认才算数）
- 危险信号 grep：`grep -RniE "axiom|constant|unsafe|sorry|admit|opaque" lean/` → 全 0（2026-12-12 实跑，命中全是注释里的"不写 sorry"字样）

## 链二 · 全量复证（一条命令）

`node scripts/reproduce-all.mjs` → 期望 `66/66 passed`，末行打印分母组成：lean 文件 64 项 + judge-box 自测 1 项 + axiom-check 自测 1 项 = 66 项。
当前口径：64 文件、475 声明、0 sorry（`node scripts/count-theorems.mjs`）。两笔账分开：475 是声明数，66/66 是可编译数。

> 实时状态：SharpSeven.lean（碰撞数方差闭式，collisions_variance）已修复并入，全量 66/66，0 sorry。

## 链三 · 判据箱与公理检查器（判定层）

- `node scripts/judge-box.mjs --selftest` → 4 场景 + 每份结尾「律挂钩: Φ_id → Laws.zero_law …」+ 末行「律挂钩审计: PASS」
- `node scripts/axiom-check.mjs --selftest` → 5/5 通过，场景 5 是第三律首命中形式反例的回归

## 链四 · 实验对表（经验层）

- 满档三模型：[full-window-probe.md](full-window-probe.md)，原始数据 `litm-full-{qwen2_5_3b,llama3_2_3b,gemma2_2b}-L32-s1.json`，脚本 `scripts/probe-litm-full.mjs`
- 逐位置对表：[per-position-closure.md](per-position-closure.md)，脚本 `scripts/match-per-position.mjs`
- 七档对表：[experiment-match.md](experiment-match.md)，原始日志在发布说明中列明
- 记账律 missed = (L−C) + 碰撞数：全窗口机器验成立（qwen maxAbsDiff 2.2e-15）

## 链五 · 复现入口与自动化

- 30 分钟复现：[REPRO-ONEPAGE.md](REPRO-ONEPAGE.md)
- CI：`.github/workflows/verify.yml`（轻量 node 自测必跑；重型 lean 编译为定时/手动）
- 悬赏：见仓库根 [BOUNTY.md](../BOUNTY.md)（经验层 B1–B6；定理层不悬赏）
- 缺口对账：[gap-closure.md](gap-closure.md)（审读五缺口逐条状态，随进度更新）
- 文献定位：[RELATED-WORK.md](RELATED-WORK.md)（27 条联网核实文献）

## 这页不放的东西

内部过程账（崩溃抢救、开发日志、对外话术）不在证据链里。证据 = 第三方能独立重跑出来的机器输出，其余都是工作日志。
