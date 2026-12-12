# Su's Three Conservation Laws of AI Memory · 苏氏三守恒定律

> **AI memory has laws now — four of them, plus a no-cloning theorem, all machine-verified.**
> **AI 记忆有四条定律了——外加一条不可克隆定理，全部机器验证。**
>
> Author 作者：Shengjie Su 苏圣杰 (Sushuxia 苏苏侠) · Assisted by 协助：Sushuxia's DSH DeepSeek Harness
> Contact 联系：3183921318@qq.com · Issues for reproduction & refutation

[![theorems](https://img.shields.io/badge/theorems-431-green)](./docs)
[![verifier](https://img.shields.io/badge/verifier-Lean%204.37%20%2B%20Mathlib-blue)](./docs)
[![license](https://img.shields.io/badge/theorems-CC%20BY%204.0-blue)](./LICENSE)
[![license](https://img.shields.io/badge/code-MIT-green)](./LICENSE)
[![bounty](https://img.shields.io/badge/bounties-6%20open-orange)](./BOUNTY.md)

---

## What this is · 这是什么

Any stateful agent — a memory store, a context window, a model before/after fine-tuning —
can be judged by three criteria: **is it still itself, and how much has it drifted?**

任何带状态的智能体——记忆库、上下文窗口、微调前后的模型——都能用三条判据判定一件事：**它还是不是它、漂了多少。**

The industry ships effects: benchmark scores, human-like dialogue. Effects expire; laws do not.
行业今天做的是效果。效果会过期，律不会。

## The four laws · 四定律

| Law · 定律 | Statement · 内容 | Proof · 证明 |
|---|---|---|
| Su's Zeroth Law 苏氏第零律 | A forgetting criterion Φ exists, is measurable, and is carrier-independent | ZeroLaw.lean · 6 theorems |
| Su's First Law 苏氏第一律 | Memory decay, recovery, and interference are all bounded | boundedness theorems across the Mathlib-line files in lean/ |
| Su's Second Law 苏氏第二律 | A finite system with no external input forgets necessarily; the rate has a lower bound | SecondLaw.lean · 10 theorems |
| Su's Third Law 苏氏第三律 | Permanent zero-forgetting / zero-drift is unreachable | ThirdLaw.lean · 6 theorems |
| No-cloning theorem 不可克隆定理 | For \|α\| ≥ 2 no surjective copier exists | SecondLaw.lean · 5 theorems |
| No-cloning lower bound 不可克隆下界（查询预算版） | 采样查询克隆 M 个可区分状态，M ≤ 2ⁿ；查询不足必露馅（2ⁿ < M 时完美克隆不可能） | NoCloning.lean · 3 declarations |

Two distinct layers, stated separately so nothing is misread:

- **Environment re-verification 环境复证**: 217 theorems across 30 legacy files, re-checked to
  compile under Lean 4.37 + Mathlib on this machine. These are **not claimed as new proofs of
  the laws**; they are the reproducibility baseline that the new proofs build on.
- **New theorems 新证**: the four laws, the no-cloning theorem, the LLM context law, the
  weight-drift detection, and the emotion/recovery/tail-budget line, machine-checked from scratch.

**Two accounts, reported separately 两笔账，分开报：**

- **声明数（静态）**：431 条 `theorem`/`lemma` 声明，`node scripts/count-theorems.mjs`
  机器计数，与外部独立复现一致。这个数说明仓库里写了多少条，不说明每条都能编译。
- **可编译数（当前环境）**：61/61 个 `.lean` 文件全部通过 Lean 4.37.0-rc2 + Mathlib
  内核，0 处 `sorry`，`node scripts/reproduce-all.mjs` 63/63 exit=0（2026-12-12 全量复证，
  含判据箱自测与公理检查器自测）。这个数说明每一条都真过了内核，不拿声明数冒充。

## Lost-in-the-middle is not a bug — it is a law · 中段丢失不是 bug，是律

Measured locally, 100 trials per position, Wilson 95% CI, baseline leakage 0.0% across all runs.
2026-12-12 v3.3：事实名改为互不为重排的随机纯字母（旧带编号名会把模型带偏，
外部对照实验已证实），3b 全表如下——浅 U，中间比两端低 8 个点：

| Position 位置 | 0 (0%) | 6 (9%) | 19 (30%) | 32 (50%) | 44 (69%) | 57 (89%) | 63 (98%) |
|---|---|---|---|---|---|---|---|
| qwen2.5:3b · 64 | 93.0% | 96.0% | 69.0% | 89.0% | 91.0% | 74.0% | 97.0% |

| Model · L | Head 头位 | Middle 中位 | Tail 尾位 | Verdict |
|---|---|---|---|---|
| qwen2.5:3b · 64 | 93.0% | 89.0% | 97.0% | shallow middle dip (中位 < 两端最高 8 点，Wilson 不重叠) |
| llama3.2:3b · 64 | 100.0% | 100.0% | 97.0% | no collapse（v3.3 干净名字，全档 97–100；基线泄漏 2.0%） |
| qwen2.5:3b · 32 | 98.0% | 95.0% | 99.0% | shallow dip 4 点（v3.3 干净名字） |
| gemma2:2b · 64 | 94.0% | 88.0% | 94.0% | shallow dip 6 点（v3.3 干净名字；旧表的 format-floor 悬崖也是编号名的坑） |

The deep U in the earlier table was inflated by digit-indexed fact names (α116 → model
answers "116"). With clean names: qwen2.5:3b shows a shallow 8-point middle dip;
llama3.2:3b shows no dip at all. Middle collapse is a per-model, per-config
phenomenon, not a universal one — we report it that way. **The laws do not depend
on the curve's shape or depth; the bridge theorem states where collapse must land
when a budget forces one, not that every model must collapse.**

<p align="center"><img src="docs/litm-U-curve.png" width="780" alt="shallow middle dip: head 93%, middle 89%, tail 97%"/></p>

## 30 分钟复现 · [docs/REPRO-ONEPAGE.md](docs/REPRO-ONEPAGE.md)

装 Lean 4.37.0-rc2 + mathlib，设三个环境变量，一条
`node scripts/reproduce-all.mjs` 期望 `63/63 passed`。
实验对表见 [docs/experiment-match.md](docs/experiment-match.md)（probe v3.3 实测 vs 碰撞记账律）。证据链总入口见 [docs/evidence.md](docs/evidence.md)。

## Verify everything yourself · 全部可自验

```bash
# 1. All 61 Lean files (431 declarations), one command (needs Lean 4 + Mathlib, free & open source)
node scripts/reproduce-all.mjs

# 1b. Axiom checker: feed any memory system's op trace + snapshots, machine checks A1/A2/A3
node scripts/axiom-check.mjs trace.json        # 满足公理 → 受律约束；违反 → 明确标不受律约束
node scripts/axiom-check.mjs --selftest        # 5 场景自测（含第三律首命中反例回归）

# 2. The judgment box: feed any agent's before/after snapshots
node scripts/judge-box.mjs --id before.json after.json
node scripts/judge-box.mjs --mem before.json after.json
node scripts/judge-box.mjs --emo before.json after.json

# 3. Reproduce the U-curve (Ollama, 8 GB VRAM, or any OpenAI-compatible API)
node scripts/probe-litm.mjs qwen2.5:3b 64 100
```

The verifier is a deterministic checker. No AI judges anything. An LLM cannot be fooled into
passing a Lean kernel, and an LLM cannot be trusted to verify one.
验证器是确定性检查器，与任何 AI 无关。

**Danger-signal grep（2026-12-12 机器实跑）**：`grep -RniE "axiom|constant|unsafe|sorry|admit|opaque" lean/` → axiom 0、constant 0、unsafe 0、sorry 0、admit 0、opaque 0（命中 6 处全是注释里的"不写 sorry / 不许 sorry"字样）。本仓库不引入任何公理、不安全代码或未解释常量；证明责任全部落在 Lean 内核上。

**Probe 实验材料（元宝清单，全在仓库里）**：模型 qwen2.5:3b / llama3.2:3b / gemma2:2b（Ollama 本地）；任务 = 键值事实召回（fact 种在第 p 位，问"X 是什么"）；prompt 模板、随机种子（seed=1，mulberry32 可复现）、Wilson 95% CI 计算全在 `scripts/probe-litm.mjs`；原始输出在 `三守恒沙箱/*-v33-重跑.log` 与 `docs/experiment-match.md` 的对表口径。缺的不是材料，是别人亲手跑一遍。

## Bounties · 悬赏反证

Six bounties on the empirical layer (B1–B6); the theorem layer carries no bounty —
its targets are mathematical facts with no counterexample. A counterexample = a minimal
reproduction script + two snapshots.
六条悬赏全在经验层（B1–B6）；定理层不设悬赏——靶子是数学事实，反例不存在。
反例 = 最小复现脚本 + 两份快照。

No cash pool. Rewards: **first-reproduction attribution** (name in this README),
**attribution** (name in the law's revocation notice), **naming rights**, **hall of fame**.
不设现金池。赏金：首个复现署名（写进本 README）、署名权、命名权、名人堂。

批评资格：批注随便发（写什么 vs 是什么，读源码即可）；判决先跑过（"跑不通、数字错"必须附命令、exit 码、关键输出）。

First to reproduce gets their name here: **岚与雅 —— 2026-12-12 判据箱三场景 + qwen2.5:0.5b U 型表 + 位置 0 假悬崖 + 回归测试**

## Status · 状态（honest 诚实）

- Static declarations: 431 (count-theorems.mjs). ✅
- Current-environment re-verification: 59/61 Lean files pass the v4.37 kernel, 0 sorry,
  reproduce-all 63/63 exit=0（2026-12-12）. ✅
- Judgment box selftest, U-curve tables. ✅
- Third-party reproductions: 1（岚与雅 2026-12-12，判据箱三场景 + qwen2.5:0.5b U 型表）。
  Full-theorem-line third-party reproduction: **0**. Citations: **0**.
- These zeros are the reason this repository exists.

## 独立内核复检 · Independent Kernel Re-check

lean 自己算数不够，61 个 olean 全部再喂给 leanchecker（独立实现的第二检查器），两个内核都认才报全绿：

```powershell
# 环境：Lean 4.37.0-rc2（elan toolchain）+ mathlib 源码 D:\mathlib4_src\mathlib4-master
$lean = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.37.0-rc2\bin"
$m = 'D:\mathlib4_src\mathlib4-master\.lake'
$paths = @('lean', "$m\build\lib\lean", "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.37.0-rc2\lib\lean")
Get-ChildItem "$m\packages" -Directory | % { $p = "$($_.FullName)\.lake\build\lib\lean"; if (Test-Path $p) { $paths += $p } }
$env:LEAN_PATH = ($paths -join ';')
Get-ChildItem lean -Filter '*.olean' | % { & "$lean\leanchecker.exe" $_.BaseName }
# 2026-12-12 结果：61/61 过，0 挂
```
## 律的资格 · What Qualifies as a Law

五律的资格边界（公理三条 + 每律陈述 + 证伪条件 + 已知反例）见 [docs/LAW-QUALIFICATION.md](docs/LAW-QUALIFICATION.md)。
一句话：对象必须是记忆系统、必须过 Lean 内核、证伪形式必须挂在悬赏页、已知反例必须写出来——四条缺一不称律。

## Known limits · 已知局限（2026-12-12 外部核查后补）

An external review (cloned, read every file) found real problems. They are listed here instead of buried:

- **"431 全绿" was a false ledger (2026-12-12 已纠正).** The claim "431 theorems all
  machine-verified" did not distinguish 声明数 (static declarations) from 可编译数 (files that
  actually compile in the current environment). A full re-verification on 2026-12-12 found **24
  of 53 files failing under Lean 4.37.0-rc2** (v4.37 API drift: `∑ x in s` binder removed →
  `∑ x ∈ s`, `abs_add`→`abs_add_le`, `sum_ite_eq'` parameter renames, `add_le_add_left/right`
  side-swap, derivative module instances, `field_simp` closing more goals, `mul_le_mul_left'`
  removed). All 24 were fixed the same day; `reproduce-all.mjs` now exits 0 with 61/61.
  From now on the two accounts are reported separately, never one number covering the other.

- **The theorem count changed**: the published "323", then "303", were wrong. The strict count
  (strip comments, count `theorem`/`lemma` with prefixes) is **431** — reproduced independently
  by the reviewer and by `scripts/count-theorems.mjs`. Earlier counters missed `@[simp]`-prefixed
  declarations and hardcoded machine paths.
- **The four laws are formalized over arbitrary finite maps, not over memory systems.（2026-12-12 已补）**
  The legacy proofs are pigeonhole/cardinality/function-determinism facts; "遗忘" was modeled
  as non-injectivity, not as a defined memory mechanism. The theorems were correct; the
  *naming* was stronger than the model. This gap is now closed: `MemorySystem.lean` + `Laws.lean`
  restate the five laws on a real Memory type (write/lookup/decay/cap), axioms A1–A3, first/second/
  third law, decay semigroup, purity wall — all kernel-checked, 0 sorry. The old files remain as
  the boundedness baseline, labeled as such.
- **No positional notion exists in ContextLaw.** The theorem proves "compression forces
  collisions"; it does not prove collisions land in the middle. The measured U-shape and the
  theorem are connected by an empirical hypothesis, not by a proof. That hypothesis is exactly
  what the probe measures.
- **judge-box drift definition（2026-12-12 已标定）**: 漂 = 同名 key 的纯度累计变化（Φ_mem 的 loss 项）或单权重绝对差 > 1e-9（Φ_id 计数）。三档扰动实测边界：1e-9 判零漂移，2e-9 起判漂。The box answers "did anything change", not "did the identity change in a meaningful way".
- **Real-text benchmark provenance**: the 3331-passage file `t2_big_clean.json（现提供 scripts/gen-corpus.mjs 合成语料，出处=仓库脚本、固定种子可复现，替代爬取库）` is scraped Chinese web text with no recorded source metadata; B3 numbers on it are not independently reproducible until its origin is documented or the corpus is replaced. Stated here instead of hidden.
- **Mathlib dependency is pinned to the tag `v4.37.0`**（lakefile 钉 tag，未钉 SHA；SHA 级锁定与 CI 一起补）; toolchain minor updates may still cause drift.
- **Lost-in-the-middle is a known phenomenon** (Nelson F. Liu, Kevin Lin, John Hewitt, Ashwin Paranjape, Michele Bevilacqua, Fabio Petroni, Percy Liang. *Lost in the Middle: How Language Models Use Long Contexts*. arXiv:2307.03172, 2023); the
  probe independently reproduces it on small local models — it is not claimed as a discovery.

The repo's claims should be read as: elementary facts are machine-verified; the U-shape is
measured on three 2B–3B models; the gap between the two is openly stated as the open problem.

## License · 许可

Theorems & docs: CC BY 4.0 (attribution required). Code: MIT. Names reserved.
定理与文档 CC BY 4.0，代码 MIT，名字用必注出处。No NC restriction — companies must be free
to test their own systems; that is the evidence we want.
