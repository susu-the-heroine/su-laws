# INSTALL / 安装与复现

## What you need · 需要什么

| Layer | Requirement | Time |
|---|---|---|
| Judgment box 判据箱 | Node.js ≥ 18 | instant 即时 |
| Retention curve 保持率曲线 | Node.js + benchmark JSON（设 BENCH_JSON） | minutes |
| U-curve probe U 型探针 | Ollama + qwen2.5:3b (~1.9 GB) or any OpenAI-compatible API | ~90 min for 100 trials × 7 |
| Lean theorems 定理 | Lean 4 v4.37.0-rc2 + Mathlib（免费开源） | ~30 min setup |

## 干净 clone 复现（2026-12-12 起，仓库自带 lean-toolchain 与 lakefile.lean）

```bash
git clone https://gitee.com/susu-the-heroine/su-laws
cd su-laws

# 1. 装 elan（Lean 版本管理器，会按 lean-toolchain 装 v4.37.0-rc2）
#    Windows: https://leanprover-community.github.io/elan/ （无需管理员）
#    Linux/macOS: curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# 2. 拉 Mathlib 依赖与预编译缓存（约 1 GB，lakefile.lean 已锁定版本）
lake exe cache get

# 3. 一键复现：逐个文件交给 Lean 内核编译 + 判据箱自测
node scripts/reproduce-all.mjs
```

判据：50+ 文件全部 PASS，末尾 0 处未证占位。Lean 内核是唯一裁判，与任何 AI 无关。

如果 `lean`/`lake` 不在 PATH，设 `LEAN_BIN`、`LAKE_BIN` 环境变量指向 elan 安装目录下的可执行文件。

离线/被墙机器：`lake exe cache get` 拉不动 Mathlib 时，改用本地已装好的 Mathlib 源码目录：

```bash
# 设 MATHLIB_DIR 指向本地 Mathlib 仓库（含已构建缓存），reproduce-all 会用它的 lake 环境编译
export MATHLIB_DIR=/path/to/mathlib4   # Windows PowerShell: $env:MATHLIB_DIR='D:\mathlib4'
node scripts/reproduce-all.mjs
```

## U-curve probe · U 型探针

```bash
ollama pull qwen2.5:3b
node scripts/probe-litm.mjs qwen2.5:3b 64 100
```

输出：7 个位置的命中率、Wilson 95% 置信区间、无上下文基线泄漏率、U 型判决。
仓库结果：`results/` 下各模型各窗口的原始表。

## Judgment box · 判据箱

```bash
node scripts/judge-box.mjs --id before.json after.json
node scripts/judge-box.mjs --mem before.json after.json
node scripts/judge-box.mjs --emo before.json after.json
node scripts/judge-box.mjs --selftest   # 自测三场景
```

漂的定义：同名 key 的纯度累计变化（Φ_mem loss）或 Φ 值变化超阈值，或 after 中同 key 重复（合并见证）。阈值当前 1e-9，未标定。

## Contact · 联系

Author: Shengjie Su (苏圣杰) · 3183921318@qq.com
Bounties & refutations: see BOUNTY.md
