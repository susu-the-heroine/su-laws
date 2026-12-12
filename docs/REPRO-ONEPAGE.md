# 一页纸复现指南 · Reproduce in 30 Minutes

跑一遍，三守恒定律仓库的全部机器验证在你机器上重放。三样东西：64 个 Lean 文件、判据箱、公理检查器。期望输出写死在每一步后面，对不上就是复现失败。

> 注意：本仓库**不是 lake 包**，没有 lakefile，`lake build` 会直接报错——正确的入口是下面的 `node scripts/reproduce-all.mjs`，它逐个调用 Lean 内核。

## 1. 装工具（一次性，约 10 分钟）

- Lean 4 工具链：<https://leanprover-community.github.io/get_started.html>，用 elan 装。
- mathlib 源码：`git clone https://github.com/leanprover-community/mathlib4.git`（master 分支即可；本仓库当前验证环境是 leanprover--lean4---v4.37.0-rc2）。
- 装完确认：`lean --version` 输出 `Lean (version 4.37.0-rc2, ...)`。
- Node.js ≥ 18（跑脚本用）。

## 2. 设环境变量（PowerShell，每开新窗口跑一次）

```powershell
$lean = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.37.0-rc2\bin"
$env:LEAN_BIN = "$lean\lean.exe"
$env:LAKE_BIN = "$lean\lake.exe"
$env:MATHLIB_DIR = "D:\mathlib4_src\mathlib4-master"   # 改成你自己的 mathlib 源码路径
$env:PATH = "$lean;$env:PATH"
```

## 3. 全量复证（核心一步，约 5–20 分钟）

```powershell
cd <本仓库>
node scripts/reproduce-all.mjs
```

期望输出：每一行 `PASS`，最后一行 `66/66 passed`。任何一个 FAIL 都是真失败。

## 4. 判据箱自测（判定漂移的机器）

```powershell
node scripts/judge-box.mjs --selftest
```

期望输出：4 个场景报告，每份结尾一行 `律挂钩: Φ_id → Laws.zero_law ...`，最后一行 `律挂钩审计: PASS`。

## 5. 公理检查器自测（判定"受不受律约束"的机器）

```powershell
node scripts/axiom-check.mjs --selftest
```

期望输出：5 个场景 `PASS`，最后一行 `axiom-check selftest 5/5 通过`。其中场景 5 是第三律首命中形式反例的回归——它必须判"受律约束"（max 形式不受那个反例影响）。

## 6. 独立内核复检（可选，防 Lean 内核自带洞）

```powershell
$m = "$env:MATHLIB_DIR\.lake"
$paths = @('lean', "$m\build\lib\lean", "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.37.0-rc2\lib\lean")
Get-ChildItem "$m\packages" -Directory | % { $p = "$($_.FullName)\.lake\build\lib\lean"; if (Test-Path $p) { $paths += $p } }
$env:LEAN_PATH = ($paths -join ';')
Get-ChildItem lean -Filter '*.olean' | % { & "$lean\leanchecker.exe" $_.BaseName }
```

期望输出：无输出（leanchecker 静默通过）。有任何一行 "found a problem" 都是真失败。注意：oleans 需要先跑过一遍 lean 编译（reproduce-all 会产）。

## 7. CI 在跑什么（每次提交都有机器验证）

两份配置，同一套判据：

- GitHub Actions：[`.github/workflows/verify.yml`](../.github/workflows/verify.yml)
- Gitee Go：[`.gitee/workflows/verify.yml`](../.gitee/workflows/verify.yml)

**轻量 job（每次 push / PR 必跑，十秒级）** —— 不经 Lean，纯 Node，三步：

1. `node scripts/count-theorems.mjs` → 断言结尾 `文件 59 个`、`声明合计 475`，且表里恰好 59 行。
2. `node scripts/judge-box.mjs --selftest` → 断言 4 个场景全在，场景 1 判 `还是它（零漂移）`、场景 2/3/4 判 `漂了`，4 份报告都带律挂钩行，末行 `律挂钩审计: PASS`。
3. `node scripts/axiom-check.mjs --selftest` → 断言 5 行 `PASS`，场景 5 的反例回归必须在，末行 `axiom-check selftest 5/5 通过`。

重型 job（Lean 全量编译）**不挂在 push 上**：GitHub 侧只在每周一定时（UTC 03:17）和手动 `workflow_dispatch` 触发。原因写在配置里：首次要几十分钟——先 `lake exe cache get` 拉 mathlib 预编译缓存（约 1–2 GB），再把 `lean/` 下 59 个文件逐个交给 Lean 内核。那个 job 用 `elan` 钉到 `lean-toolchain` 里的 4.37.0-rc2，`MATHLIB_DIR` 指向克隆的 mathlib，最后跑 `node scripts/reproduce-all.mjs`，判据是末行 `66/66 passed` 且日志里没有 `FAIL`（59 个文件 + 两个自测 = 64 项）。不是 `lake build`——本仓库不是 lake 包，见本文开头。

Gitee 侧只有轻量 job 落地：云端构建节点顶不住 mathlib 缓存和几十分钟编译，重型要走自建主机组，配置文件的注释段落里写了挂法。

**这两条流水线跟本机复现的关系**：CI 用的是同一批脚本、同一批判据，所以你在本机 `node scripts/reproduce-all.mjs` 看到的数字，应该和重型 job 日志里的一致。对不上就是有一边在说谎，开 Issue 贴日志。

## 对不上怎么办

- 输出对不上 → 开 Issue，贴完整命令、exit 码、关键输出数字三样，缺一样不算跑过。
- 环境版本不同 → 报出你的 `lean --version` 和 mathlib commit，我们按版本查。

## 复现后你能干什么

- 拿任意两份快照喂判据箱：`node scripts/judge-box.mjs --id before.json after.json`
- 拿任意系统操作轨迹喂公理检查器：`node scripts/axiom-check.mjs trace.json`
- 五律、注意力桥、不可克隆下界、碰撞记账律全部在 `lean/` 下，声明计数 `node scripts/count-theorems.mjs`。
