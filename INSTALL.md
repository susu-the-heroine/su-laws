# INSTALL / 安装与复现

## What you need · 需要什么

| Layer | Requirement | Time |
|---|---|---|
| Judgment box 判据箱 | Node.js ≥ 18 | instant 即时 |
| Retention curve 保持率曲线 | Node.js + benchmark JSON (contact author) | minutes |
| U-curve probe U 型探针 | Ollama + qwen2.5:3b (~1.9 GB) or any OpenAI-compatible API | ~90 min for 100 trials × 7 |
| Lean theorems 定理 | Lean 4 + Mathlib (free, open source) | ~30 min setup |

## Lean toolchain (one time) · Lean 环境（一次性）

```bash
# Linux/macOS
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
# Windows: install elan from https://leanprover-community.github.io/elan/ (no admin needed)

# create a project that fetches Mathlib
lake new su-laws math && cd su-laws
lake update   # pulls Mathlib (~1 GB, cached)

# point this repo's files at it
cp /path/to/su-laws-repo/lean/*.lean .   # Windows: copy instead of cp
lake env lean Core.lean                  # spot check one file
```

Then run the whole thing:

```bash
node scripts/reproduce-all.mjs           # from the repo root
```

Notes:
- The verifier is the Lean kernel. No AI is involved in checking. A proof either typechecks or it does not.
- `lake env lean X.lean` compiles each file against the fetched Mathlib; files in `lean/` import each other by name.
- If your `lean`/`lake` are not on PATH, set `LEAN_BIN` and `LAKE_BIN` environment variables.

## U-curve probe · U 型探针

```bash
ollama pull qwen2.5:3b
node scripts/probe-litm.mjs qwen2.5:3b 64 100
```

Output: per-position hit rates with Wilson 95% CIs, a no-context baseline leakage check,
and the U-shape verdict. Results in this repo: `results/litm-L64.txt`, `results/litm-L32.txt`.

## Judgment box · 判据箱

```bash
node scripts/judge-box.mjs --id before.json after.json
node scripts/judge-box.mjs --mem before.json after.json
node scripts/judge-box.mjs --emo before.json after.json
```

## Contact · 联系

Author: Shengjie Su (苏圣杰) · 3183921318@qq.com
Bounties & refutations: see BOUNTY.md
