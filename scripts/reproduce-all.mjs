#!/usr/bin/env node
/**
 * Su's Laws — one-command reproduction (repo-local paths).
 * Run from the repository root:
 *   node scripts/reproduce-all.mjs
 *
 * Layers:
 *   1-3. Lean theorem files in lean/ (Std-only files + Mathlib-line files + the five law files).
 *        Requires Lean 4 + Mathlib; see INSTALL.md. Set LEAN_BIN/LAKE_BIN if not on PATH.
 *   4. Judgment box self-test (Node only).
 *   5. Retention measurement on the 3371-item benchmark (Node only, optional: set BENCH_JSON).
 */
import { spawnSync } from 'node:child_process'
import { existsSync, readdirSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { dirname, join } from 'node:path'

const ROOT = dirname(dirname(fileURLToPath(import.meta.url)))
const results = []
let exit = 0

function run(label, cmd, args, opts = {}) {
  const r = spawnSync(cmd, args, { encoding: 'utf8', timeout: 30 * 60 * 1000, ...opts })
  const ok = r.status === 0
  if (!ok) exit = 1
  results.push({ label, ok })
  const tail = ((r.stdout || '') + (r.stderr || '')).split('\n').filter(Boolean).slice(-3).join(' | ')
  console.log(`${ok ? 'PASS' : 'FAIL'}  ${label}${ok ? '' : ' :: ' + tail}`)
}

const LEAN = process.env.LEAN_BIN || 'lean'
const LAKE = process.env.LAKE_BIN || 'lake'
const leanDir = join(ROOT, 'lean')
// 离线/被墙机器：设 MATHLIB_DIR=<已装好 Mathlib 的源码目录>，
// 用它的 lake 环境编译（repo 自带 lakefile 需要联网拉 Mathlib，那一步在此类机器上不可用）。
const MATHLIB_DIR = process.env.MATHLIB_DIR || ''
const lakeCwd = MATHLIB_DIR || ROOT

// 编译 lean/ 下全部 50 个文件：按已知依赖序先排（Std 线 → Mathlib 30 文件 → 五律），
// 其余未列出的文件排在后面。全部编译，一个不漏（2026-12-12 外部核查后补全）。
const knownOrder = [
  'Core', 'Pigeonhole', 'MemoryStructure', 'MemoryClarity', 'MemoryPurity',
  'MemoryForget', 'MemoryInterf', 'MemoryTail', 'EmotionCarrier', 'EmotionConverge',
  'EmotionRecover', 'EmotionRecoverContinuous', 'EmotionQuotient', 'EmotionTrajectory',
  'CarrierChain',
  'Pinsker', 'SecondOrder', 'CouplingLaw', 'Defect', 'EmotionLaw', 'Gibbs', 'Horizon', 'Invariant',
  'KLetter', 'LambdaLaw', 'MemoryLaw', 'Noise',
  'O3Concentration', 'O4Concentration', 'O5Assembly', 'O6Concentration', 'O7Concentration',
  'O8Concentration', 'O9Concentration', 'O10Concentration', 'O11Concentration',
  'O12Multistep', 'O13Multistep', 'O14Coarsening', 'O15Limit', 'O16Kernel',
  'O17Cauchy', 'O18RelaxedBridge', 'O19RealKernel', 'O20Convergence',
  'FirstLaw',
  'SecondLaw', 'ThirdLaw', 'ZeroLaw', 'ContextLaw', 'DriftLaw', 'MiddleBridge',
  'MemorySystem', 'Laws', 'AttentionBridge', 'NoCloning', 'SharpOne', 'SharpFour', 'SharpFive', 'SharpSix', 'SharpSeven', 'Tightness', 'ReachableLaw', 'RoundLaw',
]
const onDisk = readdirSync(leanDir).filter((f) => f.endsWith('.lean')).map((f) => f.replace(/\.lean$/, ''))
const order = [...knownOrder.filter((n) => onDisk.includes(n)), ...onDisk.filter((n) => !knownOrder.includes(n))]
console.log(`lean/ 文件 ${order.length} 个，逐个编译`)
for (const name of order) {
  const src = join(leanDir, name + '.lean')
  if (!existsSync(src)) {
    results.push({ label: name, ok: false })
    exit = 1
    console.log(`FAIL  lean/${name} :: missing`)
    continue
  }
  if (MATHLIB_DIR) {
    // 离线通道：-R 定模块根、-o 出 olean 供兄弟文件 import，LEAN_PATH 让 import 找到它们
    const olean = src.replace(/\.lean$/, '.olean')
    run('lean/' + name, LAKE, ['env', LEAN, '-R', leanDir, '-o', olean, src],
      { cwd: lakeCwd, env: { ...process.env, LEAN_PATH: leanDir } })
  } else {
    run('lean/' + name, LAKE, ['env', LEAN, src], { cwd: lakeCwd })
  }
}

// Judgment box self-test
run('judge-box selftest', process.execPath, [join(ROOT, 'scripts', 'judge-box.mjs'), '--selftest'], { cwd: ROOT })

// Axiom checker self-test（公理三判定 + 已知反例回归）
run('axiom-check selftest', process.execPath, [join(ROOT, 'scripts', 'axiom-check.mjs'), '--selftest'], { cwd: ROOT })

// Retention measurement (optional, needs the benchmark JSON)
const bench = process.env.BENCH_JSON || ''
if (bench && existsSync(bench)) {
  run('retention curve', process.execPath, [join(ROOT, 'scripts', 'measure-retention.mjs')], { cwd: ROOT })
} else {
  console.log('SKIP  retention curve :: set BENCH_JSON to the 3371-item benchmark path')
}

const pass = results.filter((r) => r.ok).length
const leanCount = results.filter((r) => r.label.startsWith('lean/')).length
console.log(`\n${pass}/${results.length} passed`)
console.log(`组成：lean 文件 ${leanCount} 项 + judge-box 自测 1 项 + axiom-check 自测 1 项 = ${results.length} 项`)
process.exit(exit)
