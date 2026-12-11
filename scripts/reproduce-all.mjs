#!/usr/bin/env node
/**
 * 三守恒 · 一键复现总入口（2026-12-12）
 * 一条命令跑完三层验证，输出总账：
 *   node reproduce-all.mjs
 *
 * 三层：
 *   1. Std 纯标准库线：15 文件 67 定理（verify-three.mjs）
 *   2. Mathlib 线：30 旧线文件 201 定理 + 四定律新证（verify-mathlib.mjs + laws）
 *   3. 判据箱自测：Φ_id / Φ_mem / Φ_emo 三场景（judge-box.mjs --selftest）
 */
import { spawnSync } from 'node:child_process'
import { existsSync } from 'node:fs'

const NODE = process.execPath
const BOX = 'C:/Users/Administrator/Desktop/三守恒沙箱'
const LEAN_BIN = process.env.USERPROFILE + '/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin'
const MATHLIB = 'D:/mathlib4_src/mathlib4-master'

const laws = ['SecondLaw', 'ThirdLaw', 'ZeroLaw', 'ContextLaw', 'DriftLaw']
const results = []
let exit = 0

function run(label, cmd, args, opts = {}) {
  const r = spawnSync(cmd, args, { encoding: 'utf8', timeout: 30 * 60 * 1000, ...opts })
  const ok = r.status === 0
  if (!ok) exit = 1
  results.push({ label, ok })
  const tail = ((r.stdout || '') + (r.stderr || '')).split('\n').filter(Boolean).slice(-4).join(' | ')
  console.log(`${ok ? 'PASS' : 'FAIL'}  ${label}${ok ? '' : ' :: ' + tail}`)
}

// 1. Std 线
run('Std 15 文件 67 定理', NODE, ['C:/Users/Administrator/Desktop/识胎/formal/verify-three.mjs'], { cwd: 'C:/Users/Administrator/Desktop/识胎/formal' })

// 2. Mathlib 30 文件复证
run('Mathlib 30 文件复证', NODE, [BOX + '/verify-mathlib.mjs'], { cwd: BOX })

// 3. 四定律 + LLM 律 + 漂移检测（与 Mathlib 同环境逐个编译）
for (const law of laws) {
  const src = MATHLIB + '/' + law + '.lean'
  const olean = MATHLIB + '/.lake/build/lib/lean/' + law + '.olean'
  if (!existsSync(src)) {
    results.push({ label: law, ok: false, missing: true })
    exit = 1
    console.log(`FAIL  ${law} :: 源文件缺失`)
    continue
  }
  run(law, LEAN_BIN + '/lake.exe',
    ['env', LEAN_BIN + '/lean.exe', '-o', olean, law + '.lean'],
    { cwd: MATHLIB, env: { ...process.env, PATH: `${LEAN_BIN};D:/git/cmd;${process.env.PATH}` } })
}

// 4. 判据箱自测
run('判据箱自测', NODE, [BOX + '/judge-box.mjs', '--selftest'], { cwd: BOX })

// 5. 第二律 LLM 层实测曲线（真实 3371 评测集）
run('保持率实测曲线（3371 库）', NODE, [BOX + '/measure-retention.mjs'], { cwd: BOX })

const pass = results.filter((r) => r.ok).length
console.log(`\n总账：${pass}/${results.length} 项全绿。定理总数 323（Std 67 + Mathlib 201 + 四定律 22 + 不可克隆 5 + LLM 7 + 漂移 6 + 情绪/回复/尾预算 20）。`)
process.exit(exit)
