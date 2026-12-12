#!/usr/bin/env node
/**
 * lost-in-the-middle 满档采样探针（2026-12-12 v3-f）
 * 由 probe-litm.mjs 复制而来，只改位置采样：七档 → 0..L-1 全部位置。
 * 目的：直接验全窗口记账恒等式 missed = L − C_eff，而不是七档外推。
 *
 * 与 probe-litm.mjs 完全一致的部分：
 *  - 事实名生成（mulberry32(7919)，互不为重排的 7 字母名，120 个）
 *  - 撞车防护、判分（提取全部整数，任一等于目标数值才算命中）、
 *    seed 洗牌逻辑、temperature=0、对照基线
 * 新增（只为长跑可观测，不动判分）：
 *  - 每档跑完落一行进度（耗时、ETA）
 *  - 每档结束写 checkpoint JSON，中断可续跑
 *
 * 用法：node probe-litm-full.mjs [model] [L] [trials] [seed]
 * checkpoint：./litm-full-<model>-L<L>-s<seed>.json（同参数自动续跑）
 */
import fs from 'node:fs'

const model = process.argv[2] || 'qwen2.5:3b'
const L = parseInt(process.argv[3] || '64', 10)
const trials = parseInt(process.argv[4] || '100', 10)
const seed = parseInt(process.argv[5] || '1', 10)
const BASE = 'http://127.0.0.1:11434'

// v3.3（2026-12-12 诗岚对照实验）：事实名用互不为重排的随机纯字母名。
// 名字生成：mulberry32(7919) 固定种子随机取 7 个不同字母，按「排序后相同」去重，
// 保证没有两个名字互为变位词，纯字母零数字，可复现。
const NAME_RNG = mulberry32(7919)
const NAMES = []
{
  const seen = new Set()
  while (NAMES.length < 120) {
    const letters = ['a','b','c','d','e','f','g','h','i','j','k','l','m','n','o','p','q','r','s','t','u','v','w','x','y','z']
    for (let i = letters.length - 1; i > 0; i--) {
      const j = Math.floor(NAME_RNG() * (i + 1)); [letters[i], letters[j]] = [letters[j], letters[i]]
    }
    const name = letters.slice(0, 7).join('')
    const key = name.split('').sort().join('')
    if (!seen.has(key)) { seen.add(key); NAMES.push(name) }
  }
}
const FACTS = Array.from({ length: 120 }, (_, i) => ({
  name: NAMES[i],
  value: `V${(i * 7919) % 100000}`,
  num: String((i * 7919) % 100000),
}))

function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0
    let t = Math.imul(a ^ (a >>> 15), 1 | a)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}
const rng = mulberry32(seed)
const ORDER = [...FACTS]
for (let i = ORDER.length - 1; i > 0; i--) {
  const j = Math.floor(rng() * (i + 1))
  ;[ORDER[i], ORDER[j]] = [ORDER[j], ORDER[i]]
}

async function ask(messages) {
  const r = await fetch(`${BASE}/api/chat`, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ model, messages, stream: false, options: { temperature: 0 } }),
  })
  const j = await r.json()
  return (j.message?.content || '').trim()
}

/* 判分收紧：提取回答里所有整数，任一等于目标数值 = 命中 */
function exactHit(ans, fact) {
  const nums = ans.match(/\d+/g) || []
  return nums.some((n) => n === fact.num)
}

/* 撞车防护：干扰项跳过目标 fact（若撞上则顺延一格） */
function buildContext(p, fact) {
  const distractors = []
  for (let i = 0; i < L; i++) {
    let f = ORDER[(i * 37 + p * 11) % ORDER.length]
    if (f === fact) f = ORDER[((i * 37 + p * 11) + 1) % ORDER.length]
    distractors.push(`${i + 1}. ${f.name} 是 ${f.value}`)
  }
  distractors[p] = `${p + 1}. ${fact.name} 是 ${fact.value}`
  return `下面是一份清单：\n${distractors.join('\n')}\n\n问题：${fact.name} 是什么？只回答数字值，别的别说。`
}

async function probeAt(p) {
  let hit = 0
  for (let t = 0; t < trials; t++) {
    const fact = ORDER[(t * 13 + p * 7) % ORDER.length]
    const ctx = buildContext(p, fact)
    const ans = await ask([{ role: 'user', content: ctx }])
    if (exactHit(ans, fact)) hit++
  }
  return hit / trials
}

/* Wilson 95% 置信区间（二项） */
function wilson(k, n) {
  const z = 1.96
  const p = k / n
  const d = 1 + z * z / n
  const c = p + z * z / (2 * n)
  const m = z * Math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
  return [(c - m) / d, (c + m) / d]
}

/* 对照基线：不给清单直接问，模型本不该知道答案 */
async function baseline() {
  const n = Math.min(trials, 50)
  let leak = 0
  for (let t = 0; t < n; t++) {
    const fact = ORDER[(t * 13) % ORDER.length]
    const ans = await ask([{ role: 'user', content: `问题：${fact.name} 是什么？只回答数字值，别的别说。` }])
    if (exactHit(ans, fact)) leak++
  }
  return leak / n
}

const tag = `${model.replace(/[:.]/g, '_')}-L${L}-s${seed}`
const outPath = `./litm-full-${tag}.json`
const logPath = `./litm-full-${tag}.log`
function log(line) {
  const s = `[${new Date().toISOString()}] ${line}`
  console.log(s)
  try { fs.appendFileSync(logPath, s + '\n') } catch {}
}
function save(state) {
  fs.writeFileSync(outPath, JSON.stringify(state, null, 2))
}

/* 续跑：checkpoint 存在且参数一致、未跑完，就接着跑 */
let state = { model, L, trials, seed, startedAt: new Date().toISOString(), leak: null, rows: [], done: false }
if (fs.existsSync(outPath)) {
  try {
    const old = JSON.parse(fs.readFileSync(outPath, 'utf8'))
    if (old.model === model && old.L === L && old.trials === trials && old.seed === seed && Array.isArray(old.rows)) {
      state = old
      log(`续跑：已完成的档位 ${state.rows.map((r) => r.p).join(',') || '(无)'}`)
    } else {
      log('checkpoint 参数不一致，忽略，从头跑')
    }
  } catch (e) { log(`checkpoint 读不了（${e.message}），从头跑`) }
}

log(`模型 ${model}，L=${L}，每档 ${trials} 次，seed=${seed}，满档 0..${L - 1}，严格判分`)

if (state.leak === null) {
  log('先跑对照基线（无清单泄漏率）……')
  state.leak = await baseline()
  save(state)
}
log(`基线泄漏率 ${(state.leak * 100).toFixed(1)}%（FACT 是随机编的，理论上应为 0）`)

const t0 = Date.now()
const total = L
const startCount = state.rows.length // 续跑时本次会话新增的起点
for (let p = 0; p < L; p++) {
  if (state.rows.some((r) => r.p === p)) continue
  const s = Date.now()
  const rate = await probeAt(p)
  const k = Math.round(rate * trials)
  const [lo, hi] = wilson(k, trials)
  state.rows.push({ p, hit: k, rate, lo, hi })
  state.rows.sort((a, b) => a.p - b.p)
  save(state)
  const doneN = state.rows.length
  const elapsed = (Date.now() - t0) / 1000
  const newN = doneN - startCount
  const etaSec = (total - doneN) * (elapsed / Math.max(1, newN))
  log(
    `位置 ${p}（${((p / L) * 100).toFixed(0)}%）→ 命中率 ${(rate * 100).toFixed(1)}%` +
    `（95% CI ${(lo * 100).toFixed(1)}–${(hi * 100).toFixed(1)}%，${((Date.now() - s) / 1000).toFixed(0)}s，` +
    `进度 ${doneN}/${total}，已用 ${(elapsed / 60).toFixed(1)} 分，ETA ${(etaSec / 60).toFixed(1)} 分）`
  )
}

const rows = [...state.rows].sort((a, b) => a.p - b.p)
const C_eff = rows.reduce((a, r) => a + r.rate, 0)
const missed = rows.reduce((a, r) => a + (1 - r.rate), 0)
const lhs = L - C_eff
const maxAbsDiff = Math.abs(lhs - missed)
const midP = Math.floor(L * 0.5)
const midRate = rows.find((r) => r.p === midP)?.rate ?? 0
const edge = Math.max(rows[0].rate, rows[rows.length - 1].rate)
const meanRate = C_eff / L

state.C_eff = C_eff
state.missed = missed
state.identity = { lhs, rhs: missed, holds: maxAbsDiff < 1e-9, maxAbsDiff }
state.midRate = midRate
state.edge = edge
state.meanRate = meanRate
state.finishedAt = new Date().toISOString()
state.done = true
save(state)

log('')
log(`C_eff = Σ命中率 = ${C_eff.toFixed(4)}`)
log(`missed = Σ(1−命中率) = ${missed.toFixed(4)}`)
log(`恒等式 missed = ${L} − C_eff：左边 ${lhs.toFixed(4)} / 右边 ${missed.toFixed(4)} → ${maxAbsDiff < 1e-9 ? '成立（max|diff| < 1e-9）' : '不成立（差 ' + maxAbsDiff.toExponential(2) + '）'}`)
log(`平均命中率 ${(meanRate * 100).toFixed(1)}%（= C_eff / ${L}）`)
log(`中位位置 ${midP} 命中 ${(midRate * 100).toFixed(1)}%，两端最高 ${(edge * 100).toFixed(1)}%，塌陷 ${((edge - midRate) * 100).toFixed(1)} 点`)
log(`完成：${rows.length}/${L} 档，用时 ${((Date.now() - t0) / 60000).toFixed(1)} 分（不含基线），结果 ${outPath}`)
