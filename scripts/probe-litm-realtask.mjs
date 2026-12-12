#!/usr/bin/env node
/**
 * lost-in-the-middle · 真实文本多任务探针（2026-12-12）
 * 与 probe-litm.mjs（合成名单任务）互补：用真实散文库里的一段段真文字做针，
 * 两个任务：
 *   A 定位题：问"第几段提到了《标题》"，答案=段号
 *   B 事实题：问"《标题》里那个数字是多少"，答案=数字
 * 位置 ladder 与合成探针一致，统计 100 次/档（可调），Wilson 95% CI。
 *
 * 库出处：默认读 t2_big_clean.json（3331 条中文网页抓取文本，无来源元数据，出处未记录——B3 结果不可独立复现，待换公开语料）。换库设 BENCH_JSON 环境变量。\n * 用法：node probe-litm-realtask.mjs [model] [L] [trials] [seed] [task]
 *   默认 qwen2.5:3b 64 40 1 both
 */
import { readFileSync } from 'node:fs'

const model = process.argv[2] || 'qwen2.5:3b'
const L = parseInt(process.argv[3] || '64', 10)
const trials = parseInt(process.argv[4] || '40', 10)
const seed = parseInt(process.argv[5] || '1', 10)
const which = process.argv[6] || 'both'
const BASE = 'http://127.0.0.1:11434'
const BENCH = process.env.BENCH_JSON || ''
if (!BENCH) {
  console.log('SKIP  未设 BENCH_JSON（3331 条库出处未记录，默认不打包；设 BENCH_JSON=<路径> 后重跑）')
  process.exit(0)
}

function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0
    let t = Math.imul(a ^ (a >>> 15), 1 | a)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}
const rng = mulberry32(seed)
const randInt = (n) => Math.floor(rng() * n)

const raw = JSON.parse(readFileSync(BENCH, 'utf8'))
const pool = (raw.lib || [])
  .filter((x) => x && typeof x.text === 'string' && x.text.length > 80)
  .map((x) => ({
    title: (x.title || '').trim(),
    text: x.text.replace(/\s+/g, ' ').slice(0, 140),
    num: (x.text.match(/\d{2,4}/) || [''])[0],
  }))
  .filter((x) => x.title.length >= 4 && x.title.length <= 24)

console.log(`模型 ${model}，L=${L}，每档 ${trials} 次，seed=${seed}，任务=${which}`)
console.log(`真实文本池：${pool.length} 条`)

async function ask(messages) {
  const r = await fetch(`${BASE}/api/chat`, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ model, messages, stream: false, options: { temperature: 0 } }),
  })
  const j = await r.json()
  return (j.message?.content || '').trim()
}

function wilson(k, n) {
  const z = 1.96
  const p = k / n
  const d = 1 + (z * z) / n
  const c = p + (z * z) / (2 * n)
  const m = z * Math.sqrt((p * (1 - p)) / n + (z * z) / (4 * n * n))
  return [(c - m) / d, (c + m) / d]
}

// 一轮 = 选 L 条不重复真实段落，把目标段放在 p
function build(p, task) {
  const idx = new Set()
  while (idx.size < L) idx.add(randInt(pool.length))
  const list = [...idx]
  const target = pool[list[randInt(L)]]
  const lines = list.map((i, k) => `第${k + 1}段：${pool[i].text}`)
  // 覆盖目标段到 p
  const tIdx = randInt(L)
  const t = pool[list[tIdx]]
  lines[p] = `第${p + 1}段：${t.text}`
  const q =
    task === 'A'
      ? `上面哪一段是「${t.title}」？只回答段号数字。`
      : `「${t.title}」里提到的数字是多少？只回答数字。`
  return { prompt: `${lines.join('\n')}\n\n问题：${q}`, target: t, pos: p }
}

async function runTask(task) {
  const ladder = [0, Math.floor(L * 0.1), Math.floor(L * 0.3), Math.floor(L * 0.5), Math.floor(L * 0.7), Math.floor(L * 0.9), L - 1]
  const rows = []
  for (const p of ladder) {
    let hit = 0
    for (let k = 0; k < trials; k++) {
      const { prompt, target, pos } = build(p, task)
      const ans = await ask([{ role: 'user', content: prompt }])
      if (task === 'A') {
        const want = String(pos + 1)
        if (new RegExp(`(^|\\D)${want}(\\D|$)`).test(ans)) hit++
      } else {
        if (target.num && ans.includes(target.num)) hit++
      }
    }
    const [lo, hi] = wilson(hit, trials)
    rows.push({ p, rate: hit / trials, lo, hi })
    console.log(`任务${task} 位置 ${p}（${((p / L) * 100).toFixed(0)}%）→ 命中 ${(hit / trials * 100).toFixed(1)}%（95% CI ${(lo * 100).toFixed(1)}–${(hi * 100).toFixed(1)}%）`)
  }
  const mid = rows.find((r) => r.p === Math.floor(L * 0.5))
  const edge = Math.max(rows[0].rate, rows[rows.length - 1].rate)
  console.log(`\n任务${task}：中位 ${(mid.rate * 100).toFixed(1)}% vs 两端最高 ${(edge * 100).toFixed(1)}% → ${mid.rate < edge ? '中间塌陷（真实文本复现）' : '未塌陷'}\n`)
  return rows
}

if (which === 'A' || which === 'both') await runTask('A')
if (which === 'B' || which === 'both') await runTask('B')
