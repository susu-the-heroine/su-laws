#!/usr/bin/env node
/**
 * lost-in-the-middle 真模型 U 型曲线探针（2026-12-12 v3）
 * 本地 Ollama，真注意力模型测：固定上下文 L，事实种在第 p 位，问"X 是什么"，统计命中率随 p 变化。
 *
 * v3 修（外部核查后）：
 *  - seed 参数（mulberry32 洗牌，同 seed 跨机可复现）
 *  - 撞车防护：干扰项永远不用目标 fact
 *  - 判分收紧：从回答里提取全部整数，任一等于目标数值才算命中（不再用 includes 子串）
 *
 * 用法：node probe-litm.mjs [model] [L] [trials] [seed]
 */
const model = process.argv[2] || 'qwen2.5:3b'
const L = parseInt(process.argv[3] || '64', 10)
const trials = parseInt(process.argv[4] || '100', 10)
const seed = parseInt(process.argv[5] || '1', 10)
const BASE = 'http://127.0.0.1:11434'

// v3.3（2026-12-12 诗岚对照实验）：事实名用互不为重排的随机纯字母名。
// v3.2 的 susuxia 变位词：120 个名字共享同一组字母，弱模型认不出行与行，
// 整条曲线被压成 0–25% 噪声（对照结论，位置 44 还出 0.0%）。
// 名字生成：mulberry32(7919) 固定种子随机取 7 个不同字母，按「排序后相同」去重，
// 保证没有两个名字互为变位词，纯字母零数字，可复现。
// susuxia 品牌不进事实名，保留在输出行、文件头与水印。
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

console.log(`模型 ${model}，L=${L}，每档 ${trials} 次，seed=${seed}，严格判分`)
console.log('先跑对照基线（无清单泄漏率）……')
const leak = await baseline()
console.log(`基线泄漏率 ${(leak * 100).toFixed(1)}%（FACT 是随机编的，理论上应为 0）`)
const rows = []
const posLadder = [0, Math.floor(L * 0.1), Math.floor(L * 0.3), Math.floor(L * 0.5), Math.floor(L * 0.7), Math.floor(L * 0.9), L - 1]
for (const p of posLadder) {
  const r = await probeAt(p)
  const [lo, hi] = wilson(Math.round(r * trials), trials)
  rows.push({ p, rate: r, lo, hi })
  console.log(`位置 ${p}（${(p / L * 100).toFixed(0)}%）→ 命中率 ${(r * 100).toFixed(1)}%（95% CI ${(lo * 100).toFixed(1)}–${(hi * 100).toFixed(1)}%）`)
}
const mid = rows.find((r) => r.p === Math.floor(L * 0.5))
const edge = Math.max(rows[0].rate, rows[rows.length - 1].rate)
console.log(`\nU 型判据：中位命中 ${(mid.rate * 100).toFixed(1)}% vs 两端最高 ${(edge * 100).toFixed(1)}% → ${mid.rate < edge ? '中间塌陷（lost-in-the-middle 复现）' : '未塌陷'}`)
