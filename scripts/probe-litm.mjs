#!/usr/bin/env node
/**
 * lost-in-the-middle 真模型 U 型曲线探针（2026-12-12）
 * 用本地 Ollama（默认 http://127.0.0.1:11434）在真注意力模型上测：
 * 固定上下文长度 L，把一条"事实"种在第 p 个位置，问模型"X 是什么"，
 * 统计命中率随 p 的变化——第二律预测：中间塌陷（U 型底），且随 L 加深。
 *
 * 用法：node probe-litm.mjs [model] [L] [trials]
 * 默认 model=qwen2.5:3b，L=64，trials=40（每个 p 档）
 */
const model = process.argv[2] || 'qwen2.5:3b'
const L = parseInt(process.argv[3] || '64', 10)
const trials = parseInt(process.argv[4] || '100', 10)
const BASE = 'http://127.0.0.1:11434'

const FACTS = Array.from({ length: 120 }, (_, i) => ({
  name: `α${i}`,
  value: `V${(i * 7919) % 100000}`,
}))

async function ask(messages) {
  const r = await fetch(`${BASE}/api/chat`, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ model, messages, stream: false, options: { temperature: 0 } }),
  })
  const j = await r.json()
  return (j.message?.content || '').trim()
}

function buildContext(p, fact) {
  const distractors = []
  for (let i = 0; i < L; i++) {
    const f = FACTS[(i * 37 + p * 11) % FACTS.length]
    distractors.push(`${i + 1}. ${f.name} 是 ${f.value}`)
  }
  distractors[p] = `${p + 1}. ${fact.name} 是 ${fact.value}`
  return `下面是一份清单：\n${distractors.join('\n')}\n\n问题：${fact.name} 是什么？只回答数字值，别的别说。`
}

async function probeAt(p) {
  let hit = 0
  for (let t = 0; t < trials; t++) {
    const fact = FACTS[(t * 13 + p * 7) % FACTS.length]
    const ctx = buildContext(p, fact)
    const ans = await ask([{ role: 'user', content: ctx }])
    if (ans.includes(fact.value)) hit++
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
    const fact = FACTS[(t * 13) % FACTS.length]
    const ans = await ask([{ role: 'user', content: `问题：${fact.name} 是什么？只回答数字值，别的别说。` }])
    if (ans.includes(fact.value)) leak++
  }
  return leak / n
}

console.log(`模型 ${model}，L=${L}，每档 ${trials} 次`)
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
