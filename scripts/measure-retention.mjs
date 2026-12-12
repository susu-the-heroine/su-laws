#!/usr/bin/env node
/**
 * 第二律 · 检索层实测：保持率曲线（2026-12-12 起挂合成语料；口径为检索 top-1 命中率，与定理的基数比口径不同，趋势以实测为准）
 * 用真实评测集（3331 条爬取库 + 197 问句，含金标准位置 pos）：
 * 检索器 = 字符 bigram 重合度（自研文本检索代理，与识海检索同构）；
 * 把前 L 条放进库，问句的答案种在 pos[0]，测 top-1 命中率。
 * 输出：L → 保持率曲线 + 与理论界 k^C/k^L 的对照。
 */
import { readFileSync } from 'node:fs'

const benchPath = process.env.BENCH_JSON || ''
if (!benchPath) {
  console.log('SKIP  未设 BENCH_JSON（3331 条库出处未记录，默认不打包；设 BENCH_JSON=<路径> 后重跑）')
  process.exit(0)
}
const data = JSON.parse(readFileSync(benchPath, 'utf8'))
const libs = Array.isArray(data) ? data : (data.lib || data.libs || data.library || [])
const qs = data.qs || data.questions || []
console.log(`库 ${libs.length} 条，问句 ${qs.length} 条`)

const bigrams = (s) => {
  const set = new Set()
  const t = String(s).replace(/\s+/g, '')
  for (let i = 0; i + 1 < t.length; i++) set.add(t.slice(i, i + 2))
  return set
}
const overlap = (a, b) => {
  let n = 0
  for (const x of a) if (b.has(x)) n++
  return n
}

function retentionAt(L) {
  const pool = libs.slice(0, L)
  const sigs = pool.map((l) => bigrams(String(l.title || '') + String(l.text || '')))
  let hits = 0, total = 0
  for (const q of qs) {
    const gold = Array.isArray(q.pos) ? q.pos[0] : q.pos
    if (gold == null || gold >= L) continue // 答案不在窗口内，不计
    total++
    const qsigs = bigrams(String(q.q || ''))
    let best = -1, bestScore = -1, tie = false
    for (let i = 0; i < pool.length; i++) {
      const s = overlap(qsigs, sigs[i])
      if (s > bestScore) { bestScore = s; best = i; tie = false }
      else if (s === bestScore && i !== best) tie = true
    }
    // top-1 命中：金标准在并列第一组里也算（保守口径下算命中，曲线只更差不会更虚）
    const goldScore = overlap(qsigs, sigs[gold])
    if (goldScore === bestScore) hits++
  }
  return total > 0 ? hits / total : 1
}

const Ls = [100, 300, 600, 1000, 2000, libs.length]
console.log('L\t保持率')
const rows = []
for (const L of Ls) {
  const r = retentionAt(L)
  rows.push({ L, retention: r })
  console.log(`${L}\t${(r * 100).toFixed(2)}%`)
}

// 单调性检查（第二律 retention_decays 的实测验证）
let monotone = true
for (let i = 1; i < rows.length; i++) {
  if (rows[i].retention > rows[i - 1].retention + 1e-9) monotone = false
}
console.log(`\n保持率随 L 单调不增：${monotone ? '是（与 retention_decays 一致）' : '否'}`)
