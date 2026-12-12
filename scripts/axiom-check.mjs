#!/usr/bin/env node
/**
 * 公理检查器 axiom-check v1（2026-12-12）
 * 任何记忆系统，把操作轨迹和每步观测快照喂进来，
 * 机器判定它是否满足三守恒定律的三条公理：
 *   A1 容量有限：任何时刻条目数 ≤ 容量 C
 *   A2 写入不扩容：write 之后的键集 ⊆ write 之前的键集 ∪ 新键
 *   A3 时间只削不涨：decay 之后每个键的最大强度 ≤ decay 之前
 * 满足 → 受律约束（五律全部适用）；不满足 → 明确标"不受律约束"。
 *
 * 用法：
 *   node axiom-check.mjs trace.json
 *   node axiom-check.mjs --selftest
 *
 * trace.json 格式：
 * {
 *   "capacity": 5,
 *   "ops":   [ { "op": "write", "key": "a", "strength": 9 }, { "op": "decay", "d": 2 } ],
 *   "snapshots": [  // 长度 = ops 长度，每个 snapshot = 对应 op 执行后的观测状态
 *     { "entries": [ { "key": "a", "strength": 9 } ] },
 *     { "entries": [ { "key": "a", "strength": 7 } ] }
 *   ]
 * }
 */
import { readFileSync } from 'node:fs'

function keysOf(entries) {
  const s = new Set()
  for (const e of entries) s.add(e.key)
  return s
}

function maxStrengthOf(entries, key) {
  let m = 0
  for (const e of entries) if (e.key === key && e.strength > m) m = e.strength
  return m
}

function check(trace) {
  const { capacity, ops, snapshots } = trace
  if (!Array.isArray(ops) || !Array.isArray(snapshots) || ops.length !== snapshots.length) {
    return { ok: false, error: 'ops 与 snapshots 数量不一致或缺失' }
  }
  const violations = []
  const checks = []
  let prev = []
  for (let i = 0; i < ops.length; i++) {
    const op = ops[i]
    const cur = snapshots[i].entries ?? []
    // A1 容量有限
    if (cur.length > capacity) {
      violations.push(`A1 违（第 ${i + 1} 步）: 条目数 ${cur.length} > 容量 ${capacity}`)
      checks.push({ step: i + 1, axiom: 'A1', ok: false })
    } else {
      checks.push({ step: i + 1, axiom: 'A1', ok: true })
    }
    if (op.op === 'write') {
      // A2 写入不扩容
      const newKeys = keysOf(cur)
      const oldPlus = keysOf(prev)
      oldPlus.add(op.key)
      let bad = null
      for (const k of newKeys) {
        if (!oldPlus.has(k)) { bad = k; break }
      }
      if (bad !== null) {
        violations.push(`A2 违（第 ${i + 1} 步）: write ${op.key} 后出现旧键集外的新键 ${bad}`)
        checks.push({ step: i + 1, axiom: 'A2', ok: false })
      } else {
        checks.push({ step: i + 1, axiom: 'A2', ok: true })
      }
    }
    if (op.op === 'decay') {
      // A3 时间只削不涨（max 形式）
      let bad = null
      for (const e of cur) {
        if (e.strength > maxStrengthOf(prev, e.key)) { bad = e.key; break }
      }
      if (bad !== null) {
        violations.push(`A3 违（第 ${i + 1} 步）: decay 后键 ${bad} 的最大强度反超衰减前`)
        checks.push({ step: i + 1, axiom: 'A3', ok: false })
      } else {
        checks.push({ step: i + 1, axiom: 'A3', ok: true })
      }
    }
    prev = cur
  }
  const ok = violations.length === 0
  return {
    ok,
    verdict: ok ? '满足三条公理 → 受律约束（五律适用）' : '不满足公理 → 不受律约束',
    stepsChecked: checks.length,
    violations,
  }
}

function main() {
  const arg = process.argv[2]
  if (arg === '--selftest') return selftest()
  if (!arg) {
    console.error('用法：node axiom-check.mjs trace.json | --selftest')
    process.exit(2)
  }
  const trace = JSON.parse(readFileSync(arg, 'utf8'))
  const r = check(trace)
  console.log(`== 公理检查 ==`)
  console.log(`判决: ${r.verdict}`)
  for (const v of r.violations) console.log(`  ${v}`)
  console.log(`步骤检查数: ${r.stepsChecked}`)
  if (!r.ok) process.exit(1)
}

function selftest() {
  // 场景 1：规范语义系统（write 顶置去重、decay 钳位、cap 截断）→ 全过
  const good = {
    capacity: 3,
    ops: [
      { op: 'write', key: 'a', strength: 9 },
      { op: 'write', key: 'b', strength: 8 },
      { op: 'decay', d: 5 },
      { op: 'write', key: 'c', strength: 7 },
    ],
    snapshots: [
      { entries: [{ key: 'a', strength: 9 }] },
      { entries: [{ key: 'b', strength: 8 }, { key: 'a', strength: 9 }] },
      { entries: [{ key: 'b', strength: 3 }, { key: 'a', strength: 4 }] },
      { entries: [{ key: 'c', strength: 7 }, { key: 'b', strength: 3 }, { key: 'a', strength: 4 }] },
    ],
  }
  // 场景 2：超容量 → A1 违
  const overflow = {
    capacity: 2,
    ops: [{ op: 'write', key: 'a', strength: 1 }, { op: 'write', key: 'b', strength: 1 }, { op: 'write', key: 'c', strength: 1 }],
    snapshots: [
      { entries: [{ key: 'a', strength: 1 }] },
      { entries: [{ key: 'b', strength: 1 }, { key: 'a', strength: 1 }] },
      { entries: [{ key: 'c', strength: 1 }, { key: 'b', strength: 1 }, { key: 'a', strength: 1 }] },
    ],
  }
  // 场景 3：写入凭空造键 → A2 违
  const magic = {
    capacity: 3,
    ops: [{ op: 'write', key: 'a', strength: 1 }],
    snapshots: [{ entries: [{ key: 'a', strength: 1 }, { key: 'ghost', strength: 1 }] }],
  }
  // 场景 4：衰减增强 → A3 违
  const boost = {
    capacity: 3,
    ops: [{ op: 'write', key: 'a', strength: 2 }, { op: 'decay', d: 1 }],
    snapshots: [
      { entries: [{ key: 'a', strength: 2 }] },
      { entries: [{ key: 'a', strength: 5 }] },
    ],
  }
  // 场景 5：第三律首命中形式的已知反例（回归）——m=[(k,2),(k,100)]、d=5 首命中反超，
  // 但 max 形式下不构成公理违例：衰减后 k 的最大强度 95 ≤ 衰减前 100，A3 通过。
  const firstHitCounterexample = {
    capacity: 3,
    ops: [{ op: 'write', key: 'k', strength: 2 }, { op: 'write', key: 'k', strength: 100 }, { op: 'decay', d: 5 }],
    snapshots: [
      { entries: [{ key: 'k', strength: 2 }] },
      { entries: [{ key: 'k', strength: 100 }, { key: 'k', strength: 2 }] },
      { entries: [{ key: 'k', strength: 95 }, { key: 'k', strength: 0 }] },
    ],
  }
  let fail = 0
  for (const [label, trace, expectOk, expectAxiom] of [
    ['场景1 · 规范语义系统', good, true, null],
    ['场景2 · 超容量', overflow, false, 'A1'],
    ['场景3 · 凭空造键', magic, false, 'A2'],
    ['场景4 · 衰减增强', boost, false, 'A3'],
    ['场景5 · 第三律首命中反例回归（max 形式不受此反例影响）', firstHitCounterexample, true, null],
  ]) {
    const r = check(trace)
    const hit = expectOk === r.ok && (expectAxiom === null || r.violations.some((v) => v.includes(expectAxiom)))
    if (!hit) fail++
    console.log(`${hit ? 'PASS' : 'FAIL'}  ${label} → ${r.verdict}`)
  }
  if (fail > 0) process.exit(1)
  console.log('axiom-check selftest 5/5 通过')
}

main()
