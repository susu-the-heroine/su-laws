#!/usr/bin/env node
// 严格计数：剥注释、认前缀（private/protected/noncomputable/@[simp]），按行首 theorem/lemma
// 用法：node scripts/count-theorems.mjs [dir]（默认 ../lean）
import { readFileSync, readdirSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { dirname, join } from 'node:path'
const here = dirname(fileURLToPath(import.meta.url))
const dir = process.argv[2] || join(here, '..', 'lean')
const files = readdirSync(dir).filter((f) => f.endsWith('.lean'))
let total = 0
const rows = []
for (const f of files) {
  let t = readFileSync(join(dir, f), 'utf8')
  t = t.replace(/\/-[\s\S]*?-\//g, '')
  t = t.split('\n').map((l) => l.replace(/--.*$/, '')).join('\n')
  let n = 0
  for (const l of t.split('\n')) {
    const s = l.trimStart()
    if (/^(private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*(theorem|lemma)\s/.test(s)) n++
  }
  total += n
  rows.push([f, n])
}
rows.sort((a, b) => b[1] - a[1])
for (const [f, n] of rows) console.log(`${f}: ${n}`)
console.log(`--- 文件 ${files.length} 个，声明合计 ${total}`)
