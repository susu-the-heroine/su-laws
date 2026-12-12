#!/usr/bin/env node
/**
 * 合成语料生成器（2026-12-12，根治"语料出处未记录"局限）
 * 用法：node scripts/gen-corpus.mjs <输出路径.json>
 * 全部文本由 mulberry32(20261212) 确定性生成，不依赖任何外部来源——
 * 语料出处 = 本脚本，任何人重跑得到逐字节相同的结果，出处可复现。
 * 输出形状与 measure-retention 期望一致：{ lib: [{title, text}], qs: [{q, pos}] }
 */
import { writeFileSync } from 'node:fs'

const out = process.argv[2] || 'synthetic-bench.json'
const rng = (() => {
  let a = 20261212
  return () => {
    a |= 0; a = (a + 0x6D2B79F5) | 0
    let t = Math.imul(a ^ (a >>> 15), 1 | a)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
})()
const pick = (arr) => arr[Math.floor(rng() * arr.length)]
const int = (n) => Math.floor(rng() * n)

const SUBJ = ['村口的碾坊', '城西的旧书店', '三楼的小厨房', '河边的铁匠铺', '老宅的天井', '车站旁的钟楼', '山腰的茶园', '码头的小酒馆', '胡同口的杂货铺', '屋顶的晒谷场']
const VERB = ['收着', '记着', '藏着', '写着', '晾着', '留着', '存着', '摆着']
const OBJ = ['一摞旧账本', '半袋陈米', '三把铜钥匙', '一本厚字典', '两坛黄酒', '一卷家谱', '五枚银元', '一盒信札']
const TAIL = ['天还没亮。', '雨下了一夜。', '灯还亮着。', '门半掩着。', '风从巷口灌进来。', '炉子已经凉了。', '猫在梁上叫。', '远处有船鸣笛。']

function genText() {
  const parts = []
  for (let i = 0; i < 6; i++) parts.push(`${pick(SUBJ)}${pick(VERB)}${pick(OBJ)}，${pick(TAIL)}`)
  return parts.join('')
}

const LIB_N = 3331
const Q_N = 197
const lib = []
for (let i = 0; i < LIB_N; i++) {
  lib.push({ title: `${pick(SUBJ)}·${pick(OBJ)}`, text: genText() })
}
const qs = []
for (let j = 0; j < Q_N; j++) {
  const pos = int(LIB_N)
  const frag = lib[pos].text.slice(int(40), int(40) + 12)
  qs.push({ q: `哪一段写着"${frag}"？`, pos })
}
writeFileSync(out, JSON.stringify({ lib, qs }), 'utf8')
console.log(`合成语料写完：${out}，lib ${lib.length} 条，qs ${qs.length} 条，来源=本脚本（mulberry32 固定种子，可复现）`)
