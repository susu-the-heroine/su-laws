// Count theorem/lemma declarations per layer, mechanically.
import { readFileSync } from 'node:fs'
const M = 'D:/mathlib4_src/mathlib4-master'
const m30 = ['Pinsker','SecondOrder','CouplingLaw','Defect','EmotionLaw','Gibbs','Horizon','Invariant',
  'KLetter','LambdaLaw','MemoryLaw','Noise','O3Concentration','O4Concentration',
  'O5Assembly','O6Concentration','O7Concentration','O8Concentration','O9Concentration',
  'O10Concentration','O11Concentration','O12Multistep','O13Multistep','O14Coarsening',
  'O15Limit','O16Kernel','O17Cauchy','O18RelaxedBridge','O19RealKernel','O20Convergence']
const laws = ['SecondLaw','ThirdLaw','ZeroLaw','ContextLaw','DriftLaw']
function count(p) {
  const t = readFileSync(p, 'utf8')
  const lines = t.split('\n')
  let n = 0
  for (const l of lines) {
    const s = l.trimStart()
    if (s.startsWith('theorem ') || s.startsWith('lemma ')) n++
  }
  return n
}
let m = 0
for (const f of m30) { const n = count(`${M}/${f}.lean`); m += n; console.log(`m30 ${f}: ${n}`) }
let l = 0
for (const f of laws) { const n = count(`${M}/${f}.lean`); l += n; console.log(`law ${f}: ${n}`) }
console.log(`Mathlib30 合计: ${m}`)
console.log(`五律合计: ${l}`)
console.log(`Std15: 67`)
console.log(`总: ${67 + m + l}`)
