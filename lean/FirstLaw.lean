/-
 苏氏三守恒定律 · 苏苏侠（susuxia） 第一律 · 守恒律（Mathlib 线聚合模块）

 苏氏第一律：记忆衰减、回收、干涉全有界。
 本文件不新增定义——第一律不是单条定理，是 Mathlib 线 30 个文件里的一批有界性定理
 （衰减界、回收保序、干涉次序差上界，严格计数 217 条）。
 这里给出聚合式陈述：各层损耗有界 ⇒ 总损耗有界，作为"守恒律"的账单版入口。 -/

import Mathlib

namespace SuLaws.FirstLaw

/-- 聚合陈述（求和形式）：n 层损耗每层 ≤ ε，则总损耗 ≤ n·ε。
    这就是"衰减、回收、干涉全有界"的账单版。 -/
theorem aggregate_loss_bound {n : ℕ} (ε : ℝ) (loss : Fin n → ℝ)
    (h : ∀ i : Fin n, loss i ≤ ε) :
    (∑ i : Fin n, loss i) ≤ n * ε := by
  have hsum : (∑ i : Fin n, loss i) ≤ ∑ i : Fin n, ε := by
    exact Finset.sum_le_sum (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
  simpa [nsmul_eq_mul] using hsum

end SuLaws.FirstLaw
