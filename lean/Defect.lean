import Mathlib
import Std

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）
人格守恒 · 缺陷层（Defect.lean）
两字母缺陷 ΔC = h₂(q̄) − (1−m)h₂(q₀) − mh₂(q₁) 的有限形式化底座。
q̄ = (1−m)q₀ + mq₁；ΔC ≥ 0 等价于 h₂ 的凹性（Jensen 缺口）。
本文件只放能干净编译的底座；凹性定理入口见文件尾注释。
-/

namespace Defect

open scoped BigOperators

/-- 二元熵 h₂(p)，用 2 为底自然定义（ln2 归一后与信息论一致，此处按惯例写 ln 版本）。 -/
noncomputable def h2 (p : ℝ) : ℝ :=
  if p = 0 then 0
  else if p = 1 then 0
  else -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- h₂ 端点取零。 -/
lemma h2_zero : h2 0 = 0 := by
  simp [h2]

lemma h2_one : h2 1 = 0 := by
  simp [h2]

/-- 两字母缺陷：两个二值信道 W₀=Bern(q₀)、W₁=Bern(q₁)，先验 m。
    恒等于 Σ_x W̄(x)·h₂ 差结构；写成这个形式是为了对齐概率底座。 -/
noncomputable def defectTwo (m q₀ q₁ : ℝ) : ℝ :=
  let qbar := (1 - m) * q₀ + m * q₁
  h2 qbar - ((1 - m) * h2 q₀ + m * h2 q₁)

/-- h₂ 的展开式对任意 p 成立：端点处由 log 0 = log 1 = 0 对齐。 -/
lemma h2_expand (p : ℝ) :
    h2 p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  by_cases hpz : p = 0
  · subst p
    simp [h2]
  · by_cases hpo : p = 1
    · subst p
      simp [h2]
    · simp [h2, hpz, hpo]

/-- x ↦ x·log x 在 [0,∞) 凸 ⇒ 两点加权 Jensen（权重 t 与 1−t）。 -/
lemma mul_log_convex_two (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * a + (1 - t) * b) * Real.log (t * a + (1 - t) * b)
      ≤ t * (a * Real.log a) + (1 - t) * (b * Real.log b) := by
  classical
  let w : Fin 2 → ℝ := fun i => if i = 0 then t else 1 - t
  let p : Fin 2 → ℝ := fun i => if i = 0 then a else b
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w, ht0, sub_nonneg.mpr ht1]
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i) = 1 := by
    simp [w, Fin.sum_univ_two]
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 2)), p i ∈ Set.Ici (0 : ℝ) := by
    intro i _
    fin_cases i <;> simp [p, ha, hb]
  have hj := (Real.convexOn_mul_log.map_sum_le (w := w) (p := p)) hw hsum hp
  simpa [w, p, Fin.sum_univ_two] using hj

/-- 两字母守恒缺陷非负：q̄ 处熵不小于两端熵的加权平均（h₂ 凹性）。
    路线：h₂ 展开成 -(x·log x) 两项，各用 mul_log_convex_two
    （Real.convexOn_mul_log + ConvexOn.map_sum_le），再 nlinarith 相加。 -/
theorem defectTwo_nonneg (m q₀ q₁ : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hq0 : 0 ≤ q₀) (hq01 : q₀ ≤ 1) (hq1 : 0 ≤ q₁) (hq11 : q₁ ≤ 1) :
    0 ≤ defectTwo m q₀ q₁ := by
  change 0 ≤ h2 ((1 - m) * q₀ + m * q₁) - ((1 - m) * h2 q₀ + m * h2 q₁)
  have h1m : 0 ≤ 1 - m := sub_nonneg.mpr hm1
  have hm1' : 1 - m ≤ 1 := by linarith
  have h1q0 : 0 ≤ 1 - q₀ := sub_nonneg.mpr hq01
  have h1q1 : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq11
  rw [h2_expand ((1 - m) * q₀ + m * q₁), h2_expand q₀, h2_expand q₁]
  have hc1 := mul_log_convex_two q₀ q₁ (1 - m) hq0 hq1 h1m hm1'
  have hc2 := mul_log_convex_two (1 - q₀) (1 - q₁) (1 - m) h1q0 h1q1 h1m hm1'
  ring_nf at hc1 hc2 ⊢
  nlinarith

end Defect