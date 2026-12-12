import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）
人格守恒 · Gibbs 不等式（Gibbs.lean）
两点 KL D(x‖y) 非负的机器检查：x ∈ [0,1]、y ∈ (0,1) 时 D(x‖y) ≥ 0。
路线：log 的切线上界 log t ≤ t−1 的倒数等价形 1 − t⁻¹ ≤ log t
（Mathlib: Real.one_sub_inv_le_log_of_pos），取 t = a/b（a>0 分支），
两边乘 a（a>0 保号）得 a·log(a/b) ≥ a−b；a=0 分支左边为 0 ≥ −b。
两项分别取 (a,b) = (x,y) 与 (1−x,1−y)，相加即 D ≥ (x−y)+(y−x) = 0。
-/

namespace Gibbs

open Real

/-- 两点 KL（自然对数），与 LambdaLaw.lean 同定义，本文件独立。 -/
noncomputable def D (x y : ℝ) : ℝ :=
  x * log (x / y) + (1 - x) * log ((1 - x) / (1 - y))

/-- 核心引理：a ≥ 0、b > 0 时 a·log(a/b) ≥ a−b。 -/
lemma divLog_ge (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 < b) : a - b ≤ a * log (a / b) := by
  rcases lt_or_eq_of_le ha0 with ha | rfl
  · -- a > 0 分支：t = a/b > 0，用 1 − t⁻¹ ≤ log t 乘 a
    have hs : 0 < a / b := div_pos ha hb0
    have hle : 1 - (a / b)⁻¹ ≤ log (a / b) := Real.one_sub_inv_le_log_of_pos hs
    have hmul : a * (1 - (a / b)⁻¹) ≤ a * log (a / b) :=
      mul_le_mul_of_nonneg_left hle ha.le
    have ha' : a ≠ 0 := ne_of_gt ha
    have hb' : b ≠ 0 := ne_of_gt hb0
    have hf : a * (1 - (a / b)⁻¹) = a - b := by
      field_simp [ha', hb']
    rw [← hf]
    exact hmul
  · -- a = 0 分支：左边 0，a−b = −b < 0
    simp
    linarith

/-- Gibbs 不等式：x ∈ [0,1]、y ∈ (0,1) 时 D(x‖y) ≥ 0。 -/
theorem D_nonneg (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 ≤ D x y := by
  unfold D
  have hA : x - y ≤ x * log (x / y) := divLog_ge x y hx0 hy0
  have hB : (1 - x) - (1 - y) ≤ (1 - x) * log ((1 - x) / (1 - y)) :=
    divLog_ge (1 - x) (1 - y) (sub_nonneg.mpr hx1) (sub_pos.mpr hy1)
  linarith

end Gibbs