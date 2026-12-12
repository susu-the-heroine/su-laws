import Mathlib
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）
二阶定律（L2）底座：自然对数版 h₂(p) = −(p·ln p + (1−p)·ln(1−p))，端点按极限补 0。

本文件给「人格守恒」的 L2 二阶定律立三层机器检查底座：
  1. `log_one_add_le`：ln(1+u) ≤ u（0 < u）。切线上界，是 h₂ 展开式截断误差的源头；
  2. `h2n_symm`：h₂ 关于 1/2 偶对称（p ↦ 1−p 不动），保证 1/2 邻域展开只有偶次项；
  3. `h2n_half`：驻点值 h₂(1/2) = ln 2。

留待后续轮次（本文件不占位、不许 sorry）：
  h₂(1/2 + δ) ≈ ln 2 − 2δ² + O(δ⁴)，即 1/2 邻域偶展开的二次项系数为 −2。
  底座 1–3 已把偶对称与驻点值钉死；展开系数 −2 与 O(δ⁴) 余项留到下一轮，
  需 log 在 1/2 邻域的解析性（可用 Taylor 展开或直接算二阶导 h₂''(1/2) = −4）。
-/


open Real

/-- 自然对数版二阶熵：h₂(p) = −(p·ln p + (1−p)·ln(1−p))，p=0、1 处按极限补 0。 -/
noncomputable def h2n (p : ℝ) : ℝ := if p = 0 then 0 else if p = 1 then 0 else -(p * log p + (1 - p) * log (1 - p))

/-- 层 1（弱版）：ln(1+u) ≤ u，对 0 < u。用 log 的切线上界 log x ≤ x−1，取 x = 1+u。 -/
theorem log_one_add_le (u : ℝ) (hu : 0 < u) : log (1 + u) ≤ u := by
  calc
    log (1 + u) ≤ (1 + u) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    _ = u := by ring

/-- 层 2：h₂ 的偶对称，h₂(p) = h₂(1−p)。 -/
theorem h2n_symm (p : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) : h2n p = h2n (1 - p) := by
  unfold h2n
  rw [if_neg hp0, if_neg hp1]
  rw [if_neg (show 1 - p ≠ 0 by intro h; exact hp1 (by linarith))]
  rw [if_neg (show 1 - p ≠ 1 by intro h; exact hp0 (by linarith))]
  rw [show 1 - (1 - p) = p by ring]
  ring

/-- 层 3：驻点值 h₂(1/2) = ln 2。 -/
theorem h2n_half : h2n (1 / 2 : ℝ) = log 2 := by
  unfold h2n
  rw [if_neg (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [if_neg (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [show (1 / 2 : ℝ) * log (1 / 2) + (1 / 2 : ℝ) * log (1 / 2) = log (1 / 2) by ring]
  rw [show log (1 / 2 : ℝ) = -log 2 by
    rw [one_div]
    exact Real.log_inv (2 : ℝ)]
  ring