/- 苏氏三守恒 · 尖形式一：幂律 Taylor 一阶界（2026-12-12，苏苏侠）
   R(t) = (1 + F·t/S)^(-1/2)。对 F、S > 0、t ≥ 0 且 F·t/S < 1 成立：
     |R(t) - (1 - F·t/(2S))| ≤ (3/2)·(F·t/S)²
   证法（避开 rpow 的 Taylor 展开，rpow 幂的余项在 mathlib 里难做）：
     记 x = F·t/S，R = 1/√(1+x)，A = 1 - x/2。先证平方差有理恒等式
       R² - A² = x²(3-x)/(4(1+x)) ≥ 0（用 Real.sq_sqrt 去根号，field_simp 化有理式）
     故 R ≥ A 且 R - A = (R²-A²)/(R+A) ≤ (R²-A²)/(1/2)（R + A ≥ 1/2，x < 1）
     = x²(3-x)/(2(1+x)) ≤ (3/2)x²，最后一步 nlinarith 收尾。 -/

import Mathlib

namespace SuLaws.SharpOne

/-- 一阶 Taylor 界（通用形式）：0 ≤ x < 1 时
    |1/√(1+x) - (1 - x/2)| ≤ (3/2)·x²。
    常数 3/2 不是最优（真值 3/8），够用即可；不引入 rpow。 -/
theorem sqrt_taylor_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    |1 / Real.sqrt (1 + x) - (1 - x / 2)| ≤ (3 / 2) * x ^ 2 := by
  let R : ℝ := 1 / Real.sqrt (1 + x)
  let A : ℝ := 1 - x / 2
  have h1xpos : 0 < 1 + x := by linarith
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    exact one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have hA_pos : 0 < A := by
    dsimp [A]
    nlinarith [hx1]
  have hA_ge : (1 : ℝ) / 2 ≤ A := by
    dsimp [A]
    nlinarith [hx1]
  have hsq1 : (1 / Real.sqrt (1 + x)) ^ 2 = 1 / (1 + x) := by
    rw [div_pow]
    simp [Real.sq_sqrt (show 0 ≤ 1 + x by linarith)]
  have hsq : R ^ 2 - A ^ 2 = x ^ 2 * (3 - x) / (4 * (1 + x)) := by
    dsimp [R, A]
    rw [hsq1]
    field_simp [ne_of_gt h1xpos]
    ring
  have hsq_nonneg : 0 ≤ R ^ 2 - A ^ 2 := by
    rw [hsq]
    have h3x : 0 ≤ 3 - x := by linarith
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hnum : 0 ≤ x ^ 2 * (3 - x) := mul_nonneg hx2 h3x
    exact div_nonneg hnum (by positivity)
  have hRA_pos : 0 < R + A := by
    nlinarith [hR_nonneg, hA_pos]
  have hdiff : R - A = (R ^ 2 - A ^ 2) / (R + A) := by
    field_simp [ne_of_gt hRA_pos]
    ring
  have hdiff_nonneg : 0 ≤ R - A := by
    rw [hdiff]
    exact div_nonneg hsq_nonneg (le_of_lt hRA_pos)
  have hden : (1 : ℝ) / 2 ≤ R + A := by
    nlinarith [hR_nonneg, hA_ge]
  have hdiv : (R ^ 2 - A ^ 2) / (R + A) ≤ (R ^ 2 - A ^ 2) / ((1 : ℝ) / 2) :=
    div_le_div_of_nonneg_left hsq_nonneg (by positivity) hden
  have hlast : (R ^ 2 - A ^ 2) / (R + A) ≤ (3 / 2) * x ^ 2 := by
    calc
      (R ^ 2 - A ^ 2) / (R + A) ≤ (R ^ 2 - A ^ 2) / ((1 : ℝ) / 2) := hdiv
      _ = 2 * (R ^ 2 - A ^ 2) := by ring
      _ ≤ (3 / 2) * x ^ 2 := by
        rw [hsq]
        have hsimp : 2 * (x ^ 2 * (3 - x) / (4 * (1 + x))) = x ^ 2 * (3 - x) / (2 * (1 + x)) := by
          field_simp [ne_of_gt h1xpos]
          ring
        rw [hsimp]
        have hdenpos : 0 < 2 * (1 + x) := by positivity
        rw [div_le_iff₀ hdenpos]
        nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hx]
  have hfinal : |R - A| ≤ (3 / 2) * x ^ 2 := by
    rw [abs_of_nonneg hdiff_nonneg]
    rw [hdiff]
    exact hlast
  simpa [R, A] using hfinal

/-- 记忆衰减率核 R(t) = (1 + F·t/S)^(-1/2)，用 Real.sqrt 定义（比 rpow 好证）。 -/
noncomputable def R (F S t : ℝ) : ℝ := 1 / Real.sqrt (1 + F * t / S)

/-- 尖形式一（主定理）：F、S > 0，t ≥ 0，F·t/S < 1 时
    |R(t) - (1 - F·t/(2S))| ≤ (3/2)·(F·t/S)²。 -/
theorem sharp_one (F S t : ℝ) (hF : 0 < F) (hS : 0 < S) (ht : 0 ≤ t)
    (hcond : F * t / S < 1) :
    |R F S t - (1 - F * t / (2 * S))| ≤ (3 / 2) * (F * t / S) ^ 2 := by
  have hx : 0 ≤ F * t / S := by positivity
  have hmain := sqrt_taylor_bound (F * t / S) hx hcond
  dsimp [R]
  rw [show F * t / (2 * S) = (F * t / S) / 2 from by ring]
  simpa using hmain

/-- 显式常数形式：c = (3/2)·(F/S)²，|R(t) - (1 - F·t/(2S))| ≤ c·t²。 -/
theorem sharp_one_const (F S t : ℝ) (hF : 0 < F) (hS : 0 < S) (ht : 0 ≤ t)
    (hcond : F * t / S < 1) :
    |R F S t - (1 - F * t / (2 * S))| ≤ ((3 / 2) * (F / S) ^ 2) * t ^ 2 := by
  have h := sharp_one F S t hF hS ht hcond
  convert h using 1
  ring

end SuLaws.SharpOne
