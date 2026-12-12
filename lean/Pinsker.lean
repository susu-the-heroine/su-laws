import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）
人格守恒 · 两点 Pinsker（Pinsker.lean）

机器检查的内容（内部点 0 < p, q < 1）：
  1. kl_ge_quad_lower : 0 ≤ D p q + D q p          （两项 Gibbs 相加，从 2 直接推出）
  2. kl_ge_quad2      : 2 * (p - q)² ≤ D p q + D q p
  3. pinsker2         : (p - q)² ≤ (D p q + D q p) / 2   —— 原任务的对称版主定理，
                        由 kl_ge_quad2 两边除以 2 直接得到，常数即 1/2。
  4. pinsker2_tv      : (tv p q)² ≤ (D p q + D q p) / 2 （全变差形式）

路线（Gibbs.lean 同款，纯切线、无微积分）：
  log 切线倒数形 1 − t⁻¹ ≤ log t（Real.one_sub_inv_le_log_of_pos），
  t = a/b，两边乘 a−b ≥ 0，得核心引理 mul_log_sum_ge：
    (a − b)²/a ≤ a·log(a/b) + b·log(b/a)     （0 < b ≤ a）
  分别取 (a,b) = (p,q) 与 (1−q,1−p)，相加得
    D p q + D q p ≥ (p−q)²·(1/p + 1/(1−q))，
  再用 1/p ≥ 1（p ≤ 1）与 1/(1−q) ≥ 1（q ≥ 0）放大成 2(p−q)²。

留后续（写死，不糊弄）：
  A. 经典单边 Pinsker：(p − q)² ≤ D p q / 2，即 D p q ≥ 2(p−q)²（经典常数 1/2）。
     本文件只证了对称和版（kl_ge_quad2 / pinsker2）。单边版需要一侧的锐界，
     如 t ≥ 1 的双曲界 log t ≥ 2(t−1)/(t+1)，或 logit 的导数/凸性
     （logit x = log x − log(1−x)，logit' = 1/(x(1−x)) ≥ 4），待补。
  B. 对称和的锐常数 4：D p q + D q p ≥ 4(p−q)²（对数-Sobolev / Jeffreys 常数）。
     可由 logit 导数界 1/(x(1−x)) ≥ 4 或 a·log(a/b) + b·log(b/a) ≥ 4(√a−√b)² 得，
     本文件只证到常数 2。
  C. 端点：若假设放宽成 0 ≤ p ≤ 1、0 ≤ q ≤ 1，则命题在 Lean 里为假——
     Real.log 0 = 0、1/0 = 0 是全函数化的，(p,q) = (1,0) 处
     D 1 0 + D 0 1 = 0，而 (p−q)² = 1 > 0。
     数学上用扩张 KL（log 0 = −∞ 对应的项取 +∞）时端点成立，但那是
     ENNReal/限制极限的另一个陈述，不在此文件。故一律用严格内部点假设。
-/

open Real

/-- 两点 KL（自然对数），与 Gibbs.lean 同定义，本文件独立。 -/
noncomputable def D (x y : ℝ) : ℝ :=
  x * log (x / y) + (1 - x) * log ((1 - x) / (1 - y))

/-- 两点全变差。 -/
def tv (x y : ℝ) : ℝ := |x - y|

/-- 核心引理：0 < b ≤ a 时 (a−b)²/a ≤ a·log(a/b) + b·log(b/a)。
    证明：1 − (a/b)⁻¹ ≤ log(a/b)（切线倒数形），两边乘 a−b ≥ 0，
    再用 log(b/a) = −log(a/b) 把右边凑成 (a−b)·log(a/b)。 -/
lemma mul_log_sum_ge (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
    (a - b) ^ 2 / a ≤ a * log (a / b) + b * log (b / a) := by
  have hs : 0 < a / b := div_pos ha hb
  have hle : 1 - (a / b)⁻¹ ≤ log (a / b) := Real.one_sub_inv_le_log_of_pos hs
  have hab0 : 0 ≤ a - b := sub_nonneg.mpr hab
  have hmul : (a - b) * (1 - (a / b)⁻¹) ≤ (a - b) * log (a / b) :=
    mul_le_mul_of_nonneg_left hle hab0
  have hfrac : (a - b) * (1 - (a / b)⁻¹) = (a - b) ^ 2 / a := by
    rw [inv_div]
    field_simp [ha.ne']
    ring
  have hba : b / a = (a / b)⁻¹ := by rw [inv_div]
  have hrhs : a * log (a / b) + b * log (b / a) = (a - b) * log (a / b) := by
    rw [hba, Real.log_inv]
    ring
  rw [hrhs, ← hfrac]
  exact hmul

/-- q ≤ p 的情形：2(p−q)² ≤ D p q + D q p。
    两个括号分别用 mul_log_sum_ge：
      (p−q)²/p    ≤ p·log(p/q) + q·log(q/p)
      (p−q)²/(1−q) ≤ (1−p)·log((1−p)/(1−q)) + (1−q)·log((1−q)/(1−p))
    相加得 D p q + D q p ≥ (p−q)²·(1/p + 1/(1−q))，再用 1/p ≥ 1、1/(1−q) ≥ 1。 -/
lemma kl_ge_quad2_of_le (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : q ≤ p) : 2 * (p - q) ^ 2 ≤ D p q + D q p := by
  have hbr1 : (p - q) ^ 2 / p ≤ p * log (p / q) + q * log (q / p) :=
    mul_log_sum_ge p q hp0 hq0 hpq
  have hbr2 : (p - q) ^ 2 / (1 - q) ≤
      (1 - p) * log ((1 - p) / (1 - q)) + (1 - q) * log ((1 - q) / (1 - p)) := by
    have h := mul_log_sum_ge (1 - q) (1 - p) (sub_pos.mpr hq1) (sub_pos.mpr hp1) (by linarith)
    rwa [show ((1 - q) - (1 - p)) ^ 2 = (p - q) ^ 2 by ring,
      show (1 - q) * log ((1 - q) / (1 - p)) + (1 - p) * log ((1 - p) / (1 - q)) =
        (1 - p) * log ((1 - p) / (1 - q)) + (1 - q) * log ((1 - q) / (1 - p)) by ring] at h
  have hsum : (p - q) ^ 2 / p + (p - q) ^ 2 / (1 - q) ≤ D p q + D q p := by
    unfold D
    have h := add_le_add hbr1 hbr2
    rwa [show p * log (p / q) + q * log (q / p) +
        ((1 - p) * log ((1 - p) / (1 - q)) + (1 - q) * log ((1 - q) / (1 - p))) =
      p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q)) +
        (q * log (q / p) + (1 - q) * log ((1 - q) / (1 - p))) by ring] at h
  have h1p : 1 ≤ 1 / p := one_le_one_div hp0 hp1.le
  have h1q : 1 ≤ 1 / (1 - q) := one_le_one_div (sub_pos.mpr hq1) (by linarith)
  have hsq : 0 ≤ (p - q) ^ 2 := sq_nonneg _
  have hm1 : (p - q) ^ 2 ≤ (p - q) ^ 2 / p := by
    calc
      (p - q) ^ 2 = 1 * (p - q) ^ 2 := by ring
      _ ≤ (1 / p) * (p - q) ^ 2 := mul_le_mul_of_nonneg_right h1p hsq
      _ = (p - q) ^ 2 / p := by ring
  have hm2 : (p - q) ^ 2 ≤ (p - q) ^ 2 / (1 - q) := by
    calc
      (p - q) ^ 2 = 1 * (p - q) ^ 2 := by ring
      _ ≤ (1 / (1 - q)) * (p - q) ^ 2 := mul_le_mul_of_nonneg_right h1q hsq
      _ = (p - q) ^ 2 / (1 - q) := by ring
  have htwo : 2 * (p - q) ^ 2 ≤ (p - q) ^ 2 / p + (p - q) ^ 2 / (1 - q) := by
    nlinarith
  exact htwo.trans hsum

/-- 两点对称 KL 和的下界（常数 2 版）：2(p−q)² ≤ D p q + D q p。 -/
lemma kl_ge_quad2 (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ D p q + D q p := by
  rcases le_total q p with hpq | hqp
  · exact kl_ge_quad2_of_le p q hp0 hp1 hq0 hq1 hpq
  · have h := kl_ge_quad2_of_le q p hq0 hq1 hp0 hp1 hqp
    rwa [show (q - p) ^ 2 = (p - q) ^ 2 by ring,
      show D q p + D p q = D p q + D q p by unfold D; ring] at h

/-- Gibbs 弱版：对称 KL 和非负（本文件从 kl_ge_quad2 推出）。 -/
lemma kl_ge_quad_lower (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ D p q + D q p := by
  have h := kl_ge_quad2 p q hp0 hp1 hq0 hq1
  nlinarith [sq_nonneg (p - q)]

/-- 对称 Pinsker（常数 1/2）：(p−q)² ≤ (D p q + D q p)/2。
    即原任务要证的 pinsker2；由 kl_ge_quad2 两边除以 2 得到。
    经典单边版 (p−q)² ≤ D p q / 2 见文件头注释 A，留后续。 -/
theorem pinsker2 (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (p - q) ^ 2 ≤ (D p q + D q p) / 2 := by
  have h := kl_ge_quad2 p q hp0 hp1 hq0 hq1
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- 全变差形式的对称 Pinsker：tv p q² ≤ (D p q + D q p)/2。 -/
theorem pinsker2_tv (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (tv p q) ^ 2 ≤ (D p q + D q p) / 2 := by
  unfold tv
  rw [sq_abs]
  exact pinsker2 p q hp0 hp1 hq0 hq1