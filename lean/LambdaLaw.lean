import Mathlib
import Std

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）
人格守恒 · λ 定律底座（LambdaLaw.lean）
L5 闭式 λ(q₀,q₁) = D(x̃‖q₀) + D(x̃‖1−q₁) − D(x̃‖q₁) 的形式化起点：
先立 D 的镜像/平移结构引理，为 λ 的域外规范化（取最小两个速率）和镜像对称铺路。

本文件分五层（自易到难）：
1. R 的定义与镜像对称（R_mirror）＋ R 的换元形态（R_swap_form）。
2. x̄ 的闭式定义与核心结构引理 xbar_cross：D(x̄‖q₀)=D(x̄‖q₁)，
   假设域 0<q₀<q₁<1−q₁<1−q₀ 全部显式写出。
3. R 在 1/2 与 x̄ 处的值：R_half、R_xbar。
4. R 的导数（hasDerivAt_D_first、hasDerivAt_R）与 x* 驻点
   （xstar_defining、xstar_pos、xstar_lt_one、hasDerivAt_R_xstar）。
5. R 的导数化简（Rp、hasDerivAt_R_simple）、Rp 在 (0,1) 严格增（Rp_strictMonoOn）、
   x* 处 Rp = 0（Rp_xstar），以及 clamp 三情形的最小性（R_min_of_xstar_le_xbar /
   R_min_of_xbar_le_xstar_le_half / R_min_of_half_le_xstar / R_min_clamp）：
   λ = R(q0,q1,·) 在 [x̄,1/2] 上的最小值点 = clamp(x*, x̄, 1/2)。
   走 R' 单调路线（R' = 单个 log，严格增），未走 R'' 二阶导路线（见 Rp_strictMonoOn 注释）。
6. 数值锚（R(0.1)(0.3)(0.3769)≈0.4796 的近似界）有意不做：
   norm_num 不计算 log，近似界机器证明无结构增益；公式已由 16 格点 +
   20 万随机对 fuzz 数值验证。

重要勘误（对任务书第 1 条的修正）：
任务书要求证 R q0 q1 x = R (1−q1) (1−q0) (1−x)，该式在一般点上不成立。
由 D_mirror/D_swap_mirror 直接展开：
  R (1−q1) (1−q0) (1−x) = D x q1 + D x (1−q0) − D x q0 = R q1 q0 x，
即它等于"交换参数"的 R，而非原 R。数值反例：q0=0.1, q1=0.3, x=0.5 时
  R(q0,q1,x) = D(1/2‖0.1) + D(1/2‖0.7) − D(1/2‖0.3) = D(1/2‖0.1) ≈ 0.5108，
  R(1−q1,1−q0,1−x) = R(0.7,0.9,0.5) = D(1/2‖0.7) ≈ 0.0872。
真正成立的镜像恒等式是 R q0 q1 x = R (1−q0) (1−q1) (1−x)（两参数同时
取补、x 取镜像、参数不交换），本文件证的是它；λ 整体的镜像对称
λ(q0,q1)=λ(1−q1,1−q0) 还要靠"域外输入取最小两个"的规范化在集合
{q0,q1,1−q0,1−q1} 上同时成立，不是纯点式 R 恒等式能推出的。
-/

namespace LambdaLaw

open Real

/-- 两点 KL（自然对数）。 -/
noncomputable def D (x y : ℝ) : ℝ :=
  x * log (x / y) + (1 - x) * log ((1 - x) / (1 - y))

/-- D 的端点：D(x‖x)=0。 -/
lemma D_self (x : ℝ) (_hx0 : x ≠ 0) (_hx1 : x ≠ 1) : D x x = 0 := by
  simp [D, log_one, sub_self]

/-- 镜像对称：D(1−x‖1−y) = D(x‖y)。 -/
lemma D_mirror (x y : ℝ) : D (1 - x) (1 - y) = D x y := by
  unfold D
  have h1 : 1 - (1 - x) = x := by ring
  have h2 : 1 - (1 - y) = y := by ring
  rw [h1, h2]
  have h3 : (1 - x) / (1 - y) = (1 - x) / (1 - y) := rfl
  rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (1:ℝ) (-x), add_comm (1:ℝ) (-y)]
  ring_nf

/-- 参数交换对称：λ 的两输入交换后 x̃ 走镜像，值不变（对 q₀,q₁ 交换的形式化入口）。 -/
lemma D_swap_mirror (x y : ℝ) : D x (1 - y) = D (1 - x) y := by
  unfold D
  ring

-- 第 1 层：R 的定义与镜像对称 ---------------------------------------------------

/-- λ 的"固定 x"版本：R(q0,q1,x) = D(x‖q0) + D(x‖1−q1) − D(x‖q1)。 -/
noncomputable def R (q0 q1 x : ℝ) : ℝ :=
  D x q0 + D x (1 - q1) - D x q1

/-- R 的镜像对称（修正版）：两参数同时取补、x 取镜像，值不变。
    注意参数不交换：(1−q0, 1−q1) 不是排序后的镜像对，但恒等式恰在这个
    方向上成立；交换版 R q0 q1 x = R (1−q1) (1−q0) (1−x) 为假（见文件头注释）。 -/
lemma R_mirror (q0 q1 x : ℝ) : R q0 q1 x = R (1 - q0) (1 - q1) (1 - x) := by
  unfold R
  have h1 : D (1 - x) (1 - q0) = D x q0 := D_mirror x q0
  have h2 : D (1 - x) (1 - (1 - q1)) = D x (1 - q1) := by
    have hq : 1 - (1 - q1) = q1 := by ring
    rw [hq]
    exact (D_swap_mirror x q1).symm
  have h3 : D (1 - x) (1 - q1) = D x q1 := D_mirror x q1
  rw [h1, h2, h3]

/-- R 的换元形态：中间项 D x (1−q1) = D (1−x) q1。 -/
lemma R_swap_form (q0 q1 x : ℝ) : R q0 q1 x = D x q0 + D (1 - x) q1 - D x q1 := by
  unfold R
  rw [D_swap_mirror x q1]

-- 第 2 层：x̄ 的闭式与交叉点 -----------------------------------------------------

/-- x̄：使 D(x̄‖q₀)=D(x̄‖q₁) 的交叉点（闭式）。
    x̄ = ln((1−q₀)/(1−q₁)) / ln(q₁(1−q₀)/(q₀(1−q₁)))。 -/
noncomputable def xbar (q0 q1 : ℝ) : ℝ :=
  log ((1 - q0) / (1 - q1)) / log (q1 * (1 - q0) / (q0 * (1 - q1)))

/-- D 关于第二参数之差：D(x‖q0)−D(x‖q1) = x·log(q1/q0) + (1−x)·log((1−q1)/(1−q0))。
    纯 log 代数（log_div），是 xbar_cross 的通用步骤。 -/
lemma D_sub_second (x q0 q1 : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1) :
    D x q0 - D x q1 = x * log (q1 / q0) + (1 - x) * log ((1 - q1) / (1 - q0)) := by
  unfold D
  have harr : x * log (x / q0) + (1 - x) * log ((1 - x) / (1 - q0))
            - (x * log (x / q1) + (1 - x) * log ((1 - x) / (1 - q1)))
          = x * (log (x / q0) - log (x / q1))
            + (1 - x) * (log ((1 - x) / (1 - q0)) - log ((1 - x) / (1 - q1))) := by
    ring
  rw [harr]
  have h1 : log (x / q0) - log (x / q1) = log (q1 / q0) := by
    rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hq0), Real.log_div (ne_of_gt hx0) (ne_of_gt hq1)]
    rw [Real.log_div (ne_of_gt hq1) (ne_of_gt hq0)]
    ring
  have h2 : log ((1 - x) / (1 - q0)) - log ((1 - x) / (1 - q1)) = log ((1 - q1) / (1 - q0)) := by
    rw [Real.log_div (ne_of_gt (by linarith : 0 < 1 - x)) (ne_of_gt (by linarith : 0 < 1 - q0)),
        Real.log_div (ne_of_gt (by linarith : 0 < 1 - x)) (ne_of_gt (by linarith : 0 < 1 - q1))]
    rw [Real.log_div (ne_of_gt (by linarith : 0 < 1 - q1)) (ne_of_gt (by linarith : 0 < 1 - q0))]
    ring
  rw [h1, h2]

/-- 核心结构引理：交叉点 x̄ 处 D(x̄‖q₀)=D(x̄‖q₁)。
    假设域 0<q₀<q₁<1−q₁<1−q₀（全部显式写出）。
    证明思路：设 A=log((1−q0)/(1−q1))、C=log(q1/q0)、B=log(q1(1−q0)/(q0(1−q1)))，
    有 B=C+A（log_mul）；由 D_sub_second，
    D(x‖q0)−D(x‖q1) = x·C − (1−x)·A，代入 x=A/B 即得 (A/B)·B − A = 0。 -/
lemma xbar_cross (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) :
    D (xbar q0 q1) q0 = D (xbar q0 q1) q1 := by
  -- 由假设链推出的正性与非零性
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  have hm1 : 0 < 1 - q1 := by linarith
  have hm0 : 0 < 1 - q0 := by linarith
  have hq0ne : q0 ≠ 0 := ne_of_gt hq0
  have hm1ne : 1 - q1 ≠ 0 := ne_of_gt hm1
  have hm0ne : 1 - q0 ≠ 0 := ne_of_gt hm0
  -- 记号：A、B、C
  unfold xbar
  set A : ℝ := log ((1 - q0) / (1 - q1)) with hAdef
  set B : ℝ := log (q1 * (1 - q0) / (q0 * (1 - q1))) with hBdef
  set C : ℝ := log (q1 / q0) with hCdef
  -- 基本正性：C = log(q1/q0) > 0，A = log((1−q0)/(1−q1)) > 0
  have hr1 : 0 < q1 / q0 := div_pos hq1 hq0
  have hr2 : 0 < (1 - q0) / (1 - q1) := div_pos hm0 hm1
  have hCpos : 0 < C := by
    rw [hCdef]
    exact Real.log_pos ((one_lt_div hq0).2 h01)
  have hApos : 0 < A := by
    rw [hAdef]
    exact Real.log_pos ((one_lt_div hm1).2 hm)
  -- B = C + A（log_mul 与域式化简）
  have hprod : (q1 / q0) * ((1 - q0) / (1 - q1)) = q1 * (1 - q0) / (q0 * (1 - q1)) := by
    field_simp [hq0ne, hm1ne]
  have hBsum : B = C + A := by
    rw [hBdef, ← hprod, hCdef, hAdef]
    exact Real.log_mul (ne_of_gt hr1) (ne_of_gt hr2)
  have hBpos : 0 < B := by
    rw [hBsum]
    exact add_pos hCpos hApos
  have hBne : B ≠ 0 := ne_of_gt hBpos
  -- x = A/B ∈ (0,1)
  have hx0 : 0 < A / B := div_pos hApos hBpos
  have hx1 : A / B < 1 := by
    have hAB : A < B := by
      rw [hBsum]
      linarith
    exact (div_lt_one hBpos).2 hAB
  -- 差式代入：D(x‖q0)−D(x‖q1) = x·C − (1−x)·A，在 x=A/B 处为零
  have hsub := D_sub_second (A / B) q0 q1 hx0 hx1 hq0 hq1 hq0l hq1l
  have hnegA : log ((1 - q1) / (1 - q0)) = -A := by
    have hfrac : (1 - q1) / (1 - q0) = ((1 - q0) / (1 - q1))⁻¹ := by
      field_simp [hm1ne, hm0ne]
    rw [hfrac, Real.log_inv ((1 - q0) / (1 - q1)), hAdef]
  have hzero : (A / B) * C + (1 - A / B) * (-A) = 0 := by
    calc
      (A / B) * C + (1 - A / B) * (-A) = (A / B) * (C + A) - A := by ring
      _ = (A / B) * B - A := by rw [hBsum]
      _ = 0 := by field_simp [hBne]; ring
  have hdiff : D (A / B) q0 - D (A / B) q1 = 0 := by
    rw [hsub, hnegA, hzero]
  exact sub_eq_zero.mp hdiff

-- 第 3 层：R 在 1/2 与 x̄ 处的值 ------------------------------------------------

/-- R(1/2) = D(1/2‖q0)：中间两项在 x=1/2 处相消（D_swap_mirror + 1−1/2=1/2）。 -/
lemma R_half (q0 q1 : ℝ) : R q0 q1 (1 / 2 : ℝ) = D (1 / 2 : ℝ) q0 := by
  unfold R
  have h : D (1 / 2 : ℝ) (1 - q1) = D (1 / 2 : ℝ) q1 := by
    rw [D_swap_mirror (1 / 2 : ℝ) q1]
    norm_num
  rw [h]
  ring

/-- R(x̄) = D(1−x̄‖q1)：xbar_cross 消去第一项与第三项，D_swap_mirror 换元。 -/
lemma R_xbar (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) :
    R q0 q1 (xbar q0 q1) = D (1 - xbar q0 q1) q1 := by
  unfold R
  rw [xbar_cross q0 q1 hq0 h01 h1m hm, D_swap_mirror (xbar q0 q1) q1]
  ring

-- 第 4 层：R 的导数与 x* 驻点（难） ---------------------------------------------

/-- x*：R 在 (0,1) 内的驻点（闭式）。
    x* = q0(1−q1)² / ((1−q0)q1² + q0(1−q1)²)。 -/
noncomputable def xstar (q0 q1 : ℝ) : ℝ :=
  q0 * (1 - q1) ^ 2 / ((1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2)

/-- ∂/∂x D(x‖q) = log(x/q) − log((1−x)/(1−q))（q 固定，0<x<1，0<q<1）。
    乘积法则 + HasDerivAt.log；x·(1/x) 与 (1−x)·(−1/(1−x)) 项相消。 -/
lemma hasDerivAt_D_first (x q : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun t : ℝ => D t q) (log (x / q) - log ((1 - x) / (1 - q))) x := by
  unfold D
  have h1 : HasDerivAt (fun t : ℝ => t * log (t / q)) (log (x / q) + 1) x := by
    have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hdiv : HasDerivAt (fun t : ℝ => t / q) (1 / q) x := hid.div_const q
    have hlog : HasDerivAt (fun t : ℝ => log (t / q)) ((1 / q) / (x / q)) x :=
      hdiv.log (ne_of_gt (div_pos hx0 hq0))
    have hmul : HasDerivAt (fun t : ℝ => t * log (t / q)) (1 * log (x / q) + x * ((1 / q) / (x / q))) x :=
      hid.mul hlog
    have hmul' : HasDerivAt (fun t : ℝ => t * log (t / q)) (log (x / q) + x * ((1 / q) / (x / q))) x := by
      simpa [one_mul] using hmul
    have hd : x * ((1 / q) / (x / q)) = 1 := by
      field_simp [ne_of_gt hx0, ne_of_gt hq0]
    have hdsum : log (x / q) + x * ((1 / q) / (x / q)) = log (x / q) + 1 := by
      rw [hd]
    exact hdsum ▸ hmul'
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * log ((1 - t) / (1 - q)))
      (-log ((1 - x) / (1 - q)) - 1) x := by
    have hsub1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) using 1
      · ext u
        simp
      · norm_num
    have hdiv2 : HasDerivAt (fun t : ℝ => (1 - t) / (1 - q)) ((-1) / (1 - q)) x :=
      hsub1.div_const (1 - q)
    have hlog2 : HasDerivAt (fun t : ℝ => log ((1 - t) / (1 - q)))
        (((-1) / (1 - q)) / ((1 - x) / (1 - q))) x :=
      hdiv2.log (ne_of_gt (div_pos (by linarith : 0 < 1 - x) (by linarith : 0 < 1 - q)))
    have hmul2 : HasDerivAt (fun t : ℝ => (1 - t) * log ((1 - t) / (1 - q)))
        ((-1) * log ((1 - x) / (1 - q)) + (1 - x) * (((-1) / (1 - q)) / ((1 - x) / (1 - q)))) x :=
      hsub1.mul hlog2
    have hd2 : (1 - x) * (((-1) / (1 - q)) / ((1 - x) / (1 - q))) = -1 := by
      field_simp [ne_of_gt (by linarith : 0 < 1 - x), ne_of_gt (by linarith : 0 < 1 - q)]
    have hd2sum : (-1) * log ((1 - x) / (1 - q)) + (1 - x) * (((-1) / (1 - q)) / ((1 - x) / (1 - q)))
        = -log ((1 - x) / (1 - q)) - 1 := by
      rw [hd2]
      ring
    have h2' : HasDerivAt (fun t : ℝ => (1 - t) * log ((1 - t) / (1 - q)))
        (-log ((1 - x) / (1 - q)) - 1) x := hd2sum ▸ hmul2
    exact h2'
  have hsum0 := h1.add h2
  have hsum : HasDerivAt (fun t : ℝ => t * log (t / q) + (1 - t) * log ((1 - t) / (1 - q)))
      (log (x / q) - log ((1 - x) / (1 - q))) x := by
    have hd : (log (x / q) + 1) + (-log ((1 - x) / (1 - q)) - 1) = log (x / q) - log ((1 - x) / (1 - q)) := by
      ring
    convert hsum0 using 2
    ring
  exact hsum

/-- R 的导数显式：
    R'(x) = log(x/q0) − log((1−x)/(1−q0)) + log(x/(1−q1)) − log((1−x)/q1)
            − log(x/q1) + log((1−x)/(1−q1))。 -/
lemma hasDerivAt_R (q0 q1 x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1) :
    HasDerivAt (fun t : ℝ => R q0 q1 t)
      (log (x / q0) - log ((1 - x) / (1 - q0))
        + (log (x / (1 - q1)) - log ((1 - x) / q1))
        - (log (x / q1) - log ((1 - x) / (1 - q1)))) x := by
  unfold R
  have h1 := hasDerivAt_D_first x q0 hx0 hx1 hq0 hq0l
  have h2 : HasDerivAt (fun t : ℝ => D t (1 - q1))
      (log (x / (1 - q1)) - log ((1 - x) / q1)) x := by
    simpa using (hasDerivAt_D_first x (1 - q1) hx0 hx1 (by linarith : 0 < 1 - q1) (by linarith : 1 - q1 < 1))
  have h3 := hasDerivAt_D_first x q1 hx0 hx1 hq1 hq1l
  exact (h1.add h2).sub h3

/-- x* 的刻画方程：x*·((1−q0)q1² + q0(1−q1)²) = q0(1−q1)²。 -/
lemma xstar_defining (q0 q1 : ℝ) (hden : (1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2 ≠ 0) :
    xstar q0 q1 * ((1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2) = q0 * (1 - q1) ^ 2 := by
  unfold xstar
  exact div_mul_cancel₀ (q0 * (1 - q1) ^ 2) hden

/-- x* ∈ (0,1)（假设 0<q0、0<q1、q0<1、q1<1）。 -/
lemma xstar_pos (q0 q1 : ℝ) (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1) :
    0 < xstar q0 q1 := by
  unfold xstar
  have hden : 0 < (1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2 := by
    have h1' : 0 < (1 - q0) * q1 ^ 2 :=
      mul_pos (by linarith : 0 < 1 - q0) (sq_pos_of_ne_zero (ne_of_gt hq1))
    have h2' : 0 < q0 * (1 - q1) ^ 2 :=
      mul_pos hq0 (sq_pos_of_ne_zero (ne_of_gt (by linarith : 0 < 1 - q1)))
    exact add_pos h1' h2'
  have hnum : 0 < q0 * (1 - q1) ^ 2 :=
    mul_pos hq0 (sq_pos_of_ne_zero (ne_of_gt (by linarith : 0 < 1 - q1)))
  exact div_pos hnum hden

/-- x* < 1（假设 0<q0、0<q1、q0<1、q1<1）。 -/
lemma xstar_lt_one (q0 q1 : ℝ) (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1) :
    xstar q0 q1 < 1 := by
  unfold xstar
  have hden : 0 < (1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2 := by
    have h1' : 0 < (1 - q0) * q1 ^ 2 :=
      mul_pos (by linarith : 0 < 1 - q0) (sq_pos_of_ne_zero (ne_of_gt hq1))
    have h2' : 0 < q0 * (1 - q1) ^ 2 :=
      mul_pos hq0 (sq_pos_of_ne_zero (ne_of_gt (by linarith : 0 < 1 - q1)))
    exact add_pos h1' h2'
  have hlt : q0 * (1 - q1) ^ 2 < (1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2 := by
    have hpos : 0 < (1 - q0) * q1 ^ 2 :=
      mul_pos (by linarith : 0 < 1 - q0) (sq_pos_of_ne_zero (ne_of_gt hq1))
    linarith
  exact (div_lt_one hden).2 hlt

/-- x* 是 R 的驻点：HasDerivAt (fun t => R q0 q1 t) 0 (xstar q0 q1)。
    假设域 0<q0<q1<1−q1<1−q0（全显式）。
    思路：把 R' 的六项 log 差式并成单个 log（log_div/log_mul），
    再用 xstar_defining 证其参数为 1，log 1 = 0。 -/
lemma hasDerivAt_R_xstar (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (_hm : 1 - q1 < 1 - q0) :
    HasDerivAt (fun t : ℝ => R q0 q1 t) 0 (xstar q0 q1) := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  have hm1 : 0 < 1 - q1 := by linarith
  have hm0 : 0 < 1 - q0 := by linarith
  have hx0 : 0 < xstar q0 q1 := xstar_pos q0 q1 hq0 hq1 hq0l hq1l
  have hx1 : xstar q0 q1 < 1 := xstar_lt_one q0 q1 hq0 hq1 hq0l hq1l
  have hxm : 0 < 1 - xstar q0 q1 := by linarith
  let x := xstar q0 q1
  have hder : HasDerivAt (fun t : ℝ => R q0 q1 t)
      (log (x / q0) - log ((1 - x) / (1 - q0))
        + (log (x / (1 - q1)) - log ((1 - x) / q1))
        - (log (x / q1) - log ((1 - x) / (1 - q1)))) x :=
    hasDerivAt_R q0 q1 x hx0 hx1 hq0 hq1 hq0l hq1l
  have hdlog :
      log (x / q0) - log ((1 - x) / (1 - q0))
        + (log (x / (1 - q1)) - log ((1 - x) / q1))
        - (log (x / q1) - log ((1 - x) / (1 - q1)))
      = log (x * q1 ^ 2 * (1 - q0) / (q0 * (1 - x) * (1 - q1) ^ 2)) := by
    have hregroup : log (x / q0) - log ((1 - x) / (1 - q0))
        + (log (x / (1 - q1)) - log ((1 - x) / q1))
        - (log (x / q1) - log ((1 - x) / (1 - q1)))
      = (log (x / q0) - log (x / q1))
        + (log (x / (1 - q1)) - log ((1 - x) / (1 - q0)))
        + (log ((1 - x) / (1 - q1)) - log ((1 - x) / q1)) := by
      ring
    have hA : log (x / q0) - log (x / q1) = log (q1 / q0) := by
      rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hq0), Real.log_div (ne_of_gt hx0) (ne_of_gt hq1),
          Real.log_div (ne_of_gt hq1) (ne_of_gt hq0)]
      ring
    have hB : log (x / (1 - q1)) - log ((1 - x) / (1 - q0))
        = log (x * (1 - q0) / ((1 - q1) * (1 - x))) := by
      have hb1 : 0 < x / (1 - q1) := div_pos hx0 hm1
      have hb2 : 0 < (1 - x) / (1 - q0) := div_pos hxm hm0
      rw [← Real.log_div (ne_of_gt hb1) (ne_of_gt hb2)]
      congr 1
      field_simp [ne_of_gt hm1, ne_of_gt hm0]
    have hC : log ((1 - x) / (1 - q1)) - log ((1 - x) / q1) = log (q1 / (1 - q1)) := by
      rw [Real.log_div (ne_of_gt hxm) (ne_of_gt hm1), Real.log_div (ne_of_gt hxm) (ne_of_gt hq1),
          Real.log_div (ne_of_gt hq1) (ne_of_gt hm1)]
      ring
    rw [hregroup, hA, hB, hC]
    have hr1 : 0 < q1 / q0 := div_pos hq1 hq0
    have hmid : 0 < x * (1 - q0) / ((1 - q1) * (1 - x)) :=
      div_pos (mul_pos hx0 hm0) (mul_pos hm1 hxm)
    rw [← Real.log_mul (ne_of_gt hr1) (ne_of_gt hmid)]
    have h12 : 0 < (q1 / q0) * (x * (1 - q0) / ((1 - q1) * (1 - x))) := mul_pos hr1 hmid
    have hr3 : 0 < q1 / (1 - q1) := div_pos hq1 hm1
    rw [← Real.log_mul (ne_of_gt h12) (ne_of_gt hr3)]
    congr 1
    field_simp [ne_of_gt hq0, ne_of_gt hm1, ne_of_gt hxm]
  have hder1 : HasDerivAt (fun t : ℝ => R q0 q1 t)
      (log (x * q1 ^ 2 * (1 - q0) / (q0 * (1 - x) * (1 - q1) ^ 2))) x := by
    simpa [hdlog] using hder
  have hden : (1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2 ≠ 0 := by
    have h1' : 0 < (1 - q0) * q1 ^ 2 :=
      mul_pos hm0 (sq_pos_of_ne_zero (ne_of_gt hq1))
    have h2' : 0 < q0 * (1 - q1) ^ 2 :=
      mul_pos hq0 (sq_pos_of_ne_zero (ne_of_gt hm1))
    exact ne_of_gt (add_pos h1' h2')
  have hdef : x * ((1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2) = q0 * (1 - q1) ^ 2 :=
    xstar_defining q0 q1 hden
  have hratio : x * q1 ^ 2 * (1 - q0) / (q0 * (1 - x) * (1 - q1) ^ 2) = 1 := by
    have hden2 : q0 * (1 - x) * (1 - q1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt hq0) (ne_of_gt hxm)) (pow_ne_zero 2 (ne_of_gt hm1))
    rw [div_eq_iff hden2]
    nlinarith [hdef]
  have hder0 : HasDerivAt (fun t : ℝ => R q0 q1 t) 0 x := by
    simpa [hratio, log_one] using hder1
  exact hder0

-- 第 5 层：R' 的化简、单调性与 clamp 三情形的最小性 --------------------------------

/-- Rp：R 的导数化简为单个 log。
    Rp(q0,q1,x) = log(x·q1²·(1−q0) / (q0·(1−x)·(1−q1)²))。
    （与上面 hasDerivAt_R_xstar 里的 hdlog 是同一计算，独立重证一次，
      避免改动已验证引理的内部结构。） -/
noncomputable def Rp (q0 q1 x : ℝ) : ℝ :=
  log (x * q1 ^ 2 * (1 - q0) / (q0 * (1 - x) * (1 - q1) ^ 2))

/-- R 的导数化简形态：HasDerivAt (fun t => R q0 q1 t) (Rp q0 q1 x) x。
    六项 log 差式（hasDerivAt_R）并成单个 log（log_div/log_mul）。 -/
lemma hasDerivAt_R_simple (q0 q1 x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1) :
    HasDerivAt (fun t : ℝ => R q0 q1 t) (Rp q0 q1 x) x := by
  have hder := hasDerivAt_R q0 q1 x hx0 hx1 hq0 hq1 hq0l hq1l
  have hm0 : 0 < 1 - q0 := by linarith
  have hm1 : 0 < 1 - q1 := by linarith
  have hxm : 0 < 1 - x := by linarith
  have hdlog :
      log (x / q0) - log ((1 - x) / (1 - q0))
        + (log (x / (1 - q1)) - log ((1 - x) / q1))
        - (log (x / q1) - log ((1 - x) / (1 - q1)))
      = log (x * q1 ^ 2 * (1 - q0) / (q0 * (1 - x) * (1 - q1) ^ 2)) := by
    have hregroup : log (x / q0) - log ((1 - x) / (1 - q0))
        + (log (x / (1 - q1)) - log ((1 - x) / q1))
        - (log (x / q1) - log ((1 - x) / (1 - q1)))
      = (log (x / q0) - log (x / q1))
        + (log (x / (1 - q1)) - log ((1 - x) / (1 - q0)))
        + (log ((1 - x) / (1 - q1)) - log ((1 - x) / q1)) := by
      ring
    have hA : log (x / q0) - log (x / q1) = log (q1 / q0) := by
      rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hq0), Real.log_div (ne_of_gt hx0) (ne_of_gt hq1),
          Real.log_div (ne_of_gt hq1) (ne_of_gt hq0)]
      ring
    have hB : log (x / (1 - q1)) - log ((1 - x) / (1 - q0))
        = log (x * (1 - q0) / ((1 - q1) * (1 - x))) := by
      have hb1 : 0 < x / (1 - q1) := div_pos hx0 hm1
      have hb2 : 0 < (1 - x) / (1 - q0) := div_pos hxm hm0
      rw [← Real.log_div (ne_of_gt hb1) (ne_of_gt hb2)]
      congr 1
      field_simp [ne_of_gt hm1, ne_of_gt hm0]
    have hC : log ((1 - x) / (1 - q1)) - log ((1 - x) / q1) = log (q1 / (1 - q1)) := by
      rw [Real.log_div (ne_of_gt hxm) (ne_of_gt hm1), Real.log_div (ne_of_gt hxm) (ne_of_gt hq1),
          Real.log_div (ne_of_gt hq1) (ne_of_gt hm1)]
      ring
    rw [hregroup, hA, hB, hC]
    have hr1 : 0 < q1 / q0 := div_pos hq1 hq0
    have hmid : 0 < x * (1 - q0) / ((1 - q1) * (1 - x)) :=
      div_pos (mul_pos hx0 hm0) (mul_pos hm1 hxm)
    rw [← Real.log_mul (ne_of_gt hr1) (ne_of_gt hmid)]
    have h12 : 0 < (q1 / q0) * (x * (1 - q0) / ((1 - q1) * (1 - x))) := mul_pos hr1 hmid
    have hr3 : 0 < q1 / (1 - q1) := div_pos hq1 hm1
    rw [← Real.log_mul (ne_of_gt h12) (ne_of_gt hr3)]
    congr 1
    field_simp [ne_of_gt hq0, ne_of_gt hm1, ne_of_gt hxm]
  simpa [Rp, hdlog] using hder

/-- x* 处 Rp = 0：x* 的刻画方程（xstar_defining）恰使 log 参数为 1。 -/
lemma Rp_xstar (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (_hm : 1 - q1 < 1 - q0) : Rp q0 q1 (xstar q0 q1) = 0 := by
  unfold Rp
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  have hm1 : 0 < 1 - q1 := by linarith
  have hx1 : xstar q0 q1 < 1 := xstar_lt_one q0 q1 hq0 hq1 hq0l hq1l
  have hxm : 0 < 1 - xstar q0 q1 := by linarith
  have hden : (1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2 ≠ 0 := by
    have h1' : 0 < (1 - q0) * q1 ^ 2 :=
      mul_pos (by linarith : 0 < 1 - q0) (sq_pos_of_ne_zero (ne_of_gt hq1))
    have h2' : 0 < q0 * (1 - q1) ^ 2 :=
      mul_pos hq0 (sq_pos_of_ne_zero (ne_of_gt hm1))
    exact ne_of_gt (add_pos h1' h2')
  have hdef : xstar q0 q1 * ((1 - q0) * q1 ^ 2 + q0 * (1 - q1) ^ 2) = q0 * (1 - q1) ^ 2 :=
    xstar_defining q0 q1 hden
  have hratio : xstar q0 q1 * q1 ^ 2 * (1 - q0) / (q0 * (1 - xstar q0 q1) * (1 - q1) ^ 2) = 1 := by
    have hden2 : q0 * (1 - xstar q0 q1) * (1 - q1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt hq0) (ne_of_gt hxm)) (pow_ne_zero 2 (ne_of_gt hm1))
    rw [div_eq_iff hden2]
    nlinarith [hdef]
  rw [hratio, log_one]

-- x̄ 的三个基本结构引理（xbar_cross 内部用过同样的计算，这里显式导出） --------------

/-- x̄ 的分子 log 正性：log((1−q0)/(1−q1)) > 0（由 1−q1 < 1−q0）。 -/
lemma xbar_log_A_pos (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) : 0 < log ((1 - q0) / (1 - q1)) := by
  have hm1 : 0 < 1 - q1 := by linarith
  exact Real.log_pos ((one_lt_div hm1).2 hm)

/-- x̄ 的分母 log 正性：log(q1(1−q0)/(q0(1−q1))) > 0（由 q0 < q1）。 -/
lemma xbar_log_B_pos (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (_hm : 1 - q1 < 1 - q0) : 0 < log (q1 * (1 - q0) / (q0 * (1 - q1))) := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hm1 : 0 < 1 - q1 := by linarith
  exact Real.log_pos ((one_lt_div (mul_pos hq0 hm1)).2 (by nlinarith))

/-- x̄ 的分母 log 拆分：log(q1(1−q0)/(q0(1−q1))) = log(q1/q0) + log((1−q0)/(1−q1))。 -/
lemma xbar_log_B_sum (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (_hm : 1 - q1 < 1 - q0) :
    log (q1 * (1 - q0) / (q0 * (1 - q1))) = log (q1 / q0) + log ((1 - q0) / (1 - q1)) := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hm0 : 0 < 1 - q0 := by linarith
  have hm1 : 0 < 1 - q1 := by linarith
  have hprod : (q1 / q0) * ((1 - q0) / (1 - q1)) = q1 * (1 - q0) / (q0 * (1 - q1)) := by
    field_simp [ne_of_gt hq0, ne_of_gt hm1]
  rw [← hprod]
  exact Real.log_mul (ne_of_gt (div_pos hq1 hq0)) (ne_of_gt (div_pos hm0 hm1))

/-- x̄ ∈ (0,1)。 -/
lemma xbar_pos (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) : 0 < xbar q0 q1 := by
  unfold xbar
  exact div_pos (xbar_log_A_pos q0 q1 hq0 h01 h1m hm) (xbar_log_B_pos q0 q1 hq0 h01 h1m hm)

/-- x̄ < 1。 -/
lemma xbar_lt_one (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) : xbar q0 q1 < 1 := by
  unfold xbar
  have hCpos : 0 < log (q1 / q0) := Real.log_pos ((one_lt_div hq0).2 h01)
  have hBpos := xbar_log_B_pos q0 q1 hq0 h01 h1m hm
  have hBsum := xbar_log_B_sum q0 q1 hq0 h01 h1m hm
  have hAB : log ((1 - q0) / (1 - q1)) < log (q1 * (1 - q0) / (q0 * (1 - q1))) := by
    rw [hBsum]
    linarith
  exact (div_lt_one hBpos).2 hAB

/-- x̄ < 1/2（严格：由 q0+q1 < 2·q1 < 1 推出 log((1−q0)/(1−q1)) < log(q1/q0)）。 -/
lemma xbar_lt_half (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) : xbar q0 q1 < 1 / 2 := by
  unfold xbar
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hm0 : 0 < 1 - q0 := by linarith
  have hm1 : 0 < 1 - q1 := by linarith
  have hBpos := xbar_log_B_pos q0 q1 hq0 h01 h1m hm
  have hBsum := xbar_log_B_sum q0 q1 hq0 h01 h1m hm
  have hAC : log ((1 - q0) / (1 - q1)) < log (q1 / q0) := by
    apply Real.log_lt_log
    · exact div_pos hm0 hm1
    · rw [div_lt_div_iff₀ hm1 hq0]
      nlinarith
  have hmain : log ((1 - q0) / (1 - q1)) < (1 / 2) * log (q1 * (1 - q0) / (q0 * (1 - q1))) := by
    rw [hBsum]
    linarith
  exact (div_lt_iff₀ hBpos).2 hmain

/-- Rp 在 (0,1) 上严格单调增：
    Rp = log ∘ (x ↦ x/(1−x) · 正常数 q1²(1−q0)/(q0(1−q1)²))，两个因子都严格增。
    此路线替代任务书的 R'' 二阶导路线：R'' = 1/(x(1−x)) 的三项系数 1+1−1=1
    形式化需二次求导 HasDerivAt 链（HasDerivAt 的 log 复合再求导），比
    "R' = 单个 log + 严格增复合" 的单调性路线更重，故取后者。 -/
lemma Rp_strictMonoOn (q0 q1 : ℝ) (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1) :
    StrictMonoOn (fun x : ℝ => Rp q0 q1 x) (Set.Ioo 0 1) := by
  intro t ht s hs hts
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hs1 : s < 1 := hs.2
  have htm : 0 < 1 - t := by linarith
  have hsm : 0 < 1 - s := by linarith
  have hm0 : 0 < 1 - q0 := by linarith
  have hm1 : 0 < 1 - q1 := by linarith
  have hconst : 0 < q1 ^ 2 * (1 - q0) / (q0 * (1 - q1) ^ 2) :=
    div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hq1)) hm0)
      (mul_pos hq0 (sq_pos_of_ne_zero (ne_of_gt hm1)))
  unfold Rp
  apply Real.log_lt_log
  · exact div_pos (mul_pos (mul_pos ht0 (sq_pos_of_ne_zero (ne_of_gt hq1))) hm0)
      (mul_pos (mul_pos hq0 htm) (sq_pos_of_ne_zero (ne_of_gt hm1)))
  · have hfrac : t / (1 - t) < s / (1 - s) := by
      rw [div_lt_div_iff₀ htm hsm]
      nlinarith
    have hmul : t / (1 - t) * (q1 ^ 2 * (1 - q0) / (q0 * (1 - q1) ^ 2))
        < s / (1 - s) * (q1 ^ 2 * (1 - q0) / (q0 * (1 - q1) ^ 2)) :=
      mul_lt_mul_of_pos_right hfrac hconst
    have h1 : t * q1 ^ 2 * (1 - q0) / (q0 * (1 - t) * (1 - q1) ^ 2)
        = t / (1 - t) * (q1 ^ 2 * (1 - q0) / (q0 * (1 - q1) ^ 2)) := by
      field_simp [ne_of_gt htm, ne_of_gt hq0, pow_ne_zero 2 (ne_of_gt hm1)]
    have h2 : s * q1 ^ 2 * (1 - q0) / (q0 * (1 - s) * (1 - q1) ^ 2)
        = s / (1 - s) * (q1 ^ 2 * (1 - q0) / (q0 * (1 - q1) ^ 2)) := by
      field_simp [ne_of_gt hsm, ne_of_gt hq0, pow_ne_zero 2 (ne_of_gt hm1)]
    rwa [h1, h2]

/-- 符号引理 1：x* < c（且 c∈(0,1)）⇒ 0 < Rp c（Rp 严格增 + Rp x* = 0）。 -/
lemma Rp_pos_of_xstar_lt (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hxc : xstar q0 q1 < c) : 0 < Rp q0 q1 c := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  have hx0 : 0 < xstar q0 q1 := xstar_pos q0 q1 hq0 hq1 hq0l hq1l
  have hx1 : xstar q0 q1 < 1 := xstar_lt_one q0 q1 hq0 hq1 hq0l hq1l
  have hlt : Rp q0 q1 (xstar q0 q1) < Rp q0 q1 c :=
    (Rp_strictMonoOn q0 q1 hq0 hq1 hq0l hq1l) ⟨hx0, hx1⟩ ⟨hc0, hc1⟩ hxc
  have hzero : Rp q0 q1 (xstar q0 q1) = 0 := Rp_xstar q0 q1 hq0 h01 h1m hm
  linarith

/-- 符号引理 2：c < x*（且 c∈(0,1)）⇒ Rp c < 0。 -/
lemma Rp_neg_of_lt_xstar (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hcx : c < xstar q0 q1) : Rp q0 q1 c < 0 := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  have hx0 : 0 < xstar q0 q1 := xstar_pos q0 q1 hq0 hq1 hq0l hq1l
  have hx1 : xstar q0 q1 < 1 := xstar_lt_one q0 q1 hq0 hq1 hq0l hq1l
  have hlt : Rp q0 q1 c < Rp q0 q1 (xstar q0 q1) :=
    (Rp_strictMonoOn q0 q1 hq0 hq1 hq0l hq1l) ⟨hc0, hc1⟩ ⟨hx0, hx1⟩ hcx
  have hzero : Rp q0 q1 (xstar q0 q1) = 0 := Rp_xstar q0 q1 hq0 h01 h1m hm
  linarith

/-- 单调性引理（Lagrange 中值定理）：a < b、[a,b] ⊆ (0,1)、Rp ≥ 0 on (a,b) ⇒ R a ≤ R b。
    R b − R a = (b−a)·Rp c ≥ 0。 -/
lemma R_mono_of_Rp_nonneg (q0 q1 : ℝ) (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1)
    {a b : ℝ} (hab : a < b) (ha0 : 0 < a) (hb1 : b < 1)
    (hpos : ∀ c ∈ Set.Ioo a b, 0 ≤ Rp q0 q1 c) :
    R q0 q1 a ≤ R q0 q1 b := by
  have hcont : ContinuousOn (fun t : ℝ => R q0 q1 t) (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt (by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
      exact (hasDerivAt_R q0 q1 t ht0 ht1 hq0 hq1 hq0l hq1l).continuousAt)
  obtain ⟨c, hcI, hcEq⟩ :=
    exists_hasDerivAt_eq_slope (fun t : ℝ => R q0 q1 t) (fun t : ℝ => Rp q0 q1 t) hab hcont
      (fun t ht => hasDerivAt_R_simple q0 q1 t (lt_trans ha0 ht.1) (lt_trans ht.2 hb1)
        hq0 hq1 hq0l hq1l)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hle : 0 ≤ (R q0 q1 b - R q0 q1 a) / (b - a) := by
    rw [← hcEq]
    exact hpos c hcI
  have hnonneg : 0 ≤ R q0 q1 b - R q0 q1 a := by
    have hmul : 0 ≤ ((R q0 q1 b - R q0 q1 a) / (b - a)) * (b - a) :=
      mul_nonneg hle (le_of_lt hba)
    have hrew : ((R q0 q1 b - R q0 q1 a) / (b - a)) * (b - a) = R q0 q1 b - R q0 q1 a :=
      div_mul_cancel₀ (R q0 q1 b - R q0 q1 a) (ne_of_gt hba)
    exact hrew ▸ hmul
  linarith

/-- 单调性引理（Lagrange 中值定理）：a < b、[a,b] ⊆ (0,1)、Rp ≤ 0 on (a,b) ⇒ R b ≤ R a。 -/
lemma R_mono_of_Rp_nonpos (q0 q1 : ℝ) (hq0 : 0 < q0) (hq1 : 0 < q1) (hq0l : q0 < 1) (hq1l : q1 < 1)
    {a b : ℝ} (hab : a < b) (ha0 : 0 < a) (hb1 : b < 1)
    (hneg : ∀ c ∈ Set.Ioo a b, Rp q0 q1 c ≤ 0) :
    R q0 q1 b ≤ R q0 q1 a := by
  have hcont : ContinuousOn (fun t : ℝ => R q0 q1 t) (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt (by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
      exact (hasDerivAt_R q0 q1 t ht0 ht1 hq0 hq1 hq0l hq1l).continuousAt)
  obtain ⟨c, hcI, hcEq⟩ :=
    exists_hasDerivAt_eq_slope (fun t : ℝ => R q0 q1 t) (fun t : ℝ => Rp q0 q1 t) hab hcont
      (fun t ht => hasDerivAt_R_simple q0 q1 t (lt_trans ha0 ht.1) (lt_trans ht.2 hb1)
        hq0 hq1 hq0l hq1l)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hle : (R q0 q1 b - R q0 q1 a) / (b - a) ≤ 0 := by
    rw [← hcEq]
    exact hneg c hcI
  have hnonpos : R q0 q1 b - R q0 q1 a ≤ 0 := by
    have hmul : ((R q0 q1 b - R q0 q1 a) / (b - a)) * (b - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hba)
    have hrew : ((R q0 q1 b - R q0 q1 a) / (b - a)) * (b - a) = R q0 q1 b - R q0 q1 a :=
      div_mul_cancel₀ (R q0 q1 b - R q0 q1 a) (ne_of_gt hba)
    exact hrew ▸ hmul
  linarith

-- clamp 三情形 -------------------------------------------------------------------

/-- 情形 1：x* ≤ x̄ 时，R 在 [x̄,1/2] 上最小值在 x̄。 -/
lemma R_min_of_xstar_le_xbar (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) (hxs : xstar q0 q1 ≤ xbar q0 q1) {x : ℝ}
    (hxa : xbar q0 q1 ≤ x) (hx : x ≤ 1 / 2) :
    R q0 q1 (xbar q0 q1) ≤ R q0 q1 x := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  by_cases hEq : xbar q0 q1 = x
  · rw [hEq]
  · have hlt : xbar q0 q1 < x := lt_of_le_of_ne hxa hEq
    have hxb0 : 0 < xbar q0 q1 := xbar_pos q0 q1 hq0 h01 h1m hm
    have hx1 : x < 1 := by linarith
    exact R_mono_of_Rp_nonneg q0 q1 hq0 hq1 hq0l hq1l hlt hxb0 hx1
      (by
        intro c hc
        have hc0 : 0 < c := lt_trans hxb0 hc.1
        have hc1 : c < 1 := lt_trans hc.2 hx1
        have hcx : xstar q0 q1 < c := lt_of_le_of_lt hxs hc.1
        exact le_of_lt (Rp_pos_of_xstar_lt q0 q1 hq0 h01 h1m hm hc0 hc1 hcx))

/-- 情形 2：x̄ ≤ x* ≤ 1/2 时，R 在 [x̄,1/2] 上最小值在 x*。
    x ∈ [x̄,x*] 用 Rp ≤ 0 段（R 减），x ∈ [x*,1/2] 用 Rp ≥ 0 段（R 增）。 -/
lemma R_min_of_xbar_le_xstar_le_half (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1)
    (h1m : q1 < 1 - q1) (hm : 1 - q1 < 1 - q0) (_hax : xbar q0 q1 ≤ xstar q0 q1)
    (_hxh : xstar q0 q1 ≤ 1 / 2) {x : ℝ} (hxa : xbar q0 q1 ≤ x) (hx : x ≤ 1 / 2) :
    R q0 q1 (xstar q0 q1) ≤ R q0 q1 x := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  have hxs0 : 0 < xstar q0 q1 := xstar_pos q0 q1 hq0 hq1 hq0l hq1l
  have hxs1 : xstar q0 q1 < 1 := xstar_lt_one q0 q1 hq0 hq1 hq0l hq1l
  have hxb0 : 0 < xbar q0 q1 := xbar_pos q0 q1 hq0 h01 h1m hm
  by_cases hle : x ≤ xstar q0 q1
  · by_cases hEq : x = xstar q0 q1
    · rw [hEq]
    · have hlt : x < xstar q0 q1 := lt_of_le_of_ne hle hEq
      have hx0 : 0 < x := lt_of_lt_of_le hxb0 hxa
      exact R_mono_of_Rp_nonpos q0 q1 hq0 hq1 hq0l hq1l hlt hx0 hxs1
        (by
          intro c hc
          have hc0 : 0 < c := lt_trans hx0 hc.1
          have hc1 : c < 1 := lt_trans hc.2 hxs1
          exact le_of_lt (Rp_neg_of_lt_xstar q0 q1 hq0 h01 h1m hm hc0 hc1 hc.2))
  · have hlt : xstar q0 q1 < x := lt_of_not_ge hle
    have hx1 : x < 1 := by linarith
    exact R_mono_of_Rp_nonneg q0 q1 hq0 hq1 hq0l hq1l hlt hxs0 hx1
      (by
        intro c hc
        have hc0 : 0 < c := lt_trans hxs0 hc.1
        have hc1 : c < 1 := lt_trans hc.2 hx1
        exact le_of_lt (Rp_pos_of_xstar_lt q0 q1 hq0 h01 h1m hm hc0 hc1 hc.1))

/-- 情形 3：1/2 ≤ x* 时，R 在 [x̄,1/2] 上最小值在 1/2。 -/
lemma R_min_of_half_le_xstar (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) (hhx : 1 / 2 ≤ xstar q0 q1) {x : ℝ}
    (hxa : xbar q0 q1 ≤ x) (hx : x ≤ 1 / 2) :
    R q0 q1 (1 / 2) ≤ R q0 q1 x := by
  have hq1 : 0 < q1 := lt_trans hq0 h01
  have hq0l : q0 < 1 := by linarith
  have hq1l : q1 < 1 := by linarith
  have hxb0 : 0 < xbar q0 q1 := xbar_pos q0 q1 hq0 h01 h1m hm
  by_cases hEq : x = 1 / 2
  · rw [hEq]
  · have hlt : x < 1 / 2 := lt_of_le_of_ne hx hEq
    have hx0 : 0 < x := lt_of_lt_of_le hxb0 hxa
    have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
    exact R_mono_of_Rp_nonpos q0 q1 hq0 hq1 hq0l hq1l hlt hx0 hhalf1
      (by
        intro c hc
        have hc0 : 0 < c := lt_trans hx0 hc.1
        have hc1 : c < 1 := lt_trans hc.2 hhalf1
        have hcx : c < xstar q0 q1 := lt_of_lt_of_le hc.2 hhx
        exact le_of_lt (Rp_neg_of_lt_xstar q0 q1 hq0 h01 h1m hm hc0 hc1 hcx))

/-- 区间投影：clamp a b x = max a (min x b)，把 x 投影到 [a,b]。
    （任务书的 clamp xbar x := max xbar (min x (1/2)) 是 a=x̄、b=1/2 的特例。） -/
noncomputable def clamp (a b x : ℝ) : ℝ := max a (min x b)

/-- 主定理：λ = R(q0,q1,·) 在 [x̄,1/2] 上的最小值点正是 clamp(x*, x̄, 1/2)。
    三情形合并：x* ≤ x̄ ⇒ min 在 x̄；x̄ < x* ≤ 1/2 ⇒ min 在 x*；1/2 < x* ⇒ min 在 1/2。 -/
lemma R_min_clamp (q0 q1 : ℝ) (hq0 : 0 < q0) (h01 : q0 < q1) (h1m : q1 < 1 - q1)
    (hm : 1 - q1 < 1 - q0) {x : ℝ} (hxa : xbar q0 q1 ≤ x) (hx : x ≤ 1 / 2) :
    R q0 q1 (clamp (xbar q0 q1) (1 / 2) (xstar q0 q1)) ≤ R q0 q1 x := by
  have hxbhalf : xbar q0 q1 < 1 / 2 := xbar_lt_half q0 q1 hq0 h01 h1m hm
  by_cases h1 : xstar q0 q1 ≤ xbar q0 q1
  · have hclamp : clamp (xbar q0 q1) (1 / 2) (xstar q0 q1) = xbar q0 q1 := by
      unfold clamp
      have hmin : min (xstar q0 q1) (1 / 2) = xstar q0 q1 := by
        apply min_eq_left_iff.mpr
        exact le_trans h1 (le_of_lt hxbhalf)
      rw [hmin]
      exact max_eq_left h1
    rw [hclamp]
    exact R_min_of_xstar_le_xbar q0 q1 hq0 h01 h1m hm h1 hxa hx
  · have hgt : xbar q0 q1 < xstar q0 q1 := lt_of_not_ge h1
    by_cases h2 : xstar q0 q1 ≤ 1 / 2
    · have hclamp : clamp (xbar q0 q1) (1 / 2) (xstar q0 q1) = xstar q0 q1 := by
        unfold clamp
        have hmin : min (xstar q0 q1) (1 / 2) = xstar q0 q1 := min_eq_left_iff.mpr h2
        rw [hmin]
        exact max_eq_right (le_of_lt hgt)
      rw [hclamp]
      exact R_min_of_xbar_le_xstar_le_half q0 q1 hq0 h01 h1m hm (le_of_lt hgt) h2 hxa hx
    · have hhalf : 1 / 2 < xstar q0 q1 := lt_of_not_ge h2
      have hclamp : clamp (xbar q0 q1) (1 / 2) (xstar q0 q1) = 1 / 2 := by
        unfold clamp
        have hmin : min (xstar q0 q1) (1 / 2) = 1 / 2 := min_eq_right_iff.mpr (le_of_lt hhalf)
        rw [hmin]
        exact max_eq_right (le_of_lt hxbhalf)
      rw [hclamp]
      exact R_min_of_half_le_xstar q0 q1 hq0 h01 h1m hm (le_of_lt hhalf) hxa hx

end LambdaLaw