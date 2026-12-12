import Mathlib

set_option maxHeartbeats 4000000

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! O3 · 经验守恒缺陷估计的集中性（确定性核心）

  两条定理：

  1. h2 的连续模：x, y ∈ [0,1] 时 |h2 x − h2 y| ≤ 2·|x−y|·(1+|log |x−y||)，L = 2。
     证法：先证 |x·log x − y·log y| ≤ |x−y|·(1+|log |x−y||)（x ≤ y 时用
     log(y/x) ≤ y/x − 1 得 x·log(y/x) ≤ y−x，下半由 y·log y − x·log x ≥ (y−x)·log y），
     再拿 h2 的两半各用一次。
  2. 主定理（确定性核心）：|m̂−m|、|q̂0−q0|、|q̂1−q1| ≤ δ 时
     |ΔC(m̂,q̂0,q̂1) − ΔC(m,q0,q1)| ≤ 14·δ·(1+|log δ|)，C = 14。
     证法：ΔC 是 h2 的仿射组合，三项三角不等式 + 定理 1 的单调化
     （t·(1+|log t|) 在 [0,1] 上单调增）；q̄ 的扰动 |q̄̂−q̄| ≤ 2δ。
     δ=0 时右侧为 0（log 0 = 0），即参数相等则估计相等。 -/

namespace O3Concentration

noncomputable section

open Real

/-- 二元熵。 -/
def h2 (x : ℝ) : ℝ := -x * log x - (1 - x) * log (1 - x)

/-- 混合均值 q̄ = (1−m)q0 + m·q1。 -/
def qbar (m q0 q1 : ℝ) : ℝ := (1 - m) * q0 + m * q1

/-- 经验守恒缺陷估计 ΔC(m,q0,q1) = h2(q̄) − (1−m)·h2(q0) − m·h2(q1)。 -/
def DC (m q0 q1 : ℝ) : ℝ := h2 (qbar m q0 q1) - (1 - m) * h2 q0 - m * h2 q1

/-! ## 准备：log 的初等界 -/

/-- x ≤ y 时 x·(log y − log x) ≤ y − x（log(y/x) ≤ y/x − 1 两边乘 x）。 -/
lemma x_mul_log_sub_le (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    x * (log y - log x) ≤ y - x := by
  rcases lt_or_eq_of_le hx0 with hx | rfl
  · have hy0 : 0 < y := lt_of_lt_of_le hx hxy
    have hd : 0 < y / x := div_pos hy0 hx
    have hle : log (y / x) ≤ y / x - 1 := log_le_sub_one_of_pos hd
    have hmul : x * log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hle (le_of_lt hx)
    have hdiv : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hx]
    rw [hdiv] at hmul
    have hld : log (y / x) = log y - log x := log_div (ne_of_gt hy0) (ne_of_gt hx)
    rw [hld] at hmul
    exact hmul
  · simp
    exact hxy

/-- log 2 > 0（log 2 = −log(1/2)，而 log(1/2) ≤ −1/2 < 0）。 -/
lemma log_two_pos : 0 < log 2 := by
  have hlog2 : log 2 = -log (1 / 2) := by
    rw [← log_inv (1 / 2 : ℝ)]
    norm_num
  have hhalf : log (1 / 2) < 0 := by
    have hle : log (1 / 2) ≤ 1 / 2 - 1 := log_le_sub_one_of_pos (by norm_num : 0 < (1 / 2 : ℝ))
    linarith
  rw [hlog2]
  exact neg_pos.mpr hhalf

/-- log 2 ≤ 1（1 − 1/t ≤ log t 取 t = 1/2 得 log(1/2) ≥ −1）。 -/
lemma log_two_le_one : log 2 ≤ 1 := by
  have hlog2 : log 2 = -log (1 / 2) := by
    rw [← log_inv (1 / 2 : ℝ)]
    norm_num
  have hhalf : -1 ≤ log (1 / 2) := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : 0 < (1 / 2 : ℝ))
    linarith
  rw [hlog2]
  linarith

/-! ## 定理 1：h2 的连续模，L = 2 -/

/-- x ≤ y 时的定向版：|x·log x − y·log y| ≤ (y−x)·(1+|log(y−x)|)。 -/
lemma xlogx_cont_aux (x y : ℝ) (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hxy : x ≤ y) :
    |x * log x - y * log y| ≤ (y - x) * (1 + |log (y - x)|) := by
  by_cases hyx : y = x
  · subst y
    simp
  · have ht : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne hxy (Ne.symm hyx))
    have hly : log y ≤ 0 := Real.log_nonpos hy0 hy1
    have hdecomp : y * log y - x * log x = x * (log y - log x) + (y - x) * log y := by ring
    have hupper : y * log y - x * log x ≤ y - x := by
      rw [hdecomp]
      have h1 : x * (log y - log x) ≤ y - x := x_mul_log_sub_le x y hx0 hxy
      have h2 : (y - x) * log y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hly
      linarith
    have hlower : -((y - x) * (1 + |log y|)) ≤ y * log y - x * log x := by
      rw [hdecomp]
      have h1 : 0 ≤ x * (log y - log x) := by
        by_cases hxpos : 0 < x
        · have hlog : log x ≤ log y := log_le_log hxpos hxy
          exact mul_nonneg (le_of_lt hxpos) (sub_nonneg.mpr hlog)
        · have hxle0 : x ≤ 0 := le_of_not_gt hxpos
          have hx0' : x = 0 := le_antisymm hxle0 hx0
          rw [hx0']
          simp
      have h2 : -(y - x) * (1 + |log y|) ≤ (y - x) * log y := by
        have hrew : (y - x) * log y = -((y - x) * |log y|) := by
          rw [abs_of_nonpos hly]
          ring
        rw [hrew]
        have hmul : (y - x) * |log y| ≤ (y - x) * (1 + |log y|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (log y)]) (le_of_lt ht)
        linarith
      linarith
    have hupper' : y * log y - x * log x ≤ (y - x) * (1 + |log y|) := by
      have hle : y - x ≤ (y - x) * (1 + |log y|) := by
        have hmul : (y - x) * 1 ≤ (y - x) * (1 + |log y|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (log y)]) (le_of_lt ht)
        simpa using hmul
      exact le_trans hupper hle
    have habs : |y * log y - x * log x| ≤ (y - x) * (1 + |log y|) := by
      rw [abs_le]
      exact ⟨hlower, hupper'⟩
    have hly2 : |log y| ≤ |log (y - x)| := by
      have hlt : log (y - x) ≤ 0 := Real.log_nonpos (le_of_lt ht) (by linarith)
      have hle' : log (y - x) ≤ log y := log_le_log ht (by linarith)
      have hneg : -log y ≤ -log (y - x) := neg_le_neg hle'
      rw [abs_of_nonpos hly, abs_of_nonpos hlt]
      exact hneg
    have hfinal : (y - x) * (1 + |log y|) ≤ (y - x) * (1 + |log (y - x)|) :=
      mul_le_mul_of_nonneg_left (by linarith [hly2]) (le_of_lt ht)
    calc
      |x * log x - y * log y| = |y * log y - x * log x| := by rw [abs_sub_comm]
      _ ≤ (y - x) * (1 + |log y|) := habs
      _ ≤ (y - x) * (1 + |log (y - x)|) := hfinal

/-- |x·log x − y·log y| ≤ |x−y|·(1+|log |x−y||)，x,y ∈ [0,1]。 -/
lemma xlogx_cont (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x * log x - y * log y| ≤ |x - y| * (1 + |log (|x - y|)|) := by
  by_cases hxy : x ≤ y
  · have h := xlogx_cont_aux x y hx0 hx1 hy0 hy1 hxy
    simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using h
  · have hyx : y ≤ x := le_of_lt (lt_of_not_ge hxy)
    have h := xlogx_cont_aux y x hy0 hy1 hx0 hx1 hyx
    have hxy_nonneg : 0 ≤ x - y := sub_nonneg.mpr hyx
    simpa [abs_of_nonneg hxy_nonneg, abs_sub_comm] using h

/-- 定理 1：h2 的连续模，L = 2。 -/
theorem h2_cont (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |h2 x - h2 y| ≤ 2 * |x - y| * (1 + |log (|x - y|)|) := by
  have hf1 := xlogx_cont x y hx0 hx1 hy0 hy1
  have hf2 := xlogx_cont (1 - x) (1 - y) (sub_nonneg.mpr hx1) (by linarith) (sub_nonneg.mpr hy1) (by linarith)
  have hB : |(1 - x) * log (1 - x) - (1 - y) * log (1 - y)| ≤ |x - y| * (1 + |log (|x - y|)|) := by
    have hsub : (1 - x) - (1 - y) = y - x := by ring
    simpa [hsub, abs_sub_comm] using hf2
  have htri : |(-x * log x - (1 - x) * log (1 - x)) - (-y * log y - (1 - y) * log (1 - y))| ≤
      |(-x * log x) - (-y * log y)| + |(-(1 - x) * log (1 - x)) - (-(1 - y) * log (1 - y))| := by
    have hgrp : (-x * log x - (1 - x) * log (1 - x)) - (-y * log y - (1 - y) * log (1 - y))
        = ((-x * log x) - (-y * log y)) + ((-(1 - x) * log (1 - x)) - (-(1 - y) * log (1 - y))) := by ring
    rw [hgrp]
    exact abs_add_le ((-x * log x) - (-y * log y)) ((-(1 - x) * log (1 - x)) - (-(1 - y) * log (1 - y)))
  have hA : |(-x * log x) - (-y * log y)| ≤ |x - y| * (1 + |log (|x - y|)|) := by
    have hneq : (-x * log x) - (-y * log y) = y * log y - x * log x := by ring
    rw [hneq]
    simpa [abs_sub_comm] using hf1
  have hB' : |(-(1 - x) * log (1 - x)) - (-(1 - y) * log (1 - y))| ≤ |x - y| * (1 + |log (|x - y|)|) := by
    have hneq : (-(1 - x) * log (1 - x)) - (-(1 - y) * log (1 - y))
        = (1 - y) * log (1 - y) - (1 - x) * log (1 - x) := by ring
    rw [hneq]
    simpa [abs_sub_comm] using hB
  have hsum : |(-x * log x) - (-y * log y)| + |(-(1 - x) * log (1 - x)) - (-(1 - y) * log (1 - y))|
      ≤ 2 * |x - y| * (1 + |log (|x - y|)|) := by
    nlinarith [hA, hB']
  unfold h2
  nlinarith [htri, hsum]

/-! ## 连续模的单调化与 h2 的 [0,1] 界 -/

/-- t ↦ t·(1−log t) 在 [0,1] 上单调增（初等：log(d/t) ≤ d/t − 1）。 -/
lemma mul_one_sub_log_mono {t d : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ d) (hd1 : d ≤ 1) :
    t * (1 - log t) ≤ d * (1 - log d) := by
  by_cases ht : t = 0
  · subst t
    have hlogd : log d ≤ 0 := Real.log_nonpos htd hd1
    have hpos : 0 ≤ d * (1 - log d) := mul_nonneg htd (sub_nonneg.mpr (by linarith [hlogd]))
    simpa using hpos
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hd0 : 0 < d := lt_of_lt_of_le htpos htd
    have hlogt_le : t * (log d - log t) ≤ d - t := x_mul_log_sub_le t d ht0 htd
    have hlogd : log d ≤ 0 := Real.log_nonpos (le_of_lt hd0) hd1
    have hdiff : 0 ≤ d * (1 - log d) - t * (1 - log t) := by
      have hring : d * (1 - log d) - t * (1 - log t)
          = (d - t) * (1 - log d) - t * (log d - log t) := by ring
      rw [hring]
      have hsub : -t * (log d - log t) ≥ -(d - t) := by
        simpa using (neg_le_neg hlogt_le)
      have hge : (d - t) * (1 - log d) - t * (log d - log t) ≥ (d - t) * (1 - log d) - (d - t) := by
        linarith
      have hm : 0 ≤ (d - t) * (1 - log d) - (d - t) := by
        have hring2 : (d - t) * (1 - log d) - (d - t) = -(d - t) * log d := by ring
        rw [hring2]
        have hnonpos : (d - t) * log d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htd) hlogd
        linarith
      linarith
    linarith

/-- t ↦ t·(1+|log t|) 在 [0,1] 上单调增（log ≤ 0 时 |log| = −log）。 -/
lemma t_mul_one_add_abs_log_mono {t d : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ d) (hd1 : d ≤ 1) :
    t * (1 + |log t|) ≤ d * (1 + |log d|) := by
  have hlt : log t ≤ 0 := Real.log_nonpos ht0 (le_trans htd hd1)
  have hld : log d ≤ 0 := Real.log_nonpos (le_trans ht0 htd) hd1
  have h := mul_one_sub_log_mono ht0 htd hd1
  simpa [abs_of_nonpos hlt, abs_of_nonpos hld, sub_eq_add_neg] using h

/-- 连续模的单调化：|x−y| ≤ d 时 |h2 x − h2 y| ≤ 2·d·(1+|log d|)。 -/
theorem h2_cont_of_le (x y d : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hxy : |x - y| ≤ d) :
    |h2 x - h2 y| ≤ 2 * d * (1 + |log d|) := by
  by_cases hd1 : d ≤ 1
  · have h := h2_cont x y hx0 hx1 hy0 hy1
    have hm : |x - y| * (1 + |log (|x - y|)|) ≤ d * (1 + |log d|) :=
      t_mul_one_add_abs_log_mono (abs_nonneg (x - y)) hxy hd1
    nlinarith [h, hm]
  · have h := h2_cont x y hx0 hx1 hy0 hy1
    have hxy1 : |x - y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hm : |x - y| * (1 + |log (|x - y|)|) ≤ 1 := by
      have hh := t_mul_one_add_abs_log_mono (abs_nonneg (x - y)) hxy1 le_rfl
      simpa using hh
    have htwo : |h2 x - h2 y| ≤ 2 := by
      nlinarith [h, hm]
    have hge : 1 ≤ d := le_of_not_ge hd1
    have hrhs : 1 ≤ d * (1 + |log d|) :=
      one_le_mul_of_one_le_of_one_le hge (by linarith [abs_nonneg (log d)])
    nlinarith [htwo, hrhs]

/-- h2 非负。 -/
theorem h2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ h2 x := by
  unfold h2
  have hlogx : log x ≤ 0 := Real.log_nonpos hx0 hx1
  have h1 : 0 ≤ -x * log x := by
    have hm : x * log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hlogx
    linarith
  have hlog1x : log (1 - x) ≤ 0 := Real.log_nonpos (sub_nonneg.mpr hx1) (by linarith)
  have h2' : 0 ≤ -(1 - x) * log (1 - x) := by
    have hm : (1 - x) * log (1 - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) hlog1x
    linarith
  linarith

/-- −x·log x ≤ 1 − x（log(1/x) ≤ 1/x − 1 两边乘 x）。 -/
lemma x_mul_neg_log_le (x : ℝ) (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) : -x * log x ≤ 1 - x := by
  by_cases hxz : x = 0
  · rw [hxz]
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
    have hle : log (x⁻¹) ≤ x⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    have hlog : 1 - x⁻¹ ≤ log x := by
      have h := log_inv x
      linarith
    have hmul : x * (1 - x⁻¹) ≤ x * log x := mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
    have hcalc : x * (1 - x⁻¹) = x - 1 := by field_simp [ne_of_gt hxpos]
    rw [hcalc] at hmul
    linarith

/-- h2 ≤ 1（每半用 −t·log t ≤ 1−t）。 -/
theorem h2_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : h2 x ≤ 1 := by
  unfold h2
  have h1 : -x * log x ≤ 1 - x := x_mul_neg_log_le x hx0 hx1
  have h2' : -(1 - x) * log (1 - x) ≤ x := by
    have h := x_mul_neg_log_le (1 - x) (sub_nonneg.mpr hx1) (by linarith)
    simpa using h
  linarith

/-! ## 定理 2：主定理，C = 14 -/

/-- 三项三角不等式。 -/
lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  calc
    |a + b + c| ≤ |a + b| + |c| := abs_add_le (a + b) c
    _ ≤ |a| + |b| + |c| := add_le_add_left (abs_add_le a b) |c|

set_option maxHeartbeats 600000
/-- 主定理（O3 确定性核心）：|m̂−m|、|q̂0−q0|、|q̂1−q1| ≤ δ 时
    |ΔC(m̂,q̂0,q̂1) − ΔC(m,q0,q1)| ≤ 14·δ·(1+|log δ|)，C = 14。
    证法：ΔC 是 h2 的仿射组合，三项三角不等式 + 定理 1 的单调化；
    q̄ 扰动 |q̄̂−q̄| ≤ 2δ，其 log 界用 |log(2δ)| ≤ 1 + |log δ|（log 2 ≤ 1）。 -/
theorem DC_cont (m mh q0 q0h q1 q1h δ : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmh0 : 0 ≤ mh) (hmh1 : mh ≤ 1)
    (hq00 : 0 ≤ q0) (hq01 : q0 ≤ 1) (hq0h0 : 0 ≤ q0h) (hq0h1 : q0h ≤ 1)
    (hq10 : 0 ≤ q1) (hq11 : q1 ≤ 1) (hq1h0 : 0 ≤ q1h) (hq1h1 : q1h ≤ 1)
    (hd0 : 0 ≤ δ)
    (hdm : |mh - m| ≤ δ) (hdq0 : |q0h - q0| ≤ δ) (hdq1 : |q1h - q1| ≤ δ) :
    |DC mh q0h q1h - DC m q0 q1| ≤ 14 * δ * (1 + |log δ|) := by
  have hqbarh0 : 0 ≤ qbar mh q0h q1h := by
    unfold qbar
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hmh1) hq0h0) (mul_nonneg hmh0 hq1h0)
  have hqbarh1 : qbar mh q0h q1h ≤ 1 := by
    unfold qbar
    calc
      (1 - mh) * q0h + mh * q1h ≤ (1 - mh) * 1 + mh * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hq0h1 (sub_nonneg.mpr hmh1)) (mul_le_mul_of_nonneg_left hq1h1 hmh0)
      _ = 1 := by ring
  have hqbar0 : 0 ≤ qbar m q0 q1 := by
    unfold qbar
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hm1) hq00) (mul_nonneg hm0 hq10)
  have hqbar1 : qbar m q0 q1 ≤ 1 := by
    unfold qbar
    calc
      (1 - m) * q0 + m * q1 ≤ (1 - m) * 1 + m * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hq01 (sub_nonneg.mpr hm1)) (mul_le_mul_of_nonneg_left hq11 hm0)
      _ = 1 := by ring
  have htq : |qbar mh q0h q1h - qbar m q0 q1| ≤ 2 * δ := by
    have hdecomp : qbar mh q0h q1h - qbar m q0 q1
        = (1 - mh) * (q0h - q0) + mh * (q1h - q1) + (mh - m) * (q1 - q0) := by
      unfold qbar
      ring
    have hA : |(1 - mh) * (q0h - q0)| ≤ (1 - mh) * δ := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmh1)]
      exact mul_le_mul_of_nonneg_left hdq0 (sub_nonneg.mpr hmh1)
    have hB : |mh * (q1h - q1)| ≤ mh * δ := by
      rw [abs_mul, abs_of_nonneg hmh0]
      exact mul_le_mul_of_nonneg_left hdq1 hmh0
    have hC : |(mh - m) * (q1 - q0)| ≤ δ * 1 := by
      rw [abs_mul]
      have hq : |q1 - q0| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul hdm hq (abs_nonneg _) hd0
    calc
      |qbar mh q0h q1h - qbar m q0 q1|
          = |(1 - mh) * (q0h - q0) + mh * (q1h - q1) + (mh - m) * (q1 - q0)| := by rw [hdecomp]
      _ ≤ |(1 - mh) * (q0h - q0)| + |mh * (q1h - q1)| + |(mh - m) * (q1 - q0)| :=
          abs_add_three _ _ _
      _ ≤ (1 - mh) * δ + mh * δ + δ * 1 := by
          exact add_le_add (add_le_add hA hB) hC
      _ = 2 * δ := by ring
  -- 第 1 项：h2(q̄) 的扰动，≤ 8δ(1+|log δ|)
  have hA0 : |h2 (qbar mh q0h q1h) - h2 (qbar m q0 q1)| ≤ 2 * (2 * δ) * (1 + |log (2 * δ)|) := by
    exact h2_cont_of_le (qbar mh q0h q1h) (qbar m q0 q1) (2 * δ)
      hqbarh0 hqbarh1 hqbar0 hqbar1 htq
  have hlog2d : |log (2 * δ)| ≤ 1 + |log δ| := by
    by_cases hdz : δ = 0
    · rw [hdz]
      simp
    · have hdpos : 0 < δ := lt_of_le_of_ne hd0 (Ne.symm hdz)
      have hlm : log (2 * δ) = log 2 + log δ := log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hdpos)
      calc
        |log (2 * δ)| = |log 2 + log δ| := by rw [hlm]
        _ ≤ |log 2| + |log δ| := abs_add_le (log 2) (log δ)
        _ = log 2 + |log δ| := by rw [abs_of_pos log_two_pos]
        _ ≤ 1 + |log δ| := by linarith [log_two_le_one]
  have hA : |h2 (qbar mh q0h q1h) - h2 (qbar m q0 q1)| ≤ 8 * δ * (1 + |log δ|) := by
    have hdL : 0 ≤ δ * |log δ| := mul_nonneg hd0 (abs_nonneg _)
    nlinarith [hA0, hlog2d, hdL]
  -- 第 2 项：(1−m)·h2(q0) 的扰动，≤ 3δ(1+|log δ|)
  have hdq0' : |q0 - q0h| ≤ δ := by
    simpa [abs_sub_comm] using hdq0
  have hh20 : |h2 q0 - h2 q0h| ≤ 2 * δ * (1 + |log δ|) := by
    exact h2_cont_of_le q0 q0h δ hq00 hq01 hq0h0 hq0h1 hdq0'
  have hB1 : |(1 - mh) * (h2 q0 - h2 q0h)| ≤ 2 * δ * (1 + |log δ|) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmh1)]
    have hle : (1 - mh) * |h2 q0 - h2 q0h| ≤ |h2 q0 - h2 q0h| := by
      have hle' : (1 - mh) * |h2 q0 - h2 q0h| ≤ 1 * |h2 q0 - h2 q0h| :=
        mul_le_mul_of_nonneg_right (by linarith [hmh0]) (abs_nonneg (h2 q0 - h2 q0h))
      simpa using hle'
    exact le_trans hle hh20
  have hh2q0 : |h2 q0| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [h2_nonneg hq00 hq01], h2_le_one hq00 hq01⟩
  have hB2 : |(mh - m) * h2 q0| ≤ δ := by
    rw [abs_mul]
    have hle := mul_le_mul hdm hh2q0 (abs_nonneg _) hd0
    simpa using hle
  have hBsum : |(1 - mh) * (h2 q0 - h2 q0h)| + |(mh - m) * h2 q0| ≤ 3 * δ * (1 + |log δ|) := by
    have hdL : 0 ≤ δ * |log δ| := mul_nonneg hd0 (abs_nonneg _)
    nlinarith [hB1, hB2, hdL]
  have hB : |(1 - m) * h2 q0 - (1 - mh) * h2 q0h| ≤ 3 * δ * (1 + |log δ|) := by
    have hdecomp : (1 - m) * h2 q0 - (1 - mh) * h2 q0h
        = (1 - mh) * (h2 q0 - h2 q0h) + (mh - m) * h2 q0 := by ring
    rw [hdecomp]
    exact le_trans (abs_add_le _ _) hBsum
  -- 第 3 项：m·h2(q1) 的扰动，≤ 3δ(1+|log δ|)
  have hdq1' : |q1 - q1h| ≤ δ := by
    simpa [abs_sub_comm] using hdq1
  have hh21 : |h2 q1 - h2 q1h| ≤ 2 * δ * (1 + |log δ|) := by
    exact h2_cont_of_le q1 q1h δ hq10 hq11 hq1h0 hq1h1 hdq1'
  have hC1 : |mh * (h2 q1 - h2 q1h)| ≤ 2 * δ * (1 + |log δ|) := by
    rw [abs_mul, abs_of_nonneg hmh0]
    have hle : mh * |h2 q1 - h2 q1h| ≤ |h2 q1 - h2 q1h| := by
      have hle' : mh * |h2 q1 - h2 q1h| ≤ 1 * |h2 q1 - h2 q1h| :=
        mul_le_mul_of_nonneg_right hmh1 (abs_nonneg (h2 q1 - h2 q1h))
      simpa using hle'
    exact le_trans hle hh21
  have hh2q1 : |h2 q1| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [h2_nonneg hq10 hq11], h2_le_one hq10 hq11⟩
  have hC2 : |(m - mh) * h2 q1| ≤ δ := by
    rw [abs_mul]
    have hmm : |m - mh| ≤ δ := by
      simpa [abs_sub_comm] using hdm
    have hle := mul_le_mul hmm hh2q1 (abs_nonneg _) hd0
    simpa using hle
  have hCsum : |mh * (h2 q1 - h2 q1h)| + |(m - mh) * h2 q1| ≤ 3 * δ * (1 + |log δ|) := by
    have hdL : 0 ≤ δ * |log δ| := mul_nonneg hd0 (abs_nonneg _)
    nlinarith [hC1, hC2, hdL]
  have hC : |m * h2 q1 - mh * h2 q1h| ≤ 3 * δ * (1 + |log δ|) := by
    have hdecomp : m * h2 q1 - mh * h2 q1h = mh * (h2 q1 - h2 q1h) + (m - mh) * h2 q1 := by ring
    rw [hdecomp]
    exact le_trans (abs_add_le _ _) hCsum
  -- 合起来：8 + 3 + 3 = 14
  have htri : |DC mh q0h q1h - DC m q0 q1| ≤
      |h2 (qbar mh q0h q1h) - h2 (qbar m q0 q1)|
      + |(1 - m) * h2 q0 - (1 - mh) * h2 q0h|
      + |m * h2 q1 - mh * h2 q1h| := by
    have hdecomp : DC mh q0h q1h - DC m q0 q1
        = (h2 (qbar mh q0h q1h) - h2 (qbar m q0 q1))
          + ((1 - m) * h2 q0 - (1 - mh) * h2 q0h)
          + (m * h2 q1 - mh * h2 q1h) := by
      unfold DC
      ring
    rw [hdecomp]
    exact abs_add_three _ _ _
  have hAB : |h2 (qbar mh q0h q1h) - h2 (qbar m q0 q1)|
      + |(1 - m) * h2 q0 - (1 - mh) * h2 q0h| ≤ 11 * δ * (1 + |log δ|) := by
    nlinarith [hA, hB]
  have htotal : |h2 (qbar mh q0h q1h) - h2 (qbar m q0 q1)|
      + |(1 - m) * h2 q0 - (1 - mh) * h2 q0h|
      + |m * h2 q1 - mh * h2 q1h| ≤ 14 * δ * (1 + |log δ|) := by
    nlinarith [hAB, hC]
  exact htri.trans htotal

/-- 概率合成的确定性骨架（O3 概率版的第一层）：三个频率全部落在 δ 邻域内、
    且 14·δ·(1+|log δ|) ≤ ε 时，经验 ΔC 估计落在真值的 ε 邻域内。
    δ=0 时右端为 0（log 0 = 0 约定），即参数相等则估计相等。 -/
theorem DC_est_close (m mh q0 q0h q1 q1h δ ε : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmh0 : 0 ≤ mh) (hmh1 : mh ≤ 1)
    (hq00 : 0 ≤ q0) (hq01 : q0 ≤ 1) (hq0h0 : 0 ≤ q0h) (hq0h1 : q0h ≤ 1)
    (hq10 : 0 ≤ q1) (hq11 : q1 ≤ 1) (hq1h0 : 0 ≤ q1h) (hq1h1 : q1h ≤ 1)
    (hd0 : 0 ≤ δ)
    (hdm : |mh - m| ≤ δ) (hdq0 : |q0h - q0| ≤ δ) (hdq1 : |q1h - q1| ≤ δ)
    (hdelta : 14 * δ * (1 + |log δ|) ≤ ε) :
    |DC mh q0h q1h - DC m q0 q1| ≤ ε :=
  le_trans (DC_cont m mh q0 q0h q1 q1h δ hm0 hm1 hmh0 hmh1
    hq00 hq01 hq0h0 hq0h1 hq10 hq11 hq1h0 hq1h1 hd0 hdm hdq0 hdq1) hdelta

end

end O3Concentration