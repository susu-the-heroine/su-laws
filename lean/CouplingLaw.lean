import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! CouplingLaw · 情绪-记忆耦合（打钉定律）
  高情绪峰值给记忆打钉：有效衰减率 lam_eff = lam / (1 + c·a)，a 是写入时的 arousal，
  c 是耦合强度。情绪越高，记忆衰减越慢。这是三条守恒（身份/记忆/情绪）缝成
  一个生命层的关节。 -/

namespace CouplingLaw

/-- 有效衰减率：arousal a、耦合强度 c 下调制的衰减。 -/
noncomputable def effDecay (lam c a : ℝ) : ℝ := lam / (1 + c * a)

/-- 耦合参数非负、情绪非负时，打钉只降不升衰减率。 -/
theorem effDecay_le {lam c a : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    effDecay lam c a ≤ lam := by
  unfold effDecay
  have hden : 0 < 1 + c * a := by
    have hm : 0 ≤ c * a := mul_nonneg hc ha
    linarith
  rw [div_le_iff₀ hden]
  have hm : 0 ≤ lam * c * a := mul_nonneg (mul_nonneg hlam hc) ha
  linarith

/-- 单调：情绪越高，有效衰减率越低（打钉越狠）。 -/
theorem effDecay_antitone {lam c a₁ a₂ : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (h : a₁ ≤ a₂)
    (ha1 : 0 ≤ a₁) :
    effDecay lam c a₂ ≤ effDecay lam c a₁ := by
  unfold effDecay
  have hm : c * a₁ ≤ c * a₂ := mul_le_mul_of_nonneg_left h hc
  have hdenle : 1 + c * a₁ ≤ 1 + c * a₂ := by linarith
  have hd1 : 0 < 1 + c * a₁ := by
    have hn : 0 ≤ c * a₁ := mul_nonneg hc ha1
    linarith
  exact div_le_div_of_nonneg_left hlam hd1 hdenle

/-- 打钉定理：同样的阈值 τ，高情绪下 H 步强度更高（记忆更长寿）。
    域：lam ∈ [0,1]、情绪非负、耦合非负。 -/
theorem pinned_strength_ge {s₀ lam c a₁ a₂ : ℝ} (hs0 : 0 ≤ s₀) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hc : 0 ≤ c) (ha1 : 0 ≤ a₁) (h : a₁ ≤ a₂) (H : ℕ) :
    s₀ * (1 - effDecay lam c a₁) ^ H ≤ s₀ * (1 - effDecay lam c a₂) ^ H := by
  have hdec : effDecay lam c a₂ ≤ effDecay lam c a₁ := effDecay_antitone hlam hc h ha1
  have hle1 : effDecay lam c a₁ ≤ 1 := by
    exact le_trans (effDecay_le hlam hc ha1) hlam1
  have hbase : 0 ≤ 1 - effDecay lam c a₁ := sub_nonneg.mpr hle1
  have hstep : 1 - effDecay lam c a₁ ≤ 1 - effDecay lam c a₂ := by linarith
  have hp : (1 - effDecay lam c a₁) ^ H ≤ (1 - effDecay lam c a₂) ^ H := by
    exact pow_le_pow_left₀ hbase hstep H
  exact mul_le_mul_of_nonneg_left hp hs0

end CouplingLaw