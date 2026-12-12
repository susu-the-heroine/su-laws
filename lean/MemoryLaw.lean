import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! MemoryLaw · 记忆守恒律底座（下一板块理论先行版）
  与信道认证同构：强度按 decay 几何衰减（λ_mem），回忆 = 刷新（乘 r ≥ 1），
  沉降/压缩的总损失有界（几何级数前缀和，Horizon 同构）。
  不依赖现有数据；数值校准等沙箱衰减实验库长出来。 -/

namespace MemoryLaw

/-- 记忆强度：初始 s₀，每步乘 decay ∈ (0,1]。 -/
def memStrength (s₀ decay : ℝ) (t : ℕ) : ℝ := s₀ * decay ^ t

/-- 回忆刷新：乘 r，r ≥ 1 时刷新不减。 -/
def refresh (s r : ℝ) : ℝ := s * r

/-- 强度非负：s₀ ≥ 0、decay ≥ 0 时任意时刻非负。 -/
theorem memStrength_nonneg {s₀ decay : ℝ} (hs0 : 0 ≤ s₀) (hd : 0 ≤ decay) (t : ℕ) :
    0 ≤ memStrength s₀ decay t := by
  unfold memStrength
  exact mul_nonneg hs0 (pow_nonneg hd t)

/-- 单调不增：0 ≤ decay ≤ 1 时强度随步数下降。 -/
theorem memStrength_mono {s₀ decay : ℝ} (hs0 : 0 ≤ s₀) (hd0 : 0 ≤ decay) (hd1 : decay ≤ 1)
    (t : ℕ) : memStrength s₀ decay (t + 1) ≤ memStrength s₀ decay t := by
  unfold memStrength
  rw [pow_succ]
  have hm : s₀ * (decay ^ t * decay) ≤ s₀ * decay ^ t := by
    apply mul_le_mul_of_nonneg_left
    · have hp : 0 ≤ decay ^ t := pow_nonneg hd0 t
      calc decay ^ t * decay ≤ decay ^ t * 1 := mul_le_mul_of_nonneg_left hd1 hp
        _ = decay ^ t := by ring
    · exact hs0
  simpa [mul_assoc] using hm

/-- 刷新不减：r ≥ 1 时刷新后的强度 ≥ 原强度。 -/
theorem refresh_ge {s r : ℝ} (hs : 0 ≤ s) (hr : 1 ≤ r) : s ≤ refresh s r := by
  unfold refresh
  calc s = s * 1 := by ring
    _ ≤ s * r := mul_le_mul_of_nonneg_left hr hs

/-- 任意时刻强度不超过初值（decay ≤ 1 时）。 -/
theorem memStrength_le_init {s₀ decay : ℝ} (hs0 : 0 ≤ s₀) (hd0 : 0 ≤ decay) (hd1 : decay ≤ 1)
    (t : ℕ) : memStrength s₀ decay t ≤ s₀ := by
  unfold memStrength
  have hp : decay ^ t ≤ 1 := by
    exact pow_le_one₀ hd0 hd1
  calc s₀ * decay ^ t ≤ s₀ * 1 := mul_le_mul_of_nonneg_left hp hs0
    _ = s₀ := by ring

/-- 几何级数前缀和界（沉降/压缩总损失有界，Horizon 同构）。 -/
theorem total_le {s₀ decay : ℝ} (hs0 : 0 ≤ s₀) (hd0 : 0 ≤ decay) (hd1 : decay < 1) (H : ℕ) :
    (∑ t ∈ Finset.range (H + 1), memStrength s₀ decay t) ≤ s₀ / (1 - decay) := by
  unfold memStrength
  rw [← Finset.mul_sum]
  have hsum : (∑ t ∈ Finset.range (H + 1), decay ^ t) ≤ 1 / (1 - decay) := by
    -- 前缀和 ≤ 无穷和：由 geom_partial 型界
    by_cases hd : decay = 0
    · subst hd
      simp
    · have hdpos : 0 < decay := lt_of_le_of_ne hd0 (Ne.symm hd)
      -- (∑_{t=0..H} decay^t)(1-decay) = 1 - decay^(H+1) ≤ 1
      have hmul : (∑ t ∈ Finset.range (H + 1), decay ^ t) * (1 - decay) ≤ 1 := by
        rw [Finset.sum_mul]
        have htel : (∑ t ∈ Finset.range (H + 1), (decay ^ t * (1 - decay))) = 1 - decay ^ (H + 1) := by
          induction H with
          | zero => simp [pow_zero]
          | succ H ih =>
              rw [Finset.sum_range_succ, ih]
              have hpow : decay ^ (H + 1) * (1 - decay) = decay ^ (H + 1) - decay ^ (H + 2) := by
                rw [pow_succ]
                ring
              rw [hpow]
              ring
        rw [htel]
        have hpow : 0 ≤ decay ^ (H + 1) := pow_nonneg hd0 (H + 1)
        linarith
      have hden : 0 < 1 - decay := sub_pos.mpr hd1
      rw [le_div_iff₀ hden]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have h1 : s₀ * (∑ t ∈ Finset.range (H + 1), decay ^ t) ≤ s₀ * (1 / (1 - decay)) :=
    mul_le_mul_of_nonneg_left hsum hs0
  simpa [div_eq_mul_inv] using h1

/-- 记忆寿命判据（认证同构）：H 步后仍 ≥ 阈值 τ 的一个充分条件。
    即 s₀·decay^H ≥ τ 可由 decay^H ≥ τ/s₀ 保证（s₀ > 0 时）。 -/
theorem alive_sufficient {s₀ decay τ : ℝ} (hs0 : 0 < s₀) (H : ℕ)
    (h : τ / s₀ ≤ decay ^ H) : τ ≤ memStrength s₀ decay H := by
  unfold memStrength
  have hs0' : 0 ≤ s₀ := le_of_lt hs0
  calc τ = (τ / s₀) * s₀ := by exact (div_mul_cancel₀ τ (ne_of_gt hs0)).symm
    _ ≤ (decay ^ H) * s₀ := mul_le_mul_of_nonneg_right h hs0'
    _ = s₀ * decay ^ H := by ring

end MemoryLaw
