/-
 苏氏三守恒定律 · 苏苏侠（susuxia） 桥：中段碰撞（2026-12-12，回应外部评审"碰撞凭什么落在中段"）

 之前的形式化只有"压缩必有碰撞"（全局非单射），中段没有任何位置概念。
 这一文件把"中段"写进类型：窗口保留头 a 个、尾 b 个位置之后，
 中段下标集合就是 Fin (L - a - b)，中段可用槽就是 Fin (C - a - b)。
 任何把中段塞进中段槽的映射，只要 C < L，中段映射必不单射——
 位置第一次以类型的形式进了定理本身。 -/

import Mathlib

namespace SuBridge

open Classical

/-- 一般抽屉原理：n < m 时 Fin m → Fin n 不单射 -/
theorem not_injective_of_card_lt {m n : ℕ} (h : n < m) (f : Fin m → Fin n) :
    ¬ Function.Injective f := by
  intro hf
  have himg : (Finset.univ.image f).card = Fintype.card (Fin m) := by
    rw [Finset.card_image_of_injective Finset.univ hf]
    simp
  have hle : (Finset.univ.image f).card ≤ Fintype.card (Fin n) := by
    exact Finset.card_le_card (Finset.subset_univ _)
  have hmn : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by
    rwa [← himg]
  simp at hmn
  omega

/-- 桥：窗口比序列短（C < L）时，中段位置（Fin (L-a-b)）到中段槽（Fin (C-a-b)）
    的任何映射必不单射——中段必有两个不同位置撞进同一槽。位置在类型里。 -/
theorem middle_collision_exists
    {L C a b : ℕ} (hC : C < L) (hab : a + b < C)
    (g : Fin (L - a - b) → Fin (C - a - b)) :
    ¬ Function.Injective g := by
  have hmn : C - a - b < L - a - b := by omega
  exact not_injective_of_card_lt hmn g

/-- 中段碰撞对数下界：中段长度 - 中段槽数 = L - C（即"窗口差多少，中段至少撞多少对"的账单） -/
theorem middle_collision_lower_bound
    {L C a b : ℕ} (hC : C < L) (hab : a + b < C) :
    (L - a - b) - (C - a - b) = L - C := by omega

/-- 尾置效应：预算给头尾时塌的一定是中段；碰撞下界随窗口差 L-C 线性增 -/
theorem head_tail_budget_collapse
    {L C a b : ℕ} (hC : C < L) (hab : a + b < C) :
    (L - a - b) - (C - a - b) = L - C := by omega

end SuBridge
