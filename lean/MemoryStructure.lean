import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! MemoryStructure · 记忆三元组的第一条结构定理（2026-12-11）
  只 import Std，分数取 Nat，本机可复现。

  实验对应（实验二·复现回收）：review:true 的一次强化，纯度分差变化中位 -0.002。
  结论是"回收作用在 μ 上救不了纯度"。这里证它的数学核：

  一、同因子缩放不改次序 → 谁第一谁第二不变（归属不变）；
  二、纯度按同一因子缩放 → 并列就是并列，缩放多少倍都还是并列。
  所以 μ 级的同因子强化，永远不会消除"并列塌陷"——回收算子必须作用于 R。
  -/

/-- 纯度：两分数按大小排好后的差（max - min）。 -/
def purity (a b : Nat) : Nat := Nat.max a b - Nat.min a b

/-- 次序在正因子缩放下不变：a ≥ b 当且仅当 c·a ≥ c·b。 -/
theorem order_invariant_of_scale {a b c : Nat} (hc : 0 < c) :
    (b ≤ a ↔ c * b ≤ c * a) := by
  constructor
  · intro h
    exact Nat.mul_le_mul_left c h
  · intro h
    by_cases h' : b ≤ a
    · exact h'
    · have hlt : a < b := Nat.lt_of_not_ge h'
      have hclt : c * a < c * b := Nat.mul_lt_mul_of_pos_left hlt hc
      have hch : c * a < c * a := Nat.lt_of_lt_of_le hclt h
      exact False.elim (Nat.lt_irrefl (c * a) hch)

/-- 纯度按同一因子缩放：purity(c·a, c·b) = c · purity(a, b)。 -/
theorem purity_scales {a b c : Nat} (_hc : 0 < c) :
    purity (c * a) (c * b) = c * purity a b := by
  unfold purity
  by_cases h : b ≤ a
  · have hcb : c * b ≤ c * a := Nat.mul_le_mul_left c h
    have hm1 : Nat.max (c * a) (c * b) = c * a := Nat.max_eq_left hcb
    have hm2 : Nat.min (c * a) (c * b) = c * b := Nat.min_eq_right hcb
    have hm3 : Nat.max a b = a := Nat.max_eq_left h
    have hm4 : Nat.min a b = b := Nat.min_eq_right h
    simp only [hm1, hm2, hm3, hm4]
    rw [Nat.mul_sub_left_distrib]
  · have hab : a ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hca : c * a ≤ c * b := Nat.mul_le_mul_left c hab
    have hm1 : Nat.max (c * a) (c * b) = c * b := Nat.max_eq_right hca
    have hm2 : Nat.min (c * a) (c * b) = c * a := Nat.min_eq_left hca
    have hm3 : Nat.max a b = b := Nat.max_eq_right hab
    have hm4 : Nat.min a b = a := Nat.min_eq_left hab
    simp only [hm1, hm2, hm3, hm4]
    rw [Nat.mul_sub_left_distrib]

/-- 并列在缩放下还是并列：纯度为零的，乘任何因子仍为零。
    这就是"μ 级同因子回收消除不了并列塌陷"的定理形式。 -/
theorem zero_purity_persists {a b c : Nat} (hc : 0 < c) (hz : purity a b = 0) :
    purity (c * a) (c * b) = 0 := by
  rw [purity_scales hc, hz]
  simp
