import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! MemoryPurity · 记忆纯度原子界（2026-12-11，三守恒记忆线第一块机器验证）
  只 import Std，距离/分数取 Int，本机可复现。

  实验对应：纯度 = top1 - top2 分差（3371 库实测中位 0.104）；
  干涉实验（近邻注入最差 -0.837）说明干涉界的形状必须由"分数范围"统一定。
  这两条是那个尾界的原子引理：任何两分数的分差，被分数范围 [min,max] 统一定死。
  -/

/-- 两分数分差（用绝对值，避免方向依赖）。 -/
def gap (a b : Int) : Int := Int.natAbs (a - b)

/-- 分差非负。 -/
theorem gap_nonneg (a b : Int) : 0 ≤ gap a b := by
  unfold gap
  exact Int.ofNat_nonneg (Int.natAbs (a - b))

/-- 原子界：两个都在 [min,max] 的分数，分差 ≤ max - min。
    这就是"注入任何新记忆，纯度增量被分数范围统一箍住"的那一条。 -/
theorem gap_le_range {a b min max : Int} (ha1 : min ≤ a) (ha2 : a ≤ max)
    (hb1 : min ≤ b) (hb2 : b ≤ max) : gap a b ≤ max - min := by
  unfold gap
  by_cases h : a ≤ b
  · have hsub : 0 ≤ b - a := by omega
    have hneg : Int.natAbs (a - b) = Int.natAbs (b - a) := by
      have h1 : a - b = -(b - a) := by omega
      rw [h1, Int.natAbs_neg]
    rw [hneg, Int.natAbs_of_nonneg hsub]
    omega
  · have hba : b ≤ a := by omega
    have hsub : 0 ≤ a - b := by omega
    rw [Int.natAbs_of_nonneg hsub]
    omega

/-- 排序后前两名的分差也不越界：从三个范围里的分数挑任意两个，分差仍 ≤ range。 -/
theorem gap_of_members_le_range {a b c min max : Int}
    (ha1 : min ≤ a) (ha2 : a ≤ max) (hb1 : min ≤ b) (hb2 : b ≤ max)
    (hc1 : min ≤ c) (hc2 : c ≤ max) :
    gap a b ≤ max - min ∧ gap a c ≤ max - min ∧ gap b c ≤ max - min := by
  constructor
  · exact gap_le_range ha1 ha2 hb1 hb2
  constructor
  · exact gap_le_range ha1 ha2 hc1 hc2
  · exact gap_le_range hb1 hb2 hc1 hc2
