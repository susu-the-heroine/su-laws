import Std
import MemoryInterf
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! MemoryForget · 遗忘算子 F 的回收界定理（2026-12-11，记忆线第二条主定理）
  只 import Std，本机可复现。

  实验对应（实验二·复现回收）：review:true 一次强化，纯度分差变化中位 -0.002，
  复现回收≈0——μ 级救不了纯度。
  定理核：F 是同因子遗忘时（每条记忆乘 γ>0），检索次序不变、并列不变。
  回收界就是这句话的机器形式：μ 上做同因子回收，改变不了谁第一谁第二，
  也消除不了并列塌陷——想救纯度，必须动 R。
  -/

/-- 纯度按同一因子缩放（Int 分数 × Nat 因子）。 -/
theorem purity_scales_int {a b : Int} {γ : Nat} (_hγ : 0 < γ) :
    purity ((γ : Int) * a) ((γ : Int) * b) = γ * purity a b := by
  unfold purity
  have hsub : (γ : Int) * a - (γ : Int) * b = (γ : Int) * (a - b) := by
    rw [Int.mul_sub]
  rw [hsub, Int.natAbs_mul]
  simp

/-- 正因子缩放保持严格序：p < q 当且仅当 γ·p < γ·q。 -/
theorem scale_preserves_order {p q γ : Nat} (hγ : 0 < γ) :
    (p < q ↔ γ * p < γ * q) := by
  constructor
  · intro h
    exact Nat.mul_lt_mul_of_pos_left h hγ
  · intro h
    have hem : (p < q) ∨ ¬ p < q := Classical.em _
    rcases hem with hp | hnp
    · exact hp
    · have hle : q ≤ p := Nat.le_of_not_gt hnp
      have hmul : γ * q ≤ γ * p := Nat.mul_le_mul_left γ hle
      omega

/-- 遗忘保持检索：F 同因子遗忘不改变任意两条记忆纯度差的严格序，
    也就是谁在前谁在后不变——回收界的第一半。 -/
theorem forgetting_preserves_retrieval {a b c : Int} {γ : Nat} (hγ : 0 < γ) :
    (purity a b < purity a c ↔
      purity ((γ : Int) * a) ((γ : Int) * b) < purity ((γ : Int) * a) ((γ : Int) * c)) := by
  rw [purity_scales_int (a := a) (b := b) (γ := γ) hγ,
      purity_scales_int (a := a) (b := c) (γ := γ) hγ]
  exact scale_preserves_order (p := purity a b) (q := purity a c) hγ

/-- 遗忘保持并列：F 同因子遗忘不改变并列塌陷——回收界的第二半。
    实验二"μ 级回收≈0"的机器形式：并列乘任何因子都还是并列。 -/
theorem forgetting_preserves_ties {a b : Int} {γ : Nat} (hγ : 0 < γ) :
    (purity a b = 0 ↔ purity ((γ : Int) * a) ((γ : Int) * b) = 0) := by
  constructor
  · intro hz
    rw [purity_scales_int (a := a) (b := b) (γ := γ) hγ, hz]
    simp
  · intro hz
    have hs := purity_scales_int (a := a) (b := b) (γ := γ) hγ
    rw [hs] at hz
    have hγpos : γ ≠ 0 := by omega
    have hm : purity a b = 0 := by
      rcases Nat.mul_eq_zero.mp hz with hγz | hpz
      · exact False.elim (hγpos hγz)
      · exact hpz
    exact hm
