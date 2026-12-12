import Std
import MemoryForget
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! CarrierChain · 判据载体无关的全线链（2026-12-11，三守恒收尾论证）
  只 import Std，本机可复现。

  载体无关链（判据不依赖底座，运行仍需要载体）：
  1. 平移不变：purity(a+c, b+c) = purity(a, b)——换基线不动结论；
  2. 缩放保序：正因子缩放保持纯度差的严格序（MemoryForget）；
  3. 等距不变：最近邻归属不变（EmotionCarrier，情绪线）；
  4. 仿射载体（平移+正缩放）保持检索次序与并列——本文件的收口定理。

  实验对应：载体切换实验——正交变换一致率 1.0、缩放一致率 1.0（情绪线），
  分数整体平移与正缩放不改变检索结论（记忆线，本定理）。
  -/

/-- 平移不变：分数整体平移不改变纯度。 -/
theorem purity_translation_invariant {a b c : Int} :
    purity (a + c) (b + c) = purity a b := by
  unfold purity
  congr 1
  omega

/-- 仿射载体下的纯度：平移 + 正缩放 = 原纯度乘同一因子。 -/
theorem purity_affine {a b : Int} {s : Nat} {t : Int} (hs : 0 < s) :
    purity ((s : Int) * a + t) ((s : Int) * b + t) = s * purity a b := by
  rw [purity_translation_invariant (a := (s : Int) * a) (b := (s : Int) * b) (c := t)]
  rw [purity_scales_int (γ := s) hs]

/-- 载体无关（检索）：仿射载体变换不改变纯度差的严格序——谁第一谁第二不变。 -/
theorem affine_preserves_retrieval {a b c : Int} {s : Nat} {t : Int} (hs : 0 < s) :
    (purity a b < purity a c ↔
      purity ((s : Int) * a + t) ((s : Int) * b + t) < purity ((s : Int) * a + t) ((s : Int) * c + t)) := by
  rw [purity_affine (a := a) (b := b) (s := s) (t := t) hs,
      purity_affine (a := a) (b := c) (s := s) (t := t) hs]
  exact scale_preserves_order (p := purity a b) (q := purity a c) hs

/-- 载体无关（并列）：仿射载体变换不改变并列塌陷。 -/
theorem affine_preserves_ties {a b : Int} {s : Nat} {t : Int} (hs : 0 < s) :
    (purity a b = 0 ↔ purity ((s : Int) * a + t) ((s : Int) * b + t) = 0) := by
  rw [purity_affine (a := a) (b := b) (s := s) (t := t) hs]
  constructor
  · intro hz
    rw [hz]
    simp
  · intro hz
    have hγpos : s ≠ 0 := by omega
    rcases Nat.mul_eq_zero.mp hz with hs0 | hpz
    · exact False.elim (hγpos hs0)
    · exact hpz
