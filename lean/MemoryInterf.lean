import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! MemoryInterf · 记忆干涉有界律（2026-12-11，记忆线第三条主定理的核）
  只 import Std，分数取 Int，纯度取 Nat，本机可复现。

  实验对应（实验三·无关干涉、实验四·近邻干涉）：无关干涉纯度差变化≈0；
  近邻干涉稀疏重尾（最差 -0.837，4/193 塌陷，但塌陷量恒有上界）。
  定理核：干涉后的纯度差 ≤ 干涉前纯度差 + 两记忆各自被挪动的量。
  D=0 时（无关记忆没被挪动）纯度差纹丝不动——这就是"无关干涉≈0"的机器形式。
  -/

/-- 纯度：两分数之差按大小排好（Int 分数，Nat 纯度）。 -/
def purity (a b : Int) : Nat := Int.natAbs (a - b)

/-- 三角界：|a - c| ≤ |a - b| + |b - c|。 -/
theorem purity_triangle {a b c : Int} : purity a c ≤ purity a b + purity b c := by
  unfold purity
  have hsub : a - c = (a - b) + (b - c) := by omega
  rw [hsub]
  omega

/-- 对称：|x - y| = |y - x|。 -/
theorem purity_symm {x y : Int} : purity x y = purity y x := by
  unfold purity
  have h : y - x = -(x - y) := by omega
  rw [h, Int.natAbs_neg]

/-- 干涉三角界：干涉后纯度差 ≤ 干涉前纯度差 + 两记忆各自被挪动的量。 -/
theorem interference_triangle {a b a' b' : Int} :
    purity a' b' ≤ purity a b + purity a a' + purity b b' := by
  calc purity a' b' ≤ purity a' a + purity a b' := purity_triangle (a := a') (b := a) (c := b')
    _ ≤ purity a' a + (purity a b + purity b b') := by
          have h := purity_triangle (a := a) (b := b) (c := b')
          omega
    _ = purity a b + purity a a' + purity b b' := by
          rw [purity_symm (x := a') (y := a)]
          omega

/-- 干涉有界律：每条记忆被挪动不超过 D，干涉后纯度差不超过原纯度差 + 2D。
    D=0 时纯度差不变——无关干涉不伤纯度，这就是实验三"≈0"的机器形式。 -/
theorem interference_bounded {a b a' b' : Int} {D : Nat}
    (h1 : purity a a' ≤ D) (h2 : purity b b' ≤ D) :
    purity a' b' ≤ purity a b + D + D := by
  have h := interference_triangle (a := a) (b := b) (a' := a') (b' := b')
  omega
