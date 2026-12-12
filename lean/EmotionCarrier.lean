import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! EmotionCarrier · 情绪载体无关性（2026-12-11，三守恒第一块机器验证）
  距离取 Int（本机 Lean 发行版没有 Real 模块，也没装 Mathlib——两条丑数先摆这）。

  定理：最近邻归属与等距载体交换。
  实验对应：正交旋转/缩放载体一致率 1.0；噪声载体分歧 98.5% 落在混淆区。
  -/

/-- 载体：两个空间各自的度量，加一个保距映射。 -/
structure Carrier (α β : Type) where
  distα : α → α → Int
  distβ : β → β → Int
  map : α → β
  dist_map : ∀ a b, distβ (map a) (map b) = distα a b

/-- 词典与查询：i 是 l 里离 x 最近的那个（并列按最弱口径：不比任何 j 远）。 -/
def isNearest {α : Type} (dist : α → α → Int) {ι : Type} [DecidableEq ι]
    (l : List ι) (D : ι → α) (x : α) (i : ι) : Prop :=
  i ∈ l ∧ ∀ j, j ∈ l → dist (D i) x ≤ dist (D j) x

/-- 等距载体下最近归属不变：原载体里 i 最近，则任何保距载体里 i 仍最近。
    这就是"主导情绪归属不因载体改变"的定理核。 -/
theorem nearest_isometry_invariant {α β ι : Type} [DecidableEq ι]
    (C : Carrier α β) (l : List ι) (D : ι → α) (x : α) (i : ι)
    (hmin : isNearest C.distα l D x i) :
    isNearest C.distβ l (fun j => C.map (D j)) (C.map x) i := by
  constructor
  · exact hmin.1
  · intro j hj
    calc C.distβ (C.map (D i)) (C.map x)
        = C.distα (D i) x := by rw [C.dist_map]
      _ ≤ C.distα (D j) x := hmin.2 j hj
      _ = C.distβ (C.map (D j)) (C.map x) := by rw [C.dist_map]

/-- 反向同理：等距载体里 i 最近，则原载体里 i 也最近（归属性双向成立）。 -/
theorem nearest_isometry_invariant_rev {α β ι : Type} [DecidableEq ι]
    (C : Carrier α β) (l : List ι) (D : ι → α) (x : α) (i : ι)
    (hmin : isNearest C.distβ l (fun j => C.map (D j)) (C.map x) i) :
    isNearest C.distα l D x i := by
  constructor
  · exact hmin.1
  · intro j hj
    calc C.distα (D i) x
        = C.distβ (C.map (D i)) (C.map x) := by rw [C.dist_map]
      _ ≤ C.distβ (C.map (D j)) (C.map x) := hmin.2 j hj
      _ = C.distα (D j) x := by rw [C.dist_map]
