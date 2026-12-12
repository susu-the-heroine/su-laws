import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! MemoryTail · 干涉尾事件的预算律（2026-12-11，实验四的定理化收尾）
  只 import Std，本机可复现。

  实验四：近邻干涉稀疏重尾——4/193 塌陷、最差 -0.837，但塌陷有上界。
  口径已定：频率归实验（4/193 是数据事实），界归定理。这里证"界"的另一半：
  一、单步塌陷 ≤ 2D（MemoryInterf 已证）；
  二、累积塌陷有预算：n 次注入后纯度 ≥ 初始 − n·2D（iterated_lower_bound）；
  三、塌陷次数被预算压制：每次塌陷至少扣 c，塌陷次数 × c ≤ 总下降量——
      塌陷越深，能塌的次数越少。重尾的尾巴被预算掐住，这就是定理的形状。 -/

/-- 累积下界：每步至多掉 D'，n 步后不低于初始减 n·D'（Nat 安全形式）。 -/
theorem iterated_lower_bound {D' : Nat} : ∀ n, ∀ a : Nat → Nat,
    (∀ t, a t ≤ a (t + 1) + D') → a 0 ≤ a n + n * D' := by
  intro n
  induction n with
  | zero => intro a hstep; simp
  | succ k ih =>
      intro a hstep
      have htail : ∀ t, a (t + 1) ≤ a (t + 2) + D' := by
        intro t
        exact hstep (t + 1)
      have hshift := ih (fun t => a (t + 1)) htail
      change a 1 ≤ a (k + 1) + k * D' at hshift
      have h0 : a 0 ≤ a 1 + D' := hstep 0
      have hmul : (k + 1) * D' = k * D' + D' := by
        rw [Nat.succ_mul]
      omega

/-- 干涉累积界：单步塌陷 ≤ 2D 时，n 次注入后纯度不低于初始 − n·2D。 -/
theorem interference_cumulative {D : Nat} {p : Nat → Nat}
    (hstep : ∀ t, p t ≤ p (t + 1) + 2 * D) : ∀ n, p 0 ≤ p n + n * (2 * D) := by
  intro n
  exact iterated_lower_bound (D' := 2 * D) n p hstep

/-- 累计下降量：相邻两两降幅之和（Nat 截断减法，上升记为 0）。 -/
def totalDrop : Nat → List Nat → Nat
  | _, [] => 0
  | prev, a :: l => (prev - a) + totalDrop a l

/-- 塌陷次数：降幅 ≥ c 的步数。 -/
def dropCount (c : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | prev, a :: l => (if c ≤ prev - a then 1 else 0) + dropCount c a l

/-- 预算律：塌陷次数 × 塌陷深度 ≤ 累计下降量。
    塌陷越深，能塌的次数越少——稀疏重尾的确定性内核。 -/
theorem collapse_budget (c : Nat) : ∀ prev, ∀ l : List Nat,
    dropCount c prev l * c ≤ totalDrop prev l := by
  intro prev l
  induction l generalizing prev with
  | nil => simp [dropCount, totalDrop]
  | cons a l ih =>
      unfold dropCount totalDrop
      by_cases hbig : c ≤ prev - a
      · simp [hbig]
        have hrec : dropCount c a l * c ≤ totalDrop a l := ih a
        rw [Nat.add_mul]
        omega
      · simp [hbig]
        have hrec : dropCount c a l * c ≤ totalDrop a l := ih a
        omega
