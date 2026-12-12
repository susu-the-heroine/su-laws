import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! EmotionTrajectory · 情绪轨迹的复杂度收敛（2026-12-11，第一批引理）
  只 import Std，字母表取 Fin N，本机可复现。

  实验对应（轨迹层 v0）：随窗口拉长，可观测秩 3 → 3 → 2 → 2 → 2，收敛。
  这里是它的组合核：
  - obsCount 单调、且每步最多涨 1；
  - "不存在无限严格上升的有界自然数列"——收敛定理的反面弹药；
  - obsCount ≤ N 那条需要鸽笼引理（本机 Std 没有 Finset），账上标"待补"，
    先证 obsCount ≤ t+1 这个无需鸽笼的真上界。
  -/

/-- f 在 t 步之前是否出现过值 x（含第 0 步）。 -/
def seenBefore {N : Nat} (f : Nat → Fin N) (t : Nat) (x : Fin N) : Bool :=
  match t with
  | 0 => decide (f 0 = x)
  | k + 1 => decide (f (k + 1) = x) || seenBefore f k x

/-- 到第 t 步为止，轨迹访问过的不同状态数（可观测秩的组合版本）。 -/
def obsCount {N : Nat} (f : Nat → Fin N) : Nat → Nat
  | 0 => 1
  | t + 1 => if seenBefore f t (f (t + 1)) then obsCount f t else obsCount f t + 1

/-- 单调：新的一步要么不涨，要么涨 1。 -/
theorem obsCount_mono {N : Nat} (f : Nat → Fin N) : ∀ t, obsCount f t ≤ obsCount f (t + 1) := by
  intro t
  cases t with
  | zero =>
      by_cases h : seenBefore f 0 (f 1)
      · simp [obsCount, h]
      · simp [obsCount, h]
  | succ k =>
      by_cases h : seenBefore f (k + 1) (f (k + 2))
      · simp [obsCount, h]
      · simp [obsCount, h]

/-- 单调的迭代版：任意步之后都不降。 -/
theorem obsCount_mono_iter {N : Nat} (f : Nat → Fin N) :
    ∀ t k, obsCount f t ≤ obsCount f (t + k) := by
  intro t k
  induction k with
  | zero => simp
  | succ j ih =>
      have hstep : obsCount f (t + j) ≤ obsCount f (t + j + 1) := obsCount_mono f (t + j)
      have h1 : t + (j + 1) = t + j + 1 := by omega
      rw [h1]
      exact Nat.le_trans ih hstep

/-- 无需鸽笼的真上界：去重状态数不超过步数加一。 -/
theorem obsCount_le_ticks {N : Nat} (f : Nat → Fin N) : ∀ t, obsCount f t ≤ t + 1 := by
  intro t
  induction t with
  | zero => simp [obsCount]
  | succ k ih =>
      by_cases h : seenBefore f k (f (k + 1))
      · simp [obsCount, h]
        exact Nat.le_trans ih (Nat.le_succ (k + 1))
      · simp [obsCount, h]
        omega

/-- 严格上升链的起点总小于任何后续项。 -/
theorem strict_start {g : Nat → Nat} (hinc : ∀ k, g k < g (k + 1)) :
    ∀ n, g 0 < g (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hinc 0
  | succ j ihj =>
      have hn : g (j + 1) < g (j + 2) := hinc (j + 1)
      exact Nat.lt_trans ihj hn

/-- 不存在无限严格上升、且整体有界的自然数列。
    这是"单调有界序列必收敛"的反面弹药：如果 obsCount 不收敛，
    就能抽出无限严格上升的有界序列，撞上这条。 -/
theorem no_infinite_increasing_bounded {N : Nat} : ∀ (g : Nat → Nat),
    (∀ k, g k < g (k + 1)) → (∀ k, g k ≤ N) → False := by
  intro g hinc hbnd
  induction N generalizing g with
  | zero =>
      have h0 : g 0 ≤ 0 := hbnd 0
      have h01 : g 0 < g 1 := hinc 0
      have h1 : g 1 ≤ 0 := hbnd 1
      omega
  | succ N ih =>
      by_cases hle0 : g 0 ≤ N
      · have hstart : ∀ n, g 0 < g (n + 1) := strict_start hinc
        let g' : Nat → Nat := fun k => g (k + 1) - 1
        have hinc' : ∀ k, g' k < g' (k + 1) := by
          intro k
          unfold g'
          have hk : g (k + 1) < g (k + 2) := hinc (k + 1)
          have hg1 : 1 ≤ g (k + 1) := by
            have h0 : 0 ≤ g 0 := Nat.zero_le (g 0)
            exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h0 (hstart k))
          change g (k + 1) - 1 < g (k + 2) - 1
          omega
        have hbnd' : ∀ k, g' k ≤ N := by
          intro k
          unfold g'
          have hb : g (k + 1) ≤ N + 1 := hbnd (k + 1)
          have hg1 : 1 ≤ g (k + 1) := by
            have h0 : 0 ≤ g 0 := Nat.zero_le (g 0)
            exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h0 (hstart k))
          omega
        exact ih g' hinc' hbnd'
      · have hb0 : g 0 ≤ N + 1 := hbnd 0
        have h0gt : N < g 0 := Nat.lt_of_not_ge hle0
        have hb1 : g 1 ≤ N + 1 := hbnd 1
        have h01 : g 0 < g 1 := hinc 0
        omega
