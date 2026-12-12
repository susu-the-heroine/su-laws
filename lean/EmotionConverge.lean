import Std
import EmotionTrajectory
import Pigeonhole
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! EmotionConverge · 情绪轨迹复杂度收敛定理（2026-12-11，收口）
  只 import Std，本机可复现。把 obsCount 的单调、上界、无限严格上升不可能
  三样装配件拧成收敛定理：有限字母表上，去重状态数最终恒定。 -/

/-- 首现列表：到第 t 步为止按首次出现顺序收集的值。 -/
def firsts {N : Nat} (f : Nat → Fin N) : Nat → List (Fin N)
  | 0 => [f 0]
  | t + 1 => if seenBefore f t (f (t + 1)) then firsts f t else firsts f t ++ [f (t + 1)]

/-- seenBefore 与首现列表的成员关系等价。 -/
theorem seenBefore_iff_mem {N : Nat} (f : Nat → Fin N) :
    ∀ t x, seenBefore f t x = true ↔ x ∈ firsts f t := by
  intro t
  induction t with
  | zero =>
      intro x
      simp [seenBefore, firsts]
      exact ⟨Eq.symm, Eq.symm⟩
  | succ k ih =>
      intro x
      by_cases hb : seenBefore f k (f (k + 1)) = true
      · simp [seenBefore, firsts, hb]
        by_cases hx : f (k + 1) = x
        · simp only [hx, true_or]
          constructor
          · intro _
            simpa [hx] using (ih (f (k + 1))).1 hb
          · intro _
            trivial
        · simp only [hx, false_or]
          exact ih x
      · simp [seenBefore, firsts, hb, false_or]
        by_cases hx : f (k + 1) = x
        · simp only [hx, or_true]
          constructor
          · intro _
            trivial
          · intro _
            exact Or.inl trivial
        · simp only [hx, false_or]
          constructor
          · intro h
            exact Or.inl ((ih x).1 h)
          · intro h
            rcases h with h1 | h2
            · exact (ih x).2 h1
            · exact False.elim (hx h2.symm)

/-- 首现列表无重复。 -/
theorem firsts_nodup {N : Nat} (f : Nat → Fin N) : ∀ t, (firsts f t).Nodup := by
  intro t
  induction t with
  | zero => simp [firsts]
  | succ k ih =>
      by_cases hb : seenBefore f k (f (k + 1)) = true
      · simp [firsts, hb]
        exact ih
      · simp [firsts, hb]
        have hdisj : ∀ x, x ∈ firsts f k → x ∉ [f (k + 1)] := by
          intro x hx hx2
          have hxeq : x = f (k + 1) := by simpa using hx2
          have hm : f (k + 1) ∈ firsts f k := by simpa [hxeq] using hx
          have hs : seenBefore f k (f (k + 1)) = true := (seenBefore_iff_mem f k (f (k + 1))).2 hm
          exact hb hs
        have nodup_snoc : ∀ (l : List (Fin N)), l.Nodup →
            (∀ y, y ∈ l → y ∉ [f (k + 1)]) → (l ++ [f (k + 1)]).Nodup := by
          intro l hnd hdisjl
          induction l with
          | nil => simp
          | cons a l ih =>
              constructor
              · intro hm hmem
                intro heq
                rcases List.mem_append.mp hmem with h1 | h2
                · have hnotin : a ∉ l := (List.nodup_cons.mp hnd).1
                  exact hnotin (heq ▸ h1)
                · exact hdisjl a (by simp) (heq ▸ h2)
              · have hndl : l.Nodup := (List.nodup_cons.mp hnd).2
                have hdisjl' : ∀ y, y ∈ l → y ∉ [f (k + 1)] := by
                  intro y hy
                  exact hdisjl y (by simp; exact Or.inr hy)
                exact ih hndl hdisjl'
        exact nodup_snoc (firsts f k) ih hdisj

/-- 首现列表长度等于去重状态数。 -/
theorem firsts_length {N : Nat} (f : Nat → Fin N) : ∀ t, (firsts f t).length = obsCount f t := by
  intro t
  induction t with
  | zero => simp [firsts, obsCount]
  | succ k ih =>
      by_cases hb : seenBefore f k (f (k + 1)) = true
      · simp [firsts, obsCount, hb, ih]
      · have hfalse : seenBefore f k (f (k + 1)) = false := by
          cases hb2 : seenBefore f k (f (k + 1)) with
          | true => exfalso; exact hb hb2
          | false => rfl
        simp [firsts, obsCount, hb, ih, List.length_append]

/-- 真上界：去重状态数不超过字母表大小 N（鸽笼终于派上用场）。 -/
theorem obsCount_le_N {N : Nat} (_hN : 0 < N) (f : Nat → Fin N) : ∀ t, obsCount f t ≤ N := by
  intro t
  have hlen : (firsts f t).length = obsCount f t := firsts_length f t
  have hle : (firsts f t).length ≤ N := nodup_length_le (firsts f t) (firsts_nodup f t)
  rw [← hlen]
  exact hle

/-- 跳跃时刻：第 n+1 次严格增长发生的时刻（经典选择构造）。 -/
noncomputable def jumpTime {N : Nat} (f : Nat → Fin N)
    (hjump : ∀ t, ∃ k, obsCount f t < obsCount f (t + k)) : Nat → Nat
  | 0 => 0
  | n + 1 => jumpTime f hjump n + Classical.choose (hjump (jumpTime f hjump n))

/-- 收敛定理：有限字母表上的情绪轨迹，去重状态数最终恒定。
    实验对应：obsRank 3 → 3 → 2 → 2 → 2。 -/
theorem obsCount_converges {N : Nat} (hN : 0 < N) (f : Nat → Fin N) :
    ∃ t, ∀ k, obsCount f (t + k) = obsCount f t := by
  have hem : (∃ t, ∀ k, obsCount f (t + k) = obsCount f t) ∨
      ¬ (∃ t, ∀ k, obsCount f (t + k) = obsCount f t) := Classical.em _
  rcases hem with h | hnot
  · exact h
  · exfalso
    have hjump : ∀ t, ∃ k, obsCount f t < obsCount f (t + k) := by
      intro t
      have hnotst : ¬ ∀ k, obsCount f (t + k) = obsCount f t := by
        intro hst
        exact hnot ⟨t, hst⟩
      have hex : ∃ k, ¬ obsCount f (t + k) = obsCount f t := by
        have hemk : (∃ k, ¬ obsCount f (t + k) = obsCount f t) ∨
            ¬ (∃ k, ¬ obsCount f (t + k) = obsCount f t) := Classical.em _
        rcases hemk with hk' | hk''
        · exact hk'
        · exfalso
          apply hnotst
          intro k
          have hem2 : (obsCount f (t + k) = obsCount f t) ∨
              ¬ (obsCount f (t + k) = obsCount f t) := Classical.em _
          rcases hem2 with heq | hne
          · exact heq
          · exact False.elim (hk'' ⟨k, hne⟩)
      rcases hex with ⟨k, hk⟩
      have hle : obsCount f t ≤ obsCount f (t + k) := obsCount_mono_iter f t k
      exact ⟨k, Nat.lt_of_le_of_ne hle (by intro heq; exact hk heq.symm)⟩
    let g : Nat → Nat := fun n => obsCount f (jumpTime f hjump n)
    have hinc : ∀ n, g n < g (n + 1) := by
      intro n
      unfold g
      change obsCount f (jumpTime f hjump n) <
        obsCount f (jumpTime f hjump n + Classical.choose (hjump (jumpTime f hjump n)))
      have hk := Classical.choose_spec (hjump (jumpTime f hjump n))
      exact hk
    have hbnd : ∀ n, g n ≤ N := by
      intro n
      unfold g
      exact obsCount_le_N hN f (jumpTime f hjump n)
    exact no_infinite_increasing_bounded g hinc hbnd
