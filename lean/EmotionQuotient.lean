import Std
import EmotionTrajectory
import EmotionConverge
import Pigeonhole
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! EmotionQuotient · 情绪轨迹的可观测商等价（2026-12-11，情绪线最后一块）
  只 import Std，本机可复现。

  可观测商：把观测值相同的情绪状态合并（g : Fin N → Fin M 是观测映射），
  商轨迹 = 原轨迹逐点过 g。定理核：
  一、商化不增加复杂度——商轨迹的去重状态数 ≤ 原轨迹；
  二、商轨迹同样收敛（obsCount_converges 直接适用）。
  合起来：情绪轨迹在可观测商上等价——商化保收敛、不涨复杂度。 -/

/-- seenBefore 在观测映射下保持：原轨迹见过 x，商轨迹就见过 g x。 -/
theorem seenBefore_g {N M : Nat} (g : Fin N → Fin M) (f : Nat → Fin N) :
    ∀ t x, seenBefore f t x = true → seenBefore (fun n => g (f n)) t (g x) = true := by
  intro t
  induction t with
  | zero => intro x h; simp [seenBefore] at h; unfold seenBefore; rw [← h]; simp
  | succ k ih =>
      intro x h
      simp [seenBefore] at h ⊢
      rcases h with h1 | h2
      · left
        exact congrArg g h1
      · right
        exact ih x h2

/-- firsts 的成员都是轨迹值。 -/
theorem firsts_of_mem {N : Nat} (f : Nat → Fin N) : ∀ t, ∀ y,
    y ∈ firsts f t → ∃ n, n ≤ t ∧ f n = y := by
  intro t
  induction t with
  | zero => intro y hy; refine ⟨0, by omega, ?_⟩; exact Eq.symm (by simpa [firsts] using hy)
  | succ k ih =>
      intro y hy
      by_cases hb : seenBefore f k (f (k + 1)) = true
      · have hy' : y ∈ firsts f k := by simpa [firsts, hb] using hy
        rcases ih y hy' with ⟨n, hn, hf⟩
        exact ⟨n, by omega, hf⟩
      · have hy' : y ∈ firsts f k ++ [f (k + 1)] := by simpa [firsts, hb] using hy
        rcases List.mem_append.mp hy' with h1 | h2
        · rcases ih y h1 with ⟨n, hn, hf⟩
          exact ⟨n, by omega, hf⟩
        · refine ⟨k + 1, by omega, ?_⟩
          exact Eq.symm (by simpa using h2)

/-- firsts 覆盖所有出现过的值。 -/
theorem firsts_complete {N : Nat} (f : Nat → Fin N) : ∀ t, ∀ n,
    n ≤ t → ∃ x, x ∈ firsts f t ∧ f n = x := by
  intro t
  induction t with
  | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      refine ⟨f 0, ?_, ?_⟩
      · simp [firsts]
      · rw [hn0]
  | succ k ih =>
      intro n hn
      have hle : n ≤ k ∨ n = k + 1 := by omega
      rcases hle with hnk | hnk
      · rcases ih n hnk with ⟨x, hx, hf⟩
        by_cases hb : seenBefore f k (f (k + 1)) = true
        · refine ⟨x, ?_, hf⟩
          simpa [firsts, hb] using hx
        · refine ⟨x, ?_, hf⟩
          have hg : firsts f (k + 1) = firsts f k ++ [f (k + 1)] := by simp [firsts, hb]
          rw [hg]
          exact List.mem_append.mpr (Or.inl hx)
      · subst hnk
        by_cases hb : seenBefore f k (f (k + 1)) = true
        · have hm : f (k + 1) ∈ firsts f k := (seenBefore_iff_mem f k (f (k + 1))).1 hb
          refine ⟨f (k + 1), ?_, rfl⟩
          simpa [firsts, hb] using hm
        · refine ⟨f (k + 1), ?_, rfl⟩
          have hg : firsts f (k + 1) = firsts f k ++ [f (k + 1)] := by simp [firsts, hb]
          rw [hg]
          exact List.mem_append.mpr (Or.inr (by simp))

/-- 商化不增加复杂度：商轨迹的去重状态数 ≤ 原轨迹（对 t 归纳）。 -/
theorem quotient_obsCount_le {N M : Nat} (g : Fin N → Fin M) (f : Nat → Fin N) :
    ∀ t, obsCount (fun n => g (f n)) t ≤ obsCount f t := by
  intro t
  induction t with
  | zero => simp [obsCount]
  | succ k ih =>
      by_cases hq : seenBefore (fun n => g (f n)) k (g (f (k + 1))) = true
      · have hle : obsCount (fun n => g (f n)) k ≤ obsCount f k := ih
        have hmono : obsCount f k ≤ obsCount f (k + 1) := obsCount_mono f k
        have hgoal : obsCount (fun n => g (f n)) (k + 1) ≤ obsCount f (k + 1) := by
          simpa [obsCount, hq] using (Nat.le_trans hle hmono)
        exact hgoal
      · -- 商轨迹里 g (f (k+1)) 是新的 → 原轨迹里 f (k+1) 也是新的
        have hfnew : ¬ seenBefore f k (f (k + 1)) = true := by
          intro hf
          have hg := seenBefore_g g f k (f (k + 1)) hf
          exact hq hg
        have hval : obsCount f (k + 1) = obsCount f k + 1 := by
          simp [obsCount, hfnew]
        have hvalq : obsCount (fun n => g (f n)) (k + 1) = obsCount (fun n => g (f n)) k + 1 := by
          simp [obsCount, hq]
        rw [hvalq, hval]
        exact Nat.succ_le_succ ih

/-- 商轨迹同样收敛：可观测商上情绪复杂度最终恒定。 -/
theorem quotient_converges {N M : Nat} (_hN : 0 < N) (hM : 0 < M)
    (g : Fin N → Fin M) (f : Nat → Fin N) :
    ∃ t, ∀ k, obsCount (fun n => g (f n)) (t + k) = obsCount (fun n => g (f n)) t := by
  exact obsCount_converges hM (fun n => g (f n))
