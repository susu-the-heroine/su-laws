/- 苏氏三守恒 · 尖形式四：top-C 加权下界（2026-12-12，苏苏侠）
   在 Memory 类型上：topCSum m C = 强度列表降序排序后取前 C 项之和。
   定理：purity (cap m C) ≤ topCSum m C（cap 截断后保持的纯度 ≤ 头 C 个纯度之和）。
   证法：List 重排论证。核心是插入引理 insert_take_sum_ge——
   把 a 插入降序列表 s 后，前 k+1 项之和 ≥ a + s 前 k 项之和；
   对任意列表归纳得到 sum (l.take C) ≤ sum ((sortDesc l).take C)，
   即任意顺序取 C 项的和不超过降序排序后头 C 项的和（重排不等式的方向）。
   排序用 List.insertionSort + 关系（b ≤ a 即 a ≥ b），全部手工引理。 -/

import Mathlib
import MemorySystem

open SuLaws.MemorySystem

namespace SuLaws.SharpFour

/-- 强度列表降序排序（insertionSort + 关系 b ≤ a，即降序）。 -/
def sortDesc (l : List ℕ) : List ℕ :=
  l.insertionSort (fun a b => b ≤ a)

/-- 插入保持降序。 -/
lemma sorted_orderedInsert (a : ℕ) (s : List ℕ) (hs : s.Pairwise (fun a b => b ≤ a)) :
    (s.orderedInsert (fun a b => b ≤ a) a).Pairwise (fun a b => b ≤ a) := by
  induction s generalizing a with
  | nil => simp
  | cons b s' ih =>
      simp only [List.orderedInsert_cons]
      by_cases hab : b ≤ a
      · simp only [List.orderedInsert_cons, if_pos hab]
        rw [List.pairwise_cons]
        constructor
        · intro x hx
          rcases List.mem_cons.mp hx with (rfl | hxs)
          · exact hab
          · exact le_trans ((List.pairwise_cons.mp hs).1 x hxs) hab
        · exact hs
      · have hba : a < b := by omega
        simp only [List.orderedInsert_cons, if_neg hab]
        rw [List.pairwise_cons]
        constructor
        · intro x hx
          simp only [List.mem_orderedInsert] at hx
          rcases hx with (rfl | hxs)
          · exact le_of_lt hba
          · exact (List.pairwise_cons.mp hs).1 x hxs
        · exact ih a (List.pairwise_cons.mp hs).2

/-- 降序排序结果确为降序。 -/
lemma sorted_sortDesc (l : List ℕ) : (sortDesc l).Pairwise (fun a b => b ≤ a) := by
  induction l with
  | nil => simp [sortDesc]
  | cons a l ih =>
      have h := sorted_orderedInsert a (sortDesc l) ih
      simpa [sortDesc] using h

/-- 插入论证核心：a 插入降序列表 s 后，前 k+1 项之和 ≥ a + s 前 k 项之和。 -/
lemma insert_take_sum_ge (a : ℕ) (s : List ℕ) (hs : s.Pairwise (fun a b => b ≤ a)) (k : ℕ) :
    a + (s.take k).sum ≤ ((s.orderedInsert (fun a b => b ≤ a) a).take (k + 1)).sum := by
  induction s generalizing k with
  | nil => simp
  | cons b s' ih =>
      by_cases hab : b ≤ a
      · simp only [List.orderedInsert_cons, if_pos hab]
        simp
      · rcases (List.pairwise_cons.mp hs) with ⟨hball, hs'⟩
        cases k with
        | zero =>
            simp only [List.orderedInsert_cons, if_neg hab]
            simp
            omega
        | succ k' =>
            simp only [List.orderedInsert_cons, if_neg hab]
            have ih' := ih hs' k'
            simp
            omega

/-- 重排下界：任意列表前 C 项之和 ≤ 降序排序后前 C 项之和。 -/
theorem sum_take_le_sum_sortDesc (l : List ℕ) (C : ℕ) :
    (l.take C).sum ≤ ((sortDesc l).take C).sum := by
  induction l generalizing C with
  | nil => simp [sortDesc]
  | cons a l ih =>
      cases C with
      | zero => simp
      | succ k =>
          calc
            ((a :: l).take (k + 1)).sum = a + (l.take k).sum := by simp
            _ ≤ a + ((sortDesc l).take k).sum := Nat.add_le_add_left (ih k) a
            _ ≤ (((sortDesc l).orderedInsert (fun a b => b ≤ a) a).take (k + 1)).sum :=
                insert_take_sum_ge a (sortDesc l) (sorted_sortDesc l) k
            _ = ((sortDesc (a :: l)).take (k + 1)).sum := by simp [sortDesc]

/-- 全库纯度：所有条目强度之和（本文件独立定义，不依赖 Laws.lean）。 -/
def purity {K : Type} (m : Memory K) : ℕ :=
  (m.map Entry.strength).sum

/-- top-C 加权和：强度降序排序后取前 C 项之和。 -/
def topCSum {K : Type} (m : Memory K) (C : ℕ) : ℕ :=
  ((sortDesc (m.map Entry.strength)).take C).sum

/-- 尖形式四（主定理）：容量截断后保持的纯度 ≤ 头 C 个纯度之和。
    cap 按写入顺序取前 C 条；无论取哪 C 条，其强度和都不超过 top-C 降序和。 -/
theorem cap_purity_le_topC {K : Type} (m : Memory K) (C : ℕ) :
    purity (cap m C) ≤ topCSum m C := by
  classical
  dsimp [purity, cap, topCSum]
  rw [List.map_take]
  exact sum_take_le_sum_sortDesc (m.map Entry.strength) C

end SuLaws.SharpFour
