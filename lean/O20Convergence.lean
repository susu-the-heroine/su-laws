import Mathlib
import O15Limit

open Filter
open scoped BigOperators

namespace O20Convergence

open O13Multistep O15Limit

variable {A M : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
variable (obs : M → A) (w : M → M → ℚ)
variable (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 碰撞熵序列的 ℝ 版：把 O13 的 ℚ 值序列铸进 ℝ。 -/
def collisionSeq (x : M) : ℕ → ℝ := fun n => (nStepCollision obs w x n : ℝ)

/-- 碰撞熵序列在 ℝ 中递减。 -/
theorem collisionSeq_antitone (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1) (x : M) :
    Antitone (collisionSeq obs w x) := by
  intro n m hnm
  have hk := nStepCollision_mono_trans obs w hw0 hw1 x n (m - n)
  have hm' : n + (m - n) = m := Nat.add_sub_of_le hnm
  have hk' : nStepCollision obs w x m ≤ nStepCollision obs w x n := by
    simpa [hm'] using hk
  exact Rat.cast_le.mpr hk'

/-- 碰撞熵序列在 ℝ 中有下界。 -/
theorem collisionSeq_bddBelow (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1) (x : M) :
    BddBelow (Set.range (collisionSeq obs w x)) := by
  refine ⟨0, ?_⟩
  rintro y ⟨n, rfl⟩
  exact Rat.cast_nonneg.mpr (nStepCollision_bounded obs w hw0 hw1 x n).1

/-- 强形式：碰撞熵序列在 ℝ 中收敛，极限是下确界 ⨅ n, C_n。 -/
theorem collisionSeq_converges (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1) (x : M) :
    Filter.Tendsto (collisionSeq obs w x) Filter.atTop (nhds (⨅ n : ℕ, collisionSeq obs w x n)) :=
  tendsto_atTop_ciInf (collisionSeq_antitone obs w hw0 hw1 x)
    (collisionSeq_bddBelow obs w hw0 hw1 x)

end O20Convergence