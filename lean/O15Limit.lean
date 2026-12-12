import Mathlib
import O13Multistep

open Finset
open scoped BigOperators

namespace O15Limit

open O13Multistep

variable {A M : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
variable (obs : M → A) (w : M → M → ℚ)
variable (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 任意远步数的碰撞熵都不超过近步数的碰撞熵（O13 的传递闭包）。 -/
theorem nStepCollision_mono_trans (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)
    (x : M) (n k : ℕ) :
    nStepCollision obs w x (n + k) ≤ nStepCollision obs w x n := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      calc
        nStepCollision obs w x (n + (k + 1))
            = nStepCollision obs w x (n + k + 1) := by ring_nf
        _ ≤ nStepCollision obs w x (n + k) := by
              exact nStepCollision_mono obs w hw0 hw1 x (n + k)
        _ ≤ nStepCollision obs w x n := ih

/-- 无穷步极限的弱形式：碰撞熵序列被首步碰撞熵压住，且非负。 -/
theorem nStepCollision_bounded (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)
    (x : M) (n : ℕ) :
    0 ≤ nStepCollision obs w x n ∧ nStepCollision obs w x n ≤ nStepCollision obs w x 0 := by
  have hmono := nStepCollision_mono_trans obs w hw0 hw1 x 0 n
  constructor
  · unfold nStepCollision
    exact Finset.sum_nonneg (fun a ha => sq_nonneg (∑ z : M, stepStateMass obs w x n z a))
  · simpa using hmono

end O15Limit