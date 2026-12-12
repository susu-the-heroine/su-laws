import Mathlib
import O14Coarsening

open Finset
open scoped BigOperators

namespace O16Kernel

open O14Coarsening

variable {A B M : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype M] [DecidableEq M]

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 观测核：从状态 x 观测到标签 a 的概率。确定性观测是它的 δ 特例。 -/
structure ObsKernel (M A : Type) where
  κ : M → A → ℚ
  nonneg : ∀ x a, 0 ≤ κ x a

/-- 核归一化：每个状态的观测分布总质量为 1。 -/
def kernelNormalized (K : ObsKernel M A) : Prop := ∀ x, ∑ a : A, K.κ x a = 1

variable (K : ObsKernel M A) (w : M → M → ℚ)
variable (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)

/-- 核观测下从 x 一步看到 a 的质量：转移后按核发射。 -/
def kernelMass (x : M) (a : A) : ℚ := ∑ y : M, w x y * K.κ y a

/-- 核观测碰撞熵：∑_a kernelMass²。 -/
def kernelCollision (x : M) : ℚ := ∑ a : A, kernelMass K w x a ^ 2

/-- 核观测质量非负。 -/
theorem kernelMass_nonneg (hw0 : ∀ x y, 0 ≤ w x y) (x : M) (a : A) :
    0 ≤ kernelMass K w x a := by
  unfold kernelMass
  exact Finset.sum_nonneg (fun y hy => mul_nonneg (hw0 x y) (K.nonneg y a))

/-- 纤维恒等式：按 f 粗化后的一步质量等于逐状态核的纤维和加权。 -/
theorem fiberIdentity (f : A → B) (x : M) (b : B) :
    (∑ a : A, if f a = b then kernelMass K w x a else 0)
      = ∑ y : M, w x y * (∑ a : A, if f a = b then K.κ y a else 0) := by
  unfold kernelMass
  rw [show (∑ a : A, if f a = b then (∑ y : M, w x y * K.κ y a) else 0)
      = ∑ a : A, ∑ y : M, if f a = b then w x y * K.κ y a else 0 by
    refine Finset.sum_congr rfl ?_
    intro a ha
    by_cases h : f a = b <;> simp [h, Finset.mul_sum]]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl ?_
  intro y hy
  simp [Finset.mul_sum]

/-- 核粗化单调：粗化观测标签只增核碰撞熵。 -/
theorem kernelCollision_coarsening_le (hw0 : ∀ x y, 0 ≤ w x y) (f : A → B) (K' : ObsKernel M B)
    (hK' : ∀ x b, K'.κ x b = fiberMass f (K.κ x) b) (x : M) :
    kernelCollision K w x ≤ kernelCollision K' w x := by
  unfold kernelCollision
  have hp0 : ∀ a : A, 0 ≤ kernelMass K w x a := fun a => kernelMass_nonneg K w hw0 x a
  have hco := coarsening_le f (fun a : A => kernelMass K w x a) hp0
  refine le_trans hco ?_
  refine Finset.sum_le_sum (fun b hb => ?_)
  have hfib : fiberMass f (fun a : A => kernelMass K w x a) b = kernelMass K' w x b := by
    unfold fiberMass
    rw [fiberIdentity K w f x b]
    unfold kernelMass
    refine Finset.sum_congr rfl ?_
    intro y hy
    rw [hK' y b]
    rfl
  rw [hfib]

/-- δ 观测核：确定性观测的核形式。 -/
def deltaKernel (obs : M → A) : ObsKernel M A := ⟨fun y a => if obs y = a then 1 else 0,
  by intro y a; by_cases h : obs y = a <;> simp [h]⟩

/-- 确定性观测是观测核的 δ 特例，碰撞熵定义一致。 -/
theorem deterministic_kernel_collision_eq (obs : M → A) (x : M) :
    kernelCollision (deltaKernel obs) w x = ∑ a : A, (∑ y : M, w x y * (if obs y = a then 1 else 0)) ^ 2 := by
  rfl

/-- δ 核归一化。 -/
theorem deterministic_kernel_normalized (obs : M → A) :
    kernelNormalized (deltaKernel obs) := by
  dsimp [kernelNormalized, deltaKernel]
  intro y
  have h := Finset.sum_ite_eq (ι := A) (M := ℚ) Finset.univ (obs y) (fun a : A => 1)
  simpa using h

end O16Kernel