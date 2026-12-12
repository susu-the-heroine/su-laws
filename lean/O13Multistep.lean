import Mathlib
import O4Concentration
import O12Multistep

open Finset
open scoped BigOperators

namespace O13Multistep

open O4Concentration O12Multistep

variable {A M : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
variable (obs : M → A) (w : M → M → ℚ)
variable (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 抽象边际收缩：联合分布的碰撞熵不超过边际的碰撞熵。 -/
theorem jointCollision_le_marginal {P C : Type*} [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (J : P → C → ℚ) (hJ0 : ∀ p c, 0 ≤ J p c) :
    (∑ p : P, ∑ c : C, J p c ^ 2) ≤ ∑ p : P, (∑ c : C, J p c) ^ 2 := by
  have hsq' : ∀ p : P, (∑ c : C, J p c ^ 2) ≤ (∑ c : C, J p c) ^ 2 :=
    fun p => sum_sq_le_sq_sum (fun c : C => J p c) (fun c => hJ0 p c)
  exact Finset.sum_le_sum (fun p hp => hsq' p)

/-- 尾部拆分等价：Fin(n+1) → α ≃ (Fin n → α) × α。 -/
def snocEquiv (n : ℕ) (α : Type*) : (Fin (n + 1) → α) ≃ ((Fin n → α) × α) where
  toFun := fun f => (f ∘ Fin.castSucc, f (Fin.last n))
  invFun := fun p => Fin.snoc p.1 p.2
  left_inv := by
    intro f
    funext i
    by_cases h : i = Fin.last n
    · simp [h, Fin.snoc_last]
    · have hj : i.val < n := Fin.val_lt_last h
      let j : Fin n := ⟨i.val, hj⟩
      have hij : i = j.castSucc := by ext; rfl
      rw [hij]
      simp [Fin.snoc_castSucc]
  right_inv := by
    intro p
    ext1
    · simp [Fin.snoc_comp_castSucc]
    · simp [Fin.snoc_last]

/-- 状态-观测联合质量：m 步后停在 z 且观测为 a 的路径总质量。 -/
def stepStateMass (obs : M → A) (w : M → M → ℚ) (x : M) : ∀ n : ℕ, M → (Fin n → A) → ℚ
  | 0, y, _ => if y = x then 1 else 0
  | m + 1, z, a =>
      ∑ y : M, stepStateMass obs w x m y (fun i : Fin m => a i.castSucc) * w y z
        * (if obs z = a (Fin.last m) then 1 else 0)

/-- 状态-观测联合质量非负。 -/
theorem stepStateMass_nonneg (hw0 : ∀ x y, 0 ≤ w x y) (x : M) : ∀ n : ℕ, ∀ z : M, ∀ a : Fin n → A,
    0 ≤ stepStateMass obs w x n z a := by
  intro n
  induction n with
  | zero =>
      intro z a
      unfold stepStateMass
      by_cases h : z = x <;> simp [h]
  | succ m ih =>
      intro z a
      unfold stepStateMass
      exact Finset.sum_nonneg (fun y hy => by
        by_cases h : obs z = a (Fin.last m)
        · simp [h]
          exact mul_nonneg (ih y (fun i : Fin m => a i.castSucc)) (hw0 y z)
        · simp [h])

/-- 尾部递归：snoc 之后的联合质量展开。 -/
theorem stepStateMass_snoc (x : M) (m : ℕ) (z : M) (a : Fin m → A) (b : A) :
    stepStateMass obs w x (m + 1) z (Fin.snoc a b)
      = ∑ y : M, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0) := by
  simp [stepStateMass, Fin.snoc_castSucc, Fin.snoc_last]

/-- 单点观测指示器和为 1。 -/
theorem obsIndicator_sum (z : M) : ∑ b : A, (if obs z = b then 1 else 0) = 1 := by
  have h := Finset.sum_ite_eq' (α := A) (β := ℚ) Finset.univ (obs z) (fun b : A => 1)
  simpa using h

/-- 边际恒等式：对最后一个观测求和，回到少一步的状态-观测联合质量。 -/
theorem stepStateMass_marginal (hw1 : ∀ x, ∑ y : M, w x y = 1) (x : M) : ∀ m : ℕ, ∀ a : Fin m → A,
    (∑ b : A, ∑ z : M, stepStateMass obs w x (m + 1) z (Fin.snoc a b))
      = ∑ y : M, stepStateMass obs w x m y a := by
  intro m a
  have hswap1 : (∑ b : A, ∑ z : M, ∑ y : M, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0))
      = ∑ z : M, ∑ b : A, ∑ y : M, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hswap2 : (∑ z : M, ∑ b : A, ∑ y : M, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0))
      = ∑ z : M, ∑ y : M, ∑ b : A, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hfactor : (∑ z : M, ∑ y : M, ∑ b : A, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0))
      = ∑ z : M, ∑ y : M, stepStateMass obs w x m y a * w y z := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    refine Finset.sum_congr rfl ?_
    intro y hy
    rw [show (∑ b : A, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0))
        = stepStateMass obs w x m y a * w y z by
      simp [Finset.mul_sum, obsIndicator_sum obs z]]
  have hswap3 : (∑ z : M, ∑ y : M, stepStateMass obs w x m y a * w y z)
      = ∑ y : M, ∑ z : M, stepStateMass obs w x m y a * w y z := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hsum : (∑ y : M, ∑ z : M, stepStateMass obs w x m y a * w y z)
      = ∑ y : M, stepStateMass obs w x m y a := by
    refine Finset.sum_congr rfl ?_
    intro y hy
    rw [show (∑ z : M, stepStateMass obs w x m y a * w y z)
        = stepStateMass obs w x m y a * (∑ z : M, w y z) by
      simp [Finset.mul_sum]]
    rw [hw1 y]
    simp
  calc
    ∑ b : A, ∑ z : M, stepStateMass obs w x (m + 1) z (Fin.snoc a b)
        = ∑ b : A, ∑ z : M, ∑ y : M, stepStateMass obs w x m y a * w y z * (if obs z = b then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            refine Finset.sum_congr rfl ?_
            intro z hz
            rw [stepStateMass_snoc obs w x m z a b]
    _ = ∑ y : M, stepStateMass obs w x m y a := by
            rw [hswap1, hswap2, hfactor, hswap3, hsum]

/-- n 步碰撞熵：∑_a (∑_z 联合质量)²。 -/
def nStepCollision (obs : M → A) (w : M → M → ℚ) (x : M) (n : ℕ) : ℚ :=
  ∑ a : Fin n → A, (∑ z : M, stepStateMass obs w x n z a) ^ 2

/-- n 步碰撞单调性：(n+1) 步联合碰撞熵 ≤ n 步联合碰撞熵。 -/
theorem nStepCollision_mono (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1) (x : M) (m : ℕ) :
    nStepCollision obs w x (m + 1) ≤ nStepCollision obs w x m := by
  let e : (Fin (m + 1) → A) ≃ ((Fin m → A) × A) := snocEquiv m A
  unfold nStepCollision
  have hJ0 : ∀ a : Fin m → A, ∀ b : A, 0 ≤ ∑ z : M, stepStateMass obs w x (m + 1) z (Fin.snoc a b) := by
    intro a b
    exact Finset.sum_nonneg (fun z hz => stepStateMass_nonneg obs w hw0 x (m + 1) z (Fin.snoc a b))
  calc
    ∑ a : Fin (m + 1) → A, (∑ z : M, stepStateMass obs w x (m + 1) z a) ^ 2
        = ∑ p : (Fin m → A) × A, (∑ z : M, stepStateMass obs w x (m + 1) z (e.symm p)) ^ 2 := by
            refine Fintype.sum_equiv e (fun a => (∑ z : M, stepStateMass obs w x (m + 1) z a) ^ 2)
              (fun p => (∑ z : M, stepStateMass obs w x (m + 1) z (e.symm p)) ^ 2) ?_
            intro a
            congr 2
            exact (Equiv.symm_apply_apply e a).symm
    _ = ∑ p : (Fin m → A) × A, (∑ z : M, stepStateMass obs w x (m + 1) z (Fin.snoc p.1 p.2)) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [show e.symm p = Fin.snoc p.1 p.2 by rfl]
    _ = ∑ a : Fin m → A, ∑ b : A, (∑ z : M, stepStateMass obs w x (m + 1) z (Fin.snoc a b)) ^ 2 := by
            rw [Fintype.sum_prod_type]
    _ ≤ ∑ a : Fin m → A, (∑ b : A, ∑ z : M, stepStateMass obs w x (m + 1) z (Fin.snoc a b)) ^ 2 := by
            exact Finset.sum_le_sum (fun a ha =>
              sum_sq_le_sq_sum (fun b : A => ∑ z : M, stepStateMass obs w x (m + 1) z (Fin.snoc a b))
                (fun b => hJ0 a b))
    _ = ∑ a : Fin m → A, (∑ y : M, stepStateMass obs w x m y a) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            rw [stepStateMass_marginal obs w hw1 x m a]

end O13Multistep