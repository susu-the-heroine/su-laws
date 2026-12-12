import Mathlib

open Finset
open scoped BigOperators

namespace O12Multistep

variable {A M : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
variable (obs : M → A) (w : M → M → ℚ)
variable (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 一步观测质量：从 x 出发第一步看到 a 的概率。 -/
def oneStepMass (x : M) (a : A) : ℚ := ∑ y : M, if obs y = a then w x y else 0

/-- 两步联合观测质量：先看到 a、再看到 b 的概率。 -/
def twoStepJoint (x : M) (a b : A) : ℚ :=
  ∑ y : M, if obs y = a then w x y * oneStepMass obs w y b else 0

/-- 一步碰撞熵：∑_a P(a)²。 -/
def obsCollision (x : M) : ℚ := ∑ a : A, oneStepMass obs w x a ^ 2

/-- 两步联合碰撞熵：∑_{a,b} P(a,b)²。 -/
def transferCollision2 (x : M) : ℚ := ∑ a : A, ∑ b : A, twoStepJoint obs w x a b ^ 2

/-- 一步质量非负。 -/
theorem oneStepMass_nonneg (hw0 : ∀ x y, 0 ≤ w x y) (x : M) (a : A) :
    0 ≤ oneStepMass obs w x a := by
  unfold oneStepMass
  exact Finset.sum_nonneg (fun y hy => by by_cases h : obs y = a <;> simp [h, hw0 x y])

/-- 两步联合质量非负。 -/
theorem twoStepJoint_nonneg (hw0 : ∀ x y, 0 ≤ w x y) (x : M) (a b : A) :
    0 ≤ twoStepJoint obs w x a b := by
  unfold twoStepJoint
  exact Finset.sum_nonneg (fun y hy => by
    by_cases h : obs y = a <;> simp [h, mul_nonneg (hw0 x y) (oneStepMass_nonneg obs w hw0 y b)])

/-- 从任意状态 y 出发，一步内看到某个标签的总概率为 1。 -/
theorem oneStepMass_sum_eq_one (hw1 : ∀ x, ∑ y : M, w x y = 1) (y : M) :
    ∑ b : A, oneStepMass obs w y b = 1 := by
  unfold oneStepMass
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hsing : ∀ z : M, ∑ b : A, (if obs z = b then w y z else 0) = w y z := by
    intro z
    have h := Finset.sum_ite_eq' (ι := A) (M := ℚ) Finset.univ (obs z) (fun b : A => w y z)
    simpa using h
  rw [show (∑ z : M, ∑ b : A, if obs z = b then w y z else 0) = ∑ z : M, w y z by
    refine Finset.sum_congr rfl ?_
    intro z hz
    exact hsing z]
  exact hw1 y

/-- 边际化恒等式：对第二步标签求和，回到一步质量。 -/
theorem twoStepJoint_marginal (hw1 : ∀ x, ∑ y : M, w x y = 1) (x : M) (a : A) :
    (∑ b : A, twoStepJoint obs w x a b) = oneStepMass obs w x a := by
  unfold twoStepJoint
  rw [Finset.sum_comm]
  rw [show (∑ y : M, ∑ b : A, if obs y = a then w x y * oneStepMass obs w y b else 0)
      = ∑ y : M, (if obs y = a then w x y * (∑ b : A, oneStepMass obs w y b) else 0) by
    refine Finset.sum_congr rfl ?_
    intro y hy
    by_cases h : obs y = a <;> simp [h, Finset.mul_sum]]
  rw [show (∑ y : M, (if obs y = a then w x y * (∑ b : A, oneStepMass obs w y b) else 0))
      = ∑ y : M, (if obs y = a then w x y else 0) by
    refine Finset.sum_congr rfl ?_
    intro y hy
    by_cases h : obs y = a <;> simp [h, oneStepMass_sum_eq_one obs w hw1 y]]
  rfl

/-- 非负列的平方和不超过和的平方（对角线外项非负）。 -/
theorem sum_sq_le_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℚ) (hf0 : ∀ i, 0 ≤ f i) :
    (∑ i : ι, f i ^ 2) ≤ (∑ i : ι, f i) ^ 2 := by
  have hpair : (∑ i : ι, f i) ^ 2 = ∑ p : ι × ι, f p.1 * f p.2 := by
    calc
      (∑ i : ι, f i) ^ 2 = (∑ i : ι, f i) * (∑ j : ι, f j) := by rw [pow_two]
      _ = ∑ i : ι, ∑ j : ι, f i * f j := by
            rw [Finset.sum_mul]
            simp [Finset.mul_sum]
      _ = ∑ p : ι × ι, f p.1 * f p.2 := by
            rw [Fintype.sum_prod_type]
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : ι × ι => p.1 = p.2), f p.1 * f p.2)
      = ∑ i : ι, f i ^ 2 := by
    refine Finset.sum_bij (fun p hp => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_univ p.1
    · intro p1 hp1 p2 hp2 h
      rw [Finset.mem_filter] at hp1 hp2
      have h' : p1.1 = p2.1 := by simpa using h
      have h12 : p1.2 = p2.2 := by rw [← hp1.2, h', hp2.2]
      exact Prod.ext h' h12
    · intro i hi
      exact ⟨(i, i), by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      simpa [hp.2, pow_two]
  have hoff : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι => ¬ p.1 = p.2), f p.1 * f p.2 :=
    Finset.sum_nonneg (fun p hp => mul_nonneg (hf0 p.1) (hf0 p.2))
  rw [hpair]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun p : ι × ι => p.1 = p.2)]
  rw [hdiag]
  linarith

/-- 多步碰撞单调性：两步联合碰撞熵不超过一步碰撞熵。 -/
theorem transferCollision2_le_obsCollision (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)
    (x : M) :
    transferCollision2 obs w x ≤ obsCollision obs w x := by
  unfold transferCollision2 obsCollision
  have hjoint0 : ∀ a b, 0 ≤ twoStepJoint obs w x a b :=
    fun a b => twoStepJoint_nonneg obs w hw0 x a b
  have hsq' : ∀ a : A, (∑ b : A, twoStepJoint obs w x a b ^ 2)
      ≤ (∑ b : A, twoStepJoint obs w x a b) ^ 2 :=
    fun a => sum_sq_le_sq_sum (fun b : A => twoStepJoint obs w x a b) (fun b => hjoint0 a b)
  calc
    ∑ a : A, ∑ b : A, twoStepJoint obs w x a b ^ 2
        ≤ ∑ a : A, (∑ b : A, twoStepJoint obs w x a b) ^ 2 :=
            Finset.sum_le_sum (fun a ha => hsq' a)
    _ = ∑ a : A, oneStepMass obs w x a ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            rw [twoStepJoint_marginal obs w hw1 x a]

end O12Multistep
