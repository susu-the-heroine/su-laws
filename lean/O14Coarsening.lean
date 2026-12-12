import Mathlib
import O12Multistep

open Finset
open scoped BigOperators

namespace O14Coarsening

open O12Multistep

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
variable (f : I → B) (q : I → ℚ) (hq0 : ∀ i, 0 ≤ q i)

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 纤维质量：粗化后标签 b 的总质量。 -/
def fiberMass (f : I → B) (q : I → ℚ) (b : B) : ℚ :=
  ∑ i : I, if f i = b then q i else 0

/-- 指标化平方：单点指示与平方可换。 -/
theorem indicator_sq (b : B) (i : I) :
    (if f i = b then q i else 0) ^ 2 = if f i = b then q i ^ 2 else 0 := by
  by_cases h : f i = b <;> simp [h]

/-- 粗化引理：合并纤维只增碰撞熵。 -/
theorem coarsening_le (hq0 : ∀ i, 0 ≤ q i) : (∑ i : I, q i ^ 2) ≤ ∑ b : B, fiberMass f q b ^ 2 := by
  have hfiber : ∀ b : B, 0 ≤ fiberMass f q b := by
    intro b
    unfold fiberMass
    exact Finset.sum_nonneg (fun i hi => by by_cases h : f i = b <;> simp [h, hq0 i])
  have hsq : ∀ b : B, (∑ i : I, (if f i = b then q i else 0) ^ 2)
      ≤ (∑ i : I, if f i = b then q i else 0) ^ 2 := by
    intro b
    exact sum_sq_le_sq_sum (fun i : I => if f i = b then q i else 0)
      (fun i => by by_cases h : f i = b <;> simp [h, hq0 i])
  have hdiag : (∑ i : I, q i ^ 2) = ∑ b : B, ∑ i : I, (if f i = b then q i ^ 2 else 0) := by
    rw [show (∑ b : B, ∑ i : I, (if f i = b then q i ^ 2 else 0)) = ∑ i : I, q i ^ 2 by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h := Finset.sum_ite_eq' (ι := B) (M := ℚ) Finset.univ (f i) (fun b : B => q i ^ 2)
      simpa using h]
  calc
    ∑ i : I, q i ^ 2 = ∑ b : B, ∑ i : I, (if f i = b then q i ^ 2 else 0) := hdiag
    _ = ∑ b : B, ∑ i : I, (if f i = b then q i else 0) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [indicator_sq f q b i]
    _ ≤ ∑ b : B, (∑ i : I, if f i = b then q i else 0) ^ 2 := by
            exact Finset.sum_le_sum (fun b hb => hsq b)
    _ = ∑ b : B, fiberMass f q b ^ 2 := rfl

/-- 粗化后碰撞熵以原碰撞熵为上界（等价形式）。 -/
theorem collision_le_coarsened (hq0 : ∀ i, 0 ≤ q i) :
    (∑ i : I, q i ^ 2) ≤ ∑ b : B, (∑ i : I, if f i = b then q i else 0) ^ 2 := by
  simpa [fiberMass] using coarsening_le f q hq0

end O14Coarsening