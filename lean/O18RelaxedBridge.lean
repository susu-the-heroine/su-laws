import Mathlib
import O16Kernel

open Finset
open scoped BigOperators

namespace O18RelaxedBridge

open O16Kernel

variable {A : Type} [Fintype A] [DecidableEq A]

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 总变差：两个观测核（单状态）的距离。 -/
def tv (p q : A → ℚ) : ℚ := (1 / 2) * ∑ a : A, |p a - q a|

/-- 碰撞熵：∑ p²。 -/
def collision (p : A → ℚ) : ℚ := ∑ a : A, p a ^ 2

/-- 局部：和的绝对值不超过绝对值的和（Finset 归纳）。 -/
theorem finset_abs_sum_le_sum_abs (s : Finset A) (f : A → ℚ) :
    |∑ a ∈ s, f a| ≤ ∑ a ∈ s, |f a| := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact le_trans (abs_add_le (f a) (∑ x ∈ s, f x)) (add_le_add_right ih (|f a|))

/-- 局部：非负且总质量 ≤1 的分布，单点 ≤1。 -/
theorem le_one_of_sum_le (p : A → ℚ) (hp0 : ∀ a, 0 ≤ p a) (hps : ∑ a : A, p a ≤ 1) :
    ∀ a : A, p a ≤ 1 := by
  intro a
  have hsingle : p a ≤ ∑ a' : A, p a' := by
    have hdecomp : (∑ a' : A, p a') = p a + ∑ a' : A, (if a' = a then 0 else p a') := by
      rw [show p a = ∑ a' : A, (if a' = a then p a else 0) by
        have h := Finset.sum_ite_eq' (ι := A) (M := ℚ) Finset.univ a (fun a' => p a')
        simpa using h.symm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro a' ha'
      by_cases h : a' = a <;> simp [h]
    rw [hdecomp]
    have hrest : 0 ≤ ∑ a' : A, (if a' = a then 0 else p a') :=
      Finset.sum_nonneg (fun a' ha' => by by_cases h : a' = a <;> simp [h, hp0 a'])
    linarith
  exact le_trans hsingle hps

/-- 局部：单点差分乘和 ≤ 2 倍单点差分的绝对值。 -/
theorem abs_diff_mul_sum_le (p q : A → ℚ) (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hple : ∀ a : A, p a ≤ 1) (hqle : ∀ a : A, q a ≤ 1) (a : A) :
    |(p a - q a) * (p a + q a)| ≤ 2 * |p a - q a| := by
  have hpqa : 0 ≤ p a + q a := add_nonneg (hp0 a) (hq0 a)
  have hp1 : p a ≤ 1 := hple a
  have hq1 : q a ≤ 1 := hqle a
  have hpqle : p a + q a ≤ 2 := by linarith
  by_cases h : 0 ≤ p a - q a
  · have hmul0 : 0 ≤ (p a - q a) * (p a + q a) := mul_nonneg h hpqa
    rw [abs_of_nonneg hmul0, abs_of_nonneg h]
    nlinarith
  · have hneg : p a - q a ≤ 0 := le_of_not_ge h
    have hmuln : (p a - q a) * (p a + q a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpqa
    rw [abs_of_nonpos hmuln, abs_of_nonpos hneg]
    nlinarith

/-- ε-松弛桥核心：核接近（TV ≤ ε）⇒ 碰撞熵差 ≤ 4ε。 -/
theorem collision_tv_bound (p q : A → ℚ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hps : ∑ a : A, p a ≤ 1) (hqs : ∑ a : A, q a ≤ 1) :
    |collision p - collision q| ≤ 4 * tv p q := by
  have hple : ∀ a : A, p a ≤ 1 := le_one_of_sum_le p hp0 hps
  have hqle : ∀ a : A, q a ≤ 1 := le_one_of_sum_le q hq0 hqs
  have hdiff : collision p - collision q = ∑ a : A, (p a - q a) * (p a + q a) := by
    unfold collision
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    ring_nf
  rw [hdiff]
  have habs : |∑ a : A, (p a - q a) * (p a + q a)| ≤ ∑ a : A, |(p a - q a) * (p a + q a)| :=
    finset_abs_sum_le_sum_abs Finset.univ (fun a => (p a - q a) * (p a + q a))
  have hsum2 : (∑ a : A, |(p a - q a) * (p a + q a)|) ≤ ∑ a : A, 2 * |p a - q a| :=
    Finset.sum_le_sum (fun a ha => abs_diff_mul_sum_le p q hp0 hq0 hple hqle a)
  calc
    |∑ a : A, (p a - q a) * (p a + q a)| ≤ ∑ a : A, |(p a - q a) * (p a + q a)| := habs
    _ ≤ ∑ a : A, 2 * |p a - q a| := hsum2
    _ = 2 * (∑ a : A, |p a - q a|) := by rw [Finset.mul_sum]
    _ = 4 * tv p q := by
          unfold tv
          ring

/-- ε-松弛桥：TV ≤ ε ⇒ 碰撞熵差 ≤ 4ε。 -/
theorem relaxed_bridge (p q : A → ℚ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hps : ∑ a : A, p a ≤ 1) (hqs : ∑ a : A, q a ≤ 1)
    (ε : ℚ) (htv : tv p q ≤ ε) (hε0 : 0 ≤ ε) :
    |collision p - collision q| ≤ 4 * ε := by
  exact le_trans (collision_tv_bound p q hp0 hq0 hps hqs)
    (mul_le_mul_of_nonneg_left htv (by norm_num : 0 ≤ (4 : ℚ)))

end O18RelaxedBridge
