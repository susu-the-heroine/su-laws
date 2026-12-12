import Mathlib
import O4Concentration

open Finset
open scoped BigOperators

namespace O9Concentration

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 自造 cosh：纯 exp 定义，值上即 (e^x+e^{−x})/2。 -/
noncomputable def myCosh (x : ℝ) : ℝ := (Real.exp x + Real.exp (-x)) / 2

/-- 自造 sinh：纯 exp 定义，值上即 (e^x−e^{−x})/2。 -/
noncomputable def mySinh (x : ℝ) : ℝ := (Real.exp x - Real.exp (-x)) / 2

/-- mySinh 在 [0,∞) 上非负。 -/
theorem mySinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mySinh x := by
  unfold mySinh
  have hExp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  exact div_nonneg (sub_nonneg.mpr hExp) (by norm_num : 0 ≤ (2 : ℝ))

/-- mySinh 的导数恒等于 myCosh。 -/
theorem hasDerivAt_mySinh (x : ℝ) : HasDerivAt (fun t => mySinh t) (myCosh x) x := by
  unfold mySinh myCosh
  have h1 : HasDerivAt (fun t => Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
  have hneg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x := HasDerivAt.exp hneg
  have hsub : HasDerivAt (fun t => Real.exp t - Real.exp (-t)) (Real.exp x - Real.exp (-x) * (-1)) x :=
    h1.sub h2
  have hdiv : HasDerivAt (fun t => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x := hsub.div_const 2
  convert hdiv using 1
  ring

/-- myCosh 的导数恒等于 mySinh。 -/
theorem hasDerivAt_myCosh (x : ℝ) : HasDerivAt (fun t => myCosh t) (mySinh x) x := by
  unfold myCosh mySinh
  have h1 : HasDerivAt (fun t => Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
  have hneg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x := HasDerivAt.exp hneg
  have hadd : HasDerivAt (fun t => Real.exp t + Real.exp (-t)) (Real.exp x + Real.exp (-x) * (-1)) x :=
    h1.add h2
  have hdiv : HasDerivAt (fun t => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x := hadd.div_const 2
  convert hdiv using 1
  ring

/-- tanh 弦界：x≥0 时 mySinh x ≤ x·myCosh x。 -/
theorem mySinh_le_mul_myCosh {x : ℝ} (hx : 0 ≤ x) : mySinh x ≤ x * myCosh x := by
  have hf : ContinuousOn (fun t => mySinh t) (Set.Icc 0 x) := by
    intro t ht
    unfold mySinh
    have h1 : ContinuousAt (fun u : ℝ => Real.exp u) t := Real.continuous_exp.continuousAt
    have h2 : ContinuousAt (fun u : ℝ => Real.exp (-u)) t := Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt
    exact ((h1.sub h2).div_const 2).continuousWithinAt
  have hf' : ∀ t ∈ Set.Ico 0 x, HasDerivWithinAt (fun u => mySinh u) (myCosh t) (Set.Ici t) t := by
    intro t ht
    exact (hasDerivAt_mySinh t).hasDerivWithinAt (s := Set.Ici t)
  have hB : ContinuousOn (fun t => t * myCosh t) (Set.Icc 0 x) := by
    intro t ht
    have hc : ContinuousAt (fun u : ℝ => myCosh u) t := by
      unfold myCosh
      have h1 : ContinuousAt (fun u : ℝ => Real.exp u) t := Real.continuous_exp.continuousAt
      have h2 : ContinuousAt (fun u : ℝ => Real.exp (-u)) t := Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt
      exact (h1.add h2).div_const 2
    exact (continuousAt_id.mul hc).continuousWithinAt
  have hB' : ∀ t ∈ Set.Ico 0 x, HasDerivWithinAt (fun u => u * myCosh u) (myCosh t + t * mySinh t) (Set.Ici t) t := by
    intro t ht
    have h1 := (hasDerivAt_id t).hasDerivWithinAt (s := Set.Ici t)
    have h2 := (hasDerivAt_myCosh t).hasDerivWithinAt (s := Set.Ici t)
    convert (h1.mul h2) using 1
    · ext u
      simp
    · simp
  have ha : mySinh 0 ≤ 0 * myCosh 0 := by
    unfold mySinh
    simp [Real.exp_zero]
  have hbound : ∀ t ∈ Set.Ico 0 x, myCosh t ≤ myCosh t + t * mySinh t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hsinh : 0 ≤ mySinh t := mySinh_nonneg_of_nonneg ht0
    have hmul : 0 ≤ t * mySinh t := mul_nonneg ht0 hsinh
    linarith
  have hmain := image_le_of_deriv_right_le_deriv_boundary hf hf' (ha := ha) hB hB' hbound
  exact hmain (by exact Set.right_mem_Icc.mpr hx)

/-- Hoeffding 引理核心：x≥0 时 myCosh x ≤ e^{x²/2}。 -/
theorem myCosh_le_exp_sq {x : ℝ} (hx : 0 ≤ x) : myCosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hf : ContinuousOn (fun t => Real.exp (-(t ^ 2 / 2)) * myCosh t) (Set.Icc 0 x) := by
    intro t ht
    have hsq : ContinuousAt (fun u : ℝ => u * u) t := continuousAt_id.mul continuousAt_id
    have hsqd : ContinuousAt (fun u : ℝ => u * u / 2) t := hsq.div_const 2
    have hneg : ContinuousAt (fun u : ℝ => -(u * u / 2)) t := hsqd.neg
    have hexp : ContinuousAt (fun u : ℝ => Real.exp (-(u * u / 2))) t := Real.continuous_exp.continuousAt.comp hneg
    have hc : ContinuousAt (fun u : ℝ => myCosh u) t := by
      unfold myCosh
      have h1 : ContinuousAt (fun u : ℝ => Real.exp u) t := Real.continuous_exp.continuousAt
      have h2 : ContinuousAt (fun u : ℝ => Real.exp (-u)) t := Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt
      exact (h1.add h2).div_const 2
    convert ((hexp.mul hc).continuousWithinAt) using 1
    funext u
    simp [pow_two]
  have hf' : ∀ t ∈ Set.Ico 0 x, HasDerivWithinAt (fun u => Real.exp (-(u ^ 2 / 2)) * myCosh u)
      (Real.exp (-(t ^ 2 / 2)) * (mySinh t - t * myCosh t)) (Set.Ici t) t := by
    intro t ht
    have hsq : HasDerivAt (fun u => u ^ 2 / 2) (t) t := by
      have hmul : HasDerivAt (fun u => u * u) (1 * t + t * 1) t := (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hdiv : HasDerivAt (fun u => (u * u) / 2) ((1 * t + t * 1) / 2) t := hmul.div_const 2
      convert hdiv using 1
      · funext u
        rw [pow_two]
      · norm_num
    have hneg : HasDerivAt (fun u => -(u ^ 2 / 2)) (-t) t := hsq.neg
    have hexp : HasDerivAt (fun u => Real.exp (-(u ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t := HasDerivAt.exp hneg
    have hcosh := hasDerivAt_myCosh t
    have hmul' : HasDerivAt (fun u => Real.exp (-(u ^ 2 / 2)) * myCosh u)
        (Real.exp (-(t ^ 2 / 2)) * (-t) * myCosh t + Real.exp (-(t ^ 2 / 2)) * mySinh t) t :=
      hexp.mul hcosh
    have hconv : Real.exp (-(t ^ 2 / 2)) * (-t) * myCosh t + Real.exp (-(t ^ 2 / 2)) * mySinh t
        = Real.exp (-(t ^ 2 / 2)) * (mySinh t - t * myCosh t) := by ring
    rw [hconv] at hmul'
    exact hmul'.hasDerivWithinAt (s := Set.Ici t)
  have hB : ContinuousOn (fun t => (1 : ℝ)) (Set.Icc 0 x) := by
    intro t ht
    exact continuousAt_const.continuousWithinAt
  have hB' : ∀ t ∈ Set.Ico 0 x, HasDerivWithinAt (fun u => (1 : ℝ)) (0 : ℝ) (Set.Ici t) t := by
    intro t ht
    exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt (s := Set.Ici t)
  have ha : Real.exp (-((0 : ℝ) ^ 2 / 2)) * myCosh 0 ≤ 1 := by
    unfold myCosh
    rw [show (-((0 : ℝ) ^ 2 / 2)) = 0 by norm_num]
    rw [Real.exp_zero]
    norm_num
  have hbound : ∀ t ∈ Set.Ico 0 x, Real.exp (-(t ^ 2 / 2)) * (mySinh t - t * myCosh t) ≤ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hsub : mySinh t - t * myCosh t ≤ 0 := by
      exact sub_nonpos.mpr (mySinh_le_mul_myCosh ht0)
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hsub
  have hmain := image_le_of_deriv_right_le_deriv_boundary hf hf' (ha := ha) hB hB' hbound
  have hle1 := hmain (by exact Set.right_mem_Icc.mpr hx)
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hEq : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]
    rw [show x ^ 2 / 2 + (-(x ^ 2 / 2)) = 0 by ring]
    rw [Real.exp_zero]
  have hfinal : myCosh x ≤ Real.exp (x ^ 2 / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt hpos)
    rw [← mul_assoc] at hmul
    rw [hEq] at hmul
    simpa using hmul
  exact hfinal

end O9Concentration