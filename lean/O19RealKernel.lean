import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace O19RealKernel

variable {M : Type} [Fintype M] [DecidableEq M]

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- ℝ 观测核：状态 x 在 ℝ 上按密度发射观测，逐点 ≤1、总质量 1。 -/
structure RealKernel (M : Type) where
  κ : M → ℝ → ℝ≥0∞
  le_one : ∀ x t, κ x t ≤ 1
  norm : ∀ x, ∫⁻ t : ℝ, κ x t ∂volume = 1

variable (K : RealKernel M)

/-- 连续碰撞熵：∫ κ²。 -/
noncomputable def realCollision (x : M) : ℝ≥0∞ := ∫⁻ t : ℝ, K.κ x t ^ 2 ∂volume

/-- 连续碰撞熵 ≤ 1（密度逐点 ≤1 时 κ² ≤ κ 逐点）。 -/
theorem realCollision_le_one (x : M) : realCollision K x ≤ 1 := by
  unfold realCollision
  have hpt : (fun t : ℝ => K.κ x t ^ 2) ≤ (fun t : ℝ => K.κ x t) := by
    intro t
    calc
      K.κ x t ^ 2 = K.κ x t * K.κ x t := by rw [pow_two]
      _ ≤ K.κ x t * 1 := by simpa [one_mul, mul_one] using mul_le_mul_left (K.le_one x t) (K.κ x t)
      _ = K.κ x t := mul_one _
  calc
    ∫⁻ t : ℝ, K.κ x t ^ 2 ∂volume ≤ ∫⁻ t : ℝ, K.κ x t ∂volume := lintegral_mono hpt
    _ = 1 := K.norm x

/-- 截断差：κ 比 κ' 多出的部分。 -/
noncomputable def truncDiff (κ κ' : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := κ t - κ' t

/-- 连续总变差：双侧截断差积分和（ENNReal 无 ½，故不含 ½ 因子）。 -/
noncomputable def realTV (κ κ' : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, (truncDiff κ κ' t + truncDiff κ' κ t) ∂volume

/-- 点式平方差控制：κ,κ' ≤ 1 时 κ² ≤ κ'² + 3(κ ⊖ κ')。 -/
theorem sq_le_sq_add_three_trunc {κ κ' : ℝ → ℝ≥0∞} (hκ : ∀ t, κ t ≤ 1) (hκ' : ∀ t, κ' t ≤ 1) (t : ℝ) :
    κ t ^ 2 ≤ κ' t ^ 2 + 3 * truncDiff κ κ' t := by
  unfold truncDiff
  by_cases h : κ' t ≤ κ t
  · have hd : κ t = κ' t + (κ t - κ' t) := by
      rw [add_comm]
      exact (tsub_add_cancel_of_le h).symm
    have hd1 : κ t - κ' t ≤ 1 := by
      exact le_trans (tsub_le_self) (hκ t)
    have hk1 : κ' t ≤ 1 := hκ' t
    have hsq : κ t ^ 2 = κ' t ^ 2 + 2 * κ' t * (κ t - κ' t) + (κ t - κ' t) ^ 2 := by
      conv_lhs => rw [hd]
      rw [add_sq]
    rw [hsq]
    have hm1 : 2 * κ' t * (κ t - κ' t) ≤ 2 * (κ t - κ' t) := by
      have h2 : 2 * κ' t * (κ t - κ' t) = 2 * (κ' t * (κ t - κ' t)) := by
        rw [mul_assoc]
      rw [h2]
      simpa [one_mul] using mul_le_mul_right (mul_le_mul hk1 le_rfl zero_le zero_le) 2
    have hm2 : (κ t - κ' t) ^ 2 ≤ κ t - κ' t := by
      rw [pow_two]
      simpa [one_mul] using mul_le_mul_left hd1 (κ t - κ' t)
    have hsum : 2 * κ' t * (κ t - κ' t) + (κ t - κ' t) ^ 2 ≤ 3 * (κ t - κ' t) := by
      calc
        2 * κ' t * (κ t - κ' t) + (κ t - κ' t) ^ 2 ≤ 2 * (κ t - κ' t) + (κ t - κ' t) :=
            add_le_add hm1 hm2
        _ = 3 * (κ t - κ' t) := by
            rw [show (3 : ℝ≥0∞) = (2 : ℝ≥0∞) + 1 by norm_num]
            rw [add_mul, one_mul]
    simpa [add_assoc] using add_le_add_right hsum (κ' t ^ 2)
  · have hle : κ t ≤ κ' t := le_of_not_ge h
    have hsub : κ t - κ' t = 0 := tsub_eq_zero_of_le hle
    rw [hsub]
    have hsq : κ t ^ 2 ≤ κ' t ^ 2 := by
      simpa [pow_two] using mul_le_mul' hle hle
    simpa using hsq

/-- 连续 ε-松弛桥：TV ≤ ε ⇒ ∫κ² ≤ ∫κ'² + 3·TV。 -/
theorem realRelaxedBridge {κ κ' : ℝ → ℝ≥0∞}
    (hκ : ∀ t, κ t ≤ 1) (hκ' : ∀ t, κ' t ≤ 1)
    (hκm : Measurable κ) (hκ'm : Measurable κ') :
    ∫⁻ t : ℝ, κ t ^ 2 ∂volume ≤ ∫⁻ t : ℝ, κ' t ^ 2 ∂volume + 3 * realTV κ κ' := by
  have hpt : (fun t : ℝ => κ t ^ 2) ≤ (fun t : ℝ => κ' t ^ 2 + 3 * truncDiff κ κ' t) := by
    intro t
    exact sq_le_sq_add_three_trunc hκ hκ' t
  have hmono := lintegral_mono (μ := volume) hpt
  have hlin : ∫⁻ t : ℝ, (κ' t ^ 2 + 3 * truncDiff κ κ' t) ∂volume
      ≤ ∫⁻ t : ℝ, κ' t ^ 2 ∂volume + 3 * (∫⁻ t : ℝ, truncDiff κ κ' t ∂volume) := by
    have hsqm : Measurable (fun t : ℝ => κ' t ^ 2) := Measurable.pow hκ'm (measurable_const : Measurable (fun _ : ℝ => (2 : ℕ)))
    have hd : Measurable (fun t : ℝ => truncDiff κ κ' t) :=
      Measurable.sub hκm hκ'm
    have htwod : Measurable (fun t : ℝ => 3 * truncDiff κ κ' t) :=
      Measurable.const_mul hd 3
    have hadd := lintegral_add_left (μ := volume) hsqm (fun t : ℝ => 3 * truncDiff κ κ' t)
    rw [hadd]
    have hthree : (∫⁻ t : ℝ, 3 * truncDiff κ κ' t ∂volume) = 3 * (∫⁻ t : ℝ, truncDiff κ κ' t ∂volume) :=
      lintegral_const_mul (μ := volume) (3 : ℝ≥0∞) hd
    rw [hthree]
  have htv' : 3 * (∫⁻ t : ℝ, truncDiff κ κ' t ∂volume) ≤ 3 * realTV κ κ' := by
    have hsum : (fun t : ℝ => truncDiff κ κ' t) ≤ (fun t : ℝ => truncDiff κ κ' t + truncDiff κ' κ t) := by
      intro t
      exact le_add_right (le_rfl)
    have hm := lintegral_mono (μ := volume) hsum
    have hlin2 : (∫⁻ t : ℝ, (truncDiff κ κ' t + truncDiff κ' κ t) ∂volume)
        = realTV κ κ' := by
      rfl
    rw [hlin2] at hm
    exact mul_le_mul_right hm (3 : ℝ≥0∞)
  exact le_trans (le_trans hmono hlin) (add_le_add_right htv' (∫⁻ t : ℝ, κ' t ^ 2 ∂volume))

end O19RealKernel