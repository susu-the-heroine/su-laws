/- 苏氏三守恒 · 尖形式六：球入盒碰撞期望（概率库版本，2026-12-12，苏苏侠）

   与 SharpFive 的区别。SharpFive 把「期望」直接定义成归一化计数
     E[g] = (Σ_f g f) / L^C，
   本质上是有限均匀分布的手工账本，没有走概率库。本文件换成概率库口径：
   先造一个真正的概率测度 P，再把期望取成 MeasureTheory 的积分 ∫ · ∂P。

   模型（多项分布 / 多项式放置）。C 个位置，每个位置独立均匀地从 L 个键（Fin L）
   里选一个。概率空间 Ω = Fin C → Fin L；单键分布 U 用 PMF 承载（L 个键等概率 1/L），
   联合分布取乘积测度 P = Measure.pi (fun _ : Fin C => U.toMeasure)。

   「各位置独立」这句话只在一个地方用到：乘积测度对矩形可乘，
     P (∀ p, f p ≠ k) = ∏ p, P (f p ≠ k)        （Measure.pi_pi）
   这就是独立性，不是再数一遍排列。剩下的全是积分线性性 + 一元代数。

   结论：
     1. 避开概率：P(键 k 一个位置都没选中) = ((L-1)/L)^C
     2. 指示期望：E[1_{键 k 被选中}] = 1 - (1 - 1/L)^C
     3. 互异键数：E[互异键数] = Σ_k E[1_k] = L·(1 - (1 - 1/L)^C)   （指示可加 + 线性性）
     4. 碰撞数：  E[碰撞数] = C - L + L·(1 - 1/L)^C
   0 sorry。-/

import Mathlib

open MeasureTheory Finset
open scoped ENNReal

namespace SuLaws.SharpSix

set_option maxHeartbeats 1000000

/-! ## 一、概率空间 -/

/-- 一次放置：C 个位置各自选一个键。 -/
abbrev Placement (L C : ℕ) := Fin C → Fin L

/-- 单键均匀分布：L 个键等概率 1/L。用 PMF 承载（总和为 1 要证一下）。 -/
noncomputable def keyPMF (L : ℕ) (hL : 0 < L) : PMF (Fin L) :=
  PMF.ofFintype (fun _ => (L : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hL.ne') (by simp))

/-- 联合分布：C 个位置**独立**地各自按 keyPMF 抽样，取乘积测度。
    这是「独立」二字唯一落地的地方。 -/
noncomputable abbrev jointMeasure (L C : ℕ) (hL : 0 < L) : Measure (Placement L C) :=
  Measure.pi (fun _ : Fin C => (keyPMF L hL).toMeasure)

/-- 联合分布是概率测度（乘积测度对概率测度封闭）。 -/
instance jointMeasure.instIsProbabilityMeasure (L C : ℕ) (hL : 0 < L) :
    IsProbabilityMeasure (jointMeasure L C hL) :=
  Measure.pi.instIsProbabilityMeasure _

/-! ## 二、两个事件：避开 / 命中 -/

/-- 键 k 一个位置都没选中（避开集）。写成矩形，好让乘积测度直接乘开。 -/
def avoidSet (L C : ℕ) (k : Fin L) : Set (Placement L C) :=
  Set.pi Set.univ (fun _ : Fin C => (↑(Finset.univ.erase k) : Set (Fin L)))

/-- 键 k 至少被一个位置选中（命中集）。 -/
def hitSet (L C : ℕ) (k : Fin L) : Set (Placement L C) :=
  {f | ∃ p : Fin C, f p = k}

/-- 避开集的成员刻画：每个位置都躲开了 k。 -/
theorem mem_avoidSet (L C : ℕ) (k : Fin L) (f : Placement L C) :
    f ∈ avoidSet L C k ↔ ∀ p : Fin C, f p ≠ k := by
  simp [avoidSet, Set.mem_pi]

/-- 命中集正好是避开集的补集（「不是全都躲开」=「有人选中」）。 -/
theorem hitSet_eq_compl_avoid (L C : ℕ) (k : Fin L) :
    hitSet L C k = (avoidSet L C k)ᶜ := by
  ext f
  rw [Set.mem_compl_iff, mem_avoidSet, hitSet]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp⟩ h
    exact h p hp
  · intro h
    by_contra hc
    push Not at hc
    exact h hc

/-- 避开集可测（矩形，每个侧面是有限集）。 -/
theorem measurableSet_avoidSet (L C : ℕ) (k : Fin L) : MeasurableSet (avoidSet L C k) := by
  unfold avoidSet
  exact MeasurableSet.univ_pi fun _ => (Finset.finite_toSet _).measurableSet

/-- 命中集可测（补集）。 -/
theorem measurableSet_hitSet (L C : ℕ) (k : Fin L) : MeasurableSet (hitSet L C k) := by
  rw [hitSet_eq_compl_avoid]
  exact (measurableSet_avoidSet L C k).compl

/-! ## 三、单个键的边际分布与避开概率 -/

/-- 单键分布下「不等于 k」的质量 = (L-1)/L。 -/
theorem keyPMF_mass_ne (L : ℕ) (hL : 0 < L) (k : Fin L) :
    (keyPMF L hL).toMeasure ((↑(Finset.univ.erase k) : Finset (Fin L)) : Set (Fin L)) =
      (((L - 1 : ℕ)) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_finset]
  simp only [keyPMF, PMF.ofFintype_apply]
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

/-- **独立性**：乘积测度把矩形的概率乘开 —— 避开概率 = ((L-1)/L)^C。 -/
theorem prob_avoid (L C : ℕ) (hL : 0 < L) (k : Fin L) :
    jointMeasure L C hL (avoidSet L C k) =
      ((((L - 1 : ℕ)) : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹) ^ C := by
  rw [avoidSet, Measure.pi_pi]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply congrArg (fun x : ℝ≥0∞ => x ^ C)
  exact keyPMF_mass_ne L hL k

/-- 避开概率的实数形式：((L-1)/L)^C = (1 - 1/L)^C。 -/
theorem prob_avoid_real (L C : ℕ) (hL : 0 < L) (k : Fin L) :
    (jointMeasure L C hL).real (avoidSet L C k) = ((1 : ℝ) - 1 / (L : ℝ)) ^ C := by
  rw [measureReal_def, prob_avoid L C hL k, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hcast : (((L - 1 : ℕ)) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L)]
    norm_num
  rw [hcast]
  field_simp

/-! ## 四、指示变量的期望 -/

/-- 命中指示（实值）：键 k 被至少一个位置选中记 1，否则 0。 -/
noncomputable def hitInd (L C : ℕ) (k : Fin L) (f : Placement L C) : ℝ :=
  (hitSet L C k).indicator (fun _ => (1 : ℝ)) f

/-- 指示可测。 -/
theorem measurable_hitInd (L C : ℕ) (k : Fin L) : Measurable (hitInd L C k) :=
  measurable_const.indicator (measurableSet_hitSet L C k)

/-- 指示可积（概率空间上界为 1 的有界函数）。 -/
theorem integrable_hitInd (L C : ℕ) (hL : 0 < L) (k : Fin L) :
    Integrable (hitInd L C k) (jointMeasure L C hL) := by
  classical
  refine Integrable.of_bound (measurable_hitInd L C k).aestronglyMeasurable 1 ?_
  filter_upwards with f
  rw [hitInd, Real.norm_eq_abs, Set.indicator_apply]
  split_ifs <;> simp

/-- **指示期望**：E[1_{k 被选中}] = 1 - (1 - 1/L)^C。
    积分把指示变成测度：∫ 1_A = P(A)，再取补集。 -/
theorem hitInd_expectation (L C : ℕ) (hL : 0 < L) (k : Fin L) :
    ∫ f, hitInd L C k f ∂(jointMeasure L C hL) = 1 - (1 - 1 / (L : ℝ)) ^ C := by
  classical
  dsimp [hitInd]
  rw [integral_indicator (measurableSet_hitSet L C k)]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  have hcompl : (jointMeasure L C hL).real (hitSet L C k) =
      (jointMeasure L C hL).real Set.univ - (jointMeasure L C hL).real (avoidSet L C k) := by
    have h := measureReal_compl (μ := jointMeasure L C hL) (s := avoidSet L C k)
      (measurableSet_avoidSet L C k)
    rwa [← hitSet_eq_compl_avoid] at h
  rw [hcompl, prob_avoid_real, measureReal_def]
  simp

/-! ## 五、互异键数与碰撞数 -/

/-- 互异键数：被选中的键的个数。 -/
def distinctCount (L C : ℕ) (f : Placement L C) : ℕ :=
  (Finset.univ.image f).card

/-- 碰撞数 = 位置数 - 互异键数。 -/
def collisions (L C : ℕ) (f : Placement L C) : ℕ :=
  C - distinctCount L C f

/-- 指示可加性（ℕ 版）：互异键数 = Σ_k [键 k 被选中]。 -/
theorem distinct_eq_sum_indicator (L C : ℕ) (f : Placement L C) :
    distinctCount L C f = ∑ k : Fin L, (if ∃ p : Fin C, f p = k then 1 else 0 : ℕ) := by
  classical
  dsimp [distinctCount]
  rw [show (∑ k : Fin L, (if ∃ p : Fin C, f p = k then 1 else 0 : ℕ)) =
      (Finset.univ.filter (fun k : Fin L => ∃ p : Fin C, f p = k)).card by
    exact Finset.sum_boole (fun k : Fin L => ∃ p : Fin C, f p = k) (Finset.univ : Finset (Fin L))]
  congr 1
  ext k
  simp

/-- 指示可加性（实数版）：互异键数 = Σ_k hitInd。 -/
theorem distinct_eq_sum_hit (L C : ℕ) (f : Placement L C) :
    (distinctCount L C f : ℝ) = ∑ k : Fin L, hitInd L C k f := by
  classical
  rw [distinct_eq_sum_indicator]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [hitInd, hitSet, Set.indicator_apply]
  by_cases h : ∃ p : Fin C, f p = k
  · simp [h]
  · simp [h]

/-- 互异键数可积。 -/
theorem integrable_distinctCount (L C : ℕ) (hL : 0 < L) :
    Integrable (fun f : Placement L C => (distinctCount L C f : ℝ)) (jointMeasure L C hL) := by
  have hfun : (fun f : Placement L C => (distinctCount L C f : ℝ)) =
      fun f => ∑ k : Fin L, hitInd L C k f := by
    funext f
    exact distinct_eq_sum_hit L C f
  rw [hfun]
  exact integrable_finsetSum _ (fun k _ => integrable_hitInd L C hL k)

/-- 互异键数不超过位置数。 -/
theorem distinctCount_le (L C : ℕ) (f : Placement L C) : distinctCount L C f ≤ C := by
  dsimp [distinctCount]
  simpa [Finset.card_univ] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C))) (f := f))

/-- **互异键数期望**：E[互异键数] = L·(1 - (1 - 1/L)^C)。
    走的是期望线性性（积分的有限和），不是重新数排列。 -/
theorem distinct_expectation (L C : ℕ) (hL : 0 < L) :
    ∫ f, (distinctCount L C f : ℝ) ∂(jointMeasure L C hL) =
      (L : ℝ) * (1 - (1 - 1 / (L : ℝ)) ^ C) := by
  have hfun : (fun f : Placement L C => (distinctCount L C f : ℝ)) =
      fun f => ∑ k : Fin L, hitInd L C k f := by
    funext f
    exact distinct_eq_sum_hit L C f
  rw [hfun]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin L)),
      Integrable (hitInd L C k) (jointMeasure L C hL) :=
    fun k _ => integrable_hitInd L C hL k
  rw [integral_finsetSum (s := (Finset.univ : Finset (Fin L)))
    (f := fun k => hitInd L C k) hint]
  have hsum : (∑ k : Fin L, ∫ f, hitInd L C k f ∂(jointMeasure L C hL)) =
      ∑ _k : Fin L, (1 - (1 - 1 / (L : ℝ)) ^ C) := by
    apply Finset.sum_congr rfl
    intro k _
    exact hitInd_expectation L C hL k
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **碰撞数期望**：E[碰撞数] = C - L + L·(1 - 1/L)^C。
    碰撞数 = C - 互异键数，两边取期望再代上式。 -/
theorem collisions_expectation (L C : ℕ) (hL : 0 < L) :
    ∫ f, (collisions L C f : ℝ) ∂(jointMeasure L C hL) =
      (C : ℝ) - (L : ℝ) + (L : ℝ) * (1 - 1 / (L : ℝ)) ^ C := by
  have hfun : (fun f : Placement L C => (collisions L C f : ℝ)) =
      fun f => (C : ℝ) - (distinctCount L C f : ℝ) := by
    funext f
    exact Nat.cast_sub (distinctCount_le L C f)
  rw [hfun]
  rw [integral_sub (integrable_const (C : ℝ)) (integrable_distinctCount L C hL)]
  have hC : ∫ _f : Placement L C, (C : ℝ) ∂(jointMeasure L C hL) = (C : ℝ) := by
    rw [integral_const, measureReal_def]
    simp [smul_eq_mul]
  rw [hC, distinct_expectation L C hL]
  ring

end SuLaws.SharpSix
