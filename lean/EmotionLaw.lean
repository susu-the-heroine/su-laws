import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! EmotionLaw · 情绪动力学底座（理论先行版）
  情绪是带惯性的状态量：arousal 按 κ 每步衰减回基线，新刺激注入后几何回落。
  与 MemoryLaw 同构：情绪衰减 = 记忆衰减的"无刷新"特例。
  情绪-记忆耦合（高 arousal 给记忆打钉、调制 λ_mem）留待下一层。 -/

namespace EmotionLaw

/-- 情绪状态一步演化：a' = a - κ·a = (1-κ)·a，κ ∈ [0,1] 是衰减系数。 -/
def emoStep (κ a : ℝ) : ℝ := a - κ * a

/-- 多步演化：闭式 a(t) = (1-κ)^t · a₀。 -/
def emoAt (κ a₀ : ℝ) (t : ℕ) : ℝ := a₀ * (1 - κ) ^ t

/-- 一步与闭式一致。 -/
theorem emoAt_succ (κ a₀ : ℝ) (t : ℕ) :
    emoAt κ a₀ (t + 1) = emoStep κ (emoAt κ a₀ t) := by
  unfold emoAt emoStep
  rw [pow_succ]
  ring

/-- 衰减系数在 [0,1] 时，情绪绝对值不膨胀：|a(t)| ≤ |a₀|。 -/
theorem emoAbs_le_init {κ a₀ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) (t : ℕ) :
    |emoAt κ a₀ t| ≤ |a₀| := by
  unfold emoAt
  have hbase : 0 ≤ 1 - κ := sub_nonneg.mpr hk1
  have hle : 1 - κ ≤ 1 := by linarith
  have hp : (1 - κ) ^ t ≤ 1 := pow_le_one₀ hbase hle
  have hp0 : 0 ≤ (1 - κ) ^ t := pow_nonneg hbase t
  rw [abs_mul]
  have h1 : |a₀| * |(1 - κ) ^ t| = |a₀| * (1 - κ) ^ t := by
    rw [abs_of_nonneg hp0]
  rw [h1]
  have hnonneg : 0 ≤ |a₀| := abs_nonneg a₀
  calc |a₀| * (1 - κ) ^ t ≤ |a₀| * 1 := mul_le_mul_of_nonneg_left hp hnonneg
    _ = |a₀| := by ring

/-- 衰减非负且 ≤1 时情绪保号：正情绪恒正、负情绪恒负。 -/
theorem emoSign_preserved {κ a₀ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) (ha : 0 ≤ a₀) (t : ℕ) :
    0 ≤ emoAt κ a₀ t := by
  unfold emoAt
  exact mul_nonneg ha (pow_nonneg (sub_nonneg.mpr hk1) t)

/-- 情绪回落到阈值内的步数下界（认证同构的充分条件）：
    若 (1-κ)^H·a₀ ≤ τ 且 a₀、τ 非负，则第 H 步起情绪 ≤ τ。 -/
theorem emoCalm_sufficient {κ a₀ τ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) (ha0 : 0 ≤ a₀) (H : ℕ)
    (h : a₀ * (1 - κ) ^ H ≤ τ) : emoAt κ a₀ H ≤ τ := by
  unfold emoAt
  exact h

/-- 更强：一旦某步 ≤ τ，后续全部 ≤ τ（单调回落，τ ≥ 0 时）。 -/
theorem emoCalm_mono {κ a₀ τ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) (ha0 : 0 ≤ a₀) (ht : 0 ≤ τ)
    (H : ℕ) (h : emoAt κ a₀ H ≤ τ) (t : ℕ) :
    emoAt κ a₀ (H + t) ≤ τ := by
  unfold emoAt
  have hbase : 0 ≤ 1 - κ := sub_nonneg.mpr hk1
  have hp : (1 - κ) ^ t ≤ 1 := pow_le_one₀ hbase (by linarith)
  have hm : a₀ * (1 - κ) ^ (H + t) ≤ a₀ * (1 - κ) ^ H := by
    rw [pow_add]
    have hnonneg : 0 ≤ a₀ * (1 - κ) ^ H := mul_nonneg ha0 (pow_nonneg hbase H)
    calc a₀ * ((1 - κ) ^ H * (1 - κ) ^ t)
        = a₀ * (1 - κ) ^ H * (1 - κ) ^ t := by ring
      _ ≤ a₀ * (1 - κ) ^ H * 1 := mul_le_mul_of_nonneg_left hp hnonneg
      _ = a₀ * (1 - κ) ^ H := by ring
  exact le_trans hm h

/- 深凿点六 · 情绪秩的拓扑不变性（TDA 特例）
   可观测秩 obsRank = 情绪序列的互异取值个数，是离散拓扑不变量：
   时间轴重参数化（覆盖同一段时间的任一满射重排/变速采样），秩不变。
   拉伸、变速、倒放、重复采样，都改不了秩——它只随"出现了哪些情绪值"而变。 -/

/-- 可观测秩：有限序列的互异取值个数。 -/
def obsRank {K : Type} [DecidableEq K] (xs : List K) : ℕ :=
  (List.toFinset xs).card

/-- 重参数化不变性：r 满射（时间轴覆盖不变）⇒ 秩不变。 -/
theorem obsRank_reparam_inv {K : Type} [DecidableEq K] {n m : ℕ}
    (f : Fin n → K) (r : Fin m → Fin n) (hr : Function.Surjective r) :
    obsRank (List.ofFn (fun j => f (r j))) = obsRank (List.ofFn f) := by
  classical
  simp [obsRank]
  congr 1
  ext k
  constructor
  · intro hk
    rcases List.mem_ofFn.mp (List.mem_toFinset.mp hk) with ⟨j, hj⟩
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨r j, hj⟩)
  · intro hk
    rcases List.mem_ofFn.mp (List.mem_toFinset.mp hk) with ⟨i, hi⟩
    rcases hr i with ⟨j, hj⟩
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j, by simpa [hj] using hi⟩)

end EmotionLaw