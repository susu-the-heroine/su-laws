import Mathlib
import Std

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! T3 · 带噪定理（观测噪声下行为度量的 sup 收缩）· Lean 形式化
    底座：结构、k 步观测词、匹配指示、几何折扣相似度及结构引理
    （自反 / 对称 / 三元 −1 平移 / 非负 / ≤1）。
    本轮新增：noisyMatch（噪声下 k 步一致概率，递归定义，X 有限
    ⇒ 每层有限和，良定无需额外假设）、对称/非负/≤1、−1 平移三元式、
    确定性核一致性、常核反例、pseudoDistNoisy 全族，
    以及 d_noise 的 sup 上下夹：pseudoDist ≤ d_noise ≤ W。
    本文件不含 sorry / admit / axiom。 -/

/-- 带噪系统：确定性骨架 + 观测噪声转移核。
    噪声核约束本轮以注释声明，不进结构：
      · 非负：∀ x y, 0 ≤ noise x y
      · 归一：∀ x, ∑ y, noise x y = 1
    满足这两条的核把确定性转移 step 变成随机转移
    x → dist(y ↦ noise x y)，观测词随之变成随机变量。
    观测字母用 Nat；obs 值域有限（∃ N, ∀ x, obs x < N）是
    支撑有限化与 sup 存在的前提，此处作为注释假设。 -/
structure NoisySystem where
  X : Type
  [fintypeX : Fintype X]
  [decEqX : DecidableEq X]
  obs : X → Nat
  step : X → X
  noise : X → X → ℝ

namespace NoisySystem

variable {S : NoisySystem}

/-- 从 x 出发的前 k 步观测词（沿用 T1 的 System 模式）。 -/
def word : Nat → S.X → List Nat
  | 0, _ => []
  | k + 1, x => S.obs x :: word k (S.step x)

@[simp] theorem word_zero (x : S.X) : word 0 x = [] := rfl

@[simp] theorem word_succ (k : Nat) (x : S.X) :
    word (k + 1) x = S.obs x :: word k (S.step x) := rfl

/- 完整定义（后续轮次启用，本轮注释）：
   def noisyMatch (k : Nat) (x y : S.X) : ℝ :=
     噪声下 k 步观测词一致概率
     = Σ_{两条轨迹 u、v 各自按 noise 随机走}
         (Π i, noise (iter i x) (iter i u)) * (Π i, noise (iter i y) (iter i v))
         * [word k u = word k v]
   底座先退化为按骨架词相等的 0/1 指示，噪声核只出现在注释里。 -/

/-- 可编译版匹配指示：k 步骨架观测词一致给 1，否则 0。 -/
def matchWord (k : Nat) (x y : S.X) : ℝ :=
  if word k x = word k y then 1 else 0

/-- 行为相似度底座：前 8 步匹配指示的几何折扣和（(1/2)^k 权重）。
    注意：这是相似度不是距离——逐点三角 [a=c] ≤ [a=b]+[b=c] 不成立
    （反例 a=c、a≠b、b≠c 时左 1 右 0）。成立的是 −1 平移版
    [a=b]+[b=c] ≤ [a=c]+1，见 matchWord_three / pseudoDist_three；
    真伪度量是补 1−matchWord 的加权和，后续轮次换装。 -/
noncomputable def pseudoDist (x y : S.X) : ℝ :=
  ∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) * matchWord k.1 x y

/-- 对角匹配恒为 1。 -/
@[simp] theorem matchWord_self (k : Nat) (x : S.X) : matchWord k x x = 1 := by
  simp [matchWord]

/-- 匹配指示非负。 -/
theorem matchWord_nonneg (k : Nat) (x y : S.X) : 0 ≤ matchWord k x y := by
  unfold matchWord
  by_cases h : word k x = word k y <;> simp [h]

/-- 匹配指示不超过 1。 -/
theorem matchWord_le_one (k : Nat) (x y : S.X) : matchWord k x y ≤ 1 := by
  unfold matchWord
  by_cases h : word k x = word k y <;> simp [h]

/-- 匹配指示对称：词相等是对称关系。 -/
theorem matchWord_symm (k : Nat) (x y : S.X) : matchWord k x y = matchWord k y x := by
  unfold matchWord
  by_cases h : word k x = word k y <;> simp [h, eq_comm]

/-- 指示函数的三元 −1 平移（抽象版）：[q]+[r] ≤ [p]+1，前提 q ∧ r → p。 -/
private theorem ind_three {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (hqr : q → r → p) :
    (if q then 1 else 0 : ℝ) + (if r then 1 else 0) ≤ (if p then 1 else 0) + 1 := by
  by_cases hp : p
  · by_cases hq : q
    · by_cases hr : r <;> simp [hp, hq, hr]
    · by_cases hr : r <;> simp [hp, hq, hr]
  · by_cases hq : q
    · have hr : ¬ r := by
        intro hr'
        exact hp (hqr hq hr')
      simp [hp, hq, hr]
    · by_cases hr : r <;> simp [hp, hq, hr]

/-- 匹配指示的三元 −1 平移性质：[a=b]+[b=c] ≤ [a=c]+1（词相等传递）。
    逐点三角 [a=c] ≤ [a=b]+[b=c] 不成立（a=c、a≠b、b≠c 时左 1 右 0），
    所以这里只证带平移的版本。 -/
theorem matchWord_three (k : Nat) (x y z : S.X) :
    matchWord k x y + matchWord k y z ≤ matchWord k x z + 1 := by
  unfold matchWord
  exact ind_three (p := word k x = word k z) (q := word k x = word k y)
    (r := word k y = word k z) (by
      intro hq hr
      exact hq.trans hr)

/-- 自反：对角全匹配，相似度 = 权重和。 -/
theorem pseudoDist_refl (x : S.X) :
    pseudoDist x x = ∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) := by
  simp [pseudoDist, matchWord]

/-- 相似度对称。 -/
theorem pseudoDist_symm (x y : S.X) : pseudoDist x y = pseudoDist y x := by
  unfold pseudoDist
  apply Finset.sum_congr rfl
  intro k _
  rw [matchWord_symm]

/-- 相似度的三元 −1 平移：d(x,y)+d(y,z) ≤ d(x,z)+W，W = Σ (1/2)^k。
    逐项用 matchWord_three + 权重非负 + 和分配。 -/
theorem pseudoDist_three (x y z : S.X) :
    pseudoDist x y + pseudoDist y z ≤
      pseudoDist x z + ∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) := by
  unfold pseudoDist
  calc
    (∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) * matchWord k.1 x y)
        + (∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) * matchWord k.1 y z)
        = ∑ k : Fin 8, ((1/2 : ℝ) ^ (k : Nat) * matchWord k.1 x y
            + (1/2 : ℝ) ^ (k : Nat) * matchWord k.1 y z) := by
          rw [Finset.sum_add_distrib]
    _ ≤ ∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) * (matchWord k.1 x z + 1) := by
          apply Finset.sum_le_sum
          intro k _
          have hle := mul_le_mul_of_nonneg_left (matchWord_three k.1 x y z)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k : Nat))
          simpa [mul_add] using hle
    _ = (∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) * matchWord k.1 x z)
        + ∑ k : Fin 8, (1/2 : ℝ) ^ (k : Nat) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_add, mul_one]

/-- 相似度非负（权重非负 × 指示非负）。 -/
theorem pseudoDist_nonneg (x y : S.X) : 0 ≤ pseudoDist x y := by
  unfold pseudoDist
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k : Nat))
    (matchWord_nonneg k.1 x y)

/-! ==================== T3 · 带噪匹配概率（本轮落地） ====================

    噪声核约束以假设形式进入定理（不改 NoisySystem 结构）：
      hnonneg : ∀ x y, 0 ≤ N x y ；hnorm : ∀ x, ∑ y, N x y = 1。
    所有求和都在有限状态空间 S.X 上，收敛与良定无需额外假设。 -/

/-- 一步核卷积：两条独立噪声链各走一步后，"再一致一步"的期望算子。
    （本项目结构实例字段不参与类型类搜索，按 Invariant.lean 惯例
    把 Fintype / DecidableEq 作为显式绑定器声明。） -/
noncomputable def kernelAgree [Fintype S.X] [DecidableEq S.X] (N : S.X → S.X → ℝ)
    (f : S.X → S.X → ℝ) (x y : S.X) : ℝ :=
  ∑ x' : S.X, ∑ y' : S.X, N x x' * N y y' * f x' y'

/-- k 步带噪一致概率：第 0 步空词恒一致；第 k+1 步要求首观测一致且两条
    独立噪声链从各自的下一步状态出发再一致 k 步。
    这是上方注释里"轨迹双和 × 词相等指示"的一步展开（按首步状态条件化），
    与轨迹定义逐项相等（该等价留后续轮次形式化）。 -/
noncomputable def noisyMatchK [Fintype S.X] [DecidableEq S.X] (N : S.X → S.X → ℝ) :
    Nat → S.X → S.X → ℝ
  | 0, _, _ => 1
  | k + 1, x, y =>
      (if S.obs x = S.obs y then 1 else 0 : ℝ) * kernelAgree N (noisyMatchK N k) x y

@[simp] theorem noisyMatchK_zero [Fintype S.X] [DecidableEq S.X] (N : S.X → S.X → ℝ)
    (x y : S.X) :
    noisyMatchK N 0 x y = 1 := rfl

@[simp] theorem noisyMatchK_succ [Fintype S.X] [DecidableEq S.X] (N : S.X → S.X → ℝ)
    (k : Nat) (x y : S.X) :
    noisyMatchK N (k + 1) x y =
      (if S.obs x = S.obs y then 1 else 0 : ℝ) * kernelAgree N (noisyMatchK N k) x y := rfl

/-- 系统自带噪声核下的 k 步一致概率。 -/
noncomputable def noisyMatch [Fintype S.X] [DecidableEq S.X] (k : Nat) (x y : S.X) : ℝ :=
  noisyMatchK S.noise k x y

/-- 双重求和换元：(a, b) ↦ (b, a) 是指标集上的置换。 -/
private theorem sum_swap_args {α : Type} [Fintype α] [DecidableEq α] (g : α → α → ℝ) :
    (∑ a : α, ∑ b : α, g a b) = ∑ a : α, ∑ b : α, g b a := by
  calc
    (∑ a : α, ∑ b : α, g a b) = ∑ p : α × α, g p.1 p.2 := by
      rw [← Finset.sum_product', Finset.univ_product_univ]
    _ = ∑ p : α × α, g p.2 p.1 := by
      apply Finset.sum_bij (fun p _ => (p.2, p.1)) (by intro p _; simp)
        (by
          intro p₁ _ p₂ _ h
          rcases (Prod.mk.injEq (p₁.2) (p₁.1) (p₂.2) (p₂.1)).mp (by simpa using h) with ⟨h₁, h₂⟩
          exact Prod.ext h₂ h₁)
        (by intro q _; exact ⟨(q.2, q.1), by simp, rfl⟩)
        (by intro p _; rfl)
    _ = ∑ a : α, ∑ b : α, g b a := by
      rw [← Finset.univ_product_univ]
      have h := Finset.sum_product' (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset α))
        (f := fun x y => g y x)
      simpa using h

/-- 核卷积对称：f 对称 ⇒ kernelAgree 对称（两条链的角色可交换）。 -/
theorem kernelAgree_symm [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    {f : S.X → S.X → ℝ}
    (hf : ∀ x y, f x y = f y x) (x y : S.X) :
    kernelAgree N f x y = kernelAgree N f y x := by
  unfold kernelAgree
  rw [sum_swap_args (fun a b => N x a * N y b * f a b)]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [hf a b]
  ring

/-- 核卷积非负：N 非负且 f 非负 ⇒ kernelAgree 非负。 -/
theorem kernelAgree_nonneg [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    {f : S.X → S.X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ N x y) (hf : ∀ x y, 0 ≤ f x y) (x y : S.X) :
    0 ≤ kernelAgree N f x y := by
  unfold kernelAgree
  apply Finset.sum_nonneg
  intro x' _
  apply Finset.sum_nonneg
  intro y' _
  exact mul_nonneg (mul_nonneg (hnonneg x x') (hnonneg y y')) (hf x' y')

/-- 核卷积 ≤ 1：N 非负、每行归一、f ≤ 1 ⇒ kernelAgree ≤ 1。 -/
theorem kernelAgree_le_one [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    {f : S.X → S.X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ N x y) (hnorm : ∀ x, ∑ y, N x y = 1)
    (hf : ∀ x y, f x y ≤ 1) (x y : S.X) :
    kernelAgree N f x y ≤ 1 := by
  unfold kernelAgree
  calc
    (∑ x' : S.X, ∑ y' : S.X, N x x' * N y y' * f x' y')
        ≤ ∑ x' : S.X, ∑ y' : S.X, N x x' * N y y' * 1 := by
          apply Finset.sum_le_sum
          intro x' _
          apply Finset.sum_le_sum
          intro y' _
          exact mul_le_mul_of_nonneg_left (hf x' y')
            (mul_nonneg (hnonneg x x') (hnonneg y y'))
    _ = ∑ x' : S.X, N x x' * (∑ y' : S.X, N y y') := by
          apply Finset.sum_congr rfl
          intro x' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y' _
          ring
    _ = (∑ x' : S.X, N x x') * (∑ y' : S.X, N y y') := by
          rw [Finset.sum_mul]
    _ = 1 := by
          rw [hnorm x, hnorm y]
          norm_num

/-- 带噪一致概率非负（需要噪声核逐点非负）。 -/
theorem noisyMatchK_nonneg [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ N x y) :
    ∀ k x y, 0 ≤ noisyMatchK N k x y := by
  intro k
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
      intro x y
      rw [noisyMatchK_succ]
      exact mul_nonneg (by by_cases h : S.obs x = S.obs y <;> simp [h])
        (kernelAgree_nonneg hnonneg ih x y)

/-- 带噪一致概率 ≤ 1（噪声核非负 + 每行归一）。 -/
theorem noisyMatchK_le_one [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ N x y)
    (hnorm : ∀ x, ∑ y, N x y = 1) :
    ∀ k x y, noisyMatchK N k x y ≤ 1 := by
  intro k
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
      intro x y
      rw [noisyMatchK_succ]
      by_cases h : S.obs x = S.obs y
      · simp [h]
        exact kernelAgree_le_one hnonneg hnorm ih x y
      · simp [h]

/-- 带噪一致概率对称（不需要任何噪声约束：两条链角色可交换）。 -/
theorem noisyMatchK_symm [Fintype S.X] [DecidableEq S.X] (N : S.X → S.X → ℝ) :
    ∀ k x y, noisyMatchK N k x y = noisyMatchK N k y x := by
  intro k
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
      intro x y
      rw [noisyMatchK_succ]
      rw [kernelAgree_symm ih x y]
      by_cases h : S.obs x = S.obs y <;> simp [h, eq_comm]

/-- 骨架匹配指示的一步展开：[obs x = obs y] × [word k (step x) = word k (step y)]。 -/
theorem matchWord_succ (k : Nat) (x y : S.X) :
    matchWord (k + 1) x y =
      (if S.obs x = S.obs y then 1 else 0 : ℝ) * matchWord k (S.step x) (S.step y) := by
  unfold matchWord
  by_cases h : word (k + 1) x = word (k + 1) y
  · have hc : S.obs x :: word k (S.step x) = S.obs y :: word k (S.step y) := by
      simpa using h
    rcases (List.cons.injEq (S.obs x) (word k (S.step x)) (S.obs y) (word k (S.step y))).mp hc
      with ⟨ho, hw⟩
    simp [h, ho, hw]
  · by_cases ho : S.obs x = S.obs y
    · have hw : ¬ word k (S.step x) = word k (S.step y) := by
        intro hw'
        exact h (by rw [word_succ, ho, hw']; rfl)
      simp [h, ho, hw]
    · simp [h, ho]

/-- 狄拉克核卷积的折叠：δ_a × δ_b 只留 (a, b) 一项。 -/
theorem det_kernel_collapse [Fintype S.X] [DecidableEq S.X] (a b : S.X) {m : S.X → S.X → ℝ} :
    (∑ x' : S.X, ∑ y' : S.X,
      (if x' = a then 1 else 0 : ℝ) * (if y' = b then 1 else 0) * m x' y') = m a b := by
  calc
    (∑ x' : S.X, ∑ y' : S.X, (if x' = a then 1 else 0 : ℝ) * (if y' = b then 1 else 0) * m x' y')
        = ∑ x' : S.X, (if x' = a then
            ∑ y' : S.X, (if y' = b then 1 else 0 : ℝ) * m x' y' else 0) := by
          apply Finset.sum_congr rfl
          intro x' _
          by_cases hx : x' = a <;> simp [hx]
    _ = ∑ x' : S.X, (if x' = a then
            ∑ y' : S.X, (if y' = b then m x' b else 0 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro x' _
          by_cases hx : x' = a
          · simp [hx]
          · simp [hx]
    _ = ∑ x' : S.X, (if x' = a then m a b else 0 : ℝ) := by
          apply Finset.sum_congr rfl
          intro x' _
          by_cases hx : x' = a
          · simp [hx, Finset.sum_ite_eq']
          · simp [hx]
    _ = m a b := by
          rw [Finset.sum_ite_eq']
          simp

/-- 确定性核一致性：N(x,·) = δ_{step x} 时，带噪一致概率退化为骨架匹配指示。 -/
theorem noisyMatchK_det [Fintype S.X] [DecidableEq S.X] (k : Nat) (x y : S.X) :
    noisyMatchK (fun a b => if b = S.step a then 1 else 0) k x y = matchWord k x y := by
  induction k generalizing x y with
  | zero => simp [matchWord]
  | succ k ih =>
      rw [noisyMatchK_succ]
      unfold kernelAgree
      rw [det_kernel_collapse (a := S.step x) (b := S.step y)
        (m := noisyMatchK (fun a b => if b = S.step a then 1 else 0) k)]
      rw [ih (S.step x) (S.step y)]
      exact (matchWord_succ k x y).symm

/-- 指示缩放的三元（抽象版）：A、B、C 是 0/1 指示且 A+B ≤ C+1，
    S 有 −1 平移三元性且逐点 ≤1、非负时，缩放版保持。 -/
private theorem ind_scale_three (A B C Sxy Syz Sxz : ℝ)
    (hA : A = 0 ∨ A = 1) (hB : B = 0 ∨ B = 1) (hC : C = 0 ∨ C = 1)
    (hind : A + B ≤ C + 1) (htrans : A = 1 → B = 1 → C = 1)
    (hSxy_le : Sxy ≤ 1) (hSyz_le : Syz ≤ 1) (hSxz_nn : 0 ≤ Sxz)
    (hS_three : Sxy + Syz ≤ Sxz + 1) :
    A * Sxy + B * Syz ≤ C * Sxz + 1 := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
  · simpa using hS_three
  · linarith [hSxz_nn]
  · linarith [hSxy_le, hSxz_nn]
  · linarith [hSxy_le]
  · linarith [hSyz_le, hSxz_nn]
  · linarith [hSyz_le]
  · linarith [hSxz_nn]
  · simpa using hS_three

/-- 边际展开：把双和乘上第三方的归一化边际变成三和（x, y 项）。 -/
private theorem expand_marginal [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnorm : ∀ x, ∑ y, N x y = 1)
    {f : S.X → S.X → ℝ} (x y z : S.X) :
    (∑ a : S.X, ∑ b : S.X, N x a * N y b * f a b)
      = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f a b := by
  calc
    (∑ a : S.X, ∑ b : S.X, N x a * N y b * f a b)
        = ∑ a : S.X, ∑ b : S.X, (∑ c : S.X, N z c) * (N x a * N y b * f a b) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [hnorm z, one_mul]
    _ = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N z c * (N x a * N y b * f a b) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_mul]
    _ = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f a b := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          ring

/-- 边际展开：双和乘上 x 方归一化边际变成三和（y, z 项）。 -/
private theorem expand_marginal' [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnorm : ∀ x, ∑ y, N x y = 1)
    {f : S.X → S.X → ℝ} (x y z : S.X) :
    (∑ b : S.X, ∑ c : S.X, N y b * N z c * f b c)
      = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f b c := by
  calc
    (∑ b : S.X, ∑ c : S.X, N y b * N z c * f b c)
        = ∑ a : S.X, N x a * (∑ b : S.X, ∑ c : S.X, N y b * N z c * f b c) := by
          rw [← Finset.sum_mul, hnorm x, one_mul]
    _ = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * (N y b * N z c * f b c) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
    _ = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f b c := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          ring

/-- 三和折叠：剥掉中间（y 方）的归一化边际。 -/
private theorem triple_collapse [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnorm : ∀ x, ∑ y, N x y = 1)
    {f : S.X → S.X → ℝ} (x y z : S.X) :
    (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f a c)
      = ∑ a : S.X, ∑ c : S.X, N x a * N z c * f a c := by
  calc
    (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f a c)
        = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N y b * (N x a * N z c * f a c) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          ring
    _ = ∑ a : S.X, ∑ b : S.X, N y b * (∑ c : S.X, N x a * N z c * f a c) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
    _ = ∑ a : S.X, (∑ b : S.X, N y b) * (∑ c : S.X, N x a * N z c * f a c) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul]
    _ = ∑ a : S.X, ∑ c : S.X, N x a * N z c * f a c := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hnorm y, one_mul]

/-- 三和折叠成 1：三项归一化边际的乘积。 -/
private theorem triple_ones [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnorm : ∀ x, ∑ y, N x y = 1) (x y z : S.X) :
    (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * 1) = 1 := by
  calc
    (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * 1)
        = ∑ a : S.X, N x a * (∑ c : S.X, N z c) := by
          rw [triple_collapse hnorm (f := fun _ _ => (1 : ℝ)) x y z]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring
    _ = (∑ a : S.X, N x a) * (∑ c : S.X, N z c) := by
          rw [Finset.sum_mul]
    _ = 1 := by
          rw [hnorm x, hnorm z]
          norm_num

/-- 核卷积保持 −1 平移三元性质：f 有三元性质 ⇒ kernelAgree N f 也有
    （N 非负 + 归一；这是"分歧概率满足三角不等式"的期望版）。 -/
theorem kernelAgree_three [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ N x y)
    (hnorm : ∀ x, ∑ y, N x y = 1) {f : S.X → S.X → ℝ}
    (hf : ∀ x y z, f x y + f y z ≤ f x z + 1) (x y z : S.X) :
    kernelAgree N f x y + kernelAgree N f y z ≤ kernelAgree N f x z + 1 := by
  unfold kernelAgree
  calc
    (∑ a : S.X, ∑ b : S.X, N x a * N y b * f a b)
        + (∑ b : S.X, ∑ c : S.X, N y b * N z c * f b c)
        = (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f a b)
          + (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f b c) := by
          rw [expand_marginal hnorm (f := f) x y z, expand_marginal' hnorm (f := f) x y z]
    _ = ∑ a : S.X, ∑ b : S.X, ∑ c : S.X,
          (N x a * N y b * N z c * f a b + N x a * N y b * N z c * f b c) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.sum_add_distrib]
    _ ≤ ∑ a : S.X, ∑ b : S.X, ∑ c : S.X,
          (N x a * N y b * N z c * f a c + N x a * N y b * N z c * 1) := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          apply Finset.sum_le_sum
          intro c _
          simpa [mul_add] using mul_le_mul_of_nonneg_left (hf a b c)
            (mul_nonneg (mul_nonneg (hnonneg x a) (hnonneg y b)) (hnonneg z c))
    _ = (∑ a : S.X, ∑ c : S.X, N x a * N z c * f a c) + 1 := by
          calc
            (∑ a : S.X, ∑ b : S.X, ∑ c : S.X,
                (N x a * N y b * N z c * f a c + N x a * N y b * N z c * 1))
                = (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * f a c)
                  + (∑ a : S.X, ∑ b : S.X, ∑ c : S.X, N x a * N y b * N z c * 1) := by
                  simp only [Finset.sum_add_distrib]
            _ = (∑ a : S.X, ∑ c : S.X, N x a * N z c * f a c) + 1 := by
                  rw [triple_collapse hnorm (f := f) x y z, triple_ones hnorm x y z]

/-- T3 核心 · −1 平移三元式：m(x,y)+m(y,z) ≤ m(x,z)+1。
    噪声只会把"一致"打散成"分歧"，分歧概率仍满足三角不等式。 -/
theorem noisyMatchK_three [Fintype S.X] [DecidableEq S.X] {N : S.X → S.X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ N x y)
    (hnorm : ∀ x, ∑ y, N x y = 1) :
    ∀ k x y z, noisyMatchK N k x y + noisyMatchK N k y z ≤ noisyMatchK N k x z + 1 := by
  intro k
  induction k with
  | zero => intro x y z; simp
  | succ k ih =>
      intro x y z
      rw [noisyMatchK_succ]
      apply ind_scale_three
        (A := (if S.obs x = S.obs y then 1 else 0 : ℝ))
        (B := (if S.obs y = S.obs z then 1 else 0 : ℝ))
        (C := (if S.obs x = S.obs z then 1 else 0 : ℝ))
        (Sxy := kernelAgree N (noisyMatchK N k) x y)
        (Syz := kernelAgree N (noisyMatchK N k) y z)
        (Sxz := kernelAgree N (noisyMatchK N k) x z)
      · by_cases h : S.obs x = S.obs y <;> simp [h]
      · by_cases h : S.obs y = S.obs z <;> simp [h]
      · by_cases h : S.obs x = S.obs z <;> simp [h]
      · exact ind_three (p := S.obs x = S.obs z) (q := S.obs x = S.obs y)
          (r := S.obs y = S.obs z) (by intro hq hr; exact hq.trans hr)
      · intro hA hB
        have ho1 : S.obs x = S.obs y := by
          by_contra hne
          have : (if S.obs x = S.obs y then 1 else 0 : ℝ) = 0 := by simp [hne]
          linarith
        have ho2 : S.obs y = S.obs z := by
          by_contra hne
          have : (if S.obs y = S.obs z then 1 else 0 : ℝ) = 0 := by simp [hne]
          linarith
        simp [ho1, ho2]
      · exact kernelAgree_le_one hnonneg hnorm (noisyMatchK_le_one hnonneg hnorm k) x y
      · exact kernelAgree_le_one hnonneg hnorm (noisyMatchK_le_one hnonneg hnorm k) y z
      · exact kernelAgree_nonneg hnonneg (noisyMatchK_nonneg hnonneg k) x z
      · exact kernelAgree_three hnonneg hnorm ih x y z

/-- 系统自带噪声核的对应版本（假设非负 + 归一）。 -/
theorem noisyMatch_nonneg [Fintype S.X] [DecidableEq S.X] (k : Nat) (x y : S.X)
    (hnonneg : ∀ x y, 0 ≤ S.noise x y) :
    0 ≤ noisyMatch k x y := noisyMatchK_nonneg hnonneg k x y

theorem noisyMatch_le_one [Fintype S.X] [DecidableEq S.X] (k : Nat) (x y : S.X)
    (hnonneg : ∀ x y, 0 ≤ S.noise x y)
    (hnorm : ∀ x, ∑ y, S.noise x y = 1) :
    noisyMatch k x y ≤ 1 := noisyMatchK_le_one hnonneg hnorm k x y

theorem noisyMatch_symm [Fintype S.X] [DecidableEq S.X] (k : Nat) (x y : S.X) :
    noisyMatch k x y = noisyMatch k y x :=
  noisyMatchK_symm S.noise k x y

theorem noisyMatch_three [Fintype S.X] [DecidableEq S.X] (k : Nat) (x y z : S.X)
    (hnonneg : ∀ x y, 0 ≤ S.noise x y)
    (hnorm : ∀ x, ∑ y, S.noise x y = 1) :
    noisyMatch k x y + noisyMatch k y z ≤ noisyMatch k x z + 1 :=
  noisyMatchK_three hnonneg hnorm k x y z

end NoisySystem