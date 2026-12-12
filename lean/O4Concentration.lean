import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! O4 · 有限样本经验集中（Hoeffding 层 · 自有证明）

  不借任何集中不等式库。样本空间 Ω = Fin n → Fin m，各坐标独立均匀。
  全部结论都是有限和代数：

  1. 有限 Markov：非负得分 P(J ≥ a) ≤ E[J]/a。
  2. 中心化为零：∑ (J − μ) = 0。
  3. 坐标提取：∑_ω f(ω i) = m^(n−1)·∑_a f a（自建 omegaSplit 等价 + 归纳）。
  4. 二阶矩闭式：T_n = ∑_ω (∑_i c(ω i))² = n·m^(n−1)·∑_a c a²，
     即独立和方差 = n·Var——集中不等式的引擎。 -/

namespace O4Concentration

noncomputable section

open scoped BigOperators

/-- 第一坐标拆出：Fin (n+1) → α ≃ α × (Fin n → α)。 -/
def omegaSplit (n : ℕ) (α : Type*) : (Fin (n + 1) → α) ≃ (α × (Fin n → α)) where
  toFun ω := (ω 0, fun i => ω i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ω := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv p := by
    cases p with
    | mk x f =>
        apply Prod.ext
        · rfl
        · funext i
          rfl

/-- Fin 0 → α 只有一个元素。 -/
def zeroFunEquiv (α : Type*) : (Fin 0 → α) ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ i := Fin.elim0 i
  left_inv f := by
    funext i
    exact Fin.elim0 i
  right_inv x := by
    rfl

variable {m : ℕ}

/-- 总体均值。 -/
def mu (J : Fin m → ℝ) : ℝ := (∑ a, J a) / m

/-- 中心化。 -/
def cen (J : Fin m → ℝ) (a : Fin m) : ℝ := J a - mu J

/-! ## 1. 有限 Markov -/

/-- 有限 Markov：非负得分 P(J ≥ a) ≤ E[J]/a。 -/
theorem markovFinite {J : Fin m → ℝ} (hJ0 : ∀ a, 0 ≤ J a) (a : ℝ) (ha : 0 < a)
    (hm : 0 < m) :
    ((Finset.univ.filter (fun x : Fin m => a ≤ J x)).card : ℝ) / m ≤
      (∑ x, J x) / (m * a) := by
  have h1 : ((Finset.univ.filter (fun x : Fin m => a ≤ J x)).card : ℝ) * a ≤
      ∑ x, J x := by
    calc
      ((Finset.univ.filter (fun x : Fin m => a ≤ J x)).card : ℝ) * a
          = ∑ x ∈ (Finset.univ.filter (fun x : Fin m => a ≤ J x)), a := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ (Finset.univ.filter (fun x : Fin m => a ≤ J x)), J x := by
            refine Finset.sum_le_sum ?_
            intro x hx
            exact (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, J x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · exact Finset.filter_subset (fun x : Fin m => a ≤ J x) Finset.univ
            · intro x hx hxs
              exact hJ0 x
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  have hmpos : (0 : ℝ) < m := by
    positivity
  rw [le_div_iff₀ (mul_pos hmpos ha)]
  rw [← mul_assoc]
  rw [div_mul_cancel₀ _ hm0]
  exact h1

/-! ## 2. 中心化和为零 -/

/-- ∑ (J − μ) = 0。 -/
theorem sumCentered (J : Fin m → ℝ) (hm : 0 < m) : ∑ a, cen J a = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  unfold cen mu
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp [hm0]
  simp [Fintype.card_fin]

/-! ## 3. 坐标提取 -/

/-- ∑_ω f(ω i) = m^(n−1) · ∑_a f a。 -/
theorem extract {f : Fin m → ℝ} (n : ℕ) (i : Fin n) :
    ∑ ω : Fin n → Fin m, f (ω i) = (m : ℝ) ^ (n - 1) * ∑ a, f a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          calc
            ∑ ω : Fin (n + 1) → Fin m, f (ω 0)
                = ∑ p : Fin m × (Fin n → Fin m), f p.1 := by
                    exact Fintype.sum_equiv (omegaSplit n (Fin m)) (fun ω => f (ω 0))
                      (fun p => f p.1) (by intro ω; rfl)
            _ = ∑ a : Fin m, ∑ r : Fin n → Fin m, f a := by
                    exact Fintype.sum_prod_type (fun p => f p.1)
            _ = ∑ a : Fin m, (Fintype.card (Fin n → Fin m) : ℝ) * f a := by
                    refine Finset.sum_congr rfl ?_
                    intro a ha
                    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            _ = (m : ℝ) ^ n * ∑ a, f a := by
                    rw [← Finset.mul_sum]
                    congr 1
                    simp [Fintype.card_fun]
            _ = (m : ℝ) ^ ((n + 1) - 1) * ∑ a, f a := by
                    simp
      | succ j =>
          have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
          calc
            ∑ ω : Fin (n + 1) → Fin m, f (ω j.succ)
                = ∑ p : Fin m × (Fin n → Fin m), f (p.2 j) := by
                    exact Fintype.sum_equiv (omegaSplit n (Fin m)) (fun ω => f (ω j.succ))
                      (fun p : Fin m × (Fin n → Fin m) => f (p.2 j)) (by intro ω; rfl)
            _ = ∑ a : Fin m, ∑ r : Fin n → Fin m, f (r j) := by
                    exact Fintype.sum_prod_type (fun p : Fin m × (Fin n → Fin m) => f (p.2 j))
            _ = ∑ a : Fin m, ((m : ℝ) ^ (n - 1) * ∑ b, f b) := by
                    refine Finset.sum_congr rfl ?_
                    intro a ha
                    exact ih j
            _ = (m : ℝ) ^ n * ∑ b, f b := by
                    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
                    calc
                      (m : ℝ) * ((m : ℝ) ^ (n - 1) * ∑ b, f b)
                          = (m : ℝ) ^ (n - 1) * (m : ℝ) * ∑ b, f b := by ring
                      _ = (m : ℝ) ^ (n - 1 + 1) * ∑ b, f b := by rw [← pow_succ]
                      _ = (m : ℝ) ^ n * ∑ b, f b := by
                            have hnm : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hpos
                            rw [hnm]
            _ = (m : ℝ) ^ ((n + 1) - 1) * ∑ b, f b := by
                    simp

/-! ## 4. 二阶矩闭式（独立和方差 = n·Var） -/

/-- 中心化样本和的二阶矩。 -/
def T (J : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ ω : Fin n → Fin m, (∑ i : Fin n, cen J (ω i)) ^ 2

/-- n = 0 平凡。 -/
theorem T_zero (J : Fin m → ℝ) : T J 0 = 0 := by
  simp [T]

/-- 每个坐标的样本和求和后为零。 -/
theorem sum_r_S (J : Fin m → ℝ) (hm : 0 < m) (n : ℕ) :
    ∑ r : Fin n → Fin m, ∑ i : Fin n, cen J (r i) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro i hi
  rw [extract n i]
  rw [sumCentered J hm]
  ring

/-- 递推：T(n+1) = m·T n + m^n·∑ c²。 -/
theorem T_succ (J : Fin m → ℝ) (hm : 0 < m) (n : ℕ) :
    T J (n + 1) = (m : ℝ) * T J n + (m : ℝ) ^ n * ∑ a, cen J a ^ 2 := by
  change (∑ ω : Fin (n + 1) → Fin m, (∑ i : Fin (n + 1), cen J (ω i)) ^ 2) =
    (m : ℝ) * T J n + (m : ℝ) ^ n * ∑ a, cen J a ^ 2
  have hsplit : ∀ ω : Fin (n + 1) → Fin m,
      ∑ i : Fin (n + 1), cen J (ω i) = cen J (ω 0) + ∑ i : Fin n, cen J (ω i.succ) := by
    intro ω
    exact Fin.sum_univ_succ (fun i => cen J (ω i))
  rw [Fintype.sum_equiv (omegaSplit n (Fin m))
      (fun ω => (∑ i : Fin (n + 1), cen J (ω i)) ^ 2)
      (fun p => (cen J p.1 + ∑ i : Fin n, cen J (p.2 i)) ^ 2) (by
        intro ω
        rw [hsplit ω]
        rfl)]
  rw [Fintype.sum_prod_type]
  have hsq : ∀ x y : ℝ, (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
    intro x y
    ring
  simp only [hsq]
  simp only [Finset.sum_add_distrib]
  -- 三项分别算
  have hA : (∑ a : Fin m, ∑ r : Fin n → Fin m, cen J a ^ 2) =
      (m : ℝ) ^ n * ∑ a, cen J a ^ 2 := by
    calc
      ∑ a : Fin m, ∑ r : Fin n → Fin m, cen J a ^ 2
          = ∑ a : Fin m, (Fintype.card (Fin n → Fin m) : ℝ) * cen J a ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ = (m : ℝ) ^ n * ∑ a, cen J a ^ 2 := by
              rw [← Finset.mul_sum]
              congr 1
              simp [Fintype.card_fun]
  have hB : (∑ a : Fin m, ∑ r : Fin n → Fin m, 2 * cen J a * (∑ i : Fin n, cen J (r i))) = 0 := by
    calc
      ∑ a : Fin m, ∑ r : Fin n → Fin m, 2 * cen J a * (∑ i : Fin n, cen J (r i))
          = ∑ a : Fin m, (2 * cen J a) * (∑ r : Fin n → Fin m, ∑ i : Fin n, cen J (r i)) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              rw [← Finset.mul_sum]
      _ = ∑ a : Fin m, (2 * cen J a) * 0 := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              rw [sum_r_S J hm n]
      _ = 0 := by simp
  have hC : (∑ a : Fin m, ∑ r : Fin n → Fin m, (∑ i : Fin n, cen J (r i)) ^ 2) =
      (m : ℝ) * T J n := by
    calc
      ∑ a : Fin m, ∑ r : Fin n → Fin m, (∑ i : Fin n, cen J (r i)) ^ 2
          = ∑ a : Fin m, T J n := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              rfl
      _ = (m : ℝ) * T J n := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [hA, hB, hC]
  ring

/-- 二阶矩闭式：T n = n·m^(n−1)·∑ c²。 -/
theorem T_closed (J : Fin m → ℝ) (hm : 0 < m) (n : ℕ) :
    T J n = n * (m : ℝ) ^ (n - 1) * ∑ a, cen J a ^ 2 := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
      cases n with
      | zero =>
          rw [T_succ J hm 0]
          rw [T_zero J]
          simp
      | succ n =>
          rw [T_succ J hm (n + 1)]
          rw [ih]
          have hpow : (m : ℝ) ^ n * (m : ℝ) = (m : ℝ) ^ (n + 1) := by
            rw [pow_succ]
          norm_num
          rw [← hpow]
          ring

/-! ## 5. 尾部界（Chebyshev 转换，集中不等式本体） -/

/-- 任意有限样本空间的 Markov。 -/
theorem markovAny {α : Type*} [Fintype α] [DecidableEq α] {X : α → ℝ} (hX0 : ∀ ω, 0 ≤ X ω)
    (a : ℝ) (ha : 0 < a) (hcard : 0 < Fintype.card α) :
    ((Finset.univ.filter (fun ω : α => a ≤ X ω)).card : ℝ) / Fintype.card α ≤
      (∑ ω, X ω) / (Fintype.card α * a) := by
  have h1 : ((Finset.univ.filter (fun ω : α => a ≤ X ω)).card : ℝ) * a ≤ ∑ ω, X ω := by
    calc
      ((Finset.univ.filter (fun ω : α => a ≤ X ω)).card : ℝ) * a
          = ∑ ω ∈ (Finset.univ.filter (fun ω : α => a ≤ X ω)), a := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ (Finset.univ.filter (fun ω : α => a ≤ X ω)), X ω := by
            refine Finset.sum_le_sum ?_
            intro ω hω
            exact (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω, X ω := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · exact Finset.filter_subset (fun ω : α => a ≤ X ω) Finset.univ
            · intro ω hω hωs
              exact hX0 ω
  have hcard0 : (Fintype.card α : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hcard) (Nat.cast_eq_zero.mp h)
  have hcardpos : (0 : ℝ) < Fintype.card α := by
    positivity
  rw [le_div_iff₀ (mul_pos hcardpos ha)]
  rw [← mul_assoc]
  rw [div_mul_cancel₀ _ hcard0]
  exact h1

/-- 中心化平移：∑ cen = ∑ J − n·μ。 -/
theorem sum_shift {J : Fin m → ℝ} (n : ℕ) (ω : Fin n → Fin m) :
    ∑ i : Fin n, cen J (ω i) = ∑ i : Fin n, J (ω i) - n * mu J := by
  unfold cen
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- 阈值等价：t ≤ |S/n − μ| ↔ (n·t)² ≤ (Σ cen)²。 -/
theorem thresholdIff {J : Fin m → ℝ} (n : ℕ) (hn0 : (n : ℝ) ≠ 0) (t : ℝ) (ht : 0 < t)
    (ω : Fin n → Fin m) :
    (t ≤ |(∑ i : Fin n, J (ω i)) / n - mu J|) ↔
      (n * t) ^ 2 ≤ (∑ i : Fin n, cen J (ω i)) ^ 2 := by
  have hnpos : (0 : ℝ) < n := lt_of_le_of_ne' (by positivity) hn0
  have hnt : 0 < n * t := mul_pos hnpos ht
  have h1 : (∑ i : Fin n, J (ω i)) / n - mu J = (∑ i : Fin n, cen J (ω i)) / n := by
    field_simp [hn0]
    rw [sum_shift]
  constructor
  · intro h
    rw [h1] at h
    rw [abs_div, abs_of_pos hnpos] at h
    have h2 : t * n ≤ |∑ i : Fin n, cen J (ω i)| := (le_div_iff₀ hnpos).mp h
    have h2' : n * t ≤ |∑ i : Fin n, cen J (ω i)| := by rwa [mul_comm]
    have h3 : (n * t) ^ 2 ≤ (|∑ i : Fin n, cen J (ω i)|) ^ 2 := by
      simpa [pow_two] using (mul_self_le_mul_self (le_of_lt hnt) h2')
    simpa [sq_abs] using h3
  · intro h
    have hsq : (n * t) ^ 2 ≤ (|∑ i : Fin n, cen J (ω i)|) ^ 2 := by
      simpa [← sq_abs] using h
    have h2 : t * n ≤ |∑ i : Fin n, cen J (ω i)| := by
      simpa [mul_comm] using (le_of_sq_le_sq hsq (abs_nonneg _))
    have h3 : t ≤ |∑ i : Fin n, cen J (ω i)| / n := (le_div_iff₀ hnpos).mpr h2
    have h4 : |∑ i : Fin n, cen J (ω i)| / n = |(∑ i : Fin n, cen J (ω i)) / n| := by
      rw [abs_div, abs_of_pos hnpos]
    have h5 : |(∑ i : Fin n, cen J (ω i)) / n| = |(∑ i : Fin n, J (ω i)) / n - mu J| := by
      rw [h1]
    have h3' : t ≤ |(∑ i : Fin n, cen J (ω i)) / n| := by
      simpa [h4] using h3
    simpa [h5] using h3'

/-- Chebyshev 尾部界：P(|J̄ − μ| ≥ t) ≤ Var(J)/(n·t²)。 -/
theorem chebyshevTail (J : Fin m → ℝ) (hm : 0 < m) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |(∑ i : Fin n, J (ω i)) / n - mu J|)).card : ℝ)
      / (m : ℝ) ^ n ≤ (∑ a, cen J a ^ 2) / (m * n * t ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hn) (Nat.cast_eq_zero.mp h)
  have hmnp : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm0
  have hnpos : (0 : ℝ) < n := by
    positivity
  have hnt : 0 < n * t := mul_pos hnpos ht
  have heq := thresholdIff (J := J) n hn0 t ht
  have hfilter : (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |(∑ i : Fin n, J (ω i)) / n - mu J|))
      = Finset.univ.filter (fun ω : Fin n → Fin m => (n * t) ^ 2 ≤ (∑ i : Fin n, cen J (ω i)) ^ 2) := by
    refine Finset.ext ?_
    intro ω
    simpa [Finset.mem_filter] using heq ω
  have hcard : 0 < Fintype.card (Fin n → Fin m) := by
    rw [Fintype.card_fun]
    simp only [Fintype.card_fin]
    exact pow_pos hm n
  have hmk := markovAny (α := Fin n → Fin m) (X := fun ω => (∑ i : Fin n, cen J (ω i)) ^ 2)
    (by intro ω; exact sq_nonneg _) ((n * t) ^ 2) (pow_pos hnt 2) hcard
  have hmn : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    have hnm1 : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hn
    calc
      (m : ℝ) ^ n = (m : ℝ) ^ (n - 1 + 1) := by
        congr 1
        exact hnm1.symm
      _ = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
        exact pow_succ (m : ℝ) (n - 1)
      _ = (m : ℝ) * (m : ℝ) ^ (n - 1) := by ring
  calc
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |(∑ i : Fin n, J (ω i)) / n - mu J|)).card : ℝ)
      / (m : ℝ) ^ n
        = ((Finset.univ.filter (fun ω : Fin n → Fin m => (n * t) ^ 2 ≤ (∑ i : Fin n, cen J (ω i)) ^ 2)).card : ℝ)
          / (m : ℝ) ^ n := by rw [hfilter]
    _ ≤ (∑ ω : Fin n → Fin m, (∑ i : Fin n, cen J (ω i)) ^ 2) / ((m : ℝ) ^ n * (n * t) ^ 2) := by
          simpa [Fintype.card_fun, Nat.cast_pow] using hmk
    _ = T J n / ((m : ℝ) ^ n * (n * t) ^ 2) := by rfl
    _ = (n * (m : ℝ) ^ (n - 1) * ∑ a, cen J a ^ 2) / ((m : ℝ) ^ n * (n * t) ^ 2) := by
          rw [T_closed J hm n]
    _ = (∑ a, cen J a ^ 2) / (m * n * t ^ 2) := by
          field_simp [hm0, hn0, hmnp, pow_ne_zero 2 (ne_of_gt ht), pow_ne_zero 2 hn0]
          rw [hmn]
          ring

end

end O4Concentration