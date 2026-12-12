import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! KLetter · O2 k 字母推广（机器检查版）
  λ_k = h2(q̄) − (1/k)Σ h2(qᵢ) 的等价 KL 形式：
  λ_k = (1/k) Σᵢ D(qᵢ, q̄)，从而由两点 KL 非负（对数不等式，标"已证参照"）得 λ_k ≥ 0。
  结构：h2/D 定义 → 对数界引理 → D 非负 → λ_k 的 KL 重排 → 主定理。 -/

namespace KLetter

noncomputable section

open Real

/-- 二元熵。 -/
def h2 (x : ℝ) : ℝ := -x * log x - (1 - x) * log (1 - x)

/-- 两点 KL 散度（Gibbs 同款定义）。 -/
def D (p q : ℝ) : ℝ := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

/-- 对数界：x > 0, y > 0 时 x·log(x/y) ≥ x − y。
    由 log t ≤ t−1 取 t = y/x 乘 x 得（Mathlib：log_le_sub_one_of_pos，标"已证参照"）。 -/
theorem log_bound_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (log x - log y) := by
  have ht : y / x > 0 := div_pos hy hx
  have hlog : log (y / x) ≤ y / x - 1 := log_le_sub_one_of_pos ht
  have hm : x * log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hlog (le_of_lt hx)
  have hdiv : x * (y / x - 1) = y - x := by
    field_simp [ne_of_gt hx]
  rw [hdiv] at hm
  have hlogdiv : log (y / x) = log y - log x := log_div (ne_of_gt hy) (ne_of_gt hx)
  rw [hlogdiv] at hm
  -- x·(log y − log x) ≤ y − x ⟺ x − y ≤ x·(log x − log y)
  linarith

/-- 两点 KL 非负（域：p ∈ [0,1]，q ∈ (0,1)）。 -/
theorem D_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ D p q := by
  unfold D
  by_cases hpz : p = 0
  · subst p
    simp
    have hm : 0 ≤ -log (1 - q) := by
      exact neg_nonneg.mpr (Real.log_nonpos (le_of_lt (sub_pos.mpr hq1)) (by linarith))
    simpa [log_inv] using hm
  by_cases hpo : p = 1
  · subst p
    simp
    have hm : 0 ≤ -log q := by
      exact neg_nonneg.mpr (Real.log_nonpos (le_of_lt hq0) (le_of_lt hq1))
    simpa [log_inv] using hm
  · have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
    have hp' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hpo)
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have h1 : p - q ≤ p * (log p - log q) := log_bound_mul hp hq0
    have h2 : (1 - p) - (1 - q) ≤ (1 - p) * (log (1 - p) - log (1 - q)) :=
      log_bound_mul hp' h1q
    have hsum : p - q + ((1 - p) - (1 - q)) ≤
        p * (log p - log q) + (1 - p) * (log (1 - p) - log (1 - q)) := add_le_add h1 h2
    have hzero : p - q + ((1 - p) - (1 - q)) = 0 := by ring
    rw [hzero] at hsum
    have hlogp : p * (log p - log q) = p * log (p / q) := by
      rw [log_div (ne_of_gt hp) (ne_of_gt hq0)]
    have hlog1 : (1 - p) * (log (1 - p) - log (1 - q)) = (1 - p) * log ((1 - p) / (1 - q)) := by
      rw [log_div (ne_of_gt hp') (ne_of_gt h1q)]
    rw [hlogp, hlog1] at hsum
    simpa [D, add_assoc] using hsum

/-- λ_k：k 个字母的熵缺口。 -/
def lambdaK (k : ℕ) (q : Fin k → ℝ) : ℝ :=
  h2 ((∑ i : Fin k, q i) / k) - (∑ i : Fin k, h2 (q i)) / k

/-- KL 重排：λ_k = (1/k)Σᵢ D(qᵢ, q̄)，q̄ = (Σ qᵢ)/k。
    注意：不加 hq（qᵢ ∈ [0,1]）时该等式在 Mathlib 的 log 约定下不成立
    （反例：k=3、q=(1/2, 1/2, 2) 时 λ_k = 0，而右边 = log 2 / 3 ≠ 0），
    故补上定义域假设；hq 正是主定理 λ_k ≥ 0 的域，够用。 -/
theorem lambdaK_eq_avgKL (k : ℕ) (hk : 0 < k) (q : Fin k → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    lambdaK k q = (∑ i : Fin k, D (q i) ((∑ j : Fin k, q j) / k)) / k := by
  set qbar : ℝ := (∑ j : Fin k, q j) / k with hqbar_def
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_le : (∑ j : Fin k, q j) ≤ (k : ℝ) := by
    calc
      (∑ j : Fin k, q j) ≤ ∑ j : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun j hj => (hq j).2)
      _ = (k : ℝ) := by simp
  have hqbar0 : 0 ≤ qbar := by
    rw [hqbar_def]
    exact div_nonneg (Finset.sum_nonneg (fun i hi => (hq i).1)) (le_of_lt hkR)
  have hqbar1 : qbar ≤ 1 := by
    rw [hqbar_def]
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hkR)
    have hm : (∑ j : Fin k, q j) * (k : ℝ)⁻¹ ≤ (k : ℝ) * (k : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hsum_le hinv
    rwa [mul_inv_cancel₀ (ne_of_gt hkR)] at hm
  by_cases hz : qbar = 0
  · have hsum0 : (∑ j : Fin k, q j) = 0 := by
      have hdiv : (∑ j : Fin k, q j) / k = 0 := by rw [← hqbar_def, hz]
      have hm : ((∑ j : Fin k, q j) / k) * k = 0 * k := congrArg (fun x : ℝ => x * k) hdiv
      rw [div_mul_cancel₀ (∑ j : Fin k, q j) (ne_of_gt hkR)] at hm
      simpa using hm
    have hqall : ∀ i : Fin k, q i = 0 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ q j := fun j hj => (hq j).1
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    unfold lambdaK
    rw [← hqbar_def, hz]
    have hh : (∑ i : Fin k, h2 (q i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hqall i]
      simp [h2]
    have hd : (∑ i : Fin k, D (q i) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hqall i]
      simp [D]
    rw [hh, hd]
    simp [h2]
  · by_cases ho : qbar = 1
    · have hsumk : (∑ j : Fin k, q j) = (k : ℝ) := by
        have hdiv : (∑ j : Fin k, q j) / k = 1 := by rw [← hqbar_def, ho]
        have hm : ((∑ j : Fin k, q j) / k) * k = 1 * k := congrArg (fun x : ℝ => x * k) hdiv
        rw [div_mul_cancel₀ (∑ j : Fin k, q j) (ne_of_gt hkR)] at hm
        simpa using hm
      have hsubsum : (∑ j : Fin k, (1 - q j)) = 0 := by
        calc
          (∑ j : Fin k, (1 - q j)) = (∑ j : Fin k, (1 : ℝ)) - ∑ j : Fin k, q j := by rw [Finset.sum_sub_distrib]
          _ = (k : ℝ) - ∑ j : Fin k, q j := by simp
          _ = 0 := by rw [hsumk]; simp
      have hqall1 : ∀ i : Fin k, q i = 1 := by
        intro i
        have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ 1 - q j := fun j hj => sub_nonneg.mpr (hq j).2
        have hzi : 1 - q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsubsum i (Finset.mem_univ i)
        linarith
      unfold lambdaK
      rw [← hqbar_def, ho]
      have hh : (∑ i : Fin k, h2 (q i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hqall1 i]
        simp [h2]
      have hd : (∑ i : Fin k, D (q i) 1) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hqall1 i]
        simp [D]
      rw [hh, hd]
      simp [h2]
    · have hqb0 : 0 < qbar := lt_of_le_of_ne hqbar0 (Ne.symm hz)
      have hqb1 : qbar < 1 := lt_of_le_of_ne hqbar1 ho
      have hDi : ∀ i : Fin k, D (q i) qbar = -h2 (q i) - q i * log qbar - (1 - q i) * log (1 - qbar) := by
        intro i
        unfold D h2
        by_cases hzq : q i = 0
        · rw [hzq]
          simp [one_div, log_inv]
        · have hqi_pos : 0 < q i := lt_of_le_of_ne (hq i).1 (Ne.symm hzq)
          rw [log_div (ne_of_gt hqi_pos) (ne_of_gt hqb0)]
          by_cases hoq : q i = 1
          · rw [hoq]
            simp
          · have h1qi_pos : 0 < 1 - q i := sub_pos.mpr (lt_of_le_of_ne (hq i).2 hoq)
            have h1qb_pos : 0 < 1 - qbar := sub_pos.mpr hqb1
            rw [log_div (ne_of_gt h1qi_pos) (ne_of_gt h1qb_pos)]
            ring
      have hsumq : k * qbar = ∑ j : Fin k, q j := by
        rw [hqbar_def, mul_div_cancel₀ (∑ j : Fin k, q j) (ne_of_gt hkR)]
      have hsumD : (∑ i : Fin k, D (q i) qbar) = k * h2 qbar - ∑ i : Fin k, h2 (q i) := by
        calc
          (∑ i : Fin k, D (q i) qbar)
              = ∑ i : Fin k, (-h2 (q i) - q i * log qbar - (1 - q i) * log (1 - qbar)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  exact hDi i
          _ = -(∑ i : Fin k, h2 (q i)) - (∑ i : Fin k, q i) * log qbar - ((∑ i : Fin k, (1 : ℝ)) - ∑ i : Fin k, q i) * log (1 - qbar) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  rw [← Finset.sum_mul, ← Finset.sum_mul]
                  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib]
          _ = k * h2 qbar - ∑ i : Fin k, h2 (q i) := by
                  simp
                  rw [← hsumq]
                  unfold h2
                  ring
      unfold lambdaK
      rw [← hqbar_def, hsumD]
      field_simp [ne_of_gt hkR]
      ring

/-- 主定理：qᵢ ∈ [0,1] 时 λ_k ≥ 0。
    内部 q̄ ∈ (0,1)：由 KL 重排 + D_nonneg 逐点非负求和；
    边界 q̄ = 0 / q̄ = 1（即全体 qᵢ = 0 / = 1）：直接展开 h2 得 λ_k = 0。 -/
theorem lambdaK_nonneg (k : ℕ) (hk : 0 < k) (q : Fin k → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ lambdaK k q := by
  set qbar : ℝ := (∑ j : Fin k, q j) / k with hqbar_def
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_le : (∑ j : Fin k, q j) ≤ (k : ℝ) := by
    calc
      (∑ j : Fin k, q j) ≤ ∑ j : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun j hj => (hq j).2)
      _ = (k : ℝ) := by simp
  have hqbar0 : 0 ≤ qbar := by
    rw [hqbar_def]
    exact div_nonneg (Finset.sum_nonneg (fun i hi => (hq i).1)) (le_of_lt hkR)
  have hqbar1 : qbar ≤ 1 := by
    rw [hqbar_def]
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hkR)
    have hm : (∑ j : Fin k, q j) * (k : ℝ)⁻¹ ≤ (k : ℝ) * (k : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hsum_le hinv
    rwa [mul_inv_cancel₀ (ne_of_gt hkR)] at hm
  by_cases hz : qbar = 0
  · have hsum0 : (∑ j : Fin k, q j) = 0 := by
      have hdiv : (∑ j : Fin k, q j) / k = 0 := by rw [← hqbar_def, hz]
      have hm : ((∑ j : Fin k, q j) / k) * k = 0 * k := congrArg (fun x : ℝ => x * k) hdiv
      rw [div_mul_cancel₀ (∑ j : Fin k, q j) (ne_of_gt hkR)] at hm
      simpa using hm
    have hqall : ∀ i : Fin k, q i = 0 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ q j := fun j hj => (hq j).1
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    have hlam : lambdaK k q = 0 := by
      unfold lambdaK
      rw [← hqbar_def, hz]
      have hh : (∑ i : Fin k, h2 (q i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hqall i]
        simp [h2]
      rw [hh]
      simp [h2]
    rw [hlam]
  · by_cases ho : qbar = 1
    · have hsumk : (∑ j : Fin k, q j) = (k : ℝ) := by
        have hdiv : (∑ j : Fin k, q j) / k = 1 := by rw [← hqbar_def, ho]
        have hm : ((∑ j : Fin k, q j) / k) * k = 1 * k := congrArg (fun x : ℝ => x * k) hdiv
        rw [div_mul_cancel₀ (∑ j : Fin k, q j) (ne_of_gt hkR)] at hm
        simpa using hm
      have hsubsum : (∑ j : Fin k, (1 - q j)) = 0 := by
        calc
          (∑ j : Fin k, (1 - q j)) = (∑ j : Fin k, (1 : ℝ)) - ∑ j : Fin k, q j := by rw [Finset.sum_sub_distrib]
          _ = (k : ℝ) - ∑ j : Fin k, q j := by simp
          _ = 0 := by rw [hsumk]; simp
      have hqall1 : ∀ i : Fin k, q i = 1 := by
        intro i
        have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ 1 - q j := fun j hj => sub_nonneg.mpr (hq j).2
        have hzi : 1 - q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsubsum i (Finset.mem_univ i)
        linarith
      have hlam : lambdaK k q = 0 := by
        unfold lambdaK
        rw [← hqbar_def, ho]
        have hh : (∑ i : Fin k, h2 (q i)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hqall1 i]
          simp [h2]
        rw [hh]
        simp [h2]
      rw [hlam]
    · have hqb0 : 0 < qbar := lt_of_le_of_ne hqbar0 (Ne.symm hz)
      have hqb1 : qbar < 1 := lt_of_le_of_ne hqbar1 ho
      rw [lambdaK_eq_avgKL k hk q hq]
      rw [← hqbar_def]
      have hsumD : 0 ≤ ∑ i : Fin k, D (q i) qbar :=
        Finset.sum_nonneg (fun i hi => D_nonneg (hq i).1 (hq i).2 hqb0 hqb1)
      exact div_nonneg hsumD (le_of_lt hkR)

end

end KLetter