import Mathlib
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）
L6 认证价码 · 几何级数截断引理（实数版）

背景（人格守恒 · 认证价码 L6）：
  认证价码按几何级数 γ^i 贴现，0 < γ < 1。视野 H 之后的尾和
  Σ_{i=H+1..n} γ^i 必须被首项外推到无穷的封顶价 γ^{H+1}/(1−γ) 压住，
  否则价格会随视野 n 无限涨。

本文件证：
  1. `horizon_bound_lt` / `horizon_bound`：尾和（严格/非严格）不超过封顶价；
  2. `horizon_tail_pos`：n > H 时尾和确实为正；
  3. `horizon_strict`：封顶价 γ^{H+1}/(1−γ) 本身为正。

路线：先证区间求和平移（`sum_Icc_shift`，用 `Finset.sum_bij` 做 k ↦ k+m），
再用有限几何级数闭式 `geom_sum_mul_neg`：
  (∑ k ∈ range m, γ^k) * (1−γ) = 1 − γ^m，
由 γ^m > 0 得严格 < 1，除以正的 1−γ 得 ∑ γ^k < 1/(1−γ)，
最后整体乘上正的 γ^{H+1}。
-/


open Finset

namespace ShitaiOwn

/-- 区间求和平移：`∑ i ∈ Icc m n` 平移成从 0 起的 `range` 求和。 -/
theorem sum_Icc_shift (f : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ Finset.Icc m n, f i) = ∑ k ∈ Finset.range (n + 1 - m), f (k + m) := by
  exact (Finset.sum_bij (s := Finset.range (n + 1 - m)) (t := Finset.Icc m n)
    (i := fun k _ => k + m) (g := f)
    (hi := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.le_add_left m k
      · have hlt : k + m < n + 1 := (Nat.lt_sub_iff_add_lt).1 hk
        exact Nat.le_of_lt_succ hlt)
    (i_inj := by
      intro k₁ k₂ hk₁ hk₂ h
      exact Nat.add_right_cancel h)
    (i_surj := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      refine ⟨x - m, Finset.mem_range.mpr (by omega), ?_⟩
      change (x - m) + m = x
      exact Nat.sub_add_cancel hx.1)
    (h := by intro k hk; rfl)).symm

/-- 有限几何级数余项严格小于封顶：`∑ k<m γ^k < 1/(1−γ)`（0<γ<1）。 -/
theorem geom_partial_lt_inv {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, γ ^ k) < 1 / (1 - γ) := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ1
  have hmul_lt : (∑ k ∈ Finset.range m, γ ^ k) * (1 - γ) < 1 := by
    have hg := geom_sum_mul_neg γ m
    rw [hg]
    have hp : 0 < γ ^ m := pow_pos hγ0 m
    linarith
  exact (lt_div_iff₀ hden).2 hmul_lt

/-- L6 认证价码 · 严格截断引理：尾和 Σ_{i=H+1..n} γ^i < γ^{H+1}/(1−γ)。

注意：本定理对一切 n 成立（n ≤ H 时左边是空和 0，右边为正）；
任务书里的 n > H 情形是它的特例，无需该假设。 -/
theorem horizon_bound_lt (H : ℕ) {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∑ i ∈ Finset.Icc (H + 1) n, γ ^ i) < γ ^ (H + 1) / (1 - γ) := by
  have hshift := sum_Icc_shift (fun i => γ ^ i) (H + 1) n
  have htail := geom_partial_lt_inv hγ0 hγ1 (n + 1 - (H + 1))
  have hpow : 0 < γ ^ (H + 1) := pow_pos hγ0 (H + 1)
  calc
    (∑ i ∈ Finset.Icc (H + 1) n, γ ^ i)
        = ∑ k ∈ Finset.range (n + 1 - (H + 1)), γ ^ (k + (H + 1)) := hshift
    _ = γ ^ (H + 1) * ∑ k ∈ Finset.range (n + 1 - (H + 1)), γ ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [pow_add]
          ring
    _ < γ ^ (H + 1) * (1 / (1 - γ)) := by
          exact mul_lt_mul_of_pos_left htail hpow
    _ = γ ^ (H + 1) / (1 - γ) := by
          rw [one_div, div_eq_mul_inv]

/-- L6 认证价码 · 几何级数截断引理（非严格）：Σ_{i=H+1..n} γ^i ≤ γ^{H+1}/(1−γ)。

对任意 n 成立（含 n ≤ H 的空截断）；任务书的 n > H 情形直接取本定理。 -/
theorem horizon_bound (H : ℕ) {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∑ i ∈ Finset.Icc (H + 1) n, γ ^ i) ≤ γ ^ (H + 1) / (1 - γ) :=
  le_of_lt (horizon_bound_lt H hγ0 hγ1)

/-- n > H 时截断尾和为正（首项 γ^{H+1} 就在区间里）。 -/
theorem horizon_tail_pos (H : ℕ) {n : ℕ} (hn : H < n) {γ : ℝ} (hγ0 : 0 < γ) :
    0 < ∑ i ∈ Finset.Icc (H + 1) n, γ ^ i := by
  have hmem : H + 1 ∈ Finset.Icc (H + 1) n :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_of_lt hn⟩
  have hpos : 0 < γ ^ (H + 1) := pow_pos hγ0 (H + 1)
  calc
    0 < γ ^ (H + 1) := hpos
    _ ≤ ∑ i ∈ Finset.Icc (H + 1) n, γ ^ i :=
      Finset.single_le_sum (fun i hi => pow_nonneg (le_of_lt hγ0) i) hmem

/-- 认证价码为正：0 < γ^{H+1}/(1−γ)（为价码做正性铺路）。 -/
theorem horizon_strict (H : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < γ ^ (H + 1) / (1 - γ) :=
  div_pos (pow_pos hγ0 (H + 1)) (sub_pos.mpr hγ1)

end ShitaiOwn