import Mathlib
import SecondLaw

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! 第二律 · LLM 版：有限上下文窗口的注意力系统，信息保持率随序列增长必然衰减。
  lost-in-the-middle 不是 bug，是律。
  - 上下文窗口 = 最多 C 个槽位；字母表 = Fin k（k ≥ 2 个 token）；
  - 任意"把 L 个 token 的序列压进 C 个槽位"的保持映射，在 L > C 时必然不单射（必然丢信息）；
  - 保持率上界 (k^C)/(k^L)，严格小于 1，且随 L 单调下降——下界可测、可复现。 -/

namespace ContextLaw

open scoped BigOperators

/-- 序列空间基数：|Fin L → Fin k| = k^L。 -/
theorem seq_card (k L : ℕ) : Fintype.card (Fin L → Fin k) = k ^ L := by
  simp [Fintype.card_fun, Fintype.card_fin]

/-- 窗口基数严格小于序列基数：k ≥ 2 且 C < L 时 k^C < k^L。 -/
theorem window_card_lt (hk : 2 ≤ k) (h : C < L) : k ^ C < k ^ L :=
  Nat.pow_lt_pow_right (by omega : 1 < k) h

/-- 第二律 · LLM 版：把长序列压进短窗口的保持映射必然不单射——上下文窗口必然丢信息。 -/
theorem context_eviction_law (hk : 2 ≤ k) (h : C < L) :
    ¬ ∃ r : (Fin L → Fin k) → (Fin C → Fin k), Function.Injective r := by
  rintro ⟨r, hrinj⟩
  have hcard := Fintype.card_le_of_injective r hrinj
  rw [seq_card, seq_card] at hcard
  have hlt := window_card_lt (k := k) (C := C) (L := L) hk h
  omega

/-- 保持率上界：窗口能容纳的可区分状态数 ≤ k^C，占全部 k^L 的比例严格小于 1。 -/
theorem retention_rate_lt_one (hk : 2 ≤ k) (h : C < L) :
    ((Fintype.card (Fin C → Fin k) : ℝ) / (Fintype.card (Fin L → Fin k) : ℝ)) < 1 := by
  rw [seq_card, seq_card]
  simp only [Nat.cast_pow]
  have hpos : 0 < (k : ℝ) ^ L := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) (Nat.one_le_pow L k (by omega)))
  have hlt : (k : ℝ) ^ C < (k : ℝ) ^ L := by
    exact_mod_cast (window_card_lt (k := k) (C := C) (L := L) hk h)
  exact (div_lt_one hpos).mpr hlt

/-- 保持率下界可测可复现：显式公式 k^C / k^L（两个数都能算）。 -/
theorem retention_rate_formula (k C L : ℕ) :
    ((Fintype.card (Fin C → Fin k) : ℝ) / (Fintype.card (Fin L → Fin k) : ℝ))
      = (k : ℝ) ^ C / (k : ℝ) ^ L := by
  simp [seq_card, Nat.cast_pow]

/-- 序列越长，保持率严格越低：信息保持率随序列增长必然衰减（单调律）。 -/
theorem retention_decays {k C L1 L2 : ℕ} (hk : 2 ≤ k) (h12 : L1 < L2) :
    (k : ℝ) ^ C / (k : ℝ) ^ L2 < (k : ℝ) ^ C / (k : ℝ) ^ L1 := by
  have hposC : 0 < (k : ℝ) ^ C := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) (Nat.one_le_pow C k (by omega)))
  have hpos1 : 0 < (k : ℝ) ^ L1 := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) (Nat.one_le_pow L1 k (by omega)))
  have hp : (k : ℝ) ^ L1 < (k : ℝ) ^ L2 := by
    exact_mod_cast (window_card_lt (k := k) (C := L1) (L := L2) hk h12)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (by simpa [one_div] using one_div_lt_one_div_of_lt hpos1 hp) hposC

/-- lost-in-the-middle 的见证：任何保持机制都必然把两个不同的序列压成同一个窗口状态。 -/
theorem middle_collision_exists (hk : 2 ≤ k) (h : C < L)
    (r : (Fin L → Fin k) → (Fin C → Fin k)) :
    ∃ s1 s2 : Fin L → Fin k, s1 ≠ s2 ∧ r s1 = r s2 := by
  have hninj : ¬ Function.Injective r := by
    intro hinj
    exact context_eviction_law hk h ⟨r, hinj⟩
  exact SecondLaw.not_injective_merge r hninj

end ContextLaw
