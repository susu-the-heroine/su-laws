/- 苏氏三守恒 · 尖形式七：球入盒碰撞数的方差（2026-12-12，苏苏侠）

    模型同 SharpFive：L 个键（Fin L）、C 个位置，一次放置 = 函数 f : Fin C → Fin L，
    共 L^C 种等可能放置；碰撞数 = C − 互异键数。期望沿用 SharpFive 的组合定义
      E[g] = (Σ_f g f) / L^C，
    全程 ℚ 代数，不依赖概率库（概率库版本另文）。

    证法（指示变量，与 SharpFive 同层）：
      1. 互异键数 D = Σ_k I_k，I_k = [键 k 被选中]；碰撞数 X = C − D，
         故 Var[X] = Var[D]（方差平移不变）。
      2. E[I_k] = 1 − (1 − 1/L)^C（SharpFive 已证）。
      3. 成对（k ≠ j）：E[I_k·I_j] = 1 − 2(1 − 1/L)^C + (1 − 2/L)^C。
         容斥：两个键都命中的放置数 h 满足 h + 2(L−1)^C = L^C + (L−2)^C。
      4. D² = Σ_k Σ_j I_k·I_j；对角 I_k² = I_k，反对角为常数，
         E[D²] = L·p + L·(L−1)·w，其中 p = 1 − (1−1/L)^C，w = 1 − 2(1−1/L)^C + (1−2/L)^C。
      5. 主定理（强形式闭式）：
         Var[碰撞数] = L·p + L·(L−1)·(1 − 2p + r) − (L·p)²，
         其中 p = 1 − (1 − 1/L)^C、r = (1 − 2/L)^C。
      6. 退化：L = 1 时 Var = 0。
    0 sorry。-/

import SharpFive

open SuLaws.SharpFive
open Finset

namespace SuLaws.SharpSeven

set_option maxHeartbeats 1000000

/-! ## 一、方差定义与平移不变性 -/

/-- 方差：Var[g] = E[g²] − (E[g])²（ℚ 上的组合定义）。 -/
def variance (L C : ℕ) (g : Placement L C → ℕ) : ℚ :=
  expectedValue L C (fun f => (g f) ^ 2) - (expectedValue L C g) ^ 2

/-- 常函数的期望 = 常数本身。 -/
lemma expectedValue_const (L C : ℕ) (hL : 0 < L) (c : ℕ) :
    expectedValue L C (fun _ : Placement L C => c) = c := by
  simp only [expectedValue]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  rw [← Nat.cast_pow]
  field_simp [show (((L ^ C : ℕ) : ℚ)) ≠ 0 by exact_mod_cast (pow_ne_zero C (ne_of_gt hL))]
  try ring

/-- 常函数的方差为 0。 -/
lemma variance_const (L C : ℕ) (hL : 0 < L) (c : ℕ) :
    variance L C (fun _ : Placement L C => c) = 0 := by
  unfold variance
  rw [expectedValue_const L C hL (c ^ 2), expectedValue_const L C hL c]
  rw [Nat.cast_pow]
  ring

/-- 互异键数不超过位置数。 -/
theorem distinctCount_le (L C : ℕ) (f : Placement L C) : distinctCount L C f ≤ C := by
  dsimp [distinctCount]
  simpa [Finset.card_univ] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C))) (f := f))

/-- 方差平移不变：g f ≤ C 时 Var[C − g] = Var[g]。
    即 E[(C−g)²] − E[C−g]² = E[g²] − E[g]²，展开后是纯环等式。 -/
theorem variance_sub_const (L C : ℕ) (hL : 0 < L) (g : Placement L C → ℕ)
    (hg : ∀ f : Placement L C, g f ≤ C) :
    variance L C (fun f => C - g f) = variance L C g := by
  unfold variance
  have hne : (((L ^ C : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast (pow_ne_zero C (ne_of_gt hL))
  have hE : expectedValue L C (fun f => C - g f) = (C : ℚ) - expectedValue L C g := by
    simp only [expectedValue]
    have hnum : (∑ f : Placement L C, (((C - g f : ℕ) : ℕ) : ℚ)) =
        (C : ℚ) * (L ^ C : ℚ) - (∑ f : Placement L C, (g f : ℚ)) := by
      calc
        (∑ f : Placement L C, (((C - g f : ℕ) : ℕ) : ℚ))
            = ∑ f : Placement L C, ((C : ℚ) - (g f : ℚ)) := by
              apply Finset.sum_congr rfl
              intro f hf
              exact Nat.cast_sub (hg f)
        _ = (∑ f : Placement L C, (C : ℚ)) - (∑ f : Placement L C, (g f : ℚ)) := by
              exact Finset.sum_sub_distrib (s := (Finset.univ : Finset (Placement L C)))
                (f := fun _ : Placement L C => (C : ℚ))
                (g := fun f : Placement L C => (g f : ℚ))
        _ = (C : ℚ) * (L ^ C : ℚ) - (∑ f : Placement L C, (g f : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, Fintype.card_fin]
              rw [Nat.cast_pow]
              ring
    rw [hnum]
    rw [← Nat.cast_pow]
    field_simp [hne]
  have hE2 : expectedValue L C (fun f => (C - g f) ^ 2) =
      (C : ℚ) ^ 2 - 2 * (C : ℚ) * expectedValue L C g + expectedValue L C (fun f => (g f) ^ 2) := by
    simp only [expectedValue]
    have hnum : (∑ f : Placement L C, ((((C - g f : ℕ) ^ 2 : ℕ) : ℕ) : ℚ)) =
        (C : ℚ) ^ 2 * (L ^ C : ℚ) - 2 * (C : ℚ) * (∑ f : Placement L C, (g f : ℚ))
          + (∑ f : Placement L C, (((g f : ℕ) ^ 2 : ℕ) : ℚ)) := by
      calc
        (∑ f : Placement L C, ((((C - g f : ℕ) ^ 2 : ℕ) : ℕ) : ℚ))
            = ∑ f : Placement L C, ((C : ℚ) ^ 2 - 2 * (C : ℚ) * (g f : ℚ) + (g f : ℚ) ^ 2) := by
              apply Finset.sum_congr rfl
              intro f hf
              rw [Nat.cast_pow, Nat.cast_sub (hg f)]
              ring
        _ = (∑ f : Placement L C, (C : ℚ) ^ 2) - (∑ f : Placement L C, 2 * (C : ℚ) * (g f : ℚ))
              + (∑ f : Placement L C, (g f : ℚ) ^ 2) := by
              rw [Finset.sum_add_distrib]
              rw [Finset.sum_sub_distrib]
        _ = (C : ℚ) ^ 2 * (L ^ C : ℚ) - 2 * (C : ℚ) * (∑ f : Placement L C, (g f : ℚ))
              + (∑ f : Placement L C, (g f : ℚ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, Fintype.card_fin]
              rw [Nat.cast_pow]
              rw [← Finset.mul_sum]
              ring
        _ = (C : ℚ) ^ 2 * (L ^ C : ℚ) - 2 * (C : ℚ) * (∑ f : Placement L C, (g f : ℚ))
              + (∑ f : Placement L C, (((g f : ℕ) ^ 2 : ℕ) : ℚ)) := by
              congr 2
    rw [hnum]
    rw [← Nat.cast_pow]
    field_simp [hne]
  rw [hE, hE2]
  ring

/-- 碰撞数方差 = 互异键数方差（X = C − D，平移不变）。 -/
theorem collisions_variance_eq_distinct_variance (L C : ℕ) (hL : 1 < L) :
    variance L C (fun f => collisions L C f) = variance L C (fun f => distinctCount L C f) := by
  dsimp [collisions]
  exact variance_sub_const L C (lt_trans Nat.zero_lt_one hL) (fun f => distinctCount L C f)
    (fun f => distinctCount_le L C f)

/-! ## 二、成对计数：两个键都命中 -/

/-- 双避计数：键 k、j 都未选中的放置数 = (L−2)^C。
    每个位置避开 k 和 j，有 L−2 个选择。 -/
theorem count_avoid_pair (L C : ℕ) (k j : Fin L) (hkj : k ≠ j) :
    (Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k ∧ f p ≠ j)).card = (L - 2) ^ C := by
  classical
  let e : {f : Placement L C // ∀ p : Fin C, f p ≠ k ∧ f p ≠ j} ≃
      (Fin C → {x : Fin L // x ≠ k ∧ x ≠ j}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin C => Fin L) (p := fun (_ : Fin C) (x : Fin L) => x ≠ k ∧ x ≠ j)
  calc
    (Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k ∧ f p ≠ j)).card
        = Fintype.card {f : Placement L C // ∀ p : Fin C, f p ≠ k ∧ f p ≠ j} := by
          rw [Fintype.card_subtype]
    _ = Fintype.card (Fin C → {x : Fin L // x ≠ k ∧ x ≠ j}) := by
          exact Fintype.card_congr e
    _ = (Fintype.card {x : Fin L // x ≠ k ∧ x ≠ j}) ^ C := by
          rw [Fintype.card_pi_const]
    _ = (L - 2) ^ C := by
          congr 1
          rw [Fintype.card_subtype]
          rw [show Finset.univ.filter (fun x : Fin L => x ≠ k ∧ x ≠ j) = (Finset.univ.erase k).erase j by
            ext x
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
            constructor
            · intro h
              exact ⟨h.2, h.1, trivial⟩
            · intro h
              exact ⟨h.2.1, h.1⟩]
          rw [Finset.card_erase_of_mem (show j ∈ (Finset.univ : Finset (Fin L)).erase k by
            exact Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩)]
          rw [Finset.card_erase_of_mem (Finset.mem_univ k)]
          rw [Finset.card_univ, Fintype.card_fin]
          omega

/-- 成对命中计数（容斥）：k、j 都至少被选中一次的放置数 h 满足
    h + 2·(L−1)^C = L^C + (L−2)^C。
    推导：h + |避k ∪ 避j| = L^C（补集划分），|避k ∪ 避j| + (L−2)^C = 2·(L−1)^C（容斥）。 -/
theorem count_hit_pair (L C : ℕ) (hL : 1 < L) (k j : Fin L) (hkj : k ≠ j) :
    (Finset.univ.filter (fun f : Placement L C => (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j))).card
        + 2 * (L - 1) ^ C = L ^ C + (L - 2) ^ C := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun f : Placement L C => (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j)))
      (Finset.univ.filter (fun f : Placement L C => (∀ p : Fin C, f p ≠ k) ∨ (∀ p : Fin C, f p ≠ j))) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rcases (Finset.mem_filter.mp hf1).2 with ⟨⟨pk, hpk⟩, ⟨pj, hpj⟩⟩
    rcases (Finset.mem_filter.mp hf2).2 with (hkA | hjB)
    · exact hkA pk hpk
    · exact hjB pj hpj
  have hunion : Finset.univ.filter (fun f : Placement L C => (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j)) ∪
      Finset.univ.filter (fun f : Placement L C => (∀ p : Fin C, f p ≠ k) ∨ (∀ p : Fin C, f p ≠ j)) =
      (Finset.univ : Finset (Placement L C)) := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [iff_true]
    by_cases h : (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j)
    · exact Or.inl h
    · have hnot : (∀ p : Fin C, f p ≠ k) ∨ (∀ p : Fin C, f p ≠ j) := by
        have hna : ¬ (∃ p : Fin C, f p = k) ∨ ¬ (∃ p : Fin C, f p = j) := by
          exact (not_and_or.mp h)
        rcases hna with (hnk | hnj)
        · left
          intro p hpk
          exact hnk ⟨p, hpk⟩
        · right
          intro p hpj
          exact hnj ⟨p, hpj⟩
      exact Or.inr hnot
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  rw [show (Finset.univ : Finset (Placement L C)).card = L ^ C by simp] at hcard
  have hor : (Finset.univ.filter (fun f : Placement L C => (∀ p : Fin C, f p ≠ k) ∨ (∀ p : Fin C, f p ≠ j))).card
      + (L - 2) ^ C = 2 * (L - 1) ^ C := by
    rw [show Finset.univ.filter (fun f : Placement L C => (∀ p : Fin C, f p ≠ k) ∨ (∀ p : Fin C, f p ≠ j)) =
        Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k) ∪
          Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ j) by
      ext f
      simp]
    have hcu := Finset.card_union_add_card_inter
      (s := Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k))
      (t := Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ j))
    have hcap : Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k) ∩
        Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ j) =
        Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k ∧ f p ≠ j) := by
      ext f
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h p
        exact ⟨h.1 p, h.2 p⟩
      · intro h
        exact ⟨fun p => (h p).1, fun p => (h p).2⟩
    rw [hcap] at hcu
    rw [count_avoid L C k, count_avoid L C j, count_avoid_pair L C k j hkj] at hcu
    omega
  omega

/-! ## 三、成对期望与指示平方 -/

/-- 指示平方 = 指示（0、1 值）。 -/
theorem indicator_sq (L C : ℕ) (f : Placement L C) (k : Fin L) :
    indicator L C f k * indicator L C f k = indicator L C f k := by
  dsimp [indicator]
  by_cases h : ∃ p : Fin C, f p = k <;> simp [h]

/-- E[I_k²] = E[I_k]。 -/
theorem indicator_sq_expectation (L C : ℕ) (k : Fin L) :
    expectedValue L C (fun f => indicator L C f k * indicator L C f k) =
      expectedValue L C (fun f => indicator L C f k) := by
  simp only [expectedValue]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  exact_mod_cast (indicator_sq L C f k)

/-- **成对期望**：k ≠ j 时 E[I_k·I_j] = 1 − 2(1 − 1/L)^C + (1 − 2/L)^C。
    计数面（count_hit_pair）换成 ℚ，再用 (L−1)/L = 1−1/L、(L−2)/L = 1−2/L。 -/
theorem indicator_pair_expectation (L C : ℕ) (hL : 1 < L) (k j : Fin L) (hkj : k ≠ j) :
    expectedValue L C (fun f => indicator L C f k * indicator L C f j) =
      1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C := by
  classical
  dsimp [expectedValue, indicator]
  have hsumNat : (∑ f : Placement L C, ((if ∃ p : Fin C, f p = k then 1 else 0 : ℕ) * (if ∃ p : Fin C, f p = j then 1 else 0 : ℕ))) =
      (Finset.univ.filter (fun f : Placement L C => (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j))).card := by
    rw [show (∑ f : Placement L C, ((if ∃ p : Fin C, f p = k then 1 else 0 : ℕ) * (if ∃ p : Fin C, f p = j then 1 else 0 : ℕ))) =
        (∑ f : Placement L C, (if (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j) then 1 else 0 : ℕ)) by
      apply Finset.sum_congr rfl
      intro f hf
      by_cases hk : ∃ p : Fin C, f p = k <;> by_cases hj : ∃ p : Fin C, f p = j <;> simp [hk, hj]]
    exact Finset.sum_boole
      (fun f : Placement L C => (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j))
      (Finset.univ : Finset (Placement L C))
  have hsum : (∑ f : Placement L C, ((((if ∃ p : Fin C, f p = k then 1 else 0 : ℕ) * (if ∃ p : Fin C, f p = j then 1 else 0 : ℕ)) : ℕ) : ℚ))
      + 2 * (((L - 1 : ℕ) ^ C : ℕ) : ℚ) = (((L ^ C : ℕ) : ℚ)) + (((L - 2 : ℕ) ^ C : ℕ) : ℚ) := by
    have hcard := count_hit_pair L C hL k j hkj
    have hc : (((Finset.univ.filter (fun f : Placement L C => (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j))).card : ℕ) : ℚ)
        + 2 * (((L - 1 : ℕ) ^ C : ℕ) : ℚ) = (((L ^ C : ℕ) : ℚ)) + (((L - 2 : ℕ) ^ C : ℕ) : ℚ) := by
      exact_mod_cast hcard
    have hsumQ : (∑ f : Placement L C, ((((if ∃ p : Fin C, f p = k then 1 else 0 : ℕ) * (if ∃ p : Fin C, f p = j then 1 else 0 : ℕ)) : ℕ) : ℚ)) =
        (((Finset.univ.filter (fun f : Placement L C => (∃ p : Fin C, f p = k) ∧ (∃ p : Fin C, f p = j))).card : ℕ) : ℚ) := by
      exact_mod_cast hsumNat
    rw [hsumQ]
    exact hc
  have hS : (∑ f : Placement L C, ((((if ∃ p : Fin C, f p = k then 1 else 0 : ℕ) * (if ∃ p : Fin C, f p = j then 1 else 0 : ℕ)) : ℕ) : ℚ)) =
      (((L ^ C : ℕ) : ℚ)) + (((L - 2 : ℕ) ^ C : ℕ) : ℚ) - 2 * (((L - 1 : ℕ) ^ C : ℕ) : ℚ) := by
    linarith
  rw [hS]
  have hpowne : (((L ^ C : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast (pow_ne_zero C (ne_of_gt (lt_trans Nat.zero_lt_one hL)))
  have hq0 : (((L ^ C : ℕ) : ℚ)) / (((L ^ C : ℕ) : ℚ)) = 1 := by
    exact div_self hpowne
  have hq1 : (((L - 1 : ℕ) ^ C : ℕ) : ℚ) / (((L ^ C : ℕ) : ℚ)) = (1 - 1 / (L : ℚ)) ^ C := by
    rw [Nat.cast_pow, Nat.cast_pow, ← div_pow]
    rw [show (((L - 1 : ℕ) : ℚ) / ((L : ℕ) : ℚ)) = 1 - 1 / (L : ℚ) by
      rw [show (((L - 1 : ℕ) : ℚ)) = (L : ℚ) - 1 by exact Nat.cast_sub (by omega : 1 ≤ L)]
      field_simp [show (L : ℚ) ≠ 0 by exact_mod_cast (ne_of_gt (lt_trans Nat.zero_lt_one hL))]
      try ring]
  have hq2 : (((L - 2 : ℕ) ^ C : ℕ) : ℚ) / (((L ^ C : ℕ) : ℚ)) = (1 - 2 / (L : ℚ)) ^ C := by
    rw [Nat.cast_pow, Nat.cast_pow, ← div_pow]
    rw [show (((L - 2 : ℕ) : ℚ) / ((L : ℕ) : ℚ)) = 1 - 2 / (L : ℚ) by
      rw [show (((L - 2 : ℕ) : ℚ)) = (L : ℚ) - 2 by exact Nat.cast_sub (by omega : 2 ≤ L)]
      field_simp [show (L : ℚ) ≠ 0 by exact_mod_cast (ne_of_gt (lt_trans Nat.zero_lt_one hL))]
      try ring]
  rw [← Nat.cast_pow]
  rw [sub_div]
  rw [add_div]
  rw [hq0]
  rw [hq2]
  have hmul : (2 * (((L - 1 : ℕ) ^ C : ℕ) : ℚ)) / (((L ^ C : ℕ) : ℚ)) =
      2 * ((((L - 1 : ℕ) ^ C : ℕ) : ℚ) / (((L ^ C : ℕ) : ℚ))) := by
    field_simp [hpowne]
    try ring
  rw [hmul, hq1]
  ring

/-! ## 四、二阶矩与方差主定理 -/

/-- 期望的有限和线性性：E[Σ_k g k] = Σ_k E[g k]（ℚ）。 -/
lemma expectedValue_sum (L C : ℕ) (g : Fin L → Placement L C → ℕ) :
    expectedValue L C (fun f => ∑ k : Fin L, g k f) = ∑ k : Fin L, expectedValue L C (fun f => g k f) := by
  simp only [expectedValue]
  have hnum : (∑ f : Placement L C, (((∑ k : Fin L, g k f) : ℕ) : ℚ)) =
      ∑ k : Fin L, ∑ f : Placement L C, (g k f : ℚ) := by
    calc
      (∑ f : Placement L C, (((∑ k : Fin L, g k f) : ℕ) : ℚ))
          = ∑ f : Placement L C, (∑ k : Fin L, (g k f : ℚ)) := by
            apply Finset.sum_congr rfl
            intro f hf
            push_cast
            rfl
      _ = ∑ k : Fin L, ∑ f : Placement L C, (g k f : ℚ) := by
            rw [Finset.sum_comm]
  rw [hnum]
  rw [Finset.sum_div]

/-- 互异键数的二阶矩（核心恒等式）：E[D²] = L·p + L·(L−1)·w，
    p = 1 − (1−1/L)^C（单键命中概率），w = 1 − 2(1−1/L)^C + (1−2/L)^C（双键同命中概率）。
    结构：D² = (Σ_k I_k)² = Σ_k Σ_j I_k·I_j；对角 j=k 用 I_k² = I_k，反对角 k≠j 用成对期望。 -/
theorem distinct_second_moment (L C : ℕ) (hL : 1 < L) :
    expectedValue L C (fun f => (distinctCount L C f) ^ 2) =
      (L : ℚ) * (1 - (1 - 1 / (L : ℚ)) ^ C)
        + (L : ℚ) * ((L : ℚ) - 1) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C) := by
  classical
  have hLpos : 0 < L := lt_trans Nat.zero_lt_one hL
  calc
    expectedValue L C (fun f => (distinctCount L C f) ^ 2)
        = expectedValue L C (fun f => (∑ k : Fin L, indicator L C f k) * (∑ k : Fin L, indicator L C f k)) := by
            simp only [expectedValue]
            congr 1
            apply Finset.sum_congr rfl
            intro f hf
            rw [distinct_eq_sum_indicator, sq]
    _ = expectedValue L C (fun f => ∑ k : Fin L, ∑ j : Fin L, indicator L C f k * indicator L C f j) := by
            simp only [expectedValue]
            congr 1
            apply Finset.sum_congr rfl
            intro f hf
            rw [Finset.sum_mul_sum]
    _ = ∑ k : Fin L, ∑ j : Fin L, expectedValue L C (fun f => indicator L C f k * indicator L C f j) := by
            rw [expectedValue_sum L C (fun k : Fin L => fun f : Placement L C => ∑ j : Fin L, indicator L C f k * indicator L C f j)]
            apply Finset.sum_congr rfl
            intro k _hk
            rw [expectedValue_sum L C (fun j : Fin L => fun f : Placement L C => indicator L C f k * indicator L C f j)]
    _ = (∑ k : Fin L, expectedValue L C (fun f => indicator L C f k * indicator L C f k))
          + (∑ k : Fin L, ∑ j ∈ (Finset.univ.erase k), expectedValue L C (fun f => indicator L C f k * indicator L C f j)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k _hk
            conv_lhs =>
              rw [show (Finset.univ : Finset (Fin L)) = insert k (Finset.univ.erase k) by
                ext x
                by_cases hx : x = k <;> simp [hx]]
            rw [Finset.sum_insert (by simp [Finset.mem_erase])]
    _ = (L : ℚ) * (1 - (1 - 1 / (L : ℚ)) ^ C)
          + (L : ℚ) * ((L : ℚ) - 1) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C) := by
            rw [show (∑ k : Fin L, expectedValue L C (fun f => indicator L C f k * indicator L C f k)) =
                (L : ℚ) * (1 - (1 - 1 / (L : ℚ)) ^ C) by
              have hdiag : (∑ k : Fin L, expectedValue L C (fun f => indicator L C f k * indicator L C f k)) =
                  ∑ k : Fin L, (1 - (1 - 1 / (L : ℚ)) ^ C) := by
                apply Finset.sum_congr rfl
                intro k _hk
                rw [indicator_sq_expectation L C k, indicator_expectation L C hLpos k]
              rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
            rw [show (∑ k : Fin L, ∑ j ∈ (Finset.univ.erase k), expectedValue L C (fun f => indicator L C f k * indicator L C f j)) =
                (L : ℚ) * ((L : ℚ) - 1) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C) by
              calc
                (∑ k : Fin L, ∑ j ∈ (Finset.univ.erase k), expectedValue L C (fun f => indicator L C f k * indicator L C f j))
                    = ∑ k : Fin L, ∑ j ∈ (Finset.univ.erase k), (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C) := by
                      apply Finset.sum_congr rfl
                      intro k _hk
                      apply Finset.sum_congr rfl
                      intro j hj
                      rcases Finset.mem_erase.mp hj with ⟨hjk, _⟩
                      exact indicator_pair_expectation L C hL k j hjk.symm
                _ = ∑ k : Fin L, (((Finset.univ.erase k).card : ℚ) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C)) := by
                      apply Finset.sum_congr rfl
                      intro k _hk
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ = ∑ k : Fin L, (((L - 1 : ℕ) : ℚ) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C)) := by
                      apply Finset.sum_congr rfl
                      intro k _hk
                      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
                _ = (L : ℚ) * (((L - 1 : ℕ) : ℚ) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C)) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ = (L : ℚ) * ((L : ℚ) - 1) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C) := by
                      rw [show ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 by exact Nat.cast_sub (by omega : 1 ≤ L)]
                      ring]

/-- **互异键数方差**：Var[D] = L·p + L·(L−1)·(1 − 2p + r) − (L·p)²，
    p = 1 − (1 − 1/L)^C、r = (1 − 2/L)^C。 -/
theorem distinct_variance (L C : ℕ) (hL : 1 < L) :
    variance L C (fun f => distinctCount L C f) =
      (L : ℚ) * (1 - (1 - 1 / (L : ℚ)) ^ C)
        + (L : ℚ) * ((L : ℚ) - 1) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C)
        - ((L : ℚ) * (1 - (1 - 1 / (L : ℚ)) ^ C)) ^ 2 := by
  unfold variance
  rw [distinct_second_moment L C hL, distinct_expectation L C (lt_trans Nat.zero_lt_one hL)]

/-- **碰撞数方差（强形式闭式，ℚ）**：
    Var[碰撞数] = L·p + L·(L−1)·(1 − 2p + r) − (L·p)²，
    其中 p = 1 − (1 − 1/L)^C、r = (1 − 2/L)^C。
    （Var[碰撞数] = Var[互异数]，碰撞数 = C − 互异数，平移不变。） -/
theorem collisions_variance (L C : ℕ) (hL : 1 < L) :
    variance L C (fun f => collisions L C f) =
      (L : ℚ) * (1 - (1 - 1 / (L : ℚ)) ^ C)
        + (L : ℚ) * ((L : ℚ) - 1) * (1 - 2 * (1 - 1 / (L : ℚ)) ^ C + (1 - 2 / (L : ℚ)) ^ C)
        - ((L : ℚ) * (1 - (1 - 1 / (L : ℚ)) ^ C)) ^ 2 := by
  rw [collisions_variance_eq_distinct_variance L C hL]
  exact distinct_variance L C hL

/-! ## 五、单键退化与数值验算 -/

/-- 单键退化：L = 1 时碰撞数 = C − 1（C > 0）或 0（C = 0），是常数，方差为 0。 -/
theorem collisions_variance_one (C : ℕ) :
    variance 1 C (fun f => collisions 1 C f) = 0 := by
  by_cases hC : C = 0
  · subst C
    have hcol : ∀ f : Placement 1 0, collisions 1 0 f = 0 := by
      intro f
      simp [collisions, distinctCount]
    rw [show (fun f : Placement 1 0 => collisions 1 0 f) = (fun _ : Placement 1 0 => (0 : ℕ)) by
      funext f
      exact hcol f]
    exact variance_const 1 0 Nat.zero_lt_one 0
  · have hCpos : 0 < C := Nat.pos_of_ne_zero hC
    have hdist : ∀ f : Placement 1 C, distinctCount 1 C f = 1 := by
      intro f
      dsimp [distinctCount]
      have hcardle : (Finset.univ.image f).card ≤ 1 := by
        calc
          (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin 1)).card := by
            exact Finset.card_le_card (Finset.subset_univ (s := Finset.univ.image f))
          _ = 1 := by simp
      have hnonempty : (Finset.univ.image f).Nonempty := by
        refine ⟨f ⟨0, hCpos⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨⟨0, hCpos⟩, Finset.mem_univ _, rfl⟩
      have hcardpos : 0 < (Finset.univ.image f).card := by
        exact Finset.card_pos.mpr hnonempty
      omega
    have hcol : ∀ f : Placement 1 C, collisions 1 C f = C - 1 := by
      intro f
      dsimp [collisions]
      rw [hdist f]
    rw [show (fun f : Placement 1 C => collisions 1 C f) = (fun _ : Placement 1 C => C - 1) by
      funext f
      exact hcol f]
    exact variance_const 1 C Nat.zero_lt_one (C - 1)

-- 数值验算：L=2、C=2 时碰撞数 ∈ {0,1,1,0}，Var = 1/4。
example : variance 2 2 (fun f => collisions 2 2 f) = (1 / 4 : ℚ) := by
  rw [collisions_variance 2 2 (by norm_num : 1 < 2)]
  norm_num

-- 数值验算：L=3、C=2 时 9 种放置，碰撞数 3 个 1、6 个 0，Var = 2/9。
example : variance 3 2 (fun f => collisions 3 2 f) = (2 / 9 : ℚ) := by
  rw [collisions_variance 3 2 (by norm_num : 1 < 3)]
  norm_num

end SuLaws.SharpSeven
