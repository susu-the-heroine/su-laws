/- 苏氏三守恒 · 尖形式五：球入盒碰撞期望与方差（2026-12-12，苏苏侠）
   模型：L 个键（Fin L）、预算 C 个位置；一次放置 = 函数 f : Fin C → Fin L，
   每个位置独立均匀选键，共 L^C 种等可能放置。碰撞数 = C - 互异键数。
   本文件证明（有限均匀分布，期望 = 归一化计数，不依赖 MeasureTheory 概率库；
   概率库版本留作后续，不写 sorry）：
     1. 指示可加性：互异键数 = Σ_k I_k，I_k = [键 k 被某位置选中]
     2. 计数：避开 k 的放置数 = (L-1)^C，命中 k 的放置数 = L^C - (L-1)^C
     3. E[I_k] = 1 - (1 - 1/L)^C（补集计数）
     4. E[互异键数] = L·(1 - (1 - 1/L)^C)（指示线性性）
     5. E[碰撞数] = C - L + L·(1 - 1/L)^C -/

import Mathlib

open Finset

namespace SuLaws.SharpFive

/-- 一次放置：C 个位置各自选一个键。 -/
abbrev Placement (L C : ℕ) := Fin C → Fin L

/-- 互异键数：被选中的键的个数。 -/
def distinctCount (L C : ℕ) (f : Placement L C) : ℕ :=
  (Finset.univ.image f).card

/-- 碰撞数 = 位置数 - 互异键数。 -/
def collisions (L C : ℕ) (f : Placement L C) : ℕ :=
  C - distinctCount L C f

/-- 指示变量：键 k 被至少一个位置选中。 -/
def indicator (L C : ℕ) (f : Placement L C) (k : Fin L) : ℕ :=
  if ∃ p : Fin C, f p = k then 1 else 0

/-- 指示可加性：互异键数 = Σ_k I_k。 -/
theorem distinct_eq_sum_indicator (L C : ℕ) (f : Placement L C) :
    distinctCount L C f = ∑ k : Fin L, indicator L C f k := by
  classical
  dsimp [distinctCount, indicator]
  rw [show (∑ k : Fin L, (if ∃ p : Fin C, f p = k then 1 else 0 : ℕ)) =
      (Finset.univ.filter (fun k : Fin L => ∃ p : Fin C, f p = k)).card by
    exact Finset.sum_boole (fun k : Fin L => ∃ p : Fin C, f p = k) (Finset.univ : Finset (Fin L))]
  congr 1
  ext k
  simp

/-- 补集计数：不含键 k 的放置数 = (L-1)^C。
    每个位置避开 k 有 L-1 个选择，C 个位置独立（subtypePiEquivPi + card_pi）。 -/
theorem count_avoid (L C : ℕ) (k : Fin L) :
    (Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k)).card = (L - 1) ^ C := by
  classical
  let e : {f : Placement L C // ∀ p : Fin C, f p ≠ k} ≃
      (Fin C → {x : Fin L // x ≠ k}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin C => Fin L) (p := fun (_ : Fin C) (x : Fin L) => x ≠ k)
  calc
    (Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k)).card
        = Fintype.card {f : Placement L C // ∀ p : Fin C, f p ≠ k} := by
          rw [Fintype.card_subtype]
    _ = Fintype.card (Fin C → {x : Fin L // x ≠ k}) := by
          exact Fintype.card_congr e
    _ = (Fintype.card {x : Fin L // x ≠ k}) ^ C := by
          rw [Fintype.card_pi_const]
    _ = (L - 1) ^ C := by
          congr 1
          rw [Fintype.card_subtype]
          rw [show Finset.univ.filter (fun x : Fin L => x ≠ k) = Finset.univ.erase k by
            ext x
            simp]
          rw [Finset.card_erase_of_mem (Finset.mem_univ k)]
          simp

/-- 命中计数：恰好命中键 k 的放置数 = L^C - (L-1)^C（命中与避开两集划分全集）。 -/
theorem count_hit (L C : ℕ) (k : Fin L) :
    (Finset.univ.filter (fun f : Placement L C => ∃ p : Fin C, f p = k)).card =
      L ^ C - (L - 1) ^ C := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun f : Placement L C => ∃ p : Fin C, f p = k))
      (Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rcases (Finset.mem_filter.mp hf1).2 with ⟨p, hpk⟩
    exact ((Finset.mem_filter.mp hf2).2 p) hpk
  have hunion : Finset.univ.filter (fun f : Placement L C => ∃ p : Fin C, f p = k) ∪
      Finset.univ.filter (fun f : Placement L C => ∀ p : Fin C, f p ≠ k) =
      (Finset.univ : Finset (Placement L C)) := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [iff_true]
    by_cases h : ∃ p : Fin C, f p = k
    · exact Or.inl h
    · exact Or.inr (fun p hpk => h ⟨p, hpk⟩)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  have htotal : (Finset.univ : Finset (Placement L C)).card = L ^ C := by
    simp
  rw [htotal] at hcard
  have havoid := count_avoid L C k
  omega

/-- 有限均匀期望：每个放置等概率 1/L^C，g 的期望 = 归一化计数。 -/
def expectedValue (L C : ℕ) (g : Placement L C → ℕ) : ℚ :=
  (∑ f : Placement L C, (g f : ℚ)) / (L ^ C : ℚ)

/-- E[I_k] = P[k 被选中] = 1 - (1 - 1/L)^C（补集计数 + 有理代数）。 -/
theorem indicator_expectation (L C : ℕ) (hL : 0 < L) (k : Fin L) :
    expectedValue L C (fun f => indicator L C f k) = 1 - (1 - 1 / (L : ℚ)) ^ C := by
  classical
  dsimp [expectedValue, indicator]
  have hsumNat : (∑ f : Placement L C, (if ∃ p : Fin C, f p = k then 1 else 0 : ℕ)) =
      L ^ C - (L - 1) ^ C := by
    rw [Finset.sum_boole]
    exact count_hit L C k
  have hsum : (∑ f : Placement L C, ((if ∃ p : Fin C, f p = k then 1 else 0 : ℕ) : ℚ)) =
      ((L ^ C - (L - 1) ^ C : ℕ) : ℚ) := by
    exact_mod_cast hsumNat
  rw [hsum]
  have hpowne : (L ^ C : ℚ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero C (ne_of_gt hL))
  have hle : (L - 1) ^ C ≤ L ^ C := by
    exact pow_le_pow_left (Nat.sub_le L 1) C
  rw [Nat.cast_sub hle]
  have hone : (1 : ℚ) - 1 / (L : ℚ) = ((L - 1 : ℕ) : ℚ) / (L : ℚ) := by
    rw [show ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 by exact Nat.cast_sub (by omega : 1 ≤ L)]
    field_simp [show (L : ℚ) ≠ 0 by exact_mod_cast (ne_of_gt hL)]
    try ring
  rw [hone]
  rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow]
  field_simp [hpowne]
  try ring

/-- 互异键数期望：E[互异键数] = L·(1 - (1 - 1/L)^C)。 -/
theorem distinct_expectation (L C : ℕ) (hL : 0 < L) :
    expectedValue L C (fun f => distinctCount L C f) = L * (1 - (1 - 1 / (L : ℚ)) ^ C) := by
  classical
  dsimp [expectedValue]
  have hsum : (∑ f : Placement L C, (distinctCount L C f : ℚ)) =
      L * ((L ^ C - (L - 1) ^ C : ℕ) : ℚ) := by
    calc
      (∑ f : Placement L C, (distinctCount L C f : ℚ))
          = ∑ f : Placement L C, (∑ k : Fin L, (indicator L C f k : ℚ)) := by
            apply Finset.sum_congr rfl
            intro f hf
            exact_mod_cast (distinct_eq_sum_indicator L C f)
      _ = ∑ k : Fin L, ∑ f : Placement L C, (indicator L C f k : ℚ) := by
            rw [Finset.sum_comm]
      _ = ∑ k : Fin L, ((L ^ C - (L - 1) ^ C : ℕ) : ℚ) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hnat : (∑ f : Placement L C, indicator L C f k) = L ^ C - (L - 1) ^ C := by
              dsimp [indicator]
              rw [Finset.sum_boole]
              exact count_hit L C k
            exact_mod_cast hnat
      _ = L * ((L ^ C - (L - 1) ^ C : ℕ) : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hpowne : (L ^ C : ℚ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero C (ne_of_gt hL))
  have hle : (L - 1) ^ C ≤ L ^ C := by
    exact pow_le_pow_left (Nat.sub_le L 1) C
  rw [Nat.cast_sub hle]
  have hone : (1 : ℚ) - 1 / (L : ℚ) = ((L - 1 : ℕ) : ℚ) / (L : ℚ) := by
    rw [show ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 by exact Nat.cast_sub (by omega : 1 ≤ L)]
    field_simp [show (L : ℚ) ≠ 0 by exact_mod_cast (ne_of_gt hL)]
    try ring
  rw [hone]
  rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow]
  field_simp [hpowne]
  try ring

/-- 碰撞数期望：E[碰撞数] = C − L + L·(1 − 1/L)^C（ℚ 形式；C > L 时 C−L 为负，ℚ 下仍然成立）。
    注：这里 (1 − 1/L)^C 不包在 1−(…) 里——E[互异] = L(1−(1−1/L)^C)，碰撞 = C − E[互异]。 -/
theorem collisions_expectation (L C : ℕ) (hL : 0 < L) :
    expectedValue L C (fun f => collisions L C f) =
      (C : ℚ) - (L : ℚ) + (L : ℚ) * (1 - 1 / (L : ℚ)) ^ C := by
  classical
  dsimp [expectedValue, collisions]
  have hdist_le : ∀ f : Placement L C, distinctCount L C f ≤ C := by
    intro f
    dsimp [distinctCount]
    simpa [Finset.card_univ] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C))) (f := f))
  have hsub : (∑ f : Placement L C, ((C : ℚ) - (distinctCount L C f : ℚ))) =
      (∑ f : Placement L C, (C : ℚ)) - (∑ f : Placement L C, (distinctCount L C f : ℚ)) := by
    exact Finset.sum_sub_distrib (s := (Finset.univ : Finset (Placement L C)))
      (f := fun _ : Placement L C => (C : ℚ))
      (g := fun f : Placement L C => (distinctCount L C f : ℚ))
  have hsum : (∑ f : Placement L C, ((C - distinctCount L C f : ℕ) : ℚ)) =
      (C : ℚ) * (L ^ C : ℚ) - (∑ f : Placement L C, (distinctCount L C f : ℚ)) := by
    calc
      (∑ f : Placement L C, ((C - distinctCount L C f : ℕ) : ℚ))
          = ∑ f : Placement L C, ((C : ℚ) - (distinctCount L C f : ℚ)) := by
            apply Finset.sum_congr rfl
            intro f hf
            exact Nat.cast_sub (hdist_le f)
      _ = (∑ f : Placement L C, (C : ℚ)) - (∑ f : Placement L C, (distinctCount L C f : ℚ)) := hsub
      _ = (C : ℚ) * (L ^ C : ℚ) - (∑ f : Placement L C, (distinctCount L C f : ℚ)) := by
            rw [Finset.sum_const, Finset.card_univ]
            simp
            ring
  have hd := distinct_expectation L C hL
  dsimp [expectedValue] at hd
  have hpowne : (L ^ C : ℚ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero C (ne_of_gt hL))
  have hSdiv : (∑ f : Placement L C, (distinctCount L C f : ℚ)) / (L ^ C : ℚ) =
      L * (1 - (1 - 1 / (L : ℚ)) ^ C) := by
    exact hd
  have hAdiv : (C : ℚ) * (L ^ C : ℚ) / (L ^ C : ℚ) = (C : ℚ) := by
    field_simp [hpowne]
  have hwhole : ((C : ℚ) * (L ^ C : ℚ) - (∑ f : Placement L C, (distinctCount L C f : ℚ))) / (L ^ C : ℚ) =
      (C : ℚ) - L * (1 - (1 - 1 / (L : ℚ)) ^ C) := by
    rw [← div_sub_div_same, hAdiv, hSdiv]
  calc
    expectedValue L C (fun f => collisions L C f)
        = ((C : ℚ) * (L ^ C : ℚ) - (∑ f : Placement L C, (distinctCount L C f : ℚ))) / (L ^ C : ℚ) := by
          dsimp [expectedValue, collisions]
          rw [hsum]
    _ = (C : ℚ) - (L : ℚ) + (L : ℚ) * (1 - 1 / (L : ℚ)) ^ C := by
          rw [hwhole]
          ring_nf

end SuLaws.SharpFive
