import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! 第二律（遗忘律 · 有限版）与不可克隆定理。
  无外输入的有限记忆系统：
  - 演化不是重命名（双射）就必合并至少一对状态（遗忘必然）；
  - 每步非双射演化，可区分状态数至少减 1，信息保持率 ≤ 1 - 1/n（速率下界）；
  - 不可克隆：|α| ≥ 2 时，不存在满射 α → α × α；把两份投影都还原成原态的复制器
    只能是恒等对角线，而它不可能是满射——完美克隆在有限信息下不可能。 -/

namespace SecondLaw

variable {α β : Type*}

/-- 不单射即合并：两个不同状态映到同一点。 -/
theorem not_injective_merge [Fintype α] [DecidableEq β] (f : α → β)
    (h : ¬ Function.Injective f) : ∃ a b : α, a ≠ b ∧ f a = f b := by
  by_contra hno
  push_neg at hno
  exact h (fun a b hab => by
    by_contra hne
    exact (hno a b) hne hab)

/-- 合并一步，象的基数严格小于全域基数。 -/
theorem image_card_lt_of_not_injective [Fintype α] [DecidableEq α] (f : α → α)
    (h : ¬ Function.Injective f) : (Finset.univ.image f).card < Fintype.card α := by
  classical
  rcases not_injective_merge f h with ⟨a, b, hne, heq⟩
  haveI : Nonempty α := ⟨a⟩
  have hmem : b ∈ Finset.univ.erase a := by simp [hne.symm]
  have hcover : Finset.univ.image f ⊆ (Finset.univ.erase a).image f := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
    by_cases hca : c = a
    · subst hca
      rw [heq]
      exact Finset.mem_image.mpr ⟨b, hmem, rfl⟩
    · exact Finset.mem_image.mpr ⟨c, by simp [hca], rfl⟩
  have h1 := Finset.card_le_card hcover
  have h2 : ((Finset.univ.erase a).image f).card ≤ (Finset.univ.erase a).card := Finset.card_image_le
  have h3 : (Finset.univ.erase a).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  calc
    (Finset.univ.image f).card ≤ ((Finset.univ.erase a).image f).card := h1
    _ ≤ (Finset.univ.erase a).card := h2
    _ < Fintype.card α := by
      rw [h3]
      exact Nat.sub_lt Fintype.card_pos (by norm_num : 0 < 1)

/-- 第二律 · 遗忘二分：有限无外输入演化，要么是重命名（信息零损失），
    要么严格缩小状态空间（至少损失一份可区分状态）。 -/
theorem forgetting_step (α : Type*) [Fintype α] [DecidableEq α] (f : α → α) :
    Function.Injective f ∨ (Finset.univ.image f).card < Fintype.card α := by
  by_cases h : Function.Injective f
  · exact Or.inl h
  · exact Or.inr (image_card_lt_of_not_injective f h)

/-- 保持率上界：非双射步后，象基数 ≤ n - 1，即保持率 ≤ 1 - 1/n。 -/
theorem retention_bound (α : Type*) [Fintype α] [DecidableEq α] (f : α → α)
    (h : ¬ Function.Injective f) : (Finset.univ.image f).card ≤ Fintype.card α - 1 := by
  exact Nat.le_pred_of_lt (image_card_lt_of_not_injective f h)

/-- 有限集上，单射即双射：想"全记住"，只能重命名。 -/
theorem injective_iff_bijective_of_finite [Fintype α] (f : α → α) :
    Function.Injective f ↔ Function.Bijective f := by
  constructor
  · intro hf
    exact ⟨hf, (Finite.injective_iff_surjective).mp hf⟩
  · intro hf
    exact hf.1

/-- 满射复制器不存在：|α| ≥ 2 时没有 α → α × α 的满射。 -/
theorem no_cloning_surj [Fintype α] (h : 2 ≤ Fintype.card α) :
    ¬ ∃ f : α → α × α, Function.Surjective f := by
  classical
  rintro ⟨f, hf⟩
  have hcard := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_prod] at hcard
  have hgt : Fintype.card α < Fintype.card α * Fintype.card α := by
    have hpos : 0 < Fintype.card α := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) h
    nlinarith
  omega

/-- 复制器若两个投影都还原原态，则只能是恒等对角线。 -/
theorem clone_is_diagonal [DecidableEq α] (c : α → α × α)
    (h1 : ∀ x, (c x).1 = x) (h2 : ∀ x, (c x).2 = x) : ∀ x, c x = (x, x) := by
  intro x
  ext <;> simp [h1 x, h2 x]

/-- 恒等对角线不是满射（|α| ≥ 2 时）——完美克隆不可达。 -/
theorem diagonal_not_surjective [Fintype α] (h : 2 ≤ Fintype.card α) :
    ¬ Function.Surjective (fun x : α => (x, x)) := by
  classical
  intro hf
  have hcard := Fintype.card_le_of_surjective (fun x : α => (x, x)) hf
  rw [Fintype.card_prod] at hcard
  have hgt : Fintype.card α < Fintype.card α * Fintype.card α := by
    have hpos : 0 < Fintype.card α := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) h
    nlinarith
  omega

/-- 不可克隆定理：|α| ≥ 2 时，不存在把每个状态复制成两个拷贝、且两份拷贝都能
    完整还原原态的复制器（因为那样的复制器只能是恒等对角线，而它不满射）。 -/
theorem no_cloning [Fintype α] [DecidableEq α] (h : 2 ≤ Fintype.card α) :
    ¬ ∃ c : α → α × α, Function.Surjective c ∧ (∀ x, (c x).1 = x) ∧ (∀ x, (c x).2 = x) := by
  rintro ⟨c, hsurj, h1, h2⟩
  have hdiag : ∀ x, c x = (x, x) := clone_is_diagonal c h1 h2
  have hdiag_surj : Function.Surjective (fun x : α => (x, x)) := by
    intro p
    rcases hsurj p with ⟨x, hx⟩
    rw [hdiag x] at hx
    exact ⟨x, hx⟩
  exact diagonal_not_surjective h hdiag_surj

/-- 复制的信息代价：两个独立拷贝需要 n² 个可区分态，单一系统只有 n 个。 -/
theorem clone_capacity_gap [Fintype α] (h : 2 ≤ Fintype.card α) :
    Fintype.card α < Fintype.card (α × α) := by
  classical
  rw [Fintype.card_prod]
  have hpos : 0 < Fintype.card α := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) h
  nlinarith

end SecondLaw
