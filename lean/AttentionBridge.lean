import Mathlib

/- 检索下界 · 注意力桥（Attention Bridge）
   =======================================

   中段塌陷的真身不是"某个模型会忘"，而是一条对任意检索函数的无条件下界：
   窗口 L 个位置、检索函数 f 把位置映到键（注意力读数），
   只要 f 的"命中集"（读得出的位置）不超过 C 个，
   就必有 ≥ L−C 个键读不出来——连"读数互异"都不需要。

   这条不假设任何模型结构：不假设 transformer、不假设 RNN、不假设我们自己的
   Memory 类型。它只认两样东西：位置数、命中集大小。
   任何注意力机制，只要读得出的位置有预算上限，就落在下界里。
   这就是"桥"——从中段现象跨到机制无关的定理。

   ReadsDistinct（读数互异）保留给下一刀：碰撞分布与 multiplicity 细化。 -/

namespace SuLaws.AttentionBridge

universe u
variable {L C : ℕ} {K : Type u} [DecidableEq K]

/-- 检索函数：每个位置读出一个键（读不出为 none）。 -/
abbrev Retrieval (K : Type u) (L : ℕ) := Fin L → Option K

/-- 命中集：读得出键的位置集合。 -/
def hits {K : Type u} {L : ℕ} (f : Retrieval K L) : Finset (Fin L) :=
  Finset.univ.filter (fun i => (f i).isSome)

/-- 读数集：命中位置读出的键（不含 none）。 -/
def reading {K : Type u} {L : ℕ} [DecidableEq K] (f : Retrieval K L) : Finset K :=
  (hits f).attach.image (fun i => (f i.1).get (by
    exact (Finset.mem_filter.mp i.2).2))

/-- 前提：命中集 ≤ C（预算）。 -/
def WithinBudget {K : Type u} {L : ℕ} (f : Retrieval K L) (C : ℕ) : Prop :=
  (hits f).card ≤ C

/-- 读数互异（保留给碰撞分布细化，本文件的下界不依赖它）。 -/
def ReadsDistinct {K : Type u} {L : ℕ} (f : Retrieval K L) : Prop :=
  ∀ i j : Fin L, f i = f j → f i ≠ none → i = j

/-- 读不出的键 = 键库 \ 读数集。 -/
def missed {L : ℕ} (f : Retrieval (Fin L) L) : Finset (Fin L) :=
  Finset.univ \ reading f

/- 读数集基数 ≤ 命中集基数（image 不扩容）。 -/
lemma reading_card_le_hits (f : Retrieval K L) :
    (reading f).card ≤ (hits f).card := by
  classical
  unfold reading
  calc
    ((hits f).attach.image (fun i => (f i.1).get (by
      exact (Finset.mem_filter.mp i.2).2))).card
        ≤ (hits f).attach.card := Finset.card_image_le
    _ = (hits f).card := Finset.card_attach

/- 读数集 ≤ C。 -/
lemma reading_within_budget (f : Retrieval K L) (hb : WithinBudget f C) :
    (reading f).card ≤ C := by
  exact le_trans (reading_card_le_hits f) hb

/- 读不出的键数 = L − |读数集|。 -/
lemma missed_card (f : Retrieval (Fin L) L) :
    (missed f).card = L - (reading f).card := by
  classical
  simp [missed]
  rw [Finset.card_sdiff]
  simp

/- 检索下界（注意力桥）：预算 C < L 时，必有 ≥ L−C 个键读不出。
   无需任何模型结构假设，也无需读数互异。 -/
theorem retrieval_lower_bound (f : Retrieval (Fin L) L) (hb : WithinBudget f C) :
    (missed f).card ≥ L - C := by
  classical
  rw [missed_card f]
  have hle : (reading f).card ≤ C := reading_within_budget f hb
  exact Nat.sub_le_sub_left hle L

/- 推论（经典中段塌陷）：只要命中预算 C < L，遗忘必然——哪怕把预算全塞给头尾。 -/
theorem forgotten_when_budget_short (f : Retrieval (Fin L) L) (hb : WithinBudget f C)
    (hshort : C < L) :
    ∃ k : Fin L, ∀ i : Fin L, f i ≠ some k := by
  classical
  have hlow := retrieval_lower_bound f hb
  have hpos : 0 < (missed f).card := by
    have : L - C > 0 := by omega
    exact lt_of_lt_of_le this hlow
  rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  intro i hi
  exact (Finset.mem_sdiff.mp hk).2 (by
    apply Finset.mem_image.mpr
    refine ⟨⟨i, by
      simp [hits]
      exact (by rw [hi]; simp : (f i).isSome)⟩, ?_⟩
    simp [reading, hi])

/- 深凿点五（确定性核心）· 碰撞记账律
   碰撞 = 命中位置数 − 互异读出键数：C 个预算位置若读出互异键，撞 0 次；
   多撞一次，就多一个键读不出。精确等式（C ≤ L 时）：
       读不出的键数 = (L − C) + 碰撞数
   即遗忘 = 预算缺口 + 碰撞损耗，两项独立可拆。
   期望/方差形式（球入盒）需要概率工具，另行排队；这条确定性等式是分布的地基。 -/

/-- 碰撞数：命中位置数 − 互异读出的键数。 -/
def collisions {L : ℕ} (f : Retrieval (Fin L) L) : ℕ :=
  (hits f).card - (reading f).card

/-- 碰撞记账律（预算用满：命中位置数 = C，且 C ≤ L）：
    missed = (L − C) + collisions。遗忘 = 预算缺口 + 碰撞损耗，两项独立可拆。 -/
theorem collision_accounting (f : Retrieval (Fin L) L) (hsat : (hits f).card = C)
    (hCL : C ≤ L) :
    (missed f).card = (L - C) + collisions f := by
  classical
  have hread : (reading f).card ≤ C := reading_within_budget f (by simpa [WithinBudget] using hsat.le)
  unfold collisions
  rw [missed_card f]
  omega

/-- 碰撞单调加重遗忘：预算都用满且相同，碰撞越多，读不出的键越多。 -/
theorem collisions_add_to_missing (f g : Retrieval (Fin L) L)
    (hsatf : (hits f).card = C) (hsatg : (hits g).card = C) (hCL : C ≤ L)
    (hcol : collisions f ≤ collisions g) :
    (missed f).card ≤ (missed g).card := by
  rw [collision_accounting f hsatf hCL, collision_accounting g hsatg hCL]
  exact Nat.add_le_add_left hcol (L - C)

end SuLaws.AttentionBridge
