import Mathlib
import SecondLaw

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! 第三律（极限律 · 有限版）：永久零遗忘、零漂移不可达。
  - 合并不可逆：被合并的一对状态，没有任何后续映射能把它们重新区分开；
  - 遗忘传染：一旦某步不单射，之后所有复合演化都不单射——遗忘不可逆、不可补偿；
  - 第三律本体：有限系统只要真遗忘过一次，此后永远回不到零漂移（双射）状态。 -/

namespace ThirdLaw

variable {α β : Type*}

/-- 合并不可逆：f 合并 a、b 后，不存在 g 同时还原两者。 -/
theorem merge_irreversible [DecidableEq α] (f : α → α) {a b : α} (hne : a ≠ b)
    (heq : f a = f b) : ¬ ∃ g : α → α, g (f a) = a ∧ g (f b) = b := by
  rintro ⟨g, hga, hgb⟩
  have : a = b := by
    calc
      a = g (f a) := hga.symm
      _ = g (f b) := by rw [heq]
      _ = b := hgb
  exact hne this

/-- 先忘后补不可能：f 真遗忘后，没有任何后续映射 g 能让 g ∘ f 成为恒等（零遗忘复原不可达）。 -/
theorem zero_forgetting_unreachable_after_merge [Fintype α] [DecidableEq α] (f : α → α)
    (h : ¬ Function.Injective f) : ¬ ∃ g : α → α, ∀ x, g (f x) = x := by
  classical
  rcases SecondLaw.not_injective_merge f h with ⟨a, b, hne, heq⟩
  rintro ⟨g, hg⟩
  have : a = b := by
    calc
      a = g (f a) := (hg a).symm
      _ = g (f b) := by rw [heq]
      _ = b := hg b
  exact hne this

/-- 遗忘传染：f 不单射 ⇒ g ∘ f 不单射（无论 g 是什么）。 -/
theorem forgetting_propagates (f : α → α) (g : α → α)
    (h : ¬ Function.Injective f) : ¬ Function.Injective (g ∘ f) := by
  intro hinj
  exact h (fun a b hab => hinj (congrArg g hab))

/-- 第三律本体：有限系统真遗忘过一次，此后复合演化永远不是双射——
    永久零遗忘、零漂移不可达。 -/
theorem third_law (f g : α → α) (h : ¬ Function.Injective f) :
    ¬ Function.Bijective (g ∘ f) := by
  intro hb
  exact forgetting_propagates f g h hb.1

/-- 遗忘持久：f 不单射，则任何正次幂 f^[n] 都不单射。 -/
theorem forgetting_persists_iterate [Fintype α] [DecidableEq α] (f : α → α)
    (h : ¬ Function.Injective f) : ∀ n : ℕ, 0 < n → ¬ Function.Injective (f^[n]) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero =>
          simpa using h
      | succ n =>
          -- f^[n+2] = f ∘ f^[n+1]，由 ih 传染
          have hih : ¬ Function.Injective (f^[n+1]) := ih (by omega)
          rw [Function.iterate_succ']
          exact forgetting_propagates (f^[n+1]) f hih

/-- 第三律 · 保持率版本：真遗忘一步后，任意后续演化后的可区分状态数
    恒 ≤ n - 1，即保持率永久低于 1。 -/
theorem retention_forever_capped [Fintype α] [DecidableEq α] (f g : α → α)
    (h : ¬ Function.Injective f) :
    (Finset.univ.image (g ∘ f)).card ≤ Fintype.card α - 1 := by
  have hcomp : (Finset.univ.image (g ∘ f)).card ≤ (Finset.univ.image f).card := by
    classical
    have hsub : Finset.univ.image (g ∘ f) ⊆ (Finset.univ.image f).image g := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    exact le_trans h1 Finset.card_image_le
  exact le_trans hcomp (SecondLaw.retention_bound α f h)

end ThirdLaw
