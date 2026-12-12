import Mathlib

/- 不可克隆律 · 信息论下界（No-Cloning Lower Bound）
   =================================================

   克隆一个"人格" = 用有限次采样查询（每次回答落在有限字母表），
   造出一个能复现全部可区分行为状态的复制品。

   定理（本文件）：查询预算 n、每次查询二值（Bit = 1 bit），
   能区分的状态最多 2ⁿ 个。所以：
      - 有 M 个可区分行为状态的系统，完美克隆至少需要 2ⁿ ≥ M 的区分能力，
        即 n 至少要 log₂M；
      - 2ⁿ < M 时，不存在 n 次查询的完美克隆器——必然有至少一个状态露馅。

   这不是"造不出像样的仿品"，而是计数的墙：查询记录（transcript）一共
   只有 2ⁿ 种，克隆器是 transcript → 行为 的映射，映射的像最多 2ⁿ 个点，
   盖不住 M 个状态。

   这个下界不依赖任何实现细节：不假设记忆如何存储、模型如何训练，
   只认"查询输出有限 + 行为状态有限"两件事。 -/

namespace SuLaws.NoCloning

universe u

/-- 查询记录：n 次二值查询的全部可能回答序列，共 2ⁿ 种。 -/
abbrev Transcript (n : ℕ) := Fin n → Bool

/-- 行为：状态的应答。克隆器 = 查询记录 → 行为。 -/
abbrev Cloner (M n : ℕ) := Transcript n → Fin M

/-- 完美克隆器：能命中全部 M 个可区分状态（满射）。 -/
def PerfectCloner (M n : ℕ) : Prop :=
  ∃ c : Cloner M n, Function.Surjective c

/- 计数墙：二值 n 查询最多 2ⁿ 条记录。 -/
lemma transcript_count (n : ℕ) : Fintype.card (Transcript n) = 2 ^ n := by
  rw [Fintype.card_fun]
  simp

/- 不可克隆下界：n 次查询的完美克隆器存在 ⇒ M ≤ 2ⁿ。 -/
theorem no_cloning_lower_bound (M n : ℕ) (h : PerfectCloner M n) :
    M ≤ 2 ^ n := by
  classical
  rcases h with ⟨c, hsurj⟩
  have hcard : Fintype.card (Fin M) ≤ Fintype.card (Transcript n) :=
    Fintype.card_le_of_surjective c hsurj
  simpa [transcript_count n] using hcard

/- 推论（露馅形式）：查询预算不够（2ⁿ < M），完美克隆不可能。 -/
theorem no_cloning_impossible (M n : ℕ) (hshort : 2 ^ n < M) :
    ¬ PerfectCloner M n := by
  intro h
  have hle := no_cloning_lower_bound M n h
  omega

/- 预算门槛的直白形式：要让完美克隆不可能，只需查询预算 n 满足 2ⁿ < M；
   反过来说，任何声称"完美克隆"的方案，其查询次数必须 ≥ 使 2ⁿ ≥ M 的最小数，
   也就是 log₂M 的向上取整。这个数不在这里定义，但它的存在由
   no_cloning_impossible 直接保证：预算低于它，必露馅。 -/

end SuLaws.NoCloning
