/- 苏氏三守恒定律 · 紧性补强（2026-12-13，苏苏侠 susuxia）
   回应「律是同义反复」审读：上界本身只是墙的高度，紧性说的是墙高一块不多。
   本文件对三条上界给出等号可达的构造见证：
     1. zero_law_tight      零律：截断后保留键数 = 容量 C 可达
     2. purity_wall_tight   纯度墙：purity (cap m C) = topCSum m C 可达
     3. retention_tight     截断保持：purity (cap m C) = purity m 可达（长度 ≤ C 时恒等）
   上界 + 可达 = 紧匹配。三条 ∃ 由 tightness_summary 收尾并连。
   对应上界：Laws.zero_law、SharpFour.cap_purity_le_topC、Laws.retention_le_total。 -/

import Mathlib
import MemorySystem
import Laws
import SharpFour

open SuLaws.MemorySystem
open SuLaws.Laws
open SuLaws.SharpFour (topCSum sortDesc)

namespace SuLaws.Tightness

variable {K : Type}

/-- 互异键数：强度 > 0 的键去重后的个数，即键集这个 Finset 的势
    （键集 keys 内部本来就是 List.toFinset，所以这就是「键列表 toFinset 的 card」）。 -/
def distinctKeys [DecidableEq K] (m : Memory K) : ℕ :=
  (keys m).card

/- ==================== 零律紧：保留键数 = C 可达 ==================== -/

/-- 零律紧见证：C 个互异键（Fin C 自身当键），每条强度 1 > 0。 -/
def zeroWitness (C : ℕ) : Memory (Fin C) :=
  List.ofFn (fun i : Fin C => Entry.mk i 1)

/-- 见证长度恰为 C，截断不动它。 -/
lemma zeroWitness_cap (C : ℕ) : cap (zeroWitness C) C = zeroWitness C := by
  unfold cap zeroWitness
  apply List.take_of_length_le
  simp [List.length_ofFn]

/-- 见证的键集 = 全体 Fin C。 -/
lemma zeroWitness_keys (C : ℕ) :
    keys (zeroWitness C) = (Finset.univ : Finset (Fin C)) := by
  ext k
  constructor
  · intro _
    exact Finset.mem_univ k
  · intro _
    rw [keys_mem_iff (zeroWitness C) k]
    refine ⟨Entry.mk k 1, ?_, rfl, by simp⟩
    dsimp [zeroWitness]
    rw [List.mem_ofFn']
    exact ⟨k, rfl⟩

/-- 见证的互异键数 = C。 -/
lemma zeroWitness_distinctKeys (C : ℕ) : distinctKeys (zeroWitness C) = C := by
  unfold distinctKeys
  rw [zeroWitness_keys]
  simp

/-- 见证的每条强度都 > 0。 -/
lemma zeroWitness_pos (C : ℕ) : ∀ e ∈ zeroWitness C, e.strength > 0 := by
  intro e he
  dsimp [zeroWitness] at he
  rw [List.mem_ofFn'] at he
  rcases he with ⟨i, hi⟩
  rw [← hi]
  simp

/-- 零律紧：保留键数 ≤ C 的等号可达。截断后保留键数 = C、截断前互异键数 = C、
    且见证里每条强度 > 0。 -/
theorem zero_law_tight (C : ℕ) :
    ∃ m : Memory (Fin C), distinctKeys (cap m C) = C ∧ distinctKeys m = C ∧
      ∀ e ∈ m, e.strength > 0 := by
  refine ⟨zeroWitness C, ?_, ?_, ?_⟩
  · rw [zeroWitness_cap]
    exact zeroWitness_distinctKeys C
  · exact zeroWitness_distinctKeys C
  · exact zeroWitness_pos C

/- ==================== 纯度墙紧：purity (cap m C) = topCSum m C 可达 ==================== -/

/-- 纯度墙紧见证：C 条互异键，强度严格降序 C、C-1、…、1（tail 取空，
    即「后面接几条更小的」取零条的最小形式）。 -/
def pureWitness (C : ℕ) : Memory (Fin C) :=
  List.ofFn (fun i : Fin C => Entry.mk i (C - i.val))

/-- 见证的强度列表 = [C, C-1, …, 1]。 -/
lemma pureWitness_strengths (C : ℕ) :
    (pureWitness C).map Entry.strength = List.ofFn (fun i : Fin C => C - i.val) := by
  unfold pureWitness
  rw [List.map_ofFn]
  rfl

/-- 见证的强度列表已是降序，sortDesc 不动它。 -/
lemma pureWitness_sorted (C : ℕ) :
    sortDesc ((pureWitness C).map Entry.strength) = (pureWitness C).map Entry.strength := by
  rw [pureWitness_strengths]
  unfold sortDesc
  apply List.Pairwise.insertionSort_eq
  rw [List.pairwise_ofFn]
  intro i j hij
  have hij' : i.val < j.val := hij
  omega

/-- 见证的强度列表长度 ≤ C（实为 = C）。 -/
lemma pureWitness_length_le (C : ℕ) : ((pureWitness C).map Entry.strength).length ≤ C := by
  rw [pureWitness_strengths, List.length_ofFn]

/-- top-C 和 = 见证全强度之和：排序不动、取前 C 项取全。 -/
lemma pureWitness_topC (C : ℕ) :
    topCSum (pureWitness C) C = ((pureWitness C).map Entry.strength).sum := by
  unfold topCSum
  rw [pureWitness_sorted]
  have htake : ((pureWitness C).map Entry.strength).take C = (pureWitness C).map Entry.strength := by
    apply List.take_of_length_le
    exact pureWitness_length_le C
  rw [htake]

/-- 截断不损见证的纯度（长度恰为 C）。 -/
lemma pureWitness_cap_purity (C : ℕ) :
    purity (cap (pureWitness C) C) = ((pureWitness C).map Entry.strength).sum := by
  unfold purity cap
  have htake : (pureWitness C).take C = pureWitness C := by
    apply List.take_of_length_le
    unfold pureWitness
    rw [List.length_ofFn]
  rw [htake]

/-- 纯度墙紧：purity (cap m C) ≤ topCSum m C 的等号可达。 -/
theorem purity_wall_tight (C : ℕ) :
    ∃ m : Memory (Fin C), purity (cap m C) = topCSum m C ∧ ∀ e ∈ m, e.strength > 0 := by
  refine ⟨pureWitness C, ?_, ?_⟩
  · rw [pureWitness_cap_purity, pureWitness_topC]
  · intro e he
    dsimp [pureWitness] at he
    rw [List.mem_ofFn'] at he
    rcases he with ⟨i, hi⟩
    rw [← hi]
    simp

/- ==================== 截断保持紧：purity (cap m C) = purity m 可达 ==================== -/

/-- 截断保持紧（强形式）：长度 ≤ C 时截断不损纯度，等号恒成立。 -/
theorem retention_tight_le (m : Memory K) (C : ℕ) (hlen : m.length ≤ C) :
    purity (cap m C) = purity m := by
  unfold purity cap
  rw [List.take_of_length_le hlen]

/-- 截断保持紧（存在形式）：任意短记忆（如空库）都是等号见证。 -/
theorem retention_tight (C : ℕ) : ∃ m : Memory K, purity (cap m C) = purity m :=
  ⟨[], retention_tight_le [] C (by simp)⟩

/- ==================== 收尾：三条上界均紧 ==================== -/

/-- 三条上界均紧：零律、纯度墙、截断保持各存在取等见证。
    与三条上界（Laws.zero_law / SharpFour.cap_purity_le_topC / Laws.retention_le_total）
    合起来即「上界 + 可达 = 紧匹配，墙高一块不多」。 -/
theorem tightness_summary (C : ℕ) :
    (∃ m : Memory (Fin C), distinctKeys (cap m C) = C ∧ distinctKeys m = C ∧
      ∀ e ∈ m, e.strength > 0) ∧
    (∃ m : Memory (Fin C), purity (cap m C) = topCSum m C ∧ ∀ e ∈ m, e.strength > 0) ∧
    (∃ m : Memory K, purity (cap m C) = purity m) := by
  exact ⟨zero_law_tight C, purity_wall_tight C, retention_tight C⟩

end SuLaws.Tightness
