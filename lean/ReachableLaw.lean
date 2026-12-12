/- 可达律 · ReachableLaw（2026-12-13，苏苏侠 susuxia）
  苏氏三守恒 Memory 模型收口：把「可达状态」钉进机器证明。

  可达不变量：键无重复（NoDupKeys）。write 覆盖同键、decay 不增删键、
  cap 只丢尾部，所以从空记忆出发，三个操作都出不了「同键多条」的状态。
  LAW-QUALIFICATION.md 里第三律首命中形式的反例 m = [(k,2),(k,100)] 正是
  键重复的状态、不可达；本文件在可达状态上把首命中形式证成定理，与反例不冲突。

  两条真定理（收口目标）：
    1. decay_mono_lookup   第三律首命中形式的可达状态版：
       衰减后首命中强度 ≤ 衰减前首命中强度。
    2. decay_no_creation   衰减不创造记忆：
       衰减后能召回的键，衰减前必能召回（不需要键无重复前提）。

  支撑件（不变量 + 三个保持 + 唯一性）：
    NoDupKeys 定义（List 上 pairwise 键不等）；
    nodupKeys_write / nodupKeys_decay / nodupKeys_cap 三个保持引理；
    lookup_unique：键无重复时，lookup 命中的条目由键唯一决定。 -/

import MemorySystem

namespace SuLaws.ReachableLaw

open SuLaws.MemorySystem

/-! ## 可达不变量 -/

/-- 键无重复：列表中任意两个条目键互不相同（pairwise 形式）。 -/
def NoDupKeys {K : Type} (m : Memory K) : Prop :=
  m.Pairwise (fun a b => a.key ≠ b.key)

/-! ## 辅助：衰减映射 -/

/-- 衰减映射：强度减 d、钳到 0，键原地不动。 -/
def decayed {K : Type} (d : ℕ) (e : Entry K) : Entry K :=
  { e with strength := if e.strength > d then e.strength - d else 0 }

@[simp] lemma decayed_key {K : Type} (d : ℕ) (e : Entry K) : (decayed d e).key = e.key := rfl

@[simp] lemma decayed_strength {K : Type} (d : ℕ) (e : Entry K) :
    (decayed d e).strength = if e.strength > d then e.strength - d else 0 := rfl

@[simp] lemma decay_eq_map {K : Type} (m : Memory K) (d : ℕ) : decay m d = m.map (decayed d) := rfl

lemma decayed_strength_le {K : Type} (d : ℕ) (e : Entry K) : (decayed d e).strength ≤ e.strength := by
  rw [decayed_strength]
  split <;> omega

/-! ## 键唯一性 -/

/-- 键无重复时，同键条目必相等（键唯一决定条目）。 -/
lemma eq_of_NoDupKeys {K : Type} : ∀ {m : Memory K}, NoDupKeys m →
    ∀ (a b : Entry K), a ∈ m → b ∈ m → a.key = b.key → a = b := by
  intro m h
  induction m with
  | nil =>
      intro a b ha hb hk
      cases ha
  | cons x xs ih =>
      intro a b ha hb hk
      unfold NoDupKeys at h
      rw [List.pairwise_cons] at h
      rcases h with ⟨hx, hxs⟩
      rw [List.mem_cons] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · rfl
        · exact False.elim ((hx b hb) hk)
      · rcases hb with rfl | hb
        · exact False.elim ((hx a ha) hk.symm)
        · exact ih hxs a b ha hb hk

/-! ## 三个保持引理 -/

/-- write 保持键无重复：新条目顶置，同键旧条目先滤掉。 -/
lemma nodupKeys_write {K : Type} [DecidableEq K] (m : Memory K) (e : Entry K) :
    NoDupKeys m → NoDupKeys (write m e) := by
  intro h
  change (e :: m.filter (fun x => x.key ≠ e.key)).Pairwise (fun a b => a.key ≠ b.key)
  rw [List.pairwise_cons]
  constructor
  · intro b hb
    have hbf : b.key ≠ e.key := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hbf.symm
  · exact (List.Pairwise.filter (p := fun x => x.key ≠ e.key)) h

/-- decay 保持键无重复：只动强度，键原地不动。 -/
lemma nodupKeys_decay {K : Type} (m : Memory K) (d : ℕ) :
    NoDupKeys m → NoDupKeys (decay m d) := by
  intro h
  change (m.map (decayed d)).Pairwise (fun a b => a.key ≠ b.key)
  refine List.Pairwise.map (f := decayed d) (S := fun a b => a.key ≠ b.key) ?_ h
  intro a b hab
  simpa using hab

/-- cap 保持键无重复：截断只丢尾部条目。 -/
lemma nodupKeys_cap {K : Type} (m : Memory K) (C : ℕ) :
    NoDupKeys m → NoDupKeys (cap m C) := by
  intro h
  change (m.take C).Pairwise (fun a b => a.key ≠ b.key)
  exact List.Pairwise.sublist (List.take_sublist C m) h

/-! ## lookup 唯一性 -/

/-- 键无重复时，lookup 命中的条目由键唯一决定。 -/
lemma lookup_unique {K : Type} [DecidableEq K] (m : Memory K) (k : K) (h : NoDupKeys m)
    {e₁ e₂ : Entry K} (h₁ : lookup m k = some e₁) (h₂ : lookup m k = some e₂) : e₁ = e₂ := by
  have h₁' : m.find? (fun e => e.key = k ∧ e.strength > 0) = some e₁ := by
    simpa [lookup] using h₁
  have h₂' : m.find? (fun e => e.key = k ∧ e.strength > 0) = some e₂ := by
    simpa [lookup] using h₂
  have hm₁ : e₁ ∈ m := List.mem_of_find?_eq_some h₁'
  have hm₂ : e₂ ∈ m := List.mem_of_find?_eq_some h₂'
  have hk₁ : e₁.key = k :=
    (of_decide_eq_true (List.find?_some (p := fun e : Entry K => decide (e.key = k ∧ e.strength > 0)) h₁')).1
  have hk₂ : e₂.key = k :=
    (of_decide_eq_true (List.find?_some (p := fun e : Entry K => decide (e.key = k ∧ e.strength > 0)) h₂')).1
  exact eq_of_NoDupKeys h e₁ e₂ hm₁ hm₂ (by rw [hk₁, hk₂])

/-! ## 两条真定理 -/

/-- lookup 在 decay 上的展开：衰减后的召回 = 原列表按衰减后谓词 find? 再 map。 -/
lemma lookup_decay_eq {K : Type} [DecidableEq K] (m : Memory K) (k : K) (d : ℕ) :
    lookup (decay m d) k =
      (m.find? (fun x => (decayed d x).key = k ∧ (decayed d x).strength > 0)).map (decayed d) := by
  unfold lookup
  rw [decay_eq_map, List.find?_map]
  rfl

/-- 定理（第三律首命中形式的可达状态版）：键无重复时，衰减后的首命中强度
    ≤ 衰减前的首命中强度。全量 List 上这条不成立（反例 [(k,2),(k,100)]、d=5，
    见 LAW-QUALIFICATION.md）；可达状态把同键多条挡在门外。 -/
theorem decay_mono_lookup {K : Type} [DecidableEq K] (m : Memory K) (k : K) (d : ℕ)
    (hnd : NoDupKeys m) {e₁ e₂ : Entry K}
    (h₂ : lookup (decay m d) k = some e₂) (h₁ : lookup m k = some e₁) :
    e₂.strength ≤ e₁.strength := by
  rw [lookup_decay_eq] at h₂
  rw [Option.map_eq_some_iff] at h₂
  rcases h₂ with ⟨x, hx, hxe⟩
  have hxp : (decayed d x).key = k ∧ (decayed d x).strength > 0 :=
    of_decide_eq_true (List.find?_some
      (p := fun x : Entry K => decide ((decayed d x).key = k ∧ (decayed d x).strength > 0)) hx)
  have hxkey : x.key = k := by simpa [decayed_key] using hxp.1
  have hxmem : x ∈ m := List.mem_of_find?_eq_some hx
  have h₁' : m.find? (fun e => e.key = k ∧ e.strength > 0) = some e₁ := by
    simpa [lookup] using h₁
  have h₁mem : e₁ ∈ m := List.mem_of_find?_eq_some h₁'
  have h₁key : e₁.key = k :=
    (of_decide_eq_true (List.find?_some (p := fun e : Entry K => decide (e.key = k ∧ e.strength > 0)) h₁')).1
  have hxeq : x = e₁ := eq_of_NoDupKeys hnd x e₁ hxmem h₁mem (by rw [hxkey, h₁key])
  have hfe : decayed d e₁ = e₂ := by simpa [hxeq] using hxe
  rw [← hfe]
  exact decayed_strength_le d e₁

/-- 定理（衰减不创造记忆）：衰减后能召回的键，衰减前必能召回。
    前提不需要键无重复：find? 找到的衰减后条目强度 > 0，
    说明原条目的强度 > d > 0，原列表同一位置同一条目也命中。 -/
theorem decay_no_creation {K : Type} [DecidableEq K] (m : Memory K) (k : K) (d : ℕ) {e : Entry K}
    (h : lookup (decay m d) k = some e) : lookup m k ≠ none := by
  rw [lookup_decay_eq] at h
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨x, hx, hxe⟩
  have hxp : (decayed d x).key = k ∧ (decayed d x).strength > 0 :=
    of_decide_eq_true (List.find?_some
      (p := fun x : Entry K => decide ((decayed d x).key = k ∧ (decayed d x).strength > 0)) hx)
  have hxkey : x.key = k := by simpa [decayed_key] using hxp.1
  have hxpos : x.strength > 0 := clamp_pos x.strength d (by simpa [decayed_strength] using hxp.2)
  have hxmem : x ∈ m := List.mem_of_find?_eq_some hx
  intro hnone
  have hn' : m.find? (fun y : Entry K => y.key = k ∧ y.strength > 0) = none := by
    simpa [lookup] using hnone
  have hall : ∀ y ∈ m, ¬ (decide (y.key = k ∧ y.strength > 0) = true) :=
    (List.find?_eq_none (p := fun y : Entry K => decide (y.key = k ∧ y.strength > 0))).1 hn'
  exact (hall x hxmem) (decide_eq_true ⟨hxkey, hxpos⟩)

end SuLaws.ReachableLaw
