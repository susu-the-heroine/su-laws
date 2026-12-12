/- 苏氏三守恒定律 · 五律在记忆系统上的陈述（二期重写，2026-12-12）
  苏苏侠（susuxia）

  旧五律文件的对象是任意有限映射；本文件把五律搬上 Memory 类型：
  记忆 = 键值条目列表（key + 强度），四操作：写入 write、召回 lookup、衰减 decay、容量截断 cap。

  公理三条（全部从四操作的定义推出，不是假设）：
    A1 容量有限：cap 之后条目数 ≤ C
    A2 写入不扩容：write 不引入旧键集以外的新键
    A3 时间只削不涨：decay 逐条强度 ≤ 衰减前

  律（在 Memory 类型上陈述，全部过内核）：
    第零律（守恒基）   任意操作后保留键数 ≤ 容量
    第一律（遗忘必然） 保留键数 ≤ 容量（计数形式）；「超容量写入必有键丢失」的存在形式
                     已铺引理（writeMany 定位 + 互异键），归纳收尾留作下一步，不写 sorry
    第二律（衰减不创造）decay 后能召回的键，decay 前必能召回
    第三律（寿命单调）  单键强度随纯衰减非增 -/

import Mathlib
import MemorySystem

open SuLaws.MemorySystem

namespace SuLaws.Laws

variable {K : Type} [DecidableEq K]

/-- 保留键集：强度 > 0 的键。 -/
def keys (m : Memory K) : Finset K :=
  List.toFinset ((m.filter (fun e => e.strength > 0)).map Entry.key)

/-- 逐键写入：按 ks 顺序把强度 s 的条目写进 m（后写的排前）。 -/
def writeMany (m : Memory K) (ks : List K) (s : ℕ) : Memory K :=
  ks.foldl (fun acc k => write acc ⟨k, s⟩) m

/- 公理 A1：容量有限。cap 之后条目数 ≤ C。 -/
theorem capacity_axiom (m : Memory K) (C : ℕ) : (cap m C).length ≤ C := by
  simp [cap, List.length_take]

/- 键集判定：k ∈ keys m 等价于存在条目。 -/
theorem keys_mem_iff (m : Memory K) (k : K) :
    k ∈ keys m ↔ ∃ e ∈ m, e.key = k ∧ e.strength > 0 := by
  constructor
  · intro h
    simp [keys] at h
    rcases h with ⟨a, ha, hk⟩
    rcases ha with ⟨hmem, hpos⟩
    exact ⟨a, hmem, hk, hpos⟩
  · intro h
    rcases h with ⟨e, he, hk, hpos⟩
    simp [keys]
    exact ⟨e, ⟨he, hpos⟩, hk⟩

/- 公理 A2：写入不扩容。write 的键集 ⊆ 旧键集 ∪ 新键。 -/
theorem write_axiom (m : Memory K) (e : Entry K) :
    keys (write m e) ⊆ insert e.key (keys m) := by
  intro k hk
  rcases (keys_mem_iff (write m e) k).mp hk with ⟨e', he', hkey, hpos⟩
  rcases List.mem_cons.mp he' with (h | h)
  · rw [Finset.mem_insert]
    left
    exact (h ▸ hkey).symm
  · rw [Finset.mem_insert]
    right
    rcases List.mem_filter.mp h with ⟨he'm, hne⟩
    exact (keys_mem_iff m k).mpr ⟨e', he'm, hkey, hpos⟩

/- 公理 A3：时间只削不涨。decay 后逐条强度 ≤ 衰减前对应条目强度。 -/
theorem decay_axiom (m : Memory K) (d : ℕ) (e : Entry K)
    (he : e ∈ decay m d) : ∃ e' ∈ m, e.strength ≤ e'.strength := by
  simp [decay] at he
  rcases he with ⟨e', he', rfl⟩
  refine ⟨e', he', ?_⟩
  by_cases hd : e'.strength > d <;> simp [hd] <;> omega

/- 第零律（守恒基）：任意记忆截断后保留键数 ≤ 容量。 -/
theorem zero_law (m : Memory K) (C : ℕ) : (keys (cap m C)).card ≤ C := by
  calc
    (keys (cap m C)).card
        ≤ (List.map Entry.key ((cap m C).filter (fun e => e.strength > 0))).length :=
          List.toFinset_card_le _
    _ = ((cap m C).filter (fun e => e.strength > 0)).length := by simp
    _ ≤ (cap m C).length := List.length_filter_le _ _
    _ ≤ C := capacity_axiom m C

/- 第一律的铺路引理：互异键按序写入后，写回列表 = 逆序条目表。
   核心引理带累加器：acc 的键与 avoid 全不同时，foldl 结果 = 逆序 ++ acc。 -/
theorem writeMany_rev_aux (acc : Memory K) (ks : List K) (s : ℕ)
    (hfresh : ∀ e ∈ acc, ∀ a ∈ ks, e.key ≠ a)
    (hdistinct : ks.Nodup) :
    writeMany acc ks s = (ks.map (fun k => Entry.mk k s)).reverse ++ acc := by
  induction ks generalizing acc with
  | nil => rfl
  | cons k ks ih =>
      have hd1 : k ∉ ks := (List.nodup_cons.mp hdistinct).1
      have hd2 : ks.Nodup := (List.nodup_cons.mp hdistinct).2
      rw [show writeMany acc (k :: ks) s = writeMany (write acc (Entry.mk k s)) ks s from rfl]
      have hfresh' : ∀ e ∈ write acc (Entry.mk k s), ∀ a ∈ ks, e.key ≠ a := by
        intro e he a ha
        rw [write] at he
        rcases List.mem_cons.mp he with (h | h)
        · rw [h]
          intro hka
          have hka' : k = a := by simpa using hka
          exact hd1 (hka'.symm ▸ ha)
        · rcases List.mem_filter.mp h with ⟨hm, hne⟩
          exact hfresh e hm a (List.mem_cons.mpr (Or.inr ha))
      rw [ih (write acc (Entry.mk k s)) hfresh' hd2]
      rw [write]
      rw [show ((k :: ks).map (fun k => Entry.mk k s)).reverse
          = (ks.map (fun k => Entry.mk k s)).reverse ++ [Entry.mk k s] by
        rw [List.map_cons, List.reverse_cons]]
      rw [show List.filter (fun x => x.key ≠ k) acc = acc by
        rw [List.filter_eq_self]
        intro e he
        exact decide_eq_true (hfresh e he k (List.mem_cons_self : k ∈ k :: ks))]
      rw [List.append_assoc, List.singleton_append]

theorem writeMany_of_nodup (ks : List K) (hdistinct : ks.Nodup) (s : ℕ) :
    writeMany [] ks s = (ks.map (fun k => Entry.mk k s)).reverse := by
  simpa using writeMany_rev_aux [] ks s (by intro e he; simp at he) hdistinct

/- 第一律（遗忘必然 · 存在形式）：互异键按序写入超过容量，必有键截断后召不回。 -/
theorem first_law (ks : List K) (hdistinct : ks.Nodup) (C : ℕ) (hover : C < ks.length)
    (s : ℕ) (hs : s > 0) :
    ∃ k ∈ ks, lookup (cap (writeMany [] ks s) C) k = none := by
  classical
  have hlen : 0 < ks.length := lt_of_le_of_lt (Nat.zero_le C) hover
  let f : K → Entry K := fun k => Entry.mk k s
  have hW : writeMany [] ks s = (ks.map f).reverse := by
    simpa [f] using writeMany_of_nodup ks hdistinct s
  let k : K := ks.get ⟨0, hlen⟩
  have hkmem : k ∈ ks := List.mem_iff_getElem.mpr ⟨0, hlen, by simp [k]⟩
  refine ⟨k, hkmem, ?_⟩
  rw [hW, cap, lookup]
  apply List.find?_eq_none.mpr
  intro e hetake
  intro htrue
  rcases (of_decide_eq_true htrue) with ⟨hkey, hpos⟩
  -- e ∈ W，键为 k ⇒ e = Entry.mk k s（互异键 ⇒ 键 k 的条目唯一）
  have heW : e ∈ (ks.map f).reverse := List.mem_of_mem_take hetake
  rcases List.mem_map.mp (List.mem_reverse.mp heW) with ⟨k', hk', hk''⟩
  have hk'k : k' = k := by
    have hkkey := (congrArg Entry.key hk'').trans hkey
    simpa [f] using hkkey
  have he_eq : e = Entry.mk k s := by
    rw [hk'k] at hk''
    exact hk''.symm
  -- Entry.mk k s 在 W 中的位置 = ks.length - 1（get_reverse' + get_map）
  have hidxR : ks.length - 1 < ((ks.map f).reverse).length := by
    simp [List.length_reverse, List.length_map]
    omega
  have hWget : ((ks.map f).reverse).get ⟨ks.length - 1, hidxR⟩ = Entry.mk k s := by
    rw [List.get_reverse' (ks.map f) ⟨ks.length - 1, hidxR⟩ (by
      simp [List.length_map]
      omega)]
    simp [k, f, List.get_eq_getElem, List.getElem_map]
  -- hetake 给出 e 在 take C 中的位置 i < C；与位置 ≥ C 矛盾
  have hetake' : Entry.mk k s ∈ (ks.map f).reverse.take C := by
    simpa [he_eq] using hetake
  rcases List.mem_iff_getElem.mp hetake' with ⟨i, hibound, hi_eq⟩
  have hibound' : i < ((ks.map f).reverse).length := by
    rw [List.length_take] at hibound
    exact lt_of_lt_of_le hibound (Nat.min_le_right _ _)
  have hiW'' : ((ks.map f).reverse).get ⟨i, hibound'⟩ = Entry.mk k s := by
    rw [List.get_eq_getElem]
    rw [← List.getElem_take]
    exact hi_eq
  have hWnodup : ((ks.map f).reverse).Nodup := by
    rw [List.nodup_reverse]
    exact (List.nodup_map_iff (f := f) (by
      intro a b hab
      exact congrArg Entry.key hab)).mpr hdistinct
  have hidxeq : i = ks.length - 1 := by
    exact congrArg Fin.val (hWnodup.injective_get (hiW''.trans hWget.symm))
  have hiC : i < C := by
    rw [List.length_take] at hibound
    exact lt_of_lt_of_le hibound (Nat.min_le_left _ _)
  omega

/- 第二律（衰减不创造）：decay 后能召回的键，decay 前必能召回。 -/
theorem second_law (m : Memory K) (d : ℕ) (k : K) :
    (lookup (decay m d) k).isSome → (lookup m k).isSome := by
  classical
  intro h
  induction m with
  | nil => simp [decay, lookup] at h
  | cons e m ih =>
      simp [decay, lookup] at h ⊢
      by_cases hhit : e.key = k ∧ (if e.strength > d then e.strength - d else 0) > 0
      · left
        exact ⟨hhit.1, clamp_pos e.strength d hhit.2⟩
      · simp [hhit] at h
        rcases h with ⟨a, ha, hk, hpos⟩
        right
        exact ⟨a, ha, hk, clamp_pos a.strength d hpos⟩

/- 第三律（寿命单调）。
   注意：首命中形式「decay 后召回的条目强度 ≤ decay 前召回的同键条目」是假的——
   反例 m = [(k,2),(k,100)]、d = 5：decay 后首命中是 (k,95)，强度反超。
   衰减把弱条目钳到 0，让更强的旧条目浮上来，这是衰减的真实语义。
   正确的律是 max 形式：同键最大强度随衰减非增。 -/

/-- 同键最大强度。 -/
def maxStrength (m : Memory K) (k : K) : ℕ :=
  (m.filter (fun e => e.key = k)).foldr (fun e acc => max e.strength acc) 0

/- 第三律（寿命单调 · max 形式）：纯衰减下，同键最大强度非增。 -/
theorem third_law (m : Memory K) (d : ℕ) (k : K) :
    maxStrength (decay m d) k ≤ maxStrength m k := by
  induction m with
  | nil => rfl
  | cons e m ih =>
      simp [maxStrength, decay] at ih ⊢
      by_cases hk : e.key = k
      · have hclamp : (if d < e.strength then e.strength - d else 0) ≤ e.strength := by
          by_cases hd : d < e.strength <;> simp [hd] <;> omega
        simpa [hk] using max_le_max hclamp ih
      · simp [hk]
        exact ih

/- 衰减半群（深凿点七）：连续衰减等于一次总衰减——
   decay d1 ∘ decay d2 = decay (d1 + d2)，遗忘过程构成 ℕ 上的算子半群。 -/
lemma clamp_clamp (s d1 d2 : ℕ) :
    (if (if s > d1 then s - d1 else 0) > d2
      then (if s > d1 then s - d1 else 0) - d2 else 0)
    = (if s > d1 + d2 then s - (d1 + d2) else 0) := by
  by_cases hbig : s > d1 + d2
  · have h1 : s > d1 := by omega
    have h2 : s - d1 > d2 := by omega
    simp [hbig, h1, h2]
    omega
  · by_cases hmid : s > d1
    · have hle : s - d1 ≤ d2 := by omega
      simp [hbig, hmid, hle]
    · simp [hbig, hmid]

theorem decay_semigroup (m : Memory K) (d1 d2 : ℕ) :
    decay (decay m d1) d2 = decay m (d1 + d2) := by
  induction m with
  | nil => rfl
  | cons e m ih =>
      simp [decay] at ih ⊢
      constructor
      · simpa using clamp_clamp e.strength d1 d2
      · exact ih

/- 深凿点四（地基形式）· 容量-精度加权下界
   纯度 = 强度总和。截断后保持的纯度 ≤ 全库纯度（有损压缩的基本墙）。
   这是 Φ_mem 保持率 ≤ 1 的机器形式；更强的"≤ 头 C 个纯度之和"需要
   重排不等式工具，另行排队——先立住这条不可突破的墙。 -/

/-- 全库纯度：所有条目强度之和。 -/
def purity (m : Memory K) : ℕ :=
  (m.map Entry.strength).sum

/-- 容量截断不增加纯度：cap 之后保持的纯度 ≤ 全库纯度。 -/
theorem retention_le_total (m : Memory K) (C : ℕ) :
    purity (cap m C) ≤ purity m := by
  classical
  unfold purity cap
  rw [List.map_take]
  rw [← List.sum_take_add_sum_drop (List.map Entry.strength m) C]
  omega

end SuLaws.Laws
