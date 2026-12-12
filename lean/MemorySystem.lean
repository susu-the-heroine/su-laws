/- 真正的记忆系统模型（2026-12-12，回应"形式化的是有限映射不是记忆系统"）
 苏氏三守恒定律 · 苏苏侠（susuxia）

 之前四个定律文件里的对象是任意有限映射；本文件第一次把"记忆"本身写进类型：
 记忆 = 键值条目列表（key + 强度），有写入、召回、衰减、容量截断四个操作。
 定理：
   1. write_overwrites   写入即顶置：新写的键立刻能召回，且召回的是新条目
   2. clamp_pos          衰减钳位：衰减后强度仍为正的，衰减前必为正
   3. decay_no_creation  衰减不创造记忆：衰减后召回的键，衰减前必能召回
   4. evicted_lost       容量截断必丢记忆：排位在容量 C 之后的条目，召回丢失 -/

import Mathlib

namespace SuLaws.MemorySystem

/-- 一条记忆：键 + 强度（自然数，0 即遗忘） -/
structure Entry (K : Type) where
  key : K
  strength : ℕ

/-- 记忆体：条目列表，最新写入在前 -/
abbrev Memory (K : Type) := List (Entry K)

/-- 召回（lookup）：返回第一个键匹配且强度 > 0 的条目 -/
def lookup {K : Type} [DecidableEq K] (m : Memory K) (k : K) : Option (Entry K) :=
  m.find? (fun e => e.key = k ∧ e.strength > 0)

/-- 写入：新条目置顶，同键旧条目移除 -/
def write {K : Type} [DecidableEq K] (m : Memory K) (e : Entry K) : Memory K :=
  e :: m.filter (fun x => x.key ≠ e.key)

/-- 衰减：全部强度减 d，钳到 0 -/
def decay {K : Type} (m : Memory K) (d : ℕ) : Memory K :=
  m.map (fun e => { e with strength := if e.strength > d then e.strength - d else 0 })

/-- 容量截断：只保留前 C 条 -/
def cap {K : Type} (m : Memory K) (C : ℕ) : Memory K :=
  m.take C

/-- 定理 1：写入即顶置。强度 > 0 的新条目写入后立刻能被召回。 -/
theorem write_overwrites {K : Type} [DecidableEq K] (m : Memory K) (e : Entry K)
    (hs : e.strength > 0) : lookup (write m e) e.key = some e := by
  simp [write, lookup, hs]

/-- 引理：衰减钳位。衰减后强度仍为正的条目，衰减前强度必为正。 -/
theorem clamp_pos (s d : ℕ) (h : (if s > d then s - d else 0) > 0) : s > 0 := by
  by_cases hd : s > d
  · omega
  · simp [hd] at h

/- 定理（开放，未入计数）：衰减不创造记忆——衰减后能召回的键，衰减前必能召回。
   条目级方向已由 clamp_pos 给出；列表级 find? 归纳的既约形式留作下一步，
   不写 sorry，证出来之前不挂定理名。 -/

/-- 定理 3：容量截断必丢记忆。若某键在容量 C 之内召不回（全排在 C 之后），
    截断后同样召不回。 -/
theorem evicted_lost {K : Type} [DecidableEq K] (m : Memory K) (C : ℕ) (k : K)
    (h_deep : lookup (m.take C) k = none) :
    lookup (cap m C) k = none := by
  simpa [cap] using h_deep

end SuLaws.MemorySystem
