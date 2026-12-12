import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! Pigeonhole · 有限字母表的去重上限（2026-12-11，三守恒情绪线）
  只 import Std，本机可复现。这是 obsCount ≤ N 的根：
  Fin (N+1) → Fin N 必有碰撞；无重复列表长度 ≤ N。 -/

/-- 鸽笼：Fin (N+1) 到 Fin N 的映射必有碰撞。 -/
theorem fin_pigeonhole {N : Nat} (f : Fin (N + 1) → Fin N) :
    ∃ i j : Fin (N + 1), i ≠ j ∧ f i = f j := by
  induction N with
  | zero =>
      let x : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      have hx : Fin 0 := f x
      exact False.elim (Fin.elim0 hx)
  | succ N ih =>
      let last : Fin (N + 2) := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
      let x := f last
      by_cases hhit : ∃ j : Fin (N + 1), f (Fin.castSucc j) = x
      · rcases hhit with ⟨j, hj⟩
        refine ⟨Fin.castSucc j, last, ?_, hj⟩
        intro heq
        have hv : (Fin.castSucc j : Nat) = (last : Nat) := by rw [heq]
        change (j : Nat) = N + 1 at hv
        have hjlt : (j : Nat) < N + 1 := j.isLt
        omega
      · let g : Fin (N + 1) → Fin N := fun j =>
          let y := f (Fin.castSucc j)
          if hy : (y : Nat) < (x : Nat) then
            ⟨y.val, by
              have hyb : (y : Nat) < N + 1 := y.isLt
              have hxb : (x : Nat) < N + 1 := x.isLt
              omega⟩
          else
            ⟨y.val - 1, by
              have hyneq : y ≠ x := by
                intro heq
                exact hhit ⟨j, heq⟩
              have hyb : (y : Nat) < N + 1 := y.isLt
              have hxb : (x : Nat) < N + 1 := x.isLt
              have hnot : ¬ (y : Nat) < (x : Nat) := hy
              have hxly : (x : Nat) < (y : Nat) := by omega
              omega⟩
        rcases ih g with ⟨i, j, hne, hg⟩
        refine ⟨Fin.castSucc i, Fin.castSucc j, ?_, ?_⟩
        · intro heq
          exact hne (by
            have hv : (Fin.castSucc i : Nat) = (Fin.castSucc j : Nat) := by rw [heq]
            change (i : Nat) = (j : Nat) at hv
            exact Fin.ext hv)
        · have hg' : (g i : Nat) = (g j : Nat) := by rw [hg]
          by_cases hi : (f (Fin.castSucc i) : Nat) < (x : Nat)
          · by_cases hj : (f (Fin.castSucc j) : Nat) < (x : Nat)
            · have hv : (f (Fin.castSucc i) : Nat) = (f (Fin.castSucc j) : Nat) := by
                unfold g at hg'
                rw [dif_pos hi, dif_pos hj] at hg'
                exact hg'
              exact Fin.ext hv
            · have hgi : (g i : Nat) = (f (Fin.castSucc i) : Nat) := by
                unfold g
                rw [dif_pos hi]
              have hgj : (g j : Nat) = (f (Fin.castSucc j) : Nat) - 1 := by
                unfold g
                rw [dif_neg hj]
              have hyj : (x : Nat) ≤ (f (Fin.castSucc j) : Nat) := Nat.le_of_not_gt hj
              rw [hgi, hgj] at hg'
              have hfx : (x : Nat) = (f (Fin.castSucc j) : Nat) := by omega
              have hcol : f (Fin.castSucc j) = x := Fin.ext hfx.symm
              have hbad : ∃ j : Fin (N + 1), f (Fin.castSucc j) = x := ⟨j, hcol⟩
              exact False.elim (hhit hbad)
          · by_cases hj : (f (Fin.castSucc j) : Nat) < (x : Nat)
            · have hgi : (g i : Nat) = (f (Fin.castSucc i) : Nat) - 1 := by
                unfold g
                rw [dif_neg hi]
              have hgj : (g j : Nat) = (f (Fin.castSucc j) : Nat) := by
                unfold g
                rw [dif_pos hj]
              have hyi : (x : Nat) ≤ (f (Fin.castSucc i) : Nat) := Nat.le_of_not_gt hi
              rw [hgi, hgj] at hg'
              have hfx : (x : Nat) = (f (Fin.castSucc i) : Nat) := by omega
              have hcol : f (Fin.castSucc i) = x := Fin.ext hfx.symm
              have hbad : ∃ j : Fin (N + 1), f (Fin.castSucc j) = x := ⟨i, hcol⟩
              exact False.elim (hhit hbad)
            · have hgi : (g i : Nat) = (f (Fin.castSucc i) : Nat) - 1 := by
                unfold g
                rw [dif_neg hi]
              have hgj : (g j : Nat) = (f (Fin.castSucc j) : Nat) - 1 := by
                unfold g
                rw [dif_neg hj]
              have hgi1 : 1 ≤ (f (Fin.castSucc i) : Nat) := by
                have hneq : f (Fin.castSucc i) ≠ x := by
                  intro heq
                  exact hhit ⟨i, heq⟩
                omega
              have hgj1 : 1 ≤ (f (Fin.castSucc j) : Nat) := by
                have hneq : f (Fin.castSucc j) ≠ x := by
                  intro heq
                  exact hhit ⟨j, heq⟩
                omega
              have hv : (f (Fin.castSucc i) : Nat) = (f (Fin.castSucc j) : Nat) := by
                rw [hgi, hgj] at hg'
                omega
              exact Fin.ext hv

/-- 跳过 x 的压缩：带 y ≠ x 假设的偏函数（全函数在 x=0 边角上站不住，偏函数站得住）。 -/
def skipOf {N : Nat} (x y : Fin (N + 1)) (hyx : y ≠ x) : Fin N :=
  if hy : (y : Nat) < (x : Nat) then
    ⟨y.val, by
      have hxleN : (x : Nat) ≤ N := by omega
      exact Nat.lt_of_lt_of_le hy hxleN⟩
  else
    ⟨y.val - 1, by
      have hxlt : (x : Nat) < (y : Nat) := by
        have hnot : ¬ (y : Nat) < (x : Nat) := hy
        have hne : (y : Nat) ≠ (x : Nat) := by
          intro he
          exact hyx (Fin.ext he)
        omega
      have hx0 : 0 ≤ (x : Nat) := Nat.zero_le (x : Nat)
      have hxleN : (x : Nat) ≤ N := by omega
      have hyb : (y : Nat) < N + 1 := y.isLt
      omega⟩

/-- 压缩在"绕开 x"的意义下是单射：a、b 都不是 x 时，skipOf 相等推出 a = b。 -/
theorem skipOf_inj {N : Nat} {x : Fin (N + 1)} {a b : Fin (N + 1)}
    (hax : a ≠ x) (hbx : b ≠ x) (h : skipOf x a hax = skipOf x b hbx) : a = b := by
  have hv : (skipOf x a hax : Nat) = (skipOf x b hbx : Nat) := by rw [h]
  have hc0 : (skipOf x a hax : Nat) =
      (if hy : (a : Nat) < (x : Nat) then (a : Nat) else (a : Nat) - 1) := by
    unfold skipOf
    by_cases hcase : (a : Nat) < (x : Nat)
    · rw [dif_pos hcase]
      rw [dif_pos hcase]
    · rw [dif_neg hcase]
      rw [dif_neg hcase]
  have hd0 : (skipOf x b hbx : Nat) =
      (if hy : (b : Nat) < (x : Nat) then (b : Nat) else (b : Nat) - 1) := by
    unfold skipOf
    by_cases hcase : (b : Nat) < (x : Nat)
    · rw [dif_pos hcase]
      rw [dif_pos hcase]
    · rw [dif_neg hcase]
      rw [dif_neg hcase]
  by_cases ha' : (a : Nat) < (x : Nat)
  · by_cases hb' : (b : Nat) < (x : Nat)
    · have hc : (skipOf x a hax : Nat) = (a : Nat) := by
        rw [hc0]
        rw [dif_pos ha']
      have hd : (skipOf x b hbx : Nat) = (b : Nat) := by
        rw [hd0]
        rw [dif_pos hb']
      have he : (a : Nat) = (b : Nat) := by
        rw [hc, hd] at hv
        exact hv
      exact Fin.ext he
    · have hc : (skipOf x a hax : Nat) = (a : Nat) := by
        rw [hc0]
        rw [dif_pos ha']
      have hd : (skipOf x b hbx : Nat) = (b : Nat) - 1 := by
        rw [hd0]
        rw [dif_neg hb']
      have hxle : (x : Nat) ≤ (b : Nat) := Nat.le_of_not_gt hb'
      rw [hc, hd] at hv
      have hb_eq : (b : Nat) = (a : Nat) + 1 := by omega
      have hx_eq : (x : Nat) = (b : Nat) := by omega
      exact False.elim (hbx (Fin.ext hx_eq.symm))
  · by_cases hb' : (b : Nat) < (x : Nat)
    · have hc : (skipOf x a hax : Nat) = (a : Nat) - 1 := by
        rw [hc0]
        rw [dif_neg ha']
      have hd : (skipOf x b hbx : Nat) = (b : Nat) := by
        rw [hd0]
        rw [dif_pos hb']
      have hxle : (x : Nat) ≤ (a : Nat) := Nat.le_of_not_gt ha'
      rw [hc, hd] at hv
      have ha_eq : (a : Nat) = (b : Nat) + 1 := by omega
      have hx_eq : (x : Nat) = (a : Nat) := by omega
      exact False.elim (hax (Fin.ext hx_eq.symm))
    · have hc : (skipOf x a hax : Nat) = (a : Nat) - 1 := by
        rw [hc0]
        rw [dif_neg ha']
      have hd : (skipOf x b hbx : Nat) = (b : Nat) - 1 := by
        rw [hd0]
        rw [dif_neg hb']
      have ha1 : 1 ≤ (a : Nat) := by
        have hxlt : (x : Nat) < (a : Nat) := by
          have hnot : ¬ (a : Nat) < (x : Nat) := ha'
          have hne : (a : Nat) ≠ (x : Nat) := by
            intro he
            exact hax (Fin.ext he)
          omega
        omega
      have hb1 : 1 ≤ (b : Nat) := by
        have hxlt : (x : Nat) < (b : Nat) := by
          have hnot : ¬ (b : Nat) < (x : Nat) := hb'
          have hne : (b : Nat) ≠ (x : Nat) := by
            intro he
            exact hbx (Fin.ext he)
          omega
        omega
      have he : (a : Nat) = (b : Nat) := by
        rw [hc, hd] at hv
        omega
      exact Fin.ext he

/-- 单射映射保无重复（本机 Std 没有 List.Nodup.map，手写）。 -/
theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), (∀ ⦃a⦄, a ∈ l → ∀ ⦃b⦄, b ∈ l → f a = f b → a = b) → l.Nodup → (l.map f).Nodup := by
  intro l hinj hnd
  induction l with
  | nil => simp
  | cons a l ih =>
      constructor
      · intro hm hmem
        rcases List.mem_map.mp hmem with ⟨b, hbl, hfb⟩
        intro hfa
        have hfab : f a = f b := by
          calc f a = hm := hfa
            _ = f b := hfb.symm
        have hab : a = b := hinj (by simp) (by simp; exact Or.inr hbl) hfab
        have hnotin : a ∉ l := (List.nodup_cons.mp hnd).1
        exact hnotin (hab ▸ hbl)
      · have hndl : l.Nodup := (List.nodup_cons.mp hnd).2
        have hinjl : ∀ ⦃a'⦄, a' ∈ l → ∀ ⦃b'⦄, b' ∈ l → f a' = f b' → a' = b' := by
          intro a' ha' b' hb' heq
          exact hinj (by simp; exact Or.inr ha') (by simp; exact Or.inr hb') heq
        exact ih hinjl hndl

/-- pmap 保无重复：单射的带证映射，map 无重复则 pmap 无重复。 -/
theorem nodup_pmap {α β : Type} {P : α → Prop} (f : (a : α) → P a → β) :
    ∀ (l : List α), (H : ∀ a, a ∈ l → P a) →
    (∀ a ha b hb, f a ha = f b hb → a = b) → l.Nodup → (l.pmap f H).Nodup := by
  intro l H hinj hnd
  induction l with
  | nil => simp
  | cons a l ih =>
      constructor
      · intro hm hmem
        rcases List.mem_pmap.mp hmem with ⟨a', h', heq⟩
        intro heqa
        have hva : a' = a := by
          have h1 : f a' (H a' (by simp; exact Or.inr h')) = hm := heq
          have h2 : f a (H a (by simp)) = hm := heqa
          exact hinj a' (H a' (by simp; exact Or.inr h')) a (H a (by simp)) (h1.trans h2.symm)
        have hnotin : a ∉ l := (List.nodup_cons.mp hnd).1
        have hmeml : a' ∈ l := h'
        exact hnotin (hva ▸ hmeml)
      · have hndl : l.Nodup := (List.nodup_cons.mp hnd).2
        have H' : ∀ a, a ∈ l → P a := fun a mem => H a (by simp; exact Or.inr mem)
        exact ih H' hndl

/-- attach 保无重复。 -/
theorem nodup_attach {α : Type} : ∀ l : List α, l.Nodup → l.attach.Nodup := by
  intro l hnd
  have h := nodup_pmap (α := α) (β := { x // x ∈ l }) (P := fun a => a ∈ l)
    (f := fun a mem => (⟨a, mem⟩ : { x // x ∈ l })) l
    (H := fun a mem => mem)
    (by intro a ha b hb heq; exact congrArg (fun z : { x // x ∈ l } => z.1) heq) hnd
  simpa [List.attach, List.attachWith] using h

/-- 无重复列表的长度上界：Fin N 里挑不出超过 N 个互不相同的元素。 -/
theorem nodup_length_le {N : Nat} : ∀ l : List (Fin N), l.Nodup → l.length ≤ N := by
  intro l hnd
  induction N with
  | zero =>
      cases l with
      | nil => simp
      | cons x xs => exact False.elim (Fin.elim0 x)
  | succ N ih =>
      cases l with
      | nil => simp
      | cons x xs =>
          have hnotin : x ∉ xs := (List.nodup_cons.mp hnd).1
          have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
          let fskip : (y : Fin (N + 1)) → y ∈ xs → Fin N := fun y mem =>
            skipOf x y (by
              intro he
              exact hnotin (he ▸ mem))
          let mapped : List (Fin N) := xs.pmap fskip (fun y mem => mem)
          have hmapped_nd : mapped.Nodup := nodup_pmap fskip xs
            (fun y mem => mem)
            (by
              intro a ha b hb heq
              have hax : a ≠ x := by
                intro he
                exact hnotin (he ▸ ha)
              have hbx : b ≠ x := by
                intro he
                exact hnotin (he ▸ hb)
              exact skipOf_inj hax hbx heq) hxs
          have hlen : mapped.length = xs.length := by simp [mapped, List.length_pmap]
          have hle := ih mapped hmapped_nd
          simp [List.length_cons]
          omega