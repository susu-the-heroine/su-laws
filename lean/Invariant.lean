import Mathlib
import Std

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! T1 · 商链定理（有限确定性底座）· Lean 形式化
    缺陷 = 商距离；链收敛到双模拟；有限链在 |X|² 步内稳定。 -/

abbrev Alpha := Nat

structure System where
  X : Type
  [fintypeX : Fintype X]
  [decEqX : DecidableEq X]
  obs : X → Alpha
  step : X → X

namespace System

variable {S : System}

/-- 从 x 出发的前 k 步观测词。 -/
def word : Nat → S.X → List Alpha
  | 0, _ => []
  | k + 1, x => S.obs x :: word k (S.step x)

@[simp] theorem word_zero (x : S.X) : word 0 x = [] := rfl

@[simp] theorem word_succ (k : Nat) (x : S.X) :
    word (k + 1) x = S.obs x :: word k (S.step x) := rfl

/-- 迭代转移：iter n x = 从 x 走 n 步。 -/
def iter : Nat → S.X → S.X
  | 0, x => x
  | n + 1, x => iter n (S.step x)

@[simp] theorem iter_zero (x : S.X) : iter 0 x = x := rfl

@[simp] theorem iter_succ (n : Nat) (x : S.X) : iter (n + 1) x = iter n (S.step x) := rfl

theorem iter_step_comm (m : Nat) (x : S.X) : iter m (S.step x) = S.step (iter m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      calc
        iter (m + 1) (S.step x) = iter m (S.step (S.step x)) := rfl
        _ = S.step (iter m (S.step x)) := ih (S.step x)
        _ = S.step (S.step (iter m x)) := by
          exact congrArg (fun z => S.step z) (ih x)
        _ = S.step (iter (m + 1) x) := by
          change S.step (S.step (iter m x)) = S.step (iter m (S.step x))
          rw [ih]

theorem iter_add (m n : Nat) (x : S.X) : iter (m + n) x = iter n (iter m x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      calc
        iter (m + Nat.succ n) x = iter (m + n) (S.step x) := rfl
        _ = iter n (iter m (S.step x)) := ih (S.step x)
        _ = iter n (S.step (iter m x)) := by rw [iter_step_comm]
        _ = iter (Nat.succ n) (iter m x) := rfl

theorem word_append (i k : Nat) (x : S.X) :
    word (i + k) x = word i x ++ word k (iter i x) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
      calc
        word (Nat.succ i + k) x = S.obs x :: word (i + k) (S.step x) := by
          rw [Nat.succ_add]
          rw [word_succ]
        _ = S.obs x :: (word i (S.step x) ++ word k (iter i (S.step x))) := by rw [ih]
        _ = (S.obs x :: word i (S.step x)) ++ word k (iter i (S.step x)) := rfl
        _ = word (Nat.succ i) x ++ word k (iter i (S.step x)) := by rw [word_succ]
        _ = word (Nat.succ i) x ++ word k (iter (Nat.succ i) x) := rfl

theorem word_length (n : Nat) (x : S.X) : (word n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [word_succ, ih]

/-- 观测词末位拆分。 -/
theorem word_last (m : Nat) (x : S.X) :
    word (m + 1) x = word m x ++ [S.obs (iter m x)] := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      calc
        word (Nat.succ m + 1) x = S.obs x :: word (m + 1) (S.step x) := by
          rw [Nat.succ_add]
          rw [word_succ]
        _ = S.obs x :: (word m (S.step x) ++ [S.obs (iter m (S.step x))]) := by rw [ih]
        _ = (S.obs x :: word m (S.step x)) ++ [S.obs (iter m (S.step x))] := rfl
        _ = word (Nat.succ m) x ++ [S.obs (iter m (S.step x))] := by rw [word_succ]
        _ = word (Nat.succ m) x ++ [S.obs (iter (Nat.succ m) x)] := rfl

/-- 深度 k 的观测等价。 -/
def EqK (k : Nat) (x y : S.X) : Prop := word k x = word k y

/-- 双模拟关系（后向闭合）。 -/
def IsBisim (R : S.X → S.X → Prop) : Prop :=
  ∀ ⦃x y⦄, R x y → S.obs x = S.obs y ∧ R (S.step x) (S.step y)

/-- 行为等价 = 最大双模拟。 -/
def Bisim (x y : S.X) : Prop := ∃ R, IsBisim R ∧ R x y

theorem bisim_refl (x : S.X) : Bisim x x := by
  refine ⟨(fun a b => a = b), ?_, rfl⟩
  intro a b h
  subst h
  exact ⟨rfl, rfl⟩

/-- 双模拟推出任意深度观测相同。 -/
theorem bisim_eqk {x y : S.X} (h : Bisim x y) : ∀ k, EqK k x y := by
  rcases h with ⟨R, hR, hxy⟩
  have main : ∀ k x y, R x y → EqK k x y := by
    intro k
    induction k with
    | zero => intro x y _; rfl
    | succ k ih =>
        intro x y hxy
        rcases hR hxy with ⟨ho, hs⟩
        change S.obs x :: word k (S.step x) = S.obs y :: word k (S.step y)
        rw [ho]
        congr 1
        exact ih (S.step x) (S.step y) hs
  intro k
  exact main k x y hxy

/-- 任意深度观测相同推出双模拟。 -/
theorem bisim_of_eqk_all {x y : S.X} (h : ∀ k, EqK k x y) : Bisim x y := by
  refine ⟨(fun a b => ∀ k, EqK k a b), ?_, h⟩
  intro a b hab
  constructor
  · have h1 : [S.obs a] = [S.obs b] := by
      simpa [EqK, word_succ, word_zero] using hab 1
    exact List.cons.inj h1 |>.1
  · intro k
    have hk1 : S.obs a :: word k (S.step a) = S.obs b :: word k (S.step b) := by
      simpa [EqK, word_succ] using hab (k + 1)
    exact List.cons.inj hk1 |>.2

/-- 观测等价链递减：k+1 等价推出 k 等价。 -/
theorem eqk_antitone {k : Nat} {x y : S.X} (h : EqK (k + 1) x y) : EqK k x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
      have htail : EqK (k + 1) (S.step x) (S.step y) := by
        have h' : S.obs x :: word (k + 1) (S.step x) = S.obs y :: word (k + 1) (S.step y) := by
          simpa [EqK, word_succ] using h
        exact List.cons.inj h' |>.2
      have hhead : S.obs x = S.obs y := by
        have h' : S.obs x :: word (k + 1) (S.step x) = S.obs y :: word (k + 1) (S.step y) := by
          simpa [EqK, word_succ] using h
        exact List.cons.inj h' |>.1
      change S.obs x :: word k (S.step x) = S.obs y :: word k (S.step y)
      rw [hhead]
      congr 1
      exact ih htail

/-- 观测等价链递减（重复版）：n 步等价推出 m ≤ n 步等价。 -/
theorem eqk_of_ge {m n : Nat} (hmn : m ≤ n) {x y : S.X} (h : EqK n x y) : EqK m x y := by
  rcases Nat.exists_eq_add_of_le hmn with ⟨d, hd⟩
  subst n
  clear hmn
  induction d with
  | zero => simpa using h
  | succ d ih =>
      exact ih (eqk_antitone h)

/-- 缺陷：在深度 k 上等价、但在双模拟商上不同的一对。 -/
def DefectPair (k : Nat) (x y : S.X) : Prop := EqK k x y ∧ ¬ Bisim x y

/-- 缺陷随深度单调不增（链递减的直接推论）。 -/
theorem defect_mono {k : Nat} {x y : S.X}
    (h : DefectPair (k + 1) x y) : DefectPair k x y := by
  rcases h with ⟨hEq, hNot⟩
  exact ⟨eqk_antitone hEq, hNot⟩

/-- 有限稳定：深度超过 |X|² 时，观测等价 = 双模拟。 -/
theorem eqk_iff_bisim_of_gt_card_sq [Fintype S.X] [DecidableEq S.X]
    {k : Nat} (hk : Fintype.card (S.X × S.X) < k) {x y : S.X} :
    EqK k x y ↔ Bisim x y := by
  classical
  letI : Fintype (S.X × S.X) := inferInstance
  constructor
  · intro hEq
    by_contra hNot
    let P : Nat → Prop := fun m => ¬ EqK m x y
    have hP : ∃ m, P m := by
      by_contra hn
      apply hNot
      apply bisim_of_eqk_all
      intro m
      by_contra hne
      exact hn ⟨m, hne⟩
    let i0 := Nat.find hP
    have hi0 : P i0 := Nat.find_spec hP
    have hmin : ∀ j, j < i0 → ¬ P j := fun j hj => Nat.find_min hP hj
    have hki0 : k < i0 := by
      by_contra hge
      have hle : i0 ≤ k := Nat.le_of_not_gt hge
      have hEq_i0 : EqK i0 x y := eqk_of_ge hle hEq
      exact hi0 hEq_i0
    have hpos : 0 < i0 := lt_of_le_of_lt (Nat.zero_le k) hki0
    let g : Fin i0 → S.X × S.X := fun j => (iter j.1 x, iter j.1 y)
    have hcard : Fintype.card (S.X × S.X) < Fintype.card (Fin i0) := by
      simpa using lt_trans hk hki0
    have hnotinj : ¬ Function.Injective g := by
      intro hinj
      have hle' := Fintype.card_le_of_injective g hinj
      rw [Fintype.card_fin] at hle'
      rw [Fintype.card_fin] at hcard
      exact (not_lt_of_ge hle') hcard
    rcases not_forall.mp hnotinj with ⟨a, ha⟩
    rcases not_forall.mp ha with ⟨b, hb⟩
    have hb' : g a = g b ∧ a ≠ b := by simpa using (Classical.not_imp.mp hb)
    rcases hb' with ⟨hg, hab⟩
    have hv : a.1 ≠ b.1 := by
      intro hvv
      apply hab
      ext
      exact hvv
    have hltab : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt_of_ne hv
    rcases hltab with (hab1 | hab1)
    · -- a < b 的情形
      have hx : iter a.1 x = iter b.1 x := by
        have := congrArg Prod.fst hg
        simpa [g] using this
      have hy : iter a.1 y = iter b.1 y := by
        have := congrArg Prod.snd hg
        simpa [g] using this
      have hdpos : 0 < b.1 - a.1 := Nat.sub_pos_of_lt hab1
      let d := b.1 - a.1
      have hd_ab : b.1 = a.1 + d := by
        rw [Nat.add_comm]
        exact (Nat.sub_add_cancel (Nat.le_of_lt hab1)).symm
      have hprefix : word (i0 - 1) x = word (i0 - 1) y := by
        refine (Classical.byContradiction ?_)
        intro hne
        have hp : P (i0 - 1) := by
          change ¬ EqK (i0 - 1) x y
          exact hne
        have hlt : i0 - 1 < i0 := Nat.sub_lt hpos Nat.zero_lt_one
        exact hmin (i0 - 1) hlt hp
      have hobsdiff : S.obs (iter (i0 - 1) x) ≠ S.obs (iter (i0 - 1) y) := by
        intro ho
        apply hi0
        rw [EqK]
        rw [show i0 = i0 - 1 + 1 by omega]
        rw [word_last, word_last]
        rw [hprefix, ho]
      have hperiod_x : iter (i0 - 1) x = iter (i0 - 1 - d) x := by
        have hsub : a.1 + d ≤ i0 - 1 := by
          rw [← hd_ab]
          exact Nat.le_sub_one_of_lt b.2
        rcases Nat.exists_eq_add_of_le hsub with ⟨t, ht⟩
        rw [ht]
        rw [show (a.1 + d + t) - d = a.1 + t by omega]
        rw [iter_add]
        rw [show iter (a.1 + d) x = iter a.1 x by rw [← hd_ab]; exact hx.symm]
        exact (iter_add a.1 t x).symm
      have hperiod_y : iter (i0 - 1) y = iter (i0 - 1 - d) y := by
        have hsub : a.1 + d ≤ i0 - 1 := by
          rw [← hd_ab]
          exact Nat.le_sub_one_of_lt b.2
        rcases Nat.exists_eq_add_of_le hsub with ⟨t, ht⟩
        rw [ht]
        rw [show (a.1 + d + t) - d = a.1 + t by omega]
        rw [iter_add]
        rw [show iter (a.1 + d) y = iter a.1 y by rw [← hd_ab]; exact hy.symm]
        exact (iter_add a.1 t y).symm
      have hpd : ¬ EqK (i0 - d) x y := by
        intro hEqd
        have hlast : S.obs (iter (i0 - d - 1) x) = S.obs (iter (i0 - d - 1) y) := by
          rw [EqK] at hEqd
          rw [show i0 - d = (i0 - d - 1) + 1 by omega] at hEqd
          rw [word_last, word_last] at hEqd
          exact (List.cons.inj (List.append_inj_right hEqd (by simp [word_length]))).1
        exact hobsdiff (by
          rw [hperiod_x, hperiod_y]
          rw [show i0 - 1 - d = i0 - d - 1 by omega]
          rw [hlast])
      have hid_lt : i0 - d < i0 := Nat.sub_lt hpos hdpos
      exact hmin (i0 - d) hid_lt hpd
    · -- b < a 的情形（对称）
      have hx : iter a.1 x = iter b.1 x := by
        have := congrArg Prod.fst hg
        simpa [g] using this
      have hy : iter a.1 y = iter b.1 y := by
        have := congrArg Prod.snd hg
        simpa [g] using this
      have hdpos : 0 < a.1 - b.1 := Nat.sub_pos_of_lt hab1
      let d := a.1 - b.1
      have hd_ab : a.1 = b.1 + d := by
        rw [Nat.add_comm]
        exact (Nat.sub_add_cancel (Nat.le_of_lt hab1)).symm
      have hprefix : word (i0 - 1) x = word (i0 - 1) y := by
        refine (Classical.byContradiction ?_)
        intro hne
        have hp : P (i0 - 1) := by
          change ¬ EqK (i0 - 1) x y
          exact hne
        have hlt : i0 - 1 < i0 := Nat.sub_lt hpos Nat.zero_lt_one
        exact hmin (i0 - 1) hlt hp
      have hobsdiff : S.obs (iter (i0 - 1) x) ≠ S.obs (iter (i0 - 1) y) := by
        intro ho
        apply hi0
        rw [EqK]
        rw [show i0 = i0 - 1 + 1 by omega]
        rw [word_last, word_last]
        rw [hprefix, ho]
      have hperiod_x : iter (i0 - 1) x = iter (i0 - 1 - d) x := by
        have hsub : b.1 + d ≤ i0 - 1 := by
          rw [← hd_ab]
          exact Nat.le_sub_one_of_lt a.2
        rcases Nat.exists_eq_add_of_le hsub with ⟨t, ht⟩
        rw [ht]
        rw [show (b.1 + d + t) - d = b.1 + t by omega]
        rw [iter_add]
        rw [show iter (b.1 + d) x = iter b.1 x by rw [← hd_ab]; exact hx]
        exact (iter_add b.1 t x).symm
      have hperiod_y : iter (i0 - 1) y = iter (i0 - 1 - d) y := by
        have hsub : b.1 + d ≤ i0 - 1 := by
          rw [← hd_ab]
          exact Nat.le_sub_one_of_lt a.2
        rcases Nat.exists_eq_add_of_le hsub with ⟨t, ht⟩
        rw [ht]
        rw [show (b.1 + d + t) - d = b.1 + t by omega]
        rw [iter_add]
        rw [show iter (b.1 + d) y = iter b.1 y by rw [← hd_ab]; exact hy]
        exact (iter_add b.1 t y).symm
      have hpd : ¬ EqK (i0 - d) x y := by
        intro hEqd
        have hlast : S.obs (iter (i0 - d - 1) x) = S.obs (iter (i0 - d - 1) y) := by
          rw [EqK] at hEqd
          rw [show i0 - d = (i0 - d - 1) + 1 by omega] at hEqd
          rw [word_last, word_last] at hEqd
          exact (List.cons.inj (List.append_inj_right hEqd (by simp [word_length]))).1
        exact hobsdiff (by
          rw [hperiod_x, hperiod_y]
          rw [show i0 - 1 - d = i0 - d - 1 by omega]
          rw [hlast])
      have hid_lt : i0 - d < i0 := Nat.sub_lt hpos hdpos
      exact hmin (i0 - d) hid_lt hpd
  · intro h
    exact bisim_eqk h k

/-- 有限稳定：缺陷在超过 |X|² 的深度归零。 -/
theorem defect_zero_of_gt_card_sq [Fintype S.X] [DecidableEq S.X]
    {k : Nat} (hk : Fintype.card (S.X × S.X) < k) {x y : S.X} :
    ¬ DefectPair k x y := by
  intro h
  rcases h with ⟨hEq, hNot⟩
  exact hNot ((eqk_iff_bisim_of_gt_card_sq hk).1 hEq)

end System