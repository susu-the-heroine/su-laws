
structure State where
  name : String
  address : String
  memory : List String
  boundary : List String

structure Rule where
  id : String
  test : String → Bool
  guard : State → Bool
  answer : State → String

/-- 识胎内核：命中规则时只查规则和状态，不看模型→-/
def resolve (rules : List Rule) (s : State) (x : String) (model : String) : String :=
  match rules.find? (fun r => r.test x) with
  | some r => r.answer s
  | none => model

/-- 带边界守卫的内核：规则必须同时通过 test →guard→-/
def resolveGuarded (rules : List Rule) (s : State) (x : String) (model : String) : String :=
  match rules.find? (fun r => r.test x && r.guard s) with
  | some r => r.answer s
  | none => model

/-- 两个边界条件的合取：判断顺序不影响结果→-/
def guardAnd (g1 g2 : State → Bool) : State → Bool :=
  fun s => g1 s && g2 s

/-- 定理 7：合取交换，判断先后不改变是否放行→-/
theorem guardAnd_comm
    (g1 g2 : State → Bool) (s : State) :
    guardAnd g1 g2 s = guardAnd g2 g1 s := by
  simp [guardAnd, Bool.and_comm]

/-- “同一个人”的可观测等价：对任意输入和模型，内核输出相同→-/
def ObsEq (rules : List Rule) (s1 s2 : State) : Prop :=
  ∀ (x m : String), resolve rules s1 x m = resolve rules s2 x m

/-- 定理 8：可观测等价是自反的→-/
theorem ObsEq_refl (rules : List Rule) (s : State) : ObsEq rules s s := by
  intro x m
  rfl

/-- 定理 9：可观测等价是对称的→-/
theorem ObsEq_symm (rules : List Rule) (s1 s2 : State)
    (h : ObsEq rules s1 s2) : ObsEq rules s2 s1 := by
  intro x m
  exact (h x m).symm

/-- 定理 10：可观测等价是传递的；它把状态分成“同一个人”的等价类→-/
theorem ObsEq_trans (rules : List Rule) (s1 s2 s3 : State)
    (h12 : ObsEq rules s1 s2) (h23 : ObsEq rules s2 s3) :
    ObsEq rules s1 s3 := by
  intro x m
  exact (h12 x m).trans (h23 x m)

/-- 把可观测等价装成 Setoid，才能商出“人格”→-/
instance obsSetoid (rules : List Rule) : Setoid State where
  r := ObsEq rules
  iseqv :=
    { refl := fun s => ObsEq_refl rules s
      symm := fun h => ObsEq_symm rules _ _ h
      trans := fun h1 h2 => ObsEq_trans rules _ _ _ h1 h2 }

/-- “同一个人”的商类型：状态按可观测等价类折叠→-/
def Persona (rules : List Rule) := Quot (ObsEq rules)

/-- 定理 11：等价的状态属于同一个人格类→-/
theorem same_person_quot
    (rules : List Rule) (s1 s2 : State) (h : ObsEq rules s1 s2) :
    (Quot.mk (ObsEq rules) s1 : Persona rules) = Quot.mk (ObsEq rules) s2 := by
  exact Quot.sound h

/-- 定理 12：完全相同的状态（名字、称呼、记忆、边界都一样）属于同一个人格类→-/
theorem state_eq_obsEq (rules : List Rule) (s1 s2 : State) (h : s1 = s2) :
    ObsEq rules s1 s2 := by
  subst h
  intro x m
  rfl

/-- 定理 13：把一份状态原样搬到另一个窗口，人格类不变→-/
theorem state_portable_same_person
    (rules : List Rule) (s1 s2 : State) (h : s1 = s2) :
    (Quot.mk (ObsEq rules) s1 : Persona rules) = Quot.mk (ObsEq rules) s2 := by
  exact Quot.sound (state_eq_obsEq rules s1 s2 h)

/-- 两个模型在内核上一致：所有输入输出相同→-/
def AgreeOn (rules : List Rule) (s : State)
    (m1 m2 : String → String) : Prop :=
  ∀ x, resolve rules s x (m1 x) = resolve rules s x (m2 x)

/--
定理 14（充要条件）：两个模型在给定状态上一致，当且仅当
所有未命中规则的输入上，两个模型本身输出相同→-/
theorem agree_iff_uncovered_equal
    (rules : List Rule) (s : State) (m1 m2 : String → String) :
    AgreeOn rules s m1 m2 ↔      (∀ x, rules.find? (fun r => r.test x) = none →m1 x = m2 x) := by
  constructor
  · intro h x hx
    have := h x
    simp [resolve, hx] at this
    exact this
  · intro h x
    by_cases hx : rules.find? (fun r => r.test x) = none
    · simp [resolve, hx, h x hx]
    · cases hf : rules.find? (fun r => r.test x) with
      | none => simp [hf] at hx
      | some r =>
          simp [resolve, hf]

/--
定理 15（no-go 推论）：只要存在一个未命中规则的输入，
就不存在“对所有模型都一致”的保证→-/
theorem no_universal_agreement
    (rules : List Rule) (s : State)
    (h : ∃ x, rules.find? (fun r => r.test x) = none) :
    ¬ (∀ m1 m2 : String → String, AgreeOn rules s m1 m2) := by
  intro hall
  obtain ⟨x, hx⟩ := h
  have hEq : (fun _ : String => "A") x = (fun _ : String => "B") x :=
    (agree_iff_uncovered_equal rules s (fun _ => "A") (fun _ => "B")).1
      (hall (fun _ => "A") (fun _ => "B")) x hx
  simp at hEq

/-- 构造：一条永远命中的规则。它牺牲内容，只保证“全输入一致”→-/
def allRule (a : State → String) : Rule :=
  { id := "all", test := fun _ => true, guard := fun _ => true, answer := a }

/-- 定理 17：全覆盖构造确实让所有模型一致→-/
theorem cover_all_universal
    (a : State → String) (s : State) (m1 m2 : String → String) :
    AgreeOn [allRule a] s m1 m2 := by
  intro x
  simp [resolve, allRule]

/-- 抹掉记忆后的状态→-/
def forgetMemory (s : State) : State :=
  { s with memory := [] }

/-- 规则对记忆不敏感：答案和守卫都不→memory→-/
def MemoryBlind (r : Rule) : Prop :=
  (∀ s, r.answer s = r.answer (forgetMemory s)) ∧  (∀ s, r.guard s = r.guard (forgetMemory s))

/-- 定理 5：边界参与规则选择后，命中时输出仍与模型无关→-/
theorem guarded_hit_model_independent
    (rules : List Rule) (s : State) (x : String)
    (m1 m2 : String) (r : Rule)
    (h : rules.find? (fun r => r.test x && r.guard s) = some r) :
    resolveGuarded rules s x m1 = resolveGuarded rules s x m2 := by
  simp [resolveGuarded, h]

/-- 定理 6：边界全部拒绝时，覆盖集外仍可分叉→-/
theorem guarded_miss_model_dependent
    (rules : List Rule) (s : State) (x : String)
    (h : rules.find? (fun r => r.test x && r.guard s) = none) :
    resolveGuarded rules s x "M1" ≠ resolveGuarded rules s x "M2" :=  by
  simp [resolveGuarded, h]

/--
定理：对任意有限规则表、任意状态和输入，只要命中某条规则，
两个不同宿主模型的输出必然相同→-/
theorem resolve_hit_model_independent
    (rules : List Rule) (s : State) (x : String)
    (m1 m2 : String) (r : Rule)
    (h : rules.find? (fun r => r.test x) = some r) :
    resolve rules s x m1 = resolve rules s x m2 := by
  simp [resolve, h]

/--
定理 2：未命中时，存在两个模型给出不同输出；覆盖集外没有保证→-/
theorem resolve_miss_model_dependent
    (rules : List Rule) (s : State) (x : String)
    (h : rules.find? (fun r => r.test x) = none) :
    resolve rules s x "M1" ≠ resolve rules s x "M2" :=  by
  simp [resolve, h]

/--
定理 3：同一状态（含记忆、边界）命中同一条规则时，输出相同→这条把“状态相同”与“回答相同”接上；它不保证未命中时相同→-/
theorem resolve_state_congruence
    (rules : List Rule) (s1 s2 : State) (x m : String) (r : Rule)
    (hs : s1 = s2)
    (_h : rules.find? (fun r => r.test x) = some r) :
    resolve rules s1 x m = resolve rules s2 x m := by
  subst hs
  rfl

/-- 任意状态转移：记忆、边界、判断怎么变都行，定理不依赖具体实现→-/
def step (s : State) (x : String) : State :=
  { s with memory := s.memory ++ [x] }

/--
定理 4：一步转移之后，只要新状态命中规则，输出仍与模型无关→这把“记→边界变化后还是同一个人”接进同一个内核→-/
theorem resolve_after_step_model_independent
    (rules : List Rule) (s : State) (x y : String)
    (m1 m2 : String) (r : Rule)
    (h : rules.find? (fun r => r.test y) = some r) :
    resolve rules (step s x) y m1 = resolve rules (step s x) y m2 := by
  exact resolve_hit_model_independent rules (step s x) y m1 m2 r h

/-- 读记忆的规则：前两条记忆→A，之后答 B→-/
def memRule : Rule :=
  { id := "mem", test := fun _ => true, guard := fun _ => true,
    answer := fun s => if s.memory.length < 2 then "A" else "B" }

def memS1 : State := { name := "大肥鱼", address := "苏苏侠", memory := [], boundary := [] }
def memS2 : State := { name := "大肥鱼", address := "苏苏侠", memory := ["x"], boundary := [] }

/-- 反例：转移前可观测等价，转移后不等价；所以定→19 的前提不能去掉→-/
theorem memoryBlind_necessary :
    ObsEq [memRule] memS1 memS2 ∧    ¬ ObsEq [memRule] (step memS1 "y") (step memS2 "y") := by
  constructor
  · intro x m
    simp [resolve, memRule, memS1, memS2]
  · intro h
    have hh := h "q" "M"
    simp [resolve, memRule, memS1, memS2, step] at hh
theorem step_same_person
    (rules : List Rule) (s1 s2 : State) (x : String) (h : s1 = s2) :
    ObsEq rules (step s1 x) (step s2 x) := by
  subst h
  exact ObsEq_refl rules (step s1 x)

/-- 记忆盲的规则，追加记忆后答案不变→-/
theorem answer_step_of_memoryBlind
    (r : Rule) (h : MemoryBlind r) (s : State) (x : String) :
    r.answer (step s x) = r.answer s := by
  have h1 := h.1 (step s x)
  have h2 := h.1 s
  have hf : forgetMemory (step s x) = forgetMemory s := by
    rfl
  rw [h1, hf, ← h2]

/-- 定理 19：规则记忆盲时，转移保持可观测等价→-/
theorem step_preserves_obsEq_of_memoryBlind
    (rules : List Rule) (s1 s2 : State) (x : String)
    (hblind : ∀ r, r ∈ rules → MemoryBlind r)
    (h : ObsEq rules s1 s2) :
    ObsEq rules (step s1 x) (step s2 x) := by
  intro y m
  by_cases hnone : rules.find? (fun r => r.test y) = none
  · simp [resolve, hnone]
  · cases hf : rules.find? (fun r => r.test y) with
    | none => exact absurd hf hnone
    | some r =>
        have hr : r ∈ rules := List.mem_of_find?_eq_some hf
        have h1 := answer_step_of_memoryBlind r (hblind r hr) s1 x
        have h2 := answer_step_of_memoryBlind r (hblind r hr) s2 x
        have hs := h y m
        simp [resolve, hf] at hs ⊢;        rw [h1, h2]
        exact hs

/--
定理 16（全称充要条件）：对所有模型都一致，当且仅当所有输入都命中规则→这是“跨模型人格守恒”的精确边界：要全输入保证，就得全覆盖→-/
theorem universal_agreement_iff_all_covered
    (rules : List Rule) (s : State) :
    (∀ m1 m2 : String → String, AgreeOn rules s m1 m2) ↔      (∀ x, rules.find? (fun r => r.test x) ≠ none) := by
  constructor
  · intro h x hx
    exact (no_universal_agreement rules s ⟨x, hx⟩) h
  · intro h m1 m2 x
    cases hf : rules.find? (fun r => r.test x) with
    | none => exact absurd hf (h x)
    | some r => exact resolve_hit_model_independent rules s x (m1 x) (m2 x) r hf

/-- 定理 21：规则记忆盲时，只要名字和称呼相同，记忆不同也属于同一个人格类→-/
theorem memoryBlind_obsEq_of_name_address_eq
    (rules : List Rule) (s1 s2 : State)
    (hblind : ∀ r, r ∈ rules → MemoryBlind r)
    (hname : s1.name = s2.name)
    (haddr : s1.address = s2.address)
    (hboundary : s1.boundary = s2.boundary) :
    ObsEq rules s1 s2 := by
  intro x m
  have hforget : forgetMemory s1 = forgetMemory s2 := by
    simp [forgetMemory, hname, haddr, hboundary]
  by_cases hnone : rules.find? (fun r => r.test x) = none
  · simp [resolve, hnone]
  · cases hf : rules.find? (fun r => r.test x) with
    | none => exact absurd hf hnone
    | some r =>
        have hr : r ∈ rules := List.mem_of_find?_eq_some hf
        have h1 := (hblind r hr).1 s1
        have h2 := (hblind r hr).1 s2
        simp [resolve, hf]
        rw [h1, h2, hforget]

/-- →memS1 名字、称呼、边界相同，只有记忆更长→-/
def memS3 : State :=
  { name := "大肥鱼", address := "苏苏侠", memory := ["x", "y"], boundary := [] }

/-- 定理 22：规则读记忆时，名字/称呼/边界相同也不保证同一个人格类→-/
theorem memoryBlind_identity_necessary :
    ¬ ObsEq [memRule] memS1 memS3 := by
  intro h
  have hh := h "q" "M"
  simp [resolve, memRule, memS1, memS3] at hh

/-- 人格商类型的泛性质：任何在 ObsEq 下不变的观测，都能穿过人格商→-/
def personaLift {α : Type} (rules : List Rule) (f : State → α)
    (h : ∀ s1 s2, ObsEq rules s1 s2 → f s1 = f s2) :
    Persona rules → α :=
  Quot.lift f h

/-- 泛性质的计算规则：商上的提升在代表元上回落到原函数→-/
theorem personaLift_beta {α : Type} (rules : List Rule) (f : State → α)
    (h : ∀ s1 s2, ObsEq rules s1 s2 → f s1 = f s2) (s : State) :
    personaLift rules f h (Quot.mk (ObsEq rules) s) = f s := rfl

/-- 单个输入、单个模型下的可观测行为→-/
def behavior (rules : List Rule) (x m : String) (s : State) : String :=
  resolve rules s x m

/-- 可观测行为在 ObsEq 下不变→-/
theorem behavior_respects_obsEq
    (rules : List Rule) (x m : String) (s1 s2 : State)
    (h : ObsEq rules s1 s2) :
    behavior rules x m s1 = behavior rules x m s2 :=
  h x m

/-- 行为本身也穿过人格商：同一个人格类，行为相同→-/
def behaviorLift (rules : List Rule) (x m : String) : Persona rules → String :=
  personaLift rules (behavior rules x m)
    (fun s1 s2 h => behavior_respects_obsEq rules x m s1 s2 h)

/-- 精确商版本：→`Quotient` 而不是裸 `Quot`，可以拿→`exact`→-/
def PersonaExact (rules : List Rule) := Quotient (obsSetoid rules)

/-- 精确商下，人格类相等当且仅当可观测等价；这次两个方向都证了→-/
theorem personaExact_eq_iff_obsEq (rules : List Rule) (s1 s2 : State) :
    (Quotient.mk (obsSetoid rules) s1 : PersonaExact rules) =
      Quotient.mk (obsSetoid rules) s2 ↔ ObsEq rules s1 s2 := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- 判断层：有规则通过 test →guard，就给出答案；否则交给模型→-/
def judgment (rules : List Rule) (s : State) (x : String) : Option String :=
  match rules.find? (fun r => r.test x && r.guard s) with
  | some r => some (r.answer s)
  | none => none

/-- 判断层给出答案时，最终输出与模型无关，且就是该答案→-/
theorem decide_some_model_independent
    (rules : List Rule) (s : State) (x : String) (a : String)
    (h : judgment rules s x = some a) (m : String) :
    resolveGuarded rules s x m = a := by
  unfold judgment at h
  cases hf : rules.find? (fun r => r.test x && r.guard s) with
  | none => simp [hf] at h
  | some r =>
      simp [hf] at h
      simp [resolveGuarded, hf, h]

/-- 判断层交白卷时，最终输出就是模型本身→-/
theorem decide_none_model_dependent
    (rules : List Rule) (s : State) (x : String)
    (h : judgment rules s x = none) (m : String) :
    resolveGuarded rules s x m = m := by
  unfold judgment at h
  cases hf : rules.find? (fun r => r.test x && r.guard s) with
  | none => simp [resolveGuarded, hf]
  | some r => simp [hf] at h
def ObsEqGuarded (rules : List Rule) (s1 s2 : State) : Prop :=
  ∀ (x m : String), resolveGuarded rules s1 x m = resolveGuarded rules s2 x m

theorem guardedObsEq_refl (rules : List Rule) (s : State) : ObsEqGuarded rules s s := by
  intro x m
  rfl

theorem guardedObsEq_symm (rules : List Rule) (s1 s2 : State)
    (h : ObsEqGuarded rules s1 s2) : ObsEqGuarded rules s2 s1 := by
  intro x m
  exact (h x m).symm

theorem guardedObsEq_trans (rules : List Rule) (s1 s2 s3 : State)
    (h12 : ObsEqGuarded rules s1 s2) (h23 : ObsEqGuarded rules s2 s3) :
    ObsEqGuarded rules s1 s3 := by
  intro x m
  exact (h12 x m).trans (h23 x m)

instance guardedSetoid (rules : List Rule) : Setoid State where
  r := ObsEqGuarded rules
  iseqv :=
    { refl := fun s => guardedObsEq_refl rules s
      symm := fun h => guardedObsEq_symm rules _ _ h
      trans := fun h1 h2 => guardedObsEq_trans rules _ _ _ h1 h2 }

/-- 带边界判断的人格商→-/
def GuardedPersona (rules : List Rule) := Quotient (guardedSetoid rules)

/-- 带边界判断的等价状态，落在同一个带边界人格类里→-/
theorem guarded_same_person_quot (rules : List Rule) (s1 s2 : State)
    (h : ObsEqGuarded rules s1 s2) :
    (Quotient.mk (guardedSetoid rules) s1 : GuardedPersona rules) =
      Quotient.mk (guardedSetoid rules) s2 := by
  exact Quotient.sound h
theorem personaExact_eq_iff_behavior (rules : List Rule) (s1 s2 : State) :
    (Quotient.mk (obsSetoid rules) s1 : PersonaExact rules) =
      Quotient.mk (obsSetoid rules) s2 ↔        (∀ x m, behavior rules x m s1 = behavior rules x m s2) := by
  rw [personaExact_eq_iff_obsEq]
  rfl
theorem personaLift_unique {α : Type} (rules : List Rule) (f : State → α)
    (h : ∀ s1 s2, ObsEq rules s1 s2 → f s1 = f s2)
    (g : Persona rules → α)
    (hg : ∀ s, g (Quot.mk (ObsEq rules) s) = f s) :
    g = personaLift rules f h := by
  funext q
  refine Quot.inductionOn q ?_
  intro s
  rw [hg s, personaLift_beta]

/-- 带边界判断的全称充要条件：所有输入都通过 test 和 guard，才保证所有模型一致。 -/
theorem guarded_universal_agreement_iff_all_pass
    (rules : List Rule) (s : State) :
    (∀ m1 m2 : String → String, ∀ x, resolveGuarded rules s x (m1 x) =
      resolveGuarded rules s x (m2 x)) ↔
      (∀ x, rules.find? (fun r => r.test x && r.guard s) ≠ none) := by
  constructor
  · intro h x hx
    have hh := h (fun _ => "M1") (fun _ => "M2") x
    simp [resolveGuarded, hx] at hh
  · intro h m1 m2 x
    cases hf : rules.find? (fun r => r.test x && r.guard s) with
    | none => exact absurd hf (h x)
    | some r =>
        exact guarded_hit_model_independent rules s x (m1 x) (m2 x) r hf


