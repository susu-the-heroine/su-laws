# 苏氏三守恒定律 · 形式化规范（SPEC）

**状态**：审稿用规范，非介绍材料。陈述以 `lean/` 源码为准，本文只做精确复述与边界声明。
**验证环境**：Lean 4.37.0-rc2 + Mathlib（`lean-toolchain`、`lakefile.lean`）。
**口径**：本文出现的定理名全部在仓库中真实存在；数字口径与证明责任见 §6。
**分工**：README 面向传播，`docs/LAW-QUALIFICATION.md` 面向"凭什么称律"，`docs/verification-ledger.md` 面向逐条对账，本文面向"到底证了什么、前提是什么、什么没证"。

---

## 1. 对象定义

对象不是"任意有限映射"，而是**记忆系统**：键值条目列表 + 四个操作。定义全部在 `lean/MemorySystem.lean`，逐字复述如下。

### 1.1 条目与记忆体

```lean
structure Entry (K : Type) where
  key : K
  strength : ℕ

abbrev Memory (K : Type) := List (Entry K)
```

一条记忆 = 键 + 强度（自然数）。强度 0 即"遗忘"。记忆体是条目列表，**最新写入在前**（由 `write` 的定义保证）。

### 1.2 四个操作

```lean
def lookup {K : Type} [DecidableEq K] (m : Memory K) (k : K) : Option (Entry K) :=
  m.find? (fun e => e.key = k ∧ e.strength > 0)

def write {K : Type} [DecidableEq K] (m : Memory K) (e : Entry K) : Memory K :=
  e :: m.filter (fun x => x.key ≠ e.key)

def decay {K : Type} (m : Memory K) (d : ℕ) : Memory K :=
  m.map (fun e => { e with strength := if e.strength > d then e.strength - d else 0 })

def cap {K : Type} (m : Memory K) (C : ℕ) : Memory K :=
  m.take C
```

四点必须说清，否则后续定理会被误读：

1. **lookup 有强度门槛**：只返回"键匹配且强度 > 0"的**第一个**条目；强度为 0 的条目对 lookup 不存在。
2. **write 是覆盖式置顶**：新条目放表头，同键旧条目全部删除。`decay` 只改强度、不增删条目，`cap` 只截断，两者都不改变"同键唯一"。所以在**四操作可达**的状态上，同键恒为一条。同键多条只能来自直接构造 `Memory` 值（`Memory = List (Entry K)`，任何列表都合法）——§5.1 的反例正是这样构造的，其意义边界见 §5.1。
3. **decay 是钳位减法**：逐条减 `d`，低于 0 的钳到 0；不删除条目，不改变顺序。
4. **cap 是截断**：保留前 `C` 条，即按"新→旧"顺序保留最近的 `C` 条。

### 1.3 派生定义

```lean
def keys (m : Memory K) : Finset K :=
  List.toFinset ((m.filter (fun e => e.strength > 0)).map Entry.key)

def writeMany (m : Memory K) (ks : List K) (s : ℕ) : Memory K :=
  ks.foldl (fun acc k => write acc ⟨k, s⟩) m

def maxStrength (m : Memory K) (k : K) : ℕ :=
  (m.filter (fun e => e.key = k)).foldr (fun e acc => max e.strength acc) 0

def purity (m : Memory K) : ℕ :=
  (m.map Entry.strength).sum
```

- `keys`：**可召回的键集**（强度 > 0 的键），是第零律、第一律的计数对象。
- `writeMany`：按列表顺序逐个写入同强度 `s`；由于 `write` 置顶，**最后写入的键在表头，最先写入的键在表尾**（`writeMany_of_nodup` 把它写成 `(ks.map f).reverse`）。
- `maxStrength`：同键条目强度的最大值，是第三律的陈述对象（理由见 §5.1）。
- `purity`：强度总和，是"容量-精度"一脉的纯度定义。

---

## 2. 公理三条

三条都不是假设，而是**从 §1 的定义直接推出的定理**（`lean/Laws.lean`）。它们是"什么算受律约束的记忆系统"的判定条件，也是 `scripts/axiom-check.mjs` 对任意实现做判定的依据。

| 公理 | 内容 | Lean 定理 | 精确陈述 |
|---|---|---|---|
| A1 容量有限 | cap 之后条目数 ≤ C | `capacity_axiom` | `(cap m C).length ≤ C` |
| A2 写入不扩容 | write 不引入旧键集以外的新键 | `write_axiom` | `keys (write m e) ⊆ insert e.key (keys m)` |
| A3 时间只削不涨 | decay 逐条强度不增 | `decay_axiom` | `e ∈ decay m d → ∃ e' ∈ m, e.strength ≤ e'.strength` |

```lean
theorem capacity_axiom (m : Memory K) (C : ℕ) : (cap m C).length ≤ C
theorem write_axiom (m : Memory K) (e : Entry K) :
    keys (write m e) ⊆ insert e.key (keys m)
theorem decay_axiom (m : Memory K) (d : ℕ) (e : Entry K)
    (he : e ∈ decay m d) : ∃ e' ∈ m, e.strength ≤ e'.strength
```

**判定口径**（`docs/LAW-QUALIFICATION.md` 与 `scripts/axiom-check.mjs` 一致）：

- A1 看 cap 后的**条目数**，不是可召回键数；后者是第零律的内容，不是公理。
- A2 看**键集**包含关系，不要求强度不变。
- A3 在检查器里取 **max 形式**（同键最大强度不增），不是首命中形式——首命中形式是假的，见 §5.1。
- 三条公理对**任何**满足它们的实现成立，与该实现如何存储、如何训练无关。这是"受律约束"的唯一入口。
- 不满足公理的实现**不受**律约束；`axiom-check` 会逐条标出违反的公理与步号。这不是律的漏洞，是律的适用域边界（§7）。

`scripts/axiom-check.mjs --selftest` 含 5 个场景（规范语义系统、超容、A3 违反、衰减增强、第三律首命中反例回归），自测通过。

---

## 3. 五律

五律 = 第零、第一、第二、第三 + 桥律。前四条在 `lean/Laws.lean` 的 `Memory` 类型上陈述；桥律在 `lean/MiddleBridge.lean`。逐条给出精确陈述、定理名、前提。

### 3.1 第零律（守恒基）

```lean
theorem zero_law (m : Memory K) (C : ℕ) : (keys (cap m C)).card ≤ C
```

**陈述**：任意记忆截断到容量 `C` 后，**可召回的键数** ≤ `C`。
**前提**：无（对任意 `m`、`C`）。
**证明结构**：`keys` 的基数 ≤ 过滤后列表长度 ≤ 截断后列表长度 ≤ `C`（末步用 `capacity_axiom`）。
**经验证伪形式**：找到系统，截断后保留键数 > 容量。

### 3.2 第一律（遗忘必然）

```lean
theorem first_law (ks : List K) (hdistinct : ks.Nodup) (C : ℕ) (hover : C < ks.length)
    (s : ℕ) (hs : s > 0) :
    ∃ k ∈ ks, lookup (cap (writeMany [] ks s) C) k = none
```

**陈述**：互异键按序写入、写入数超过容量时，**至少有一个键**在截断后召不回。
**前提**（三条，缺一不成立）：
1. `ks.Nodup` — 键互异；
2. `C < ks.length` — 写入数严格超过容量；
3. `s > 0` — 写入强度为正。

**证明结构**：`writeMany_of_nodup` 给出写回列表 = 逆序条目表；取 `ks` 的第 0 个键（**最早写入 → 被压到表尾**）为见证，`List.find?_eq_none` 证明它落在 `take C` 之外。
**边界**：结论是**存在**一个丢失键，不是"所有超出容量的键都丢"。见证键是写入顺序中的第一个，这个细节是证明的一部分，不是陈述的一部分。
**经验证伪形式**：数学事实（鸽笼/计数）；经验层对应探针 B1/B2。

### 3.3 第二律（衰减不创造）

```lean
theorem second_law (m : Memory K) (d : ℕ) (k : K) :
    (lookup (decay m d) k).isSome → (lookup m k).isSome
```

**陈述**：decay 后能召回的键，decay 前必能召回。
**前提**：无（对任意 `m`、`d`、`k`）。
**证明结构**：对列表归纳；命中分支用 `clamp_pos`（衰减后强度 > 0 ⇒ 衰减前强度 > 0）把 `decay` 的钳位还原。
**只证了召回方向**：本定理是"不创造"，不是"必丢失"。更强的列表级命题"衰减后召回的键必能召回且强度不高"（`decay_no_creation`）在 `MemorySystem.lean` 中只是注释块，**未挂定理名、未入声明数**，不在本文主张范围内。
**经验证伪形式**：before 无该键、after 出现该键（悬赏 B5）。

### 3.4 第三律（寿命单调）

```lean
theorem third_law (m : Memory K) (d : ℕ) (k : K) :
    maxStrength (decay m d) k ≤ maxStrength m k
```

**陈述**：纯衰减下，同键**最大强度**非增。
**前提**：无。但**形式必须是 max**——首命中形式是假的，反例见 §5.1。
**证明结构**：对列表归纳；命中分支对钳位项用 `max_le_max`，未命中分支直接归纳。
**边界**：max 形式弱于"每个同键条目都不增"（后者在 `decay` 的逐条定义下也成立，但不是本定理的陈述）。衰减可以**抬高**首命中条目的强度，这正是反例的机制。

### 3.5 桥律（中段碰撞，位置进类型）

```lean
theorem middle_collision_exists
    {L C a b : ℕ} (hC : C < L) (hab : a + b < C)
    (g : Fin (L - a - b) → Fin (C - a - b)) :
    ¬ Function.Injective g

theorem middle_collision_lower_bound
    {L C a b : ℕ} (hC : C < L) (hab : a + b < C) :
    (L - a - b) - (C - a - b) = L - C

theorem head_tail_budget_collapse
    {L C a b : ℕ} (hC : C < L) (hab : a + b < C) :
    (L - a - b) - (C - a - b) = L - C
```

**陈述**：窗口 `L` 个位置，头部预留 `a`、尾部预留 `b`，中段位置是 `Fin (L-a-b)`，中段可用槽是 `Fin (C-a-b)`。只要 `C < L` 且 `a+b < C`，任何把中段位置映到中段槽的映射**必不单射**——中段必有两个位置撞进同一槽。
**前提**：`C < L`（窗口比容量长）、`a + b < C`（头尾预算没吃光容量）。
**这是"位置"第一次进入定理**：中段不是事后解释，而是类型 `Fin (L-a-b)` 本身。
**必须承认的三点**（审稿人应据此判断强度）：
1. `middle_collision_lower_bound` 与 `head_tail_budget_collapse` 是**同一句算术恒等式** `(L-a-b)-(C-a-b) = L-C`，两处证明都只是 `omega`；它们不独立，也不构成两条新内容。
2. 这条恒等式**不是**"碰撞对数 ≥ L−C"的证明。"碰撞对数"的下界由 `middle_collision_exists` 的非单射性承担；恒等式只说明"中段长度差 = 窗口差"，是记账，不是估计。
3. 该定理不含任何注意力/模型结构假设，也不给出碰撞发生在中段的**概率**或**位置分布**。`docs/LAW-QUALIFICATION.md` 表中"中段碰撞对数 ≥ L−C"的措辞强于定理实际内容，引用时应按本节复述。

**经验证伪形式**：真实系统头尾稳、中段反超（悬赏 B2）。经验对表见 §4.3 与 `docs/experiment-match.md`。

---

## 4. 注意力桥、不可克隆、碰撞记账律

这三条不属于"五律"，是支撑经验层的三道结构性结果。共同点：**不假设模型结构**，只认计数。

### 4.1 注意力桥（检索下界，机制无关）

```lean
abbrev Retrieval (K : Type u) (L : ℕ) := Fin L → Option K

def hits (f : Retrieval K L) : Finset (Fin L) :=
  Finset.univ.filter (fun i => (f i).isSome)

def WithinBudget (f : Retrieval K L) (C : ℕ) : Prop := (hits f).card ≤ C

theorem retrieval_lower_bound (f : Retrieval (Fin L) L) (hb : WithinBudget f C) :
    (missed f).card ≥ L - C

theorem forgotten_when_budget_short (f : Retrieval (Fin L) L) (hb : WithinBudget f C)
    (hshort : C < L) : ∃ k : Fin L, ∀ i : Fin L, f i ≠ some k
```

**陈述**：检索函数 `f` 把每个位置映到一个键（读不出为 `none`）。若命中位置数 ≤ `C`，则至少 `L − C` 个键读不出；若再 `C < L`，则存在某个键在任何位置都读不出。
**前提**：仅"每位置最多读一个键"（`Option K`）与"命中位置数 ≤ C"。**不假设** transformer、RNN、注意力头数、`Memory` 类型，**也不假设读数互异**（`ReadsDistinct` 在文件中保留但未被下界使用）。
**为什么这是桥**：它把"某个模型会忘"换成"任何预算受限的检索都必忘"。模型的特殊性只剩下 `C` 与 `L` 两个数。
**边界**：`ℕ` 减法截断——`C ≥ L` 时右端为 0，下界退化。有意义的区间是 `C < L`。定理不给"哪些键读不出"，也不给位置分布。

### 4.2 不可克隆（信息论下界）

```lean
abbrev Transcript (n : ℕ) := Fin n → Bool
abbrev Cloner (M n : ℕ) := Transcript n → Fin M

def PerfectCloner (M n : ℕ) : Prop := ∃ c : Cloner M n, Function.Surjective c

theorem no_cloning_lower_bound (M n : ℕ) (h : PerfectCloner M n) : M ≤ 2 ^ n

theorem no_cloning_impossible (M n : ℕ) (hshort : 2 ^ n < M) : ¬ PerfectCloner M n
```

**陈述**：`n` 次二值查询的查询记录只有 `2ⁿ` 种；克隆器是"记录 → 行为"的映射，像最多 `2ⁿ` 个点。所以能区分 `M` 个行为状态的完美克隆器存在 ⇒ `M ≤ 2ⁿ`；反之若 `2ⁿ < M`，完美克隆不可能，必有状态露馅。
**前提**：查询为二值（每次 1 bit）、行为状态为有限集 `Fin M`、克隆器是确定性映射。
**边界**：这是**计数墙**，不是"造不出像样的仿品"，也不涉及查询成本、自适应策略或时间。若每次查询输出 `k` 元而不是二值，界应改为 `M ≤ kⁿ`——该形式未形式化。
**与旧版的关系**：`lean/SecondLaw.lean` 另有基数版不可克隆（`no_cloning_surj`：`2 ≤ card α → ¬ ∃ f : α → α×α, Surjective f`；`no_cloning`：要求两份投影都还原原名）。两版对象不同：旧版是"复制映射的像盖不住 `α×α`"，本版是"查询记录盖不住 `M` 个状态"。README 四律表只引旧版，本版只在台账"深凿点二"里出现。

### 4.3 碰撞记账律

```lean
def collisions {L : ℕ} (f : Retrieval (Fin L) L) : ℕ :=
  (hits f).card - (reading f).card

theorem collision_accounting (f : Retrieval (Fin L) L) (hsat : (hits f).card = C)
    (hCL : C ≤ L) :
    (missed f).card = (L - C) + collisions f

theorem collisions_add_to_missing (f g : Retrieval (Fin L) L)
    (hsatf : (hits f).card = C) (hsatg : (hits g).card = C) (hCL : C ≤ L)
    (hcol : collisions f ≤ collisions g) :
    (missed f).card ≤ (missed g).card
```

**陈述**：预算用满（命中位置数 = `C`）且 `C ≤ L` 时，读不出的键数 = **预算缺口 `L−C`** + **碰撞数**。碰撞定义 = 命中位置数 − 互异读出键数；同一位置预算下，碰撞越多，读不出的越多（单调性）。
**前提**：`hits f = C`（预算刚好用满）、`C ≤ L`。
**内容**：这不是估计，是**精确等式**。经验上的用处是把"命中率"当"软预算"做换算：`missed_sampled = n_sampled − C_eff`。`docs/experiment-match.md` 用它检查采样口径有没有漏项，三模型恒等式精确成立。
**边界**：本探针每个位置的事实互不相同，结构性碰撞数为 0，所以实测只验证了换算自洽，**没有**验证碰撞项本身；碰撞项留待同键合并实验（`judge-box` 的 `mergedWitness` 路径）。期望/方差形式未形式化（§8）。

---

## 5. 已知反例与被删除的命题

这一节是本文最重要的部分：它界定"哪些话不能说"。

### 5.1 第三律的首命中形式（假）

**被删除的命题**：`decay` 后首命中条目的强度 ≤ `decay` 前首命中同键条目的强度。

**反例**：`m = [(k, 2), (k, 100)]`，`d = 5`。

- `decay m 5 = [(k, 0), (k, 95)]`：强度 2 被钳到 0，强度 100 减到 95。
- `lookup m k = some (k, 2)`（首命中是弱条目）。
- `lookup (decay m 5) k = some (k, 95)`（弱条目归零后，**强条目浮上来**）。
- 于是 95 > 2，首命中强度**反超**。

**机制**：衰减把弱条目钳到 0，`lookup` 跳过它，下一个同键条目成为首命中。这不是 bug，是"衰减 + 强度门槛"的真实语义。因此第三律只能取 **max 形式**（`maxStrength`），不能取首命中形式。

**回归**：该反例已写进 `lean/Laws.lean` 第三律注释，并作为 `scripts/axiom-check.mjs --selftest` 的场景 5：反例本身不构成 A3 违例（衰减后最大值 95 ≤ 衰减前 100），检查器判通过——反例否定的是首命中律，不是公理。

**重要边界（审稿人必读）**：`m = [(k,2),(k,100)]` **不是四操作可达的状态**。`write` 覆盖同键，`decay`/`cap` 不增删键，所以在 write 可达状态上同键恒为一条。该反例之所以成立，是因为定理按 `Memory = List (Entry K)` **全量量化**，而任何列表都是合法的 `Memory` 值——它否定的是"对全部记忆体成立"的强陈述，不是"对 write 可达状态成立"的弱陈述。

事实上在 write 可达状态上首命中形式成立：同键唯一 ⇒ `lookup m k` 就是那条唯一条目，`decay` 后其强度为 `max(s−d,0) ≤ s`。这一观察**未经机器验证**，本文只作为"反例适用范围"的说明，不作为定理主张。

这个边界也是第三律取 **max 形式**的理由：`maxStrength` 对全定义域成立，不需要可达性前提；首命中形式要么假（全定义域），要么需要额外的可达性假设（弱定义域）。声称律时必须选前者。

### 5.2 幂律收敛命题（假），纠正后为一阶吻合

**原命题（假）**：clamp 线性衰减会收敛到 Ebbinghaus 幂律 `R(t) = (1 + F·t/S)^(−1/2)`。

**为什么假**：clamp 线性衰减是**线性 ODE** 的离散化；幂律 `R(t) = (1 + F·t/S)^(−1/2)` 是**三次 ODE** `dR/dt = −(F/2S)·R³` 的解。两条流不收敛到彼此。这是解析结论，不是数值拟合问题。

**纠正后的真命题（一阶吻合）**：小 `t` 下 `R(t) ≈ 1 − (F/(2S))·t`，残差量级 `t²`。

**已形式化的部分**：`lean/SharpOne.lean` 的 `sqrt_taylor_bound`

```lean
theorem sqrt_taylor_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    |1 / Real.sqrt (1 + x) - (1 - x / 2)| ≤ (3 / 2) * x ^ 2
```

取 `x = F·t/S`，即得"幂律与其一阶截断之差 ≤ (3/2)x²"。常数 `3/2` 不是最优（真值 3/8），只求够用。
**没形式化的部分**：假命题本身（"两条流不收敛"）需要 ODE 解与收敛定义，**未**在 Lean 中写成 `¬` 命题；它的否证是解析论证 + 数值核验（台账"深凿点三"），不是内核结论。引用时必须分开说：**一阶界是定理，不收敛是分析**。

### 5.3 其他不能说的话

- **"所有 AI 都会遗忘"**：不是定理，是经验断言，交给 `scripts/probe-litm.mjs` 与悬赏 B1。
- **"中段必塌"**：桥定理只保证"若有预算强制碰撞，碰撞必发生"；v3.3 干净名字下 llama3.2:3b 全档无塌陷，已如实记录。
- **"塌陷深度是律预言的"**：不预言。三个模型的塌陷深度互不相同（浅 U / 不塌 / 较深），这是测量结果，不是定理推论；具体点数见 `docs/experiment-match.md`，本文不复述。
- **"evicted_lost 是实质定理"**：`lean/MemorySystem.lean` 的 `evicted_lost` 证明是 `simpa [cap]`，内容等于 `cap` 的定义展开。它的作用是给"截断必丢"一个可引用的名字，不是新数学。

---

## 6. 证明责任

机器可核，不靠声明。

### 6.1 零容忍项

在 `lean/` 全目录执行 `grep -RniE "axiom|constant|unsafe|sorry|admit|opaque"`，**按代码位置**判定：

| 项 | 代码命中 | 说明 |
|---|---|---|
| `axiom` | 0 | 不引入任何公理 |
| `constant` | 0 | 不引入未解释常量 |
| `unsafe` | 0 | 无 unsafe 代码 |
| `sorry` | 0 | 无未完成证明 |
| `admit` | 0 | 同上 |
| `opaque` | 0 | 无不可展开定义 |

字面命中集中在 **6 行注释**里（`Laws.lean:15`、`MemorySystem.lean:53`、`SecondOrder.lean:11`、`SharpFive.lean:5`、`SharpSix.lean:21`、`Noise.lean:12`），内容是"不写 sorry""不许 sorry"之类的自我约束；其中 `Noise.lean:12` 一行同时出现 `sorry`/`admit`/`axiom` 三词，所以按词数是 8 次字面命中，按行是 6 行。全部在 `/- -/` 注释块内，不构成证明责任缺口。任何一条若出现在代码位置，本仓库的"全绿"即作废。

### 6.2 两个数，两笔账

- **声明数（静态）**：416 条 `theorem`/`lemma` 声明。口径：剥离注释、识别 `private`/`protected`/`noncomputable`/`@[simp]` 前缀、按行首计数；`node scripts/count-theorems.mjs` 机器计数。这个数说明**写了多少条**，不说明每条都能编译。
- **可编译数（当前环境）**：59 个 `.lean` 文件全部通过 Lean 4.37.0-rc2 + Mathlib 内核，`node scripts/reproduce-all.mjs` 62/62 exit=0（2026-12-12 全量复证）。61 项的构成：60 个 Lean 文件 + `judge-box --selftest` + `axiom-check --selftest`。这个数说明**每条都真过了内核**。

两笔账从 2026-12-12 起分开报，**永远不合并成一个数**。历史上的旧计数（README 与台账里留有更正记录）是错的，引用旧数即引用错误。

**口径警告（重要）**：416/59/61 钉在 2026-12-12 那次全量复证上。`reproduce-all.mjs` 遍历的是**磁盘上所有** `.lean` 文件，不是固定清单——工作树里后来新增了 `lean/SharpSix.lean`（概率库期望版，§8），它**没有**并入这次复证，也**不计入**上述三个数。因此：直接跑计数脚本或复现脚本，会得到比 416/61 多出"这一文件"的结果；这不是数字造假，是账期不同。正式引用必须注明"2026-12-12 复证口径，60 文件树"。

### 6.3 双内核

Lean 自己算数不够。59 个 `.olean` 全部再喂给 **`leanchecker`**（Lean 4 发行版自带的独立检查器，重新推导证明项，不复用编译器结果），两个内核都认才报全绿。2026-12-12 结果：60/60 过，0 挂。命令与环境变量见 README"独立内核复检"一节（`LEAN_PATH` 需含 Mathlib 及全部依赖包的 `build/lib/lean`）。

双内核的意义：排除"编译器接受了一个不该接受的证明项"。它不排除"定理陈述写错"——陈述的正确性靠 §1–§5 的人工复述与外部评审，机器不替人读命题。

---

## 7. 适用域与不适用域

### 7.1 受律约束的

**判据**：实现的 write / lookup / decay / cap 在行为上满足 A1–A3（§2），即受 §3 五律约束；无需与 `Memory` 类型逐字同构，只需公理成立。

**具体到操作**：

- cap 之后条目数有上界 `C`；
- write 不引入旧键集 ∪ 新键以外的键；
- decay 使同键最大强度不增（钳位减法、乘性衰减、指数衰减都满足）。

**桥律的适用面更宽**：任意机制，只要"每位置读一个键"且"命中位置数有预算 `C`"，就落在 `retrieval_lower_bound` 里。它不要求实现是记忆系统。

### 7.2 不受律约束的

以下实现**明确不受**约束，且 `scripts/axiom-check.mjs` 会给出"违反 A1/A2/A3"的具体步号：

- 容量可无限增长（A1 违）；
- write 能从外部注入旧键集之外的键（A2 违）；
- decay 可增强强度、或刷新/复习使强度上升（A3 违）；
- 只在部分操作上像记忆、其余操作无定义的混合系统。

**这不是漏洞，是边界**。律的陈述里带着四操作，操作不满足公理，陈述就没有对象。把这类系统算进"反例"是范畴错误。

另外三类不适用，与公理无关，与**陈述形式**有关：

- **律不预言 U 形深度**。桥定理给的是"碰撞必发生"的存在性/计数下界，不给"哪个位置塌""塌多少点"。三个模型塌陷深度不同，是测量结果，不是定理推论（点数见 `docs/experiment-match.md`）。
- **律不预言遗忘率**。第一律只说"必有键丢失"，不说丢多少、多快。速率下界在旧文件（`FirstLaw.aggregate_loss_bound` 等）里是另一套对象。
- **不可克隆不覆盖连续/无限状态**。`M ≤ 2ⁿ` 要求行为状态有限、查询二值。连续人格向量、无限对话历史不在此列。

### 7.3 经验层的适用域

实测只到这一级，不外推：

- 模型：qwen2.5:3b、llama3.2:3b、gemma2:2b（2B–3B 本地小模型，Ollama）；
- 任务：键值事实召回，事实种在第 `p` 位，问"X 是什么"；
- 规模：每档 100 次，Wilson 95% CI，seed=1（mulberry32 可复现）；
- 结论：三个模型都出现"预算缺口以丢失兑现"，塌陷深度分别为浅 U / 不塌 / 较深。

**不外推到 frontier 模型、不外推到长文档问答、不外推到多轮对话**。README 的"中段丢失不是 bug，是律"是对**机制**的说法（预算受限必丢），不是对**曲线形状**的说法（每个模型都塌成 U）。

---

## 8. 待办（未完成项，如实列出）

1. **概率库期望版**：`lean/SharpSix.lean` 已写出（`PMF` + `Measure.pi` 乘积测度 + `MeasureTheory` 积分，结论 `E[碰撞数] = C − L + L·(1−1/L)^C`），但**未复证、未并入 416/59/61**，属待修。已复证的是 `SharpFive.lean` 的 ℚ 手工账本版（`collisions_expectation` 等）。两者结论同形，工具不同：SharpFive 数排列，SharpSix 走独立性（`Measure.pi_pi`）。
2. **方差形式**：碰撞数的方差 / 二阶矩未形式化。球入盒的方差需要概率工具，与第 1 项同一条线。
3. **满档 probe**：`docs/experiment-match.md` 只采 7 个位置，`missed = (L−C) + 碰撞数` 的全窗口恒等式只能外推；需 32 个位置全采才能直接验。碰撞项本身也需同键合并实验单独对表。
4. **Mathlib pin**：`lakefile.lean` 已钉到 tag `v4.37.0`，但**不是 commit SHA**，tag 可被移动；README 仍写"not pinned (@master)"，已过期，两处需对齐。复现随时间漂移的风险未消除。
5. **CI**：`.github/workflows/verify.yml` 与 `.gitee/workflows/verify.yml` 均为草稿，未接绿、未在干净 runner 上跑通过。当前"全绿"是本机结果，不是 CI 结果。
6. **列表级 `decay_no_creation`**：`MemorySystem.lean` 文件头把它列为定理 3，正文中是注释块（"开放，不挂定理名"）。文件头与正文不一致，需二者取一：要么补证入账，要么从头注释里删掉。

---

## 附：本文未主张的内容

- 未主张"五律解释了 LLM 为什么忘"——只主张"预算受限的检索必丢、满足公理的记忆系统必受四条计数约束"。
- 未主张经验曲线与定理之间有证明级联系——两者之间是经验假设，正是 probe 要测的东西。
- 未主张第三方已复现定理层——第三方复现记录为 1，且只覆盖判据箱与 0.5b 探针（README"Status"）。
- 未主张本文数字之外的任何计数。
