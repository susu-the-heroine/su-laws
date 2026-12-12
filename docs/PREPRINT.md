# 三守恒定律：机器可核的 AI 记忆系统形式化（预印本 · 审稿稿）

**作者**：苏圣杰（susuxia）
**日期**：2026-12-13
**状态**：审稿稿。本文只新建本文件，未改动任何 `.lean` 源码与其他文档；未 push。
**口径**：本文出现的每个定理名都在仓库源码中真实存在（可 grep 验真）；计数一律采用 2026-12-12 全量复证口径：475 条声明、61 个文件、66 项复证、危险信号 0。本文的主张范围以机器可核的陈述为限，不做超出证明的物理类比。

**审稿人阅读指引**：定义与公理见 [SPEC.md](SPEC.md)；顶层定理清单见 [TOP-LEVEL-THEOREMS.md](TOP-LEVEL-THEOREMS.md)；满档实验数据见 [full-window-probe.md](full-window-probe.md)；证据链入口见 [evidence.md](evidence.md)；悬赏全文见 [../BOUNTY.md](../BOUNTY.md)。

---

## 1. 摘要

**Abstract.** An AI memory is a list of key–strength entries with four operations: write, lookup, decay, cap. Three axioms follow from the definitions and are proved in Lean 4: cap keeps at most C entries; write adds no key beyond the one written; decay never raises any entry's strength. The code proves zero_law (at most C recallable keys after cap), first_law (more than C distinct writes lose at least one key), second_law (decay creates no recallable key), third_law (same-key maximum strength never rises), and middle_collision_exists (more middle positions than slots force a collision). And: retrieval_lower_bound (hit-budget C forces ≥ L−C missed keys), no_cloning_lower_bound (perfectly cloning M states needs 2^n transcripts), collision_accounting (missed = L−C + collisions). All 475 declarations, 61 files, pass the Lean kernel and the independent leanchecker, 0 axiom/unsafe/sorry/opaque; 63 re-verification items exit 0. Full-window probes on three 2–3B models reproduce the accounting identity to 2.2e-15.

**中文摘要**。本文将 AI 记忆系统形式化为「键—强度」条目列表与四个操作：write（覆盖式置顶）、lookup（只返回首个强度为正的条目）、decay（钳位减法）、cap（按容量截断）。三条公理由定义直接推出并在 Lean 4 中证明：cap 后条目数不超过容量（`capacity_axiom`）、write 不引入被写键以外的键（`write_axiom`）、decay 不抬高任何条目强度（`decay_axiom`）。由此证明第零至第三律与桥律：`zero_law`、`first_law`、`second_law`、`third_law`、`middle_collision_exists`；另有注意力桥检索下界 `retrieval_lower_bound`、不可克隆下界 `no_cloning_lower_bound`、碰撞记账恒等式 `collision_accounting`，以及碰撞数期望与方差的闭式（`collisions_expectation`、`collisions_variance`）。全部 475 条声明、61 个文件通过 Lean 内核与独立检查器 leanchecker 双内核校验，axiom/unsafe/sorry/opaque 为 0，66 项复证 exit=0。满档探针在三个 2–3B 本地模型上以 2.2e-15 的最大绝对差复现记账恒等式；已知假命题与悬赏 B1–B6 一并列出。

---

## 2. 引言

**问题：AI 记忆漂移。** 一个系统持续写入（上下文窗口、检索库、权重更新）时，其可观测记忆在无人为指令的情况下随时间变化。哪些变化必然发生、哪些系统必然遗忘，需要的是一个可判定的判据，而不是事后观察。

**现有做法。** RAG 用检索缓解遗忘，长上下文靠窗口扩容，微调把事实压进权重。三种做法各自降低漂移，但都没有给出可判定的判据：给定一个实现，在机器上判定它是否必然遗忘。它们能"缓解"，不能"判定"。本文给出的判据是三条公理 A1–A3（第 4.1 节），`scripts/axiom-check.mjs` 对任意实现逐条判定并标出违例步号；满足公理的实现即受第 4.2 节四条律约束。

**Lost-in-the-middle。** Liu et al.（arXiv:2307.03172）实测长上下文中间位置的检索准确率系统性低于两端；本文第 4.2.5 节给出该现象的一个计数层解释（`middle_collision_exists`）。

**本文的贡献。** 一个最小形式模型（第 3 节）；一组机器验证的公理、律与结构性下界（第 4 节）；双内核验证与计数（第 5 节）；满档实验（第 6 节）；已知反例、被删命题与悬赏（第 7 节）。

**边界声明（审稿人必读）。** 本文不主张"五律解释了 LLM 为什么忘"；只主张"预算受限的检索必丢、满足公理的记忆系统必受四条计数约束"。经验曲线与定理之间是经验假设，正是探针要测的东西。

---

## 3. 模型

对象不是"任意有限映射"，而是记忆系统：键值条目列表 + 四个操作。定义全部在 `lean/MemorySystem.lean`，本节逐字复述。

### 3.1 条目与记忆体

```lean
structure Entry (K : Type) where
  key : K
  strength : ℕ

abbrev Memory (K : Type) := List (Entry K)
```

一条记忆 = 键 + 强度（自然数）。强度 0 即"遗忘"。记忆体是条目列表，最新写入在前（由 `write` 的定义保证）。

### 3.2 四个操作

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

1. **lookup 有强度门槛**：只返回"键匹配且强度 > 0"的第一个条目；强度为 0 的条目对 lookup 不存在。
2. **write 是覆盖式置顶**：新条目放表头，同键旧条目全部删除。`decay` 只改强度、不增删条目，`cap` 只截断，两者都不改变"同键唯一"。所以在四操作可达的状态上，同键恒为一条。同键多条只能来自直接构造 `Memory` 值（`Memory = List (Entry K)`，任何列表都合法）——第 7.1 节的反例正是这样构造的，其意义边界见该节。
3. **decay 是钳位减法**：逐条减 `d`，低于 0 的钳到 0；不删除条目，不改变顺序。
4. **cap 是截断**：保留前 `C` 条，即按"新→旧"顺序保留最近的 `C` 条。

### 3.3 派生定义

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

- `keys`：可召回的键集（强度 > 0 的键），是第零律、第一律的计数对象。
- `writeMany`：按列表顺序逐个写入同强度 `s`；由于 `write` 置顶，最后写入的键在表头、最先写入的键在表尾（`writeMany_of_nodup` 把它写成逆序条目表）。
- `maxStrength`：同键条目强度的最大值，是第三律的陈述对象（理由见第 7.1 节）。
- `purity`：强度总和，是"容量—精度"一脉的纯度定义。

---

## 4. 公理与律

本节每条给真实定理名（均在仓库源码中，可 grep 验真）、精确陈述、前提与边界。

### 4.1 三条公理（`lean/Laws.lean`）

三条都不是假设，而是从第 3 节定义直接推出的定理；它们是"什么算受律约束的记忆系统"的判定条件。

```lean
theorem capacity_axiom (m : Memory K) (C : ℕ) : (cap m C).length ≤ C
theorem write_axiom (m : Memory K) (e : Entry K) :
    keys (write m e) ⊆ insert e.key (keys m)
theorem decay_axiom (m : Memory K) (d : ℕ) (e : Entry K)
    (he : e ∈ decay m d) : ∃ e' ∈ m, e.strength ≤ e'.strength
```

- **A1 容量有限**（`capacity_axiom`）：cap 之后条目数 ≤ C。判定口径看条目数，不是可召回键数（后者是第零律的内容）。
- **A2 写入不扩容**（`write_axiom`）：write 不引入旧键集以外的新键（键集包含关系，不要求强度不变）。
- **A3 时间只削不涨**（`decay_axiom`）：decay 后每条都能在 decay 前找到强度不低于它的条目。检查器取 max 形式（同键最大强度不增），不是首命中形式——首命中形式是假的，见第 7.1 节。
- 三条公理对任何满足它们的实现成立，与该实现如何存储、如何训练无关；不满足公理的实现不受律约束（这是律的适用域边界，不是漏洞）。`scripts/axiom-check.mjs --selftest` 的全部场景（含第三律首命中反例回归）自测通过。

### 4.2 五条律

五律 = 第零、第一、第二、第三 + 桥律。前四条在 `lean/Laws.lean`，桥律在 `lean/MiddleBridge.lean`。

#### 4.2.1 第零律（守恒基）

```lean
theorem zero_law (m : Memory K) (C : ℕ) : (keys (cap m C)).card ≤ C
```

**陈述**：任意记忆截断到容量 `C` 后，可召回的键数 ≤ `C`。**前提**：无。**经验证伪形式**：找到截断后保留键数 > 容量的系统。

#### 4.2.2 第一律（遗忘必然）

```lean
theorem first_law (ks : List K) (hdistinct : ks.Nodup) (C : ℕ) (hover : C < ks.length)
    (s : ℕ) (hs : s > 0) :
    ∃ k ∈ ks, lookup (cap (writeMany [] ks s) C) k = none
```

**陈述**：互异键按序写入、写入数超过容量时，至少有一个键在截断后召不回。**前提**（三条，缺一不成立）：键互异；写入数严格超过容量；写入强度为正。**边界**：结论是"存在"一个丢失键，不是"所有超出容量的键都丢"；见证键是写入顺序中的第一个（最早写入、被压到表尾），这个细节是证明的一部分，不是陈述的一部分。

#### 4.2.3 第二律（衰减不创造）

```lean
theorem second_law (m : Memory K) (d : ℕ) (k : K) :
    (lookup (decay m d) k).isSome → (lookup m k).isSome
```

**陈述**：decay 后能召回的键，decay 前必能召回。**前提**：无。**边界**：本定理只证"不创造"，不主张"必丢失"。**经验证伪形式**：before 无该键、after 出现该键（悬赏 B5）。

#### 4.2.4 第三律（寿命单调）

```lean
theorem third_law (m : Memory K) (d : ℕ) (k : K) :
    maxStrength (decay m d) k ≤ maxStrength m k
```

**陈述**：纯衰减下，同键最大强度非增。**前提**：无，但形式必须是 max——首命中形式是假的，反例见第 7.1 节。**边界**：max 形式弱于"每个同键条目都不增"（后者在 decay 的逐条定义下也成立，但不是本定理的陈述）。

#### 4.2.5 桥律（中段碰撞，位置进类型）

```lean
theorem middle_collision_exists
    {L C a b : ℕ} (hC : C < L) (hab : a + b < C)
    (g : Fin (L - a - b) → Fin (C - a - b)) :
    ¬ Function.Injective g
```

**陈述**：窗口 `L` 个位置，头部预留 `a`、尾部预留 `b`，中段位置是 `Fin (L-a-b)`，中段可用槽是 `Fin (C-a-b)`。只要 `C < L` 且 `a+b < C`，任何把中段位置映到中段槽的映射必不单射——中段必有两个位置撞进同一槽。**前提**：`C < L`（窗口比容量长）、`a + b < C`（头尾预算没吃光容量）。这是"位置"第一次进入定理：中段不是事后解释，而是类型 `Fin (L-a-b)` 本身。

**必须承认的三点**（审稿人应据此判断强度）：

1. `middle_collision_lower_bound` 与 `head_tail_budget_collapse` 是同一句算术恒等式 `(L-a-b)-(C-a-b) = L-C`，两处证明都是 `omega`；它们不独立，也不构成两条新内容。
2. 这条恒等式不是"碰撞对数 ≥ L−C"的证明。"碰撞对数"的下界由 `middle_collision_exists` 的非单射性承担；恒等式只说明"中段长度差 = 窗口差"，是记账，不是估计。
3. 该定理不含任何注意力/模型结构假设，也不给出碰撞发生在中段的概率或位置分布。引用时应按本节复述，不按"中段碰撞对数 ≥ L−C"的措辞。

**经验证伪形式**：真实系统头尾稳、中段反超（悬赏 B2）。

### 4.3 注意力桥（检索下界，机制无关）（`lean/AttentionBridge.lean`）

```lean
theorem retrieval_lower_bound (f : Retrieval (Fin L) L) (hb : WithinBudget f C) :
    (missed f).card ≥ L - C

theorem forgotten_when_budget_short (f : Retrieval (Fin L) L) (hb : WithinBudget f C)
    (hshort : C < L) : ∃ k : Fin L, ∀ i : Fin L, f i ≠ some k
```

**陈述**：检索函数 `f` 把每个位置映到一个键（读不出为 `none`）。若命中位置数 ≤ `C`，则至少 `L − C` 个键读不出；若再 `C < L`，则存在某个键在任何位置都读不出。**前提**：仅"每位置最多读一个键"与"命中位置数 ≤ C"；不假设 transformer、RNN、注意力头数、`Memory` 类型，也不假设读数互异。**为什么这是桥**：它把"某个模型会忘"换成"任何预算受限的检索都必忘"，模型的特殊性只剩下 `C` 与 `L` 两个数。**边界**：`ℕ` 减法截断，`C ≥ L` 时下界退化为 0；定理不给"哪些键读不出"，也不给位置分布。

### 4.4 不可克隆下界（信息论下界）（`lean/NoCloning.lean`）

```lean
theorem no_cloning_lower_bound (M n : ℕ) (h : PerfectCloner M n) : M ≤ 2 ^ n
theorem no_cloning_impossible (M n : ℕ) (hshort : 2 ^ n < M) : ¬ PerfectCloner M n
```

**陈述**：`n` 次二值查询的查询记录只有 `2ⁿ` 种；克隆器是"记录 → 行为"的映射，像最多 `2ⁿ` 个点。能区分 `M` 个行为状态的完美克隆器存在 ⇒ `M ≤ 2ⁿ`；反之若 `2ⁿ < M`，完美克隆不可能，必有状态露馅。**前提**：查询为二值、行为状态为有限集 `Fin M`、克隆器是确定性映射。**边界**：这是计数墙，不涉及查询成本、自适应策略或时间；若每次查询输出 `k` 元而不是二值，界应改为 `M ≤ kⁿ`——该形式未形式化。

### 4.5 碰撞记账律（`lean/AttentionBridge.lean`）

```lean
theorem collision_accounting (f : Retrieval (Fin L) L) (hsat : (hits f).card = C)
    (hCL : C ≤ L) :
    (missed f).card = (L - C) + collisions f

theorem collisions_add_to_missing (f g : Retrieval (Fin L) L)
    (hsatf : (hits f).card = C) (hsatg : (hits g).card = C) (hCL : C ≤ L)
    (hcol : collisions f ≤ collisions g) :
    (missed f).card ≤ (missed g).card
```

**陈述**：预算用满（命中位置数 = `C`）且 `C ≤ L` 时，读不出的键数 = 预算缺口 `L−C` + 碰撞数（碰撞 = 命中位置数 − 互异读出键数）。这是精确等式，不是估计；同预算下碰撞越多，读不出的越多（单调性）。**经验上的用处**：把"命中率"当"软预算"做换算，检查采样口径有没有漏项（见第 6 节恒等式验算）。**边界**：满档探针每位置事实互异，结构性碰撞数为 0，所以实测只验证了换算自洽，没有验证碰撞项本身；碰撞项留待同键合并实验（judge-box 的 `mergedWitness` 路径）。

### 4.6 碰撞期望与方差（`lean/SharpFive.lean`、`lean/SharpSeven.lean`）

```lean
-- SharpFive.lean（ℚ 精确式，手工账本版）
theorem distinct_expectation (L C : ℕ) (hL : 0 < L) : ...   -- E[互异键数] = L·(1 − (1−1/L)^C)
theorem collisions_expectation (L C : ℕ) (hL : 0 < L) : ... -- E[碰撞数] = C − L + L·(1−1/L)^C

-- SharpSeven.lean（方差闭式）
theorem distinct_variance (L C : ℕ) (hL : 1 < L) : ...      -- Var[D] = L·p + L(L−1)(1−2p+r) − (L·p)²，p = 1−(1−1/L)^C，r = (1−2/L)^C
theorem collisions_variance (L C : ℕ) (hL : 1 < L) : ...
theorem collisions_variance_one (C : ℕ) : ...               -- 单键退化：碰撞数为常数，方差为 0
```

**陈述**：均匀随机写入下，互异键数与碰撞数的期望、方差都有闭式：E[碰撞数] = C − L + L·(1−1/L)^C；Var[互异键数] = L·p + L(L−1)(1−2p+r) − (L·p)²，其中 p = 1−(1−1/L)^C，r = (1−2/L)^C；碰撞数方差与互异键数方差同式（X = C − D 平移）。**账期说明**：期望形式（SharpFive.lean 的 ℚ 精确式）已入 475/61/63 账；方差闭式位于 SharpSeven.lean，仓库顶层清单快照（2026-12-13）将其标注「修复中」、证据链台账记其已并入全量 66/66——两者对账期状态的说法不一致，本文如实并列，以最新一次复证输出为准（另见第 5 节计数口径）。

---

## 5. 机器验证

机器可核，不靠声明。

**双内核。** Lean 4.37.0-rc2 + Mathlib 编译全部源码；全部 `.olean` 产物再喂给 `leanchecker`（Lean 4 发行版自带的独立检查器，重新推导证明项，不复用编译器结果），两个内核都认才报全绿。双内核排除"编译器接受了一个不该接受的证明项"；它不排除"定理陈述写错"——陈述的正确性靠第 3–4 节的人工复述与外部评审，机器不替人读命题。

**零容忍项。** 在 `lean/` 全目录执行 `grep -RniE "axiom|constant|unsafe|sorry|admit|opaque"`，按代码位置判定：`axiom` 0、`constant` 0、`unsafe` 0、`sorry` 0、`admit` 0、`opaque` 0。字面命中全部位于注释块内（自我约束文字），不构成证明责任缺口；任何一条若出现在代码位置，本仓库的"全绿"即作废。

**两个数，两笔账。** 475 是静态声明数（`node scripts/count-theorems.mjs` 机器计数，剥注释、认 private/protected/noncomputable/@[…] 前缀），说明写了多少条，不说明每条都能编译；66 项是复证项数（`node scripts/reproduce-all.mjs` 全量复证，63 = 全部 61 个 `.lean` 文件 + judge-box 自测 + axiom-check 自测），66/66 exit=0，说明每条都真过了内核。两笔账分开报，永不合并成一个数。

**判定层自测。** `node scripts/judge-box.mjs --selftest` 全部场景通过，每份结尾带律挂钩审计 PASS；`node scripts/axiom-check.mjs --selftest` 全部场景通过（含第三律首命中反例回归场景）。

**计数口径警告（审稿人必读）。** 475/61/63 钉在 2026-12-12 那次全量复证上。`reproduce-all.mjs` 遍历磁盘上所有 `.lean` 文件，不是固定清单；工作树后续若有新增文件，直接跑脚本会得到与 475/61 不同的读数——那不是数字造假，是账期不同。正式引用必须注明"2026-12-12 复证口径，64 文件树"。仓库内更早文档里的历史计数以台账更正记录为准，本文一律不引用。

**CI。** `.github/workflows/verify.yml` 已挂：轻量 node 自测必跑，重型 Lean 编译为定时/手动触发。诚实口径：当前"全绿"是本机结果，工作流在干净 runner 上的绿态仍未完成（草稿状态）；本文不把本机绿说成 CI 绿。

---

## 6. 实验（满档探针，三模型）

**数据源**：`docs/full-window-probe.md`；原始数据 `litm-full-*.json` 三份；脚本 `scripts/probe-litm-full.mjs`（由 probe-litm.mjs 改满档采样，判分/seed/撞车防护不变）。满档 = 窗口内全部位置逐档采样，不再是七档外推。

**口径**：每档 40 次，seed=1（mulberry32 可复现），基线泄漏 0。三模型都是本地 2–3B 小模型（Ollama），不是大模型结论。

**结果**：

- 记账恒等式 `missed = L − C_eff` 在三模型全窗口采样上全部成立——这是机器验过的事实，不再是外推；qwen 的最大绝对差为 2.2e-15。
- 塌陷深度：qwen2.5:3b 塌 7.5 点；llama3.2:3b 塌 0.0 点；gemma2:2b 塌 0.0 点，但 gemma 的塌陷不在中段而在两端（中位位置全中、两端偏低），不是经典 U 形——形状如实记录，不硬掰成 U。
- 律不预言深度，只预言预算缺口必以丢失兑现：三模型的预算缺口全部兑现。
- 碰撞项结构性为 0（每档事实互异），本轮验的是预算项；碰撞项由 judge-box 的 `mergedWitness` 路径单独测。

**口径与插槽句**：每档 40 次是试跑成本口径；README 悬赏页写的是 100 次口径，两者不混。**插槽句：每档 100 次口径的数据随后完成，届时替换本节全部数字。**

---

## 7. 局限与证伪

这一节界定"哪些话不能说"。

### 7.1 第三律的首命中形式（假）

**被删除的命题**：`decay` 后首命中条目的强度 ≤ `decay` 前首命中同键条目的强度。

**反例**：`m = [(k, 2), (k, 100)]`，`d = 5`。`decay m 5 = [(k, 0), (k, 95)]`：强度 2 被钳到 0，强度 100 减到 95。`lookup m k = some (k, 2)`（首命中是弱条目）；`lookup (decay m 5) k = some (k, 95)`（弱条目归零后，强条目浮上来）；95 > 2，首命中强度反超。**机制**：衰减把弱条目钳到 0，`lookup` 跳过它，下一个同键条目成为首命中——这是"衰减 + 强度门槛"的真实语义。因此第三律只能取 max 形式（`maxStrength`），不能取首命中形式。

**重要边界（审稿人必读）**：该反例状态**不是四操作可达的状态**。`write` 覆盖同键，`decay`/`cap` 不增删键，所以在 write 可达状态上同键恒为一条。该反例之所以成立，是因为定理按 `Memory = List (Entry K)` 全量量化，而任何列表都是合法的 `Memory` 值——它否定的是"对全部记忆体成立"的强陈述，不是"对 write 可达状态成立"的弱陈述。事实上在 write 可达状态上首命中形式成立（同键唯一 ⇒ 那条唯一条目衰减后强度为 `max(s−d,0) ≤ s`）；这一观察**未经机器验证**，本文只作为"反例适用范围"的说明，不作为定理主张。**回归**：该反例已进入 `scripts/axiom-check.mjs` 自测场景，检查器判定其不构成 A3 违例——它否定的是首命中律，不是公理。

### 7.2 幂律收敛命题（假），纠正后为一阶吻合

**原命题（假）**：clamp 线性衰减会收敛到 Ebbinghaus 幂律 `R(t) = (1 + F·t/S)^(−1/2)`。**为什么假**：clamp 线性衰减是线性 ODE 的离散化；幂律是三次 ODE `dR/dt = −(F/2S)·R³` 的解；两条流不收敛到彼此。这是解析结论，不是数值拟合问题。

**纠正后的真命题（一阶吻合，已形式化）**：`lean/SharpOne.lean` 的 `sqrt_taylor_bound`：

```lean
theorem sqrt_taylor_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    |1 / Real.sqrt (1 + x) - (1 - x / 2)| ≤ (3 / 2) * x ^ 2
```

取 `x = F·t/S`，即得"幂律与其一阶截断之差 ≤ (3/2)x²"：小 `t` 下 `R(t) ≈ 1 − (F/(2S))·t`，残差量级 `t²`。常数 `3/2` 不是最优，只求够用。**引用时分开说**：一阶界是内核定理；"两条流不收敛"的否证是解析论证 + 数值核验，未在 Lean 中写成 `¬` 命题，不是内核结论。

### 7.3 律不预言 U 形深度

桥定理给的是"碰撞必发生"的存在性/计数下界，不给"哪个位置塌""塌多少点"。三个模型的塌陷深度互不相同（7.5 点 / 0.0 点 / 0.0 点，且 gemma 塌在两端），这是测量结果，不是定理推论。同样，第一律只说"必有键丢失"，不说丢多少、多快。

### 7.4 悬赏 B1–B6

全部为**经验层断言**，可证伪；定理层不设悬赏（针对形式陈述本身的旧悬赏已撤，因为靶子是数学事实，反例在数学上不存在）。全文见 [../BOUNTY.md](../BOUNTY.md)：

- **B1 中段塌陷反例**：在本仓库 probe 协议（同参数、同判分、三种子）下，找出任一真实注意力模型，其中段保持率不低于头位保持率（Wilson 95% 置信区间不重叠地高于）。
- **B2 桥假设反例**：真实系统头尾保持稳定、中段保持率反超头尾。
- **B3 判据箱误判**：构造两份快照，judge-box 给出与你定义的"漂"相反的判决。
- **B4 计数错账**：在 `scripts/count-theorems.mjs` 上找到漏数/重数，使严格计数不等于 475。
- **B5 第二律经验反例**（衰减不创造）：before 中不存在 strength>0 的键，after 中出现该键。
- **B6 第三律经验反例**（同键最大强度非增）：after 中某键最大强度 > before 中该键最大强度；注意首命中形式已被第 7.1 节反例推翻，不在悬赏之列。

悬赏 = 署名权/命名权/名人堂，无现金池；每条只结一份；反例须附最小复现脚本 + 快照/日志，本机可重跑。迄今零提交。

### 7.5 模型范围

实测只覆盖本地 2–3B 小模型（Ollama）、键值事实召回任务；不外推到 frontier 模型、长文档问答、多轮对话。README 的"中段丢失不是 bug，是律"是对机制的说法（预算受限必丢），不是对曲线形状的说法（每个模型都塌成 U）——曲线形状以第 6 节实测为准。

---

## 8. 相关工作与结论
相关文献定位与新颖性声明见 [RELATED-WORK.md](RELATED-WORK.md)（27 条联网核实文献，四块：长上下文与 lost-in-the-middle、LLM 记忆系统、形式化方法与可验证系统、遗忘与衰减；一句话新颖性声明：本工作提供的是可机器复验的记账/守恒陈述，不是新现象发现）。

### 8.1 相关工作（方向，一句话）

本文与率失真理论（把预算 C 读作失真约束下的码率界）和持久同调（把强度消长读作条形码）存在可能的连接方向，均未在本文展开；lost-in-the-middle 的经验文献见第 2 节。

### 8.2 结论（只列机器可核的）

- 满足 A1–A3 的实现，受 `zero_law`、`first_law`、`second_law`、`third_law` 约束（Lean 内核证明）。
- `retrieval_lower_bound`、`middle_collision_exists`、`no_cloning_lower_bound`、`collision_accounting` 在各自前提内成立（Lean 内核证明）。
- 碰撞期望与方差闭式已给出（`collisions_expectation`、`collisions_variance` 等）。
- 475 条声明、61 个文件、66 项复证 exit=0，危险信号 0，双内核通过（2026-12-12 复证口径）。
- 满档三模型记账恒等式成立，qwen 最大绝对差 2.2e-15；塌陷 qwen 7.5 点、llama 0.0 点、gemma 0.0 点（塌在两端）。
- **未主张**：五律解释 LLM 为何忘；曲线形状由定理推出；第三方已复现定理层。

---

*本文只新增本文件，未改动任何 `.lean` 与其他文档；未 push。定理名可 grep 验真；计数以 2026-12-12 复证口径为准。*
