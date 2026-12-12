# 相关工作与文献定位（Related Work）

**状态**：本文件是 [PREPRINT.md](PREPRINT.md) §8.1「相关工作（方向，一句话）」的正式展开，回应审稿人"缺相关工作定位与新颖性论证"的意见。本文只新增本文件，未改动任何 `.lean` 源码与其他文档；未 push。
**口径**：与 PREPRINT 一致——文中出现的定理名全部在仓库源码中真实存在（可 grep 验真）；计数一律采用 2026-12-12 全量复证口径（431 条声明、61 个文件、63 项复证、危险信号 0）。
**文献真实性承诺**：下文全部文献条目为真实文献，标题、作者、年份、venue、arXiv 号于 2026-12-13 经 arXiv API / ACL Anthology / ACM DL / IEEE Xplore / JMLR / psycnet 逐条联网核实（核实方式见文末附录）。核实不到 arXiv 号的条目不写 arXiv 号；软件条目（LangChain）如实标注为软件，不冒充论文。
**条目格式**：作者. 标题. venue / arXiv, 年份.

---

## 1. 长上下文与 lost-in-the-middle

前人把"上下文变长之后模型读不读得出东西"做成了一条可测的经验线。Liu 等人的测量是这条线的起点；其后工作分三股：**机制归因与缓解**（注意偏置校准、位置无关训练）、**位置偏置的架构机制**（attention sink）、**评测协议**（合成基准与真实任务基准）。

1. Liu, N. F., Lin, K., Hewitt, J., Paranjape, A., Bevilacqua, M., Petroni, F., Liang, P. Lost in the Middle: How Language Models Use Long Contexts. TACL 12, 2024 / arXiv:2307.03172, 2023.
   —— 在多文档问答与键值检索上实测：相关信息位于上下文两端时表现最高，位于中段时系统性下降；即使是显式长上下文模型也如此。**现象级发现**：U 形曲线的经验标准就出自这篇。
2. Hsieh, C.-Y., Chuang, Y.-S., Li, C.-L., Wang, Z., Le, L. T., Kumar, A., Glass, J., Ratner, A., Lee, C.-Y., Krishna, R., Pfister, T. Found in the Middle: Calibrating Positional Attention Bias Improves Long Context Utilization. Findings of ACL 2024, 2024 / arXiv:2406.16008.
   —— 把 lost-in-the-middle 归因于与相关性无关的 U 形注意偏置（首尾 token 注意力偏高），用训练无关的校准机制压平该偏置，RAG 场景增益最高约 15 个百分点。中段问题的首个"校准"路线。
3. He, J., Pan, K., Dong, X., Song, Z., Liu, Y., Sun, Q., Liang, Y., Wang, H., Zhang, E., Zhang, J. Never Lost in the Middle: Mastering Long-Context Question Answering with Position-Agnostic Decompositional Training. ACL 2024 / arXiv:2311.09198, 2023.
   —— 用注意力强化多文档问答（ASM QA）微调使信息搜寻能力位置无关；打乱顺序设置下相对最强基线有 13.7 个点的绝对增益。中段问题的"训练"路线。
4. Xiao, G., Tian, Y., Chen, B., Han, S., Lewis, M. Efficient Streaming Language Models with Attention Sinks. ICLR 2024 / arXiv:2309.17453, 2023.
   —— 发现初始 token 作为 attention sink 吸收大量注意力，流式部署时保留 sink 即可远超滑窗基线；这是"首部位置特权"的机制层证据，与 U 形曲线的首部端对应。
5. Hsieh, C.-P., Sun, S., Kriman, S., Acharya, S., Rekesh, D., Jia, F., Zhang, Y., Ginsburg, B. RULER: What's the Real Context Size of Your Long-Context Language Models? COLM 2024 / arXiv:2404.06654, 2024.
   —— 指出 needle-in-a-haystack 只有浅层检索含义，构造合成基准 RULER：宣称 32K 以上窗口的模型里只有一半在 32K 长度仍保持可用表现。是"位置×容量"评测口径的收紧，与本仓库满档探针的采样哲学同向。
   （另见 LongBench：Bai, Y. 等. LongBench: A Bilingual, Multitask Benchmark for Long Context Understanding. ACL 2024 / arXiv:2308.14508, 2023. 真实任务侧的长上下文基准。）

**与本工作的关系**。前人做了：现象的测量与基准化（Liu、RULER、LongBench）、机制归因与缓解（Found in the Middle、Never Lost、StreamingLLM）。缺口在于：缓解路线改的是模型或解码行为，且只回答"这个模型塌不塌"，没有一条给出机制无关、机器可核的"预算受限的检索必然丢失"这一计数下界。本工作强的部分：`middle_collision_exists`（中段位置多过中段槽位则必撞）、`retrieval_lower_bound`（命中预算 C 则至少 L−C 个键读不出）、`collision_accounting`（missed = L−C + 碰撞数的精确等式）都是 Lean 内核定理，且满档三模型探针以最大绝对差 2.2e-15 复现记账恒等式。本工作弱的部分必须写明：定理不含任何注意力/模型结构假设，不预言塌陷深度与曲线形状；实测 qwen2.5:3b 塌 7.5 点、llama3.2:3b 塌 0.0 点、gemma2:2b 塌在两端而非经典 U——这些差异我们只能记录，不能解释。lost-in-the-middle 是 Liu 等人的现象级发现，本仓库对该现象只是**复现 + 记账律**，不主张发现、不主张解释。

## 2. LLM 记忆系统

这一线横跨工程与学术两翼：工程侧是产品化的记忆层（存储、检索、过期与蒸馏）；学术侧是反思、图检索、压缩等记忆机制的实证研究。

1. Packer, C., Wooders, S., Lin, K., Fang, V., Patil, S. G., Stoica, I., Gonzalez, J. E. MemGPT: Towards LLMs as Operating Systems. arXiv:2310.08560, 2023.
   —— 把上下文窗口当主存、外部存储当分页，由 LLM 自身调度记忆进/出窗口；开源项目现名 Letta。是"窗口即容量、外存即记忆"范式的代表，与本仓库把窗口容量 C 当预算的做法同构但未公理化。
2. Chhikara, P., Khant, D., Aryan, S., Singh, T., Yadav, D. Mem0: Building Production-Ready AI Agents with Scalable Long-Term Memory. arXiv:2504.19413, 2025.
   —— 生产级记忆层：从对话动态抽取、整合、检索显著信息，带图记忆变体；LOCOMO 基准上相对全上下文方案 token 成本降 90% 以上。工程侧记忆系统的最新代表。
3. Rasmussen, P., Paliychuk, P., Beauvais, T., Ryan, J., Chalef, D. Zep: A Temporal Knowledge Graph Architecture for Agent Memory. arXiv:2501.13956, 2025.
   —— 时序知识图谱引擎（Graphiti）记忆层，在 Deep Memory Retrieval 基准上以 94.8% 超过 MemGPT 的 93.4%，LongMemEval 上延迟降 90%。与前两条同属"服务型记忆层"。
4. Park, J. S., O'Brien, J. C., Cai, C. J., Morris, M. R., Liang, P., Bernstein, M. S. Generative Agents: Interactive Simulacra of Human Behavior. UIST 2023 / arXiv:2304.03442, 2023.
   —— 给 agent 配"记忆流 + 检索（recency/importance/relevance）+ 反思"三层，产生可信的长期行为。学术侧长期记忆 agent 的奠基工作。
5. Gutiérrez, B. J., Shu, Y., Gu, Y., Yasunaga, M., Su, Y. HippoRAG: Neurobiologically Inspired Long-Term Memory for Large Language Models. NeurIPS 2024 / arXiv:2405.14831, 2024.
   —— 按海马体索引理论做个性化 PageRank 图检索，单步多跳检索可比基线快 10–30 倍、便宜 6–13 倍。学术侧"记忆增强检索"的近年代表。
   （软件侧另有 LangChain：langchain-ai/langchain, GitHub, 2022——其 `Memory` 类在 v0.3 起被标记弃用，本身是框架而非论文；学术侧另见 MemoryBank：Zhong, W. 等. MemoryBank: Enhancing Large Language Models with Long-Term Memory. AAAI 2024 / arXiv:2305.10250, 2023；A-MEM：Xu, W. 等. A-MEM: Agentic Memory for LLM Agents. arXiv:2502.12110, 2025；context engineering 一脉的 prompt 压缩见 Jiang, H., Wu, Q., Lin, C.-Y., Yang, Y., Qiu, L. LLMLingua: Compressing Prompts for Accelerated Inference of Large Language Models. EMNLP 2023 / arXiv:2310.05736, 2023.）

**与本工作的关系**。前人做了：把"记忆"落成存储层、调度策略、检索与蒸馏的具体机制，每个系统自己定义 write/decay/cap 的语义（MemGPT 的页调度、Mem0 的抽取-整合、Zep 的时序图）。缺口在于：没有一个系统给出**可机器判定的行为规范**——"怎样的 write/decay/cap 行为必然导致怎样的计数后果"，以及逐条判定一个具体实现是否满足它。本工作强的部分：A1–A3 三条公理（`capacity_axiom`、`write_axiom`、`decay_axiom`）加上 `scripts/axiom-check.mjs`，把"受律约束"从口头描述变成可判定谓词，对任意实现输出违例步号。本工作弱的部分：模型是键—强度列表的最小抽象，不覆盖向量库 ANN 检索、语义相似度、图结构、记忆蒸馏与反思；也**尚未**对 Mem0/Zep/Letta 的具体实现跑过 axiom-check（这是可做的后续工作，本文不把它说成已有结论）。与这一线的准确关系是：它们定义实例，我们定义约束；不是"我们的记忆系统比它们好"。

## 3. 形式化方法与可验证系统

这一线回答审稿人的问题："形式化对 AI 记忆是不是新贡献"。文献层面的事实是：形式化 + 机器核验是三十年以上的成熟方法论，本仓库没有贡献任何新的证明技术。

1. de Moura, L., Kong, S., Avigad, J., van Doorn, F., von Raumer, J. The Lean Theorem Prover (System Description). TACAS 2015, 2015.
   —— Lean 定理证明器的系统描述：依赖类型内核、可扩展策略语言。本仓库的全部形式化（Lean 4.37.0-rc2 + Mathlib）建立在这套现成工具上。
2. The mathlib Community. The Lean Mathematical Library. CPP 2020 / arXiv:1910.09336, 2020.
   —— 社区维护的统一数学库，本仓库 `lakefile.lean` 依赖其 tag `v4.37.0`。我们复用了它的 `Finset`、`List`、算术与 `omega`，没有为三守恒新建任何基础数学。
3. Klein, G., Elphinstone, K., Heiser, G., Andronick, J., Cock, D., Derrin, P., Elkaduwe, D., Engelhardt, K., Kolanski, R., Norrish, M., Sewell, T., Tuch, H., Winwood, S. seL4: Formal Verification of an OS Kernel. SOSP 2009, 2009.
   —— 真实系统级形式验证的标杆：微内核的功能正确性证明。对照它，本仓库的对象是最小抽象模型，规模与真实性差距必须承认。
4. Leroy, X. Formal Verification of a Realistic Compiler. Communications of the ACM 52(7), 2009.
   —— CompCert：真实编译器的机器核验。与本仓库共享同一纪律——"机器认了才算数"，差别在对象规模：编译器 vs 键值列表。
5. Pineau, J., Vincent-Lamarre, P., Sinha, K., Larivière, V., Beygelzimer, A., d'Alché-Buc, F., Fox, E., Larochelle, H. Improving Reproducibility in Machine Learning Research (A Report from the NeurIPS 2019 Reproducibility Program). JMLR 22, 2021.
   —— ML 复现性清单与报告制度的出处：实验侧"可复验"的标准做法。本仓库的 63 项复证、seed 固定（mulberry32, seed=1）、`reproduce-all.mjs` 全量重跑，执行的是同一套标准，不是新标准。

**与本工作的关系**。前人的事实：形式化方法（Lean/Mathlib）、系统级验证（seL4/CompCert）、实验复现标准（Pineau 清单）全部先于本仓库存在且成熟。缺口与本文位置：把形式化**用在 AI 记忆的守恒/记账陈述**这个对象上是新的，但"用形式化"本身不是贡献——贡献只在对象选择（一组可证伪的计数陈述）与执行纪律（Lean 内核 + leanchecker 双内核、axiom/unsafe/sorry/opaque 全 0、63/63 复证）。本工作弱的且必须写明的地方：对象规模远小于 seL4/CompCert；CI 工作流仍是草稿、绿态是本机结果不是干净 runner 结果；机器只核证明项、不替人读命题，定理陈述的正确性仍依赖人工复述（SPEC.md §6.3 同口径）。所以对审稿人的问题，本文的诚实回答是：**形式化对 AI 记忆不是新贡献，它是可信度手段；新的是被形式化的那条陈述本身。**

## 4. 遗忘与衰减

三条并行的文献线：人类记忆的经验衰减曲线（心理学）、机器学习遗忘（隐私动机的权重删除）、信息论的压缩—保真权衡（率失真）。

1. Ebbinghaus, H. Über das Gedächtnis: Untersuchungen zur experimentellen Psychologie. Duncker & Humblot, Leipzig, 1885（英译 Memory: A Contribution to Experimental Psychology, Ruger & Bussenius 译, 1913）.
   —— 遗忘曲线的源头：记忆保持率随时间的经验规律。本仓库第 7.2 节（PREPRINT）对 Ebbinghaus 幂律的处理是**否证**"clamp 线性衰减收敛到幂律"这一命题，只保留一阶吻合（`sqrt_taylor_bound`），不是拟合一条曲线。
2. Rubin, D. C., Wenzel, A. E. One Hundred Years of Forgetting: A Quantitative Description of Retention. Psychological Review 103(4), 1996.
   —— 对 210 个实验数据集的元分析：没有任何单一函数（幂律、指数、对数）能统一描述百年来的保留数据。这是"律不预言遗忘率"的文献依据：本仓库不主张任何具体衰减形状，与这条元分析结论相容。
3. Cao, Y., Yang, J. Towards Making Systems Forget with Machine Unlearning. IEEE Symposium on Security and Privacy (S&P), 2015.
   —— machine unlearning 的定名之作：把"从学习系统删除数据及其影响"做成可验证的删除目标。
4. Bourtoule, L., Chandrasekaran, V., Choquette-Choo, C., Jia, H., Travers, A., Zhang, B., Lie, D., Papernot, N. Machine Unlearning. IEEE S&P 2021 / arXiv:1912.03817, 2021.
   —— SISA 分片训练 + 精确删除：权重层的"遗忘"可以在算法上验证。与 LLM 时代的近似遗忘（见下条）共同构成"可验证遗忘"的谱系。
5. Eldan, R., Russinovich, M. Who's Harry Potter? Approximate Unlearning in LLMs. arXiv:2310.02238, 2023.
   —— LLM 的近似遗忘：模型在任务表现不崩的前提下忘掉特定事实。它回答的是"权重里的事实删得掉吗"，本仓库的 `decay` 回答的是另一个问题："条目级钳位减法会不会创造新键"。
   （率失真一脉另见 Shannon, C. E. Coding Theorems for a Discrete Source with a Fidelity Criterion. IRE National Convention Record, Part 4, 142–163, 1959——把容量 C 读作失真约束下码率界的类比正源于此；以及 Tishby, N., Pereira, F. C., Bialek, W. The Information Bottleneck Method. Proceedings of the 37th Allerton Conference, 1999 / arXiv:physics/0004057, 1999——"记忆即压缩、容量即保真预算"的现代表述。这两条在本仓库中只是方向标注，未展开，见 PREPRINT §8.1。）

**与本工作的关系**。前人的三条线各自有明确对象：人类曲线给经验形状、unlearning 给权重层的可验证删除、率失真给压缩—保真权衡。缺口在于：没有一条线把**条目级衰减/截断**的行为做成内核定理；unlearning 的删除是权重层、算法因实现而异，而我们的 `decay` 是单一定义的钳位减法。本工作强的部分：`second_law`（衰减不创造可召回键）、`third_law`（同键最大强度非增）是双内核证明，且如实保留并否证了幂律收敛命题——这比"拟合一条遗忘曲线"强在可证伪、可复验（悬赏 B5/B6 就挂在对应经验断言上）。本工作弱的部分：线性钳位只是人类遗忘曲线的一种粗化，律不预言遗忘率、不预言曲线形状；Ebbinghaus 经验曲线与定理之间是经验假设，正是探针要测的东西（PREPRINT §2 边界声明同口径）。

---

## 5. 一句话新颖性声明

**本工作提供的是可机器复验的记账/守恒陈述——预算受限的检索必丢、满足 A1–A3 的记忆系统必受四条计数约束——而不是新的经验现象发现，也不是新的形式化技术；其新颖性仅在把前述文献里事后观察到的遗忘（lost-in-the-middle、记忆系统漂移、衰减曲线）换成事前可判定的必然性，并把该必然性逐条交给 Lean 内核、独立检查器与 63 项复证，同时把"哪些话不能说"以反例、悬赏与适用域边界的形式一并公开。**

---

## 附录：文献核实方式（2026-12-13）

- 编号条目共 20 条，正文内联条目 7 条（LongBench、LangChain、MemoryBank、A-MEM、LLMLingua、Shannon 1959、Tishby 1999），合计 27 条；其中 LangChain 为软件条目（GitHub 仓库，无同行评审论文），Ebbinghaus 为 1885 年专著（英译 1913），其余 25 条均有可核的 venue 或 arXiv 号。
- 逐条核实来源：arXiv API（标题/作者/年份/arXiv 号：Liu、Found in the Middle、Never Lost、StreamingLLM、RULER、LongBench、MemGPT、Mem0、Zep、Generative Agents、HippoRAG、MemoryBank、A-MEM、LLMLingua、mathlib、Bourtoule、Eldan、Tishby）；ACL Anthology（Liu 的 TACL 卷期、Found in the Middle 的页码与作者、Never Lost、LongBench 的 venue）；ACM DL（Generative Agents 的 UIST、CompCert 的 CACM 52(7)、Cao & Yang 的 IEEE S&P 2015）；IEEE Xplore（Bourtoule 的 S&P 2021、Shannon 1959 的卷页）；JMLR（Pineau 报告）；psycnet/archive.org（Rubin & Wenzel、Ebbinghaus）。
- 核实中纠正的错误记录（如实列出）：Mem0 论文的 arXiv 号不是 2503.16501（该号是另一篇无关论文），正确为 2504.19413；"Found in the Middle"第一作者是 Cheng-Yu Hsieh（不是记忆中的 Zhang 系作者）。凡核实不到的部分一律不写（如不写 Rubin & Wenzel 的页码）。
- 本文件不新增任何仓库外的数字主张；定理名与计数的验真方式与 PREPRINT 相同（grep + `scripts/reproduce-all.mjs`，2026-12-12 口径）。
