# Su's Three Conservation Laws of AI Memory — Public Release v2

> Identity Conservation · Memory Conservation · Emotion Conservation
> Author: Shengjie Su (Sushuxia) · 2026-12-12 · Fully self-developed · One-command reproduction · Bounty refutation
> Assisted by Sushuxia's DSH DeepSeek Harness

## 0. Statement

**Any stateful agent — a memory store, a context window, a model before/after fine-tuning — can be judged by three criteria: is it still itself, and how much has it drifted.**

The industry ships effects: benchmark scores, human-like dialogue. Effects expire; laws do not.
This release ships laws. Its shape mirrors thermodynamics in physics: thermodynamics governs what must be conserved, what must dissipate, what is irreversible; the Three Conservation Laws govern what must stay invariant, what must change, and what cannot be judged about an agent's identity, memory, and emotion.

**Four laws, one no-cloning theorem, all machine-verified. One command reproduces everything. Anyone may verify. A valid counterexample overturns the corresponding law.**

## 1. The Four Laws

| Law | Content | Machine proof |
|---|---|---|
| Su's Zeroth Law (criterion law) | A forgetting criterion Φ exists, is measurable, and is carrier-independent: conjugation does not change Φ; the Second and Third Laws transfer to any carrier | ZeroLaw.lean, 6 theorems |
| Su's First Law (conservation) | Memory decay, recovery, and interference are all bounded | 201 theorems (30 Mathlib files) |
| Su's Second Law (forgetting) | A finite system with no external input forgets necessarily; the rate has a lower bound: non-injective implies merging; retention ≤ 1−1/n | SecondLaw.lean, 10 theorems |
| Su's Third Law (limit) | Permanent zero-forgetting / zero-drift is unreachable: merging is irreversible, forgetting propagates, no return to bijection | ThirdLaw.lean, 6 theorems |
| No-cloning theorem | For \|α\| ≥ 2 no surjective copier exists; perfect cloning needs n² distinguishable states | SecondLaw.lean, 5 theorems |

## 2. The Second Law, Applied to LLMs Themselves

**Any attention system with a finite context window loses information at a rate that must decay as the sequence grows. Lost-in-the-middle is not a bug; it is a law.**

- Window of C slots, alphabet k ≥ 2, sequence length L > C: any retention map is necessarily non-injective (ContextLaw.lean, 7 theorems).
- Two distinct sequences must collapse onto one window state — a hard witness of middle loss that no mechanism can escape.
- The bound is explicit and computable: retention k^C / k^L, strictly below 1, strictly decreasing in L. Measurable, reproducible.

## 3. The Identity Criterion, Applied to Weight Updates

**After every fine-tuning / RLHF step, "is it still itself" is measurable.**

- Φ_id = number of weights changed. Zero drift ⟺ identity map — it is still itself only if no weight moved.
- Drift is bounded (≤ total weights), accumulates subadditively (two updates ≤ sum of drifts), and is carrier-independent (conjugation invariant). (DriftLaw.lean, 6 theorems)

## 4. The Judgment Box

```
node judge-box.mjs --id before.json after.json    # weight drift
node judge-box.mjs --mem before.json after.json   # memory decay + merge witness
node judge-box.mjs --emo before.json after.json   # emotion observable rank
```

Three numbers in, one verdict out: still itself, or how much it drifted.

## 5. Bounty Refutation (the refutation mechanism is the distribution engine)

- Six bounties, one per theorem. A counterexample = a minimal reproduction script + two snapshots.
- No cash pool. The reward: attribution (the refuter's name enters the law's revocation notice, forever), naming rights (the renamed heuristic carries the refuter's counterexample), and the hall of fame.
- The verdict has only two outcomes: reproduction succeeds (another third-party verification) or refutation succeeds (bigger news). Both paths distribute.

## 6. One-Command Reproduction

```
node reproduce-all.mjs
```

Three layers in one command: Std-only line 15 files / 67 theorems; Mathlib line 30 files / 201 theorems plus the new law files; judgment-box self-test.
Two accounts, reported separately:
- Static declarations: **377** theorem/lemma declarations (count-theorems.mjs).
- Current-environment build: **53/53 files pass the Lean 4.37.0-rc2 kernel, 0 sorry,
  reproduce-all exit=0** (2026-12-12 full re-verification; 24 files had failed under
  v4.37 API drift and were fixed the same day).

## 7. Licensing

- Theorems & paper: CC BY 4.0 — free to cite, translate, redistribute; attribution required.
- Code (judgment box, reproduction scripts, Lean sources): MIT.
- Names (Su's Laws / Three Conservation Laws): attribution mandatory, naming rights reserved.
- No non-commercial restriction: the laws must be free for companies to test their own systems — that is the evidence we want.

## 8. Honest Status

- Proven: four laws + no-cloning + LLM context law + weight-drift detection + judgment box, all machine-checked.
- Not yet: third-party reproductions 0, citations 0, external-system measurements 0. The evidence for "shocking the world" is not proved at home; it is produced when others use it.
- This public release exists to turn those three zeros into history.
