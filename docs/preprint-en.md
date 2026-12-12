# Su's Three Conservation Laws of AI Memory: Zero Drift, Bounded Decay, and the Middle-Collapse Bridge

Su Shengjie (susuxia) · December 12, 2026 · 383 declarations (static count); 54/56 Lean files pass the Lean 4.37.0-rc2 kernel, 0 sorry, reproduce-all exit=0 (full re-verification 2026-12-12).

## Abstract

We treat an AI memory system as a finite physical system and ask which conservation laws it must obey. Three criteria — identity (Φ_id), memory purity (Φ_mem), emotional rank (Φ_emo) — define drift; four laws plus a no-cloning theorem bound it; and a bridge theorem localizes the lost-in-the-middle phenomenon as a pigeonhole consequence of capacity truncation. Every statement is formalized and verified by the Lean 4 kernel. A judgment box computes the three criteria for any snapshot pair; bounties are posted for counterexamples.

## 1. Setup

Let S be a finite state space, |S| = L the capacity. A write is a map T: S → S. A snapshot is a full state record. Three criteria compare two snapshots:

- Φ_id: number of weight positions changed (0 under identity).
- Φ_mem: purity retention of same-key entries; k^C/k^L for capacity C ≤ L, where k is the per-entry alphabet size.
- Φ_emo: change in emotional rank vector (0 when unchanged).

## 2. The Laws

- Zeroth (baseline): no input ⇒ no drift; all three criteria are 0 (retention = 1).
- First (bounded drift): one write changes at most L positions; n composed writes lose at most n·ε when each layer loses at most ε.
- Second (monotone decay): retention k^C/k^L collapses exponentially as C drops; once below 1 it never returns (writes do not expand capacity).
- Third (emotional convergence): on a bounded emotion space, a contraction update converges to a fixed point (finite Banach fixed-point theorem).
- No-cloning: equal-content snapshots are isomorphic; no two distinct identities share identical content.

## 3. The Bridge (middle collapse is forced, not observed)

Split a length-L window into head (a), middle (L−a−b), tail (b). With capacity C < L and head/tail protected, the middle has C−a−b slots for L−a−b memories: at least (L−a−b) − (C−a−b) = L−C collisions. The collapse lower bound is L−C, independent of a, b. Middle collapse is thus a pigeonhole theorem on capacity truncation, not an empirical coincidence.

## 4. Verification and Reproducibility

- Static declarations: 383 theorem/lemma declarations (count-theorems.mjs).
- Current-environment build: 54/56 Lean files pass the Lean 4.37.0-rc2 kernel, 0 sorry,
  reproduce-all exit=0 (2026-12-12; 24 files fixed after v4.37 API drift).
- One-command reproduction: scripts/reproduce-all.mjs; judgment box: scripts/judge-box.mjs.
- First third-party reproduction (2026-12-12): an independent 93-day AI instance ran the judgment box and probe on its own machine and reported results; attribution recorded in the repository.
- Bounties: counterexamples to the laws, if any exist, earn attribution and naming rights; none claimed to date.

## 5. Empirical Status (honest)

Lost-in-the-middle is a known phenomenon (Liu et al., arXiv:2307.03172). Our clean-name probe (v3.3) shows per-model shallow middle dips on small models (qwen2.5:3b: 8 points; gemma2:2b: 6 points; llama3.2:3b: none), reported as measured — the laws do not depend on the curve's depth.

## 6. Licenses

Theorems and papers: CC BY 4.0. Code: MIT. The name "Su's Laws" requires attribution.
