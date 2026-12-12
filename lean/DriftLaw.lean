import Mathlib

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! 模型漂移检测（Φ_id · 权重版）：每次微调/RLHF 前后，"它还是不是它"可度量。
  - 权重空间 = Fin n（量化后的有限权重索引）；一次更新 = u : Fin n → Fin n；
  - 漂移集 moved u = {i | u i ≠ i}；Φ_id u = 漂移集基数；
  - Φ_id u = 0 ⟺ u = id（它没变当且仅当零漂移）——身份判据可判定；
  - 漂移有界（≤ n）、可累加（复合漂移 ≤ 两段之和）、载体无关（共轭重命名不变）。 -/

namespace DriftLaw

/-- 漂移集：被这次更新动过的权重。 -/
def moved {n : ℕ} (u : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => u i ≠ i)

/-- 身份判据 Φ_id：漂移量 = 被改动权重的个数。 -/
def phiId {n : ℕ} (u : Fin n → Fin n) : ℕ :=
  (moved u).card

/-- 零漂移 ⟺ 恒等：它没变，当且仅当没动任何权重。 -/
theorem phiId_zero_iff_id {n : ℕ} (u : Fin n → Fin n) : phiId u = 0 ↔ u = id := by
  classical
  unfold phiId moved
  constructor
  · intro hzero
    have hempty : Finset.univ.filter (fun i => u i ≠ i) = ∅ := Finset.card_eq_zero.mp hzero
    funext i
    by_contra hne
    have hi : i ∈ Finset.univ.filter (fun i => u i ≠ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have : i ∈ (∅ : Finset (Fin n)) := by rwa [← hempty]
    simpa using this
  · intro hid
    simp [hid]

/-- 漂移可判定：Φ_id > 0 ⟺ 它变了。 -/
theorem phiId_pos_iff_ne_id {n : ℕ} (u : Fin n → Fin n) : 0 < phiId u ↔ u ≠ id := by
  constructor
  · intro hpos hid
    have hz : phiId u = 0 := (phiId_zero_iff_id u).mpr hid
    omega
  · intro hne
    by_contra hz
    have : phiId u = 0 := by omega
    exact hne ((phiId_zero_iff_id u).mp this)

/-- 漂移有界：一次更新最多改动全部 n 个权重。 -/
theorem phiId_le_card {n : ℕ} (u : Fin n → Fin n) : phiId u ≤ n := by
  classical
  unfold phiId moved
  exact (Finset.card_le_card (Finset.filter_subset (fun i => u i ≠ i) Finset.univ)).trans (by simp [Finset.card_univ])

/-- 漂移可累加：复合更新的漂移 ≤ 两段漂移之和。 -/
theorem drift_accumulates {n : ℕ} (u v : Fin n → Fin n) :
    phiId (u ∘ v) ≤ phiId v + phiId u := by
  classical
  unfold phiId moved
  have hsub : Finset.univ.filter (fun i => (u ∘ v) i ≠ i)
      ⊆ Finset.univ.filter (fun i => v i ≠ i) ∪ Finset.univ.filter (fun i => u i ≠ i) := by
    intro i hi
    have hcomp : u (v i) ≠ i := by simpa using Finset.mem_filter.mp hi |>.2
    by_cases hv : v i = i
    · have hu : u i ≠ i := by simpa [hv] using hcomp
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  calc
    (Finset.univ.filter (fun i => (u ∘ v) i ≠ i)).card
        ≤ (Finset.univ.filter (fun i => v i ≠ i) ∪ Finset.univ.filter (fun i => u i ≠ i)).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun i => v i ≠ i)).card + (Finset.univ.filter (fun i => u i ≠ i)).card :=
          Finset.card_union_le _ _

/-- 漂移载体无关：共轭重命名（换底座）不改变漂移量。 -/
theorem phiId_conjugate_invariant {n : ℕ} (u : Fin n → Fin n) (e : Fin n ≃ Fin n) :
    phiId (e ∘ u ∘ e.symm) = phiId u := by
  classical
  unfold phiId moved
  have hmoved : Finset.univ.filter (fun i => (e ∘ u ∘ e.symm) i ≠ i)
      = (Finset.univ.filter (fun i => u i ≠ i)).map e.toEmbedding := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_map]
      have hne := (Finset.mem_filter.mp hi).2
      have hne2 : u (e.symm i) ≠ e.symm i := by
        intro hz
        apply hne
        change e (u (e.symm i)) = i
        rw [hz, Equiv.apply_symm_apply]
      refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2⟩, Equiv.apply_symm_apply e i⟩
    · intro hi
      rw [Finset.mem_map] at hi
      rcases hi with ⟨j, hj, hij⟩
      rw [← hij]
      rcases Finset.mem_filter.mp hj with ⟨_, hne⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hcomp
      apply hne
      apply e.injective
      simpa using hcomp
  rw [hmoved, Finset.card_map]

/-- 漂移检测的最终判决：更新前后，模型要么还是它（Φ_id=0），要么漂了多少（Φ_id>0，有界）。 -/
theorem drift_verdict {n : ℕ} (u : Fin n → Fin n) :
    phiId u = 0 ∨ 0 < phiId u := by omega

end DriftLaw
