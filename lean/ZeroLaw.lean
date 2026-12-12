import Mathlib
import SecondLaw
import ThirdLaw

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! 第零律（判据律）：Φ 存在、可测、载体无关。
  Φ（遗忘判据）定义为"状态空间大小 − 演化后象的大小"：信息损失量。
  - Φ = 0 当且仅当演化是重命名（零遗忘）；
  - Φ 可测（Nat 值，纯组合定义，任何载体上都能算）；
  - 载体无关：两个共轭等价（重命名同构）的载体，Φ 与保持率完全相同，
    第二律、第三律的结论随共轭搬运到任何载体上——律不认载体。 -/

namespace ZeroLaw

variable {α β : Type*}

/-- 遗忘判据 Φ：信息损失量 = 状态数 − 象基数。 -/
def Φ [Fintype α] [DecidableEq α] (f : α → α) : ℕ :=
  Fintype.card α - (Finset.univ.image f).card

/-- Φ 非负：判据值永远可测、有意义。 -/
theorem phi_nonneg [Fintype α] [DecidableEq α] (f : α → α) : 0 ≤ Φ f := by
  unfold Φ
  have h : (Finset.univ.image f).card ≤ Fintype.card α := by
    classical
    simpa using (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  omega

/-- Φ = 0 ⟺ 零遗忘（单射，即重命名）。 -/
theorem phi_zero_iff_injective [Fintype α] [DecidableEq α] (f : α → α) :
    Φ f = 0 ↔ Function.Injective f := by
  classical
  unfold Φ
  constructor
  · intro hzero
    have himage_le : (Finset.univ.image f).card ≤ Fintype.card α := by
      simpa using (Finset.card_image_le.trans (by rw [Finset.card_univ]))
    have himage_eq : (Finset.univ.image f).card = Fintype.card α := by omega
    intro a b hab
    by_contra hne
    have hcover : Finset.univ.image f ⊆ (Finset.univ.erase a).image f := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      by_cases hca : c = a
      · subst hca
        rw [hab]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨(by intro h; exact hne h.symm), Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨c, by simp [hca], rfl⟩
    have hle := Finset.card_le_card hcover
    have hle2 : ((Finset.univ.erase a).image f).card ≤ (Finset.univ.erase a).card := Finset.card_image_le
    have herase : (Finset.univ.erase a).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    have : Fintype.card α ≤ Fintype.card α - 1 := by omega
    have hpos : 0 < Fintype.card α := by
      haveI : Nonempty α := ⟨a⟩
      exact Fintype.card_pos
    omega
  · intro hinj
    have himage_eq : (Finset.univ.image f).card = Fintype.card α := by
      rw [← Finset.card_univ]
      exact Finset.card_image_iff.mpr (fun a ha b hb hab => hinj hab)
    omega

/-- 共轭等价保持象基数：载体重命名后，可区分状态数不变。 -/
theorem image_card_conjugate [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → α) (g : β → β) (e : α ≃ β) (hconj : ∀ x, e (f x) = g (e x)) :
    (Finset.univ.image f).card = (Finset.univ.image g).card := by
  classical
  have himg : Finset.univ.image g = (Finset.univ.image f).map e.toEmbedding := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, hzw⟩
      rw [Finset.mem_map]
      refine ⟨f (e.symm w), Finset.mem_image.mpr ⟨e.symm w, Finset.mem_univ _, rfl⟩, ?_⟩
      change e (f (e.symm w)) = z
      rw [hconj, Equiv.apply_symm_apply]
      exact hzw
    · intro hz
      rw [Finset.mem_map] at hz
      rcases hz with ⟨y, hy, hzy⟩
      rw [← hzy]
      rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
      rw [← hxy]
      change e (f x) ∈ Finset.univ.image g
      rw [hconj x]
      exact Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩
  rw [himg, Finset.card_map]

/-- 第零律 · 判据载体无关：共轭等价的载体，Φ 值完全相同。 -/
theorem phi_conjugate_invariant [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → α) (g : β → β) (e : α ≃ β) (hconj : ∀ x, e (f x) = g (e x))
    (hcard : Fintype.card α = Fintype.card β) : Φ f = Φ g := by
  unfold Φ
  rw [hcard, image_card_conjugate f g e hconj]

/-- 第二律随共轭搬运：载体 A 上遗忘，则任何共轭载体 B 上也遗忘。 -/
theorem forgetting_transfers [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → α) (g : β → β) (e : α ≃ β) (hconj : ∀ x, e (f x) = g (e x))
    (h : ¬ Function.Injective f) : ¬ Function.Injective g := by
  intro hginj
  apply h
  intro a b hab
  exact e.injective (hginj (by
    calc
      g (e a) = e (f a) := (hconj a).symm
      _ = e (f b) := by rw [hab]
      _ = g (e b) := hconj b))

/-- 第三律随共轭搬运：载体 A 上回不到零漂移，载体 B 同样回不到。 -/
theorem third_law_transfers [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → α) (g g' : β → β) (e : α ≃ β) (hconj : ∀ x, e (f x) = g (e x))
    (h : ¬ Function.Injective f) : ¬ Function.Bijective (g' ∘ g) := by
  intro hb
  exact ThirdLaw.forgetting_propagates g g' (forgetting_transfers f g e hconj h) hb.1

end ZeroLaw
