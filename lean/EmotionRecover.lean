import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! EmotionRecover · 情绪回复时间定理（2026-12-11，Std 版，本机可复现）
  模型：离散减半衰减（每个"减半周期"强度减半，Nat 整除）。
  实验对应：合成轨迹 +30 注入 angry 后 57 分钟回到 tense，angry half=35。
  口径照实：实验是连续指数衰减，这里是离散减半模型——定理证的是
  "注入强度 S 的情绪在 ≤ S+1 个减半周期内必然跌到阈值以下，且不再回来"。 -/

/-- 强度减半（一个减半周期）。 -/
def halve (w : Nat) : Nat := w / 2

/-- 迭代减半 t 次。 -/
def halveIter : Nat → Nat → Nat
  | 0, w => w
  | t + 1, w => halveIter t (halve w)

/-- 减半单调（初值越大，任何时刻剩下的越多）。 -/
theorem halveIter_mono : ∀ t x y, x ≤ y → halveIter t x ≤ halveIter t y := by
  intro t
  induction t with
  | zero => intro x y h; simpa [halveIter]
  | succ k ih =>
      intro x y h
      unfold halveIter
      apply ih
      unfold halve
      omega

/-- 减半不增（随时间单调不增）。 -/
theorem halveIter_antitone : ∀ t x, halveIter (t + 1) x ≤ halveIter t x := by
  intro t
  induction t with
  | zero => intro x; unfold halveIter halve; exact Nat.div_le_self x 2
  | succ k ih =>
      intro x
      unfold halveIter
      exact ih (halve x)

/-- 减半迭代的反单调传递：之后任何时刻都不超过当前。 -/
theorem halveIter_antitone_iter : ∀ t k x, halveIter (t + k) x ≤ halveIter t x := by
  intro t k x
  induction k with
  | zero => simp
  | succ j ih =>
      have h1 : halveIter (t + j + 1) x ≤ halveIter (t + j) x := halveIter_antitone (t + j) x
      have h2 : halveIter (t + j) x ≤ halveIter t x := ih
      have hplus : t + (j + 1) = t + j + 1 := by omega
      rw [hplus]
      exact Nat.le_trans h1 h2

/-- 迭代 w+1 次必然归零（每次至少减一，直到零）。 -/
theorem halveIter_succ_zero : ∀ w, halveIter (w + 1) w = 0 := by
  intro w
  induction w with
  | zero => simp [halveIter, halve]
  | succ w ih =>
      unfold halveIter
      have hle : (w + 1) / 2 ≤ w := by omega
      have hmono := halveIter_mono (w + 1) ((w + 1) / 2) w hle
      rw [ih] at hmono
      exact Nat.eq_zero_of_le_zero hmono

/-- 回复定理：注入强度 S 的情绪，在 ≤ S+1 个减半周期内必然跌到阈值 T 以下。 -/
theorem emotion_recover {S T : Nat} (hT : 0 < T) :
    ∃ t, halveIter t S < T ∧ t ≤ S + 1 := by
  refine ⟨S + 1, ?_, by omega⟩
  rw [halveIter_succ_zero S]
  exact hT

/-- 回复后稳定：一旦跌到阈值以下，之后任何时刻都不再超过。 -/
theorem emotion_recover_stable {S T : Nat} (hT : 0 < T) :
    ∃ t, (halveIter t S < T ∧ t ≤ S + 1) ∧ ∀ k, halveIter (t + k) S < T := by
  rcases emotion_recover (S := S) (T := T) hT with ⟨t, hlt, hle⟩
  refine ⟨t, ⟨hlt, hle⟩, ?_⟩
  intro k
  have hle' : halveIter (t + k) S ≤ halveIter t S := halveIter_antitone_iter t k S
  exact Nat.lt_of_le_of_lt hle' hlt
