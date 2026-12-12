import Std
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! MemoryClarity · 清晰度加权和的衰减界（2026-12-11，记忆线 Φ_mem 加权和版本）
  只 import Std，本机可复现。

  模型：清晰度 C = Σ w(m)·purity(m)，衰减 F 把每条权重减半（w ↦ w/2）。
  定理核：衰减不增（C' ≤ C）；衰减有下界（C' ≥ C/2 − len·M，M 是纯度上界）。
  实验对应：实验二回收≈0 是"μ 级救不回纯度"，这里是"F 衰减时清晰度的下界由
  权重结构保住"——两条合起来：权重维度上，衰减温和、回收无效；纯度维度只能靠 R。 -/

/-- 权重减半。 -/
def halve (w : Nat) : Nat := w / 2

/-- 单项衰减不增：减半后的加权纯度不超过原来。 -/
theorem halve_mul_le {w p : Nat} : halve w * p ≤ w * p := by
  unfold halve
  exact Nat.mul_le_mul_right p (Nat.div_le_self w 2)

/-- 单项下界：减半后的加权纯度不比原加权的一半差出超过 p。 -/
theorem halve_mul_lower {w p : Nat} : (w * p) / 2 ≤ halve w * p + p := by
  unfold halve
  have hmod : w % 2 ≤ 1 := by
    have hlt : w % 2 < 2 := Nat.mod_lt w (by decide : 0 < 2)
    omega
  have hmul : (w % 2) * p ≤ p := by
    simpa using (Nat.mul_le_mul_right p hmod)
  have hdivmod : w = (w / 2) * 2 + w % 2 := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod w 2).symm
  have h1 : (w * p) / 2 = (((w / 2) * 2 + w % 2) * p) / 2 := by
    apply congrArg (fun x : Nat => x / 2)
    exact congrArg (· * p) hdivmod
  have h2 : (((w / 2) * 2 + w % 2) * p) / 2 = (((w / 2) * 2 * p + (w % 2) * p)) / 2 := by
    rw [Nat.add_mul]
  have h3 : (((w / 2) * 2 * p + (w % 2) * p)) / 2 = (((w / 2) * p * 2 + (w % 2) * p)) / 2 := by
    congr 1
    rw [Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
  have h4 : (((w / 2) * p * 2 + (w % 2) * p)) / 2 = (w / 2) * p + ((w % 2) * p) / 2 := by
    omega
  have h5 : (w / 2) * p + ((w % 2) * p) / 2 ≤ (w / 2) * p + p := by
    omega
  calc (w * p) / 2 = (((w / 2) * 2 + w % 2) * p) / 2 := h1
    _ = (((w / 2) * 2 * p + (w % 2) * p)) / 2 := h2
    _ = (((w / 2) * p * 2 + (w % 2) * p)) / 2 := h3
    _ = (w / 2) * p + ((w % 2) * p) / 2 := h4
    _ ≤ (w / 2) * p + p := h5

/-- 和的减半界：sum/2 ≤ Σ(每项/2) + 项数。 -/
theorem sum_div_two_le : ∀ l : List Nat, l.sum / 2 ≤ (l.map (· / 2)).sum + l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
      have hstep : (a + l.sum) / 2 ≤ a / 2 + l.sum / 2 + 1 := by omega
      simp [List.sum_cons, List.map_cons, List.length_cons]
      omega

/-- 整体衰减不增：清晰度在 F 下不上升。 -/
theorem clarity_decay_le : ∀ (ws : List Nat), ∀ (ps : List Nat),
    ((ws.map halve).zipWith (· * ·) ps).sum ≤ (ws.zipWith (· * ·) ps).sum := by
  intro ws
  induction ws with
  | nil =>
      intro ps
      simp
  | cons w ws ih =>
      intro ps
      cases ps with
      | nil => simp
      | cons p ps =>
          have hterm : halve w * p ≤ w * p := halve_mul_le (w := w) (p := p)
          have hrec : ((ws.map halve).zipWith (· * ·) ps).sum ≤ (ws.zipWith (· * ·) ps).sum := ih ps
          simp [List.zipWith]
          exact Nat.add_le_add hterm hrec

/-- 整体衰减下界：C/2 ≤ C' + len·(M+1)（M 是纯度上界，+1 是除法舍入）。 -/
theorem clarity_decay_lower {M : Nat} (hM : 0 < M) : ∀ (ws : List Nat), ∀ (ps : List Nat),
    (∀ p, p ∈ ps → p ≤ M) →
    (ws.zipWith (· * ·) ps).sum / 2 ≤
    ((ws.map halve).zipWith (· * ·) ps).sum + ws.length * (M + 1) := by
  intro ws
  induction ws with
  | nil =>
      intro ps hmax
      simp
  | cons w ws ih =>
      intro ps hmax
      cases ps with
      | nil => simp
      | cons p ps =>
          have hp : p ≤ M := hmax p (by simp)
          have htail : ∀ q, q ∈ ps → q ≤ M := by
            intro q hq
            exact hmax q (by simp; exact Or.inr hq)
          have hterm : (w * p) / 2 ≤ halve w * p + p := halve_mul_lower (w := w) (p := p)
          have hrec : (ws.zipWith (· * ·) ps).sum / 2 ≤
              ((ws.map halve).zipWith (· * ·) ps).sum + ws.length * (M + 1) := ih ps htail
          have hsplit : (w * p + (ws.zipWith (· * ·) ps).sum) / 2 ≤
              (w * p) / 2 + (ws.zipWith (· * ·) ps).sum / 2 + 1 := by omega
          have hdist : (ws.length + 1) * (M + 1) = ws.length * (M + 1) + (M + 1) := by
            rw [Nat.add_mul]
            simp
          have hM1 : 1 ≤ M := hM
          unfold halve at hterm
          have hall : (w * p + (ws.zipWith (· * ·) ps).sum) / 2 ≤
              (w / 2) * p + p + ((ws.map halve).zipWith (· * ·) ps).sum + ws.length * (M + 1) + 1 := by
            omega
          have hfinal1 : (w * p + (ws.zipWith (· * ·) ps).sum) / 2 ≤
              (w / 2) * p + ((ws.map halve).zipWith (· * ·) ps).sum + ws.length * (M + 1) + (M + 1) := by
            exact Nat.le_trans hall (by omega)
          simpa [List.zipWith, List.sum_cons, List.length_cons, halve, hdist, Nat.add_assoc] using hfinal1
