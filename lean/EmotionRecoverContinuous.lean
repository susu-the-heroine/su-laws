import Std
import EmotionRecover
/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! EmotionRecoverContinuous · 有理比例衰减的回复时间上界（2026-12-11，连续指数版）
  不用 Real：衰减步 w ↦ (w·p)/q（真分数 p<q），与连续指数 w(t) = S·(p/q)^t 同构。
  主定理：任意 0<p<q 的衰减，回复时间 ≤ p·(S+1) 个周期，且该时刻后强度为零。 -/

/-- 有理比例衰减一步。 -/
def rstep (p q w : Nat) : Nat := (w * p) / q

/-- 迭代 t 步。 -/
def rstepIter (p q : Nat) : Nat → Nat → Nat
  | 0, w => w
  | t + 1, w => rstepIter p q t (rstep p q w)

/-- 幂的正性。 -/
theorem pow_pos {q k : Nat} (hq : 0 < q) : 0 < q ^ k := by
  induction k with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hq

/-- 迭代可分裂：先走 a 步再走 b 步 = 走 a+b 步。 -/
theorem rstepIter_add : ∀ p q a b w, rstepIter p q (a + b) w = rstepIter p q b (rstepIter p q a w) := by
  intro p q a
  induction a with
  | zero => intro b w; simp [rstepIter]
  | succ k ih =>
      intro b w
      rw [Nat.succ_add]
      simp [rstepIter]
      exact ih b (rstep p q w)

/-- 二项展开前两项：(p+1)^m ≥ p^m + m·p^(m-1)。 -/
theorem pow_plus_one_ge_two_terms : ∀ p m, (p + 1) ^ m ≥ p ^ m + m * p ^ (m - 1) := by
  intro p m
  induction m with
  | zero => simp
  | succ k ih =>
      cases k with
      | zero => simp [Nat.pow_succ]
      | succ j =>
          have hk : (j + 1) - 1 + 1 = j + 1 := by omega
          have hmul : (p + 1) * (p + 1) ^ (j + 1) ≥ (p + 1) * (p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1)) := Nat.mul_le_mul_left (p + 1) ih
          have hA : (p + 1) * p ^ (j + 1) = p ^ (j + 2) + p ^ (j + 1) := by
            rw [Nat.add_mul]
            have h1 : p * p ^ (j + 1) = p ^ (j + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
            have h2 : 1 * p ^ (j + 1) = p ^ (j + 1) := by simp
            rw [h1, h2]
          have hp : p * p ^ ((j + 1) - 1) = p ^ (j + 1) := by
            have hpow : p ^ ((j + 1) - 1) * p = p ^ (j + 1) := by
              rw [← Nat.pow_succ]
              change p ^ ((j + 1 - 1) + 1) = p ^ (j + 1)
              rw [hk]
            rw [Nat.mul_comm]
            exact hpow
          have hB : (p + 1) * ((j + 1) * p ^ ((j + 1) - 1)) = (j + 1) * p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1) := by
            rw [Nat.add_mul]
            have hcalc : p * ((j + 1) * p ^ ((j + 1) - 1)) = (j + 1) * p ^ (j + 1) := by
              calc p * ((j + 1) * p ^ ((j + 1) - 1)) = (p * (j + 1)) * p ^ ((j + 1) - 1) := by rw [Nat.mul_assoc]
                _ = ((j + 1) * p) * p ^ ((j + 1) - 1) := by rw [Nat.mul_comm p (j + 1)]
                _ = (j + 1) * (p * p ^ ((j + 1) - 1)) := by rw [Nat.mul_assoc]
                _ = (j + 1) * p ^ (j + 1) := by rw [hp]
            have h2 : 1 * ((j + 1) * p ^ ((j + 1) - 1)) = (j + 1) * p ^ ((j + 1) - 1) := by simp
            rw [hcalc, h2]
          have hfinal : (p + 1) * (p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1)) = (p ^ (j + 2) + p ^ (j + 1)) + ((j + 1) * p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1)) := by
            rw [Nat.mul_add, hA, hB]
          have hge : (p ^ (j + 2) + p ^ (j + 1)) + ((j + 1) * p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1)) ≥ p ^ (j + 2) + (j + 2) * p ^ (j + 1) := by
            have hj : (j + 1) - 1 = j := by omega
            rw [hj]
            have hs : (j + 2) * p ^ (j + 1) = (j + 1) * p ^ (j + 1) + p ^ (j + 1) := by
              exact Nat.succ_mul (j + 1) (p ^ (j + 1))
            rw [hs]
            have hmain : (p ^ (j + 2) + p ^ (j + 1)) + ((j + 1) * p ^ (j + 1) + (j + 1) * p ^ j) =
                p ^ (j + 2) + ((j + 1) * p ^ (j + 1) + p ^ (j + 1)) + (j + 1) * p ^ j := by omega
            rw [hmain]
            exact Nat.le_add_right (p ^ (j + 2) + ((j + 1) * p ^ (j + 1) + p ^ (j + 1))) ((j + 1) * p ^ j)
          have hcalc : (p + 1) ^ (j + 2) ≥ (p ^ (j + 2) + p ^ (j + 1)) + ((j + 1) * p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1)) := by
            calc (p + 1) ^ (j + 2) = (p + 1) * (p + 1) ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              _ ≥ (p + 1) * (p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1)) := hmul
              _ = (p ^ (j + 2) + p ^ (j + 1)) + ((j + 1) * p ^ (j + 1) + (j + 1) * p ^ ((j + 1) - 1)) := hfinal
          exact Nat.le_trans hge hcalc

/-- (p+1)^p ≥ 2·p^p（p>0）。 -/
theorem succ_pow_ge_double : ∀ p, 0 < p → (p + 1) ^ p ≥ 2 * p ^ p := by
  intro p hp
  have h := pow_plus_one_ge_two_terms p p
  have hterm : p * p ^ (p - 1) = p ^ p := by
    have hk : p - 1 + 1 = p := by omega
    have hpow : p ^ (p - 1) * p = p ^ p := by
      rw [← Nat.pow_succ]
      change p ^ (p - 1 + 1) = p ^ p
      rw [hk]
    rw [Nat.mul_comm]
    exact hpow
  calc (p + 1) ^ p ≥ p ^ p + p * p ^ (p - 1) := h
    _ = p ^ p + p ^ p := by rw [hterm]
    _ = 2 * p ^ p := by omega

/-- 减半周期存在：2·p^p ≤ q^p。 -/
theorem halving_cycle_exists : ∀ p q, 0 < p → p < q → 2 * p ^ p ≤ q ^ p := by
  intro p q hp hpq
  have hq : p + 1 ≤ q := by omega
  have h1 : (p + 1) ^ p ≤ q ^ p := Nat.pow_le_pow_left hq p
  have h2 : 2 * p ^ p ≤ (p + 1) ^ p := succ_pow_ge_double p hp
  omega

/-- (a/b)·c ≤ (a·c)/b。 -/
theorem div_mul_le_mul_div {a b c : Nat} (hb : 0 < b) : (a / b) * c ≤ (a * c) / b := by
  rw [Nat.le_div_iff_mul_le hb]
  rw [Nat.mul_assoc, Nat.mul_comm c b, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right c (Nat.div_mul_le_self a b)

/-- (x/b)/d ≤ x/(b·d)。 -/
theorem div_div_le_mul {x b d : Nat} (hb : 0 < b) (hd : 0 < d) : (x / b) / d ≤ x / (b * d) := by
  have hbd : 0 < b * d := Nat.mul_pos hb hd
  rw [Nat.le_div_iff_mul_le hbd]
  calc ((x / b) / d) * (b * d) = ((x / b) / d) * (d * b) := by rw [Nat.mul_comm b d]
    _ = (((x / b) / d) * d) * b := by rw [Nat.mul_assoc]
    _ ≤ (x / b) * b := Nat.mul_le_mul_right b (Nat.div_mul_le_self (x / b) d)
    _ ≤ x := Nat.div_mul_le_self x b

/-- 迭代上界：m 步后不超过 (w·p^m)/q^m。 -/
theorem rstepIter_mul_bound : ∀ p q m w, 0 < q → rstepIter p q m w ≤ (w * p ^ m) / q ^ m := by
  intro p q m w hqpos
  induction m generalizing w with
  | zero => simp [rstepIter]
  | succ k ih =>
      unfold rstepIter
      have hrec := ih (rstep p q w)
      have hqk : 0 < q ^ k := pow_pos hqpos
      have hA : rstepIter p q k (rstep p q w) ≤ ((w * p) / q * p ^ k) / q ^ k := hrec
      have h1 : ((w * p) / q * p ^ k) / q ^ k ≤ ((w * p) * p ^ k / q) / q ^ k := by
        have hdm : ((w * p) / q) * p ^ k ≤ ((w * p) * p ^ k) / q := div_mul_le_mul_div (a := w * p) (b := q) (c := p ^ k) hqpos
        rw [Nat.le_div_iff_mul_le hqk]
        exact Nat.le_trans (Nat.div_mul_le_self (((w * p) / q) * p ^ k) (q ^ k)) hdm
      have h2 : ((w * p) * p ^ k / q) / q ^ k ≤ (w * p * p ^ k) / (q * q ^ k) := div_div_le_mul (x := (w * p) * p ^ k) (b := q) (d := q ^ k) hqpos hqk
      have hC : (w * p * p ^ k) / (q * q ^ k) = (w * p ^ (k + 1)) / q ^ (k + 1) := by
        have hpow : p * p ^ k = p ^ (k + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        have hqpow : q * q ^ k = q ^ (k + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        rw [Nat.mul_assoc, hpow, hqpow]
      exact Nat.le_trans (Nat.le_trans hA (Nat.le_trans h1 h2)) (Nat.le_of_eq hC)

/-- 2^k > k。 -/
theorem pow_two_gt : ∀ n, n < 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      have hle : k + 1 ≤ 2 ^ (k + 1) := by omega
      omega

/-- 幂的下界：p>0 时 p^m ≥ 1。 -/
theorem pow_ge_one {p m : Nat} (hp : 0 < p) : 1 ≤ p ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ]
      have hle : p ^ k ≤ p ^ k * p := by simpa using (Nat.mul_le_mul_left (p ^ k) hp)
      exact Nat.le_trans ih hle

/-- m 步减半：2·p^m ≤ q^m 时，m 步后不超过一半。 -/
theorem mstep_halves {p q m w : Nat} (hp : 0 < p) (h : 2 * p ^ m ≤ q ^ m) :
    rstepIter p q m w ≤ w / 2 := by
  have hq : 0 < q := by
    cases q with
    | zero =>
        cases m with
        | zero => have hbad : 2 * p ^ 0 ≤ 0 ^ 0 := h; simp at hbad
        | succ k =>
            have hbad : 2 * p ^ (k + 1) ≤ 0 ^ (k + 1) := h
            simp at hbad
            have hg : 1 ≤ p ^ (k + 1) := pow_ge_one (m := k + 1) hp
            omega
    | succ q => omega
  have hb := rstepIter_mul_bound p q m w hq
  have hqm : 0 < q ^ m := pow_pos hq
  have hdiv : (w * p ^ m) / q ^ m ≤ w / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    refine Nat.le_of_mul_le_mul_right ?_ hqm
    rw [Nat.mul_assoc, Nat.mul_comm 2 (q ^ m), ← Nat.mul_assoc]
    have h7 : (w * p ^ m) * 2 ≤ w * q ^ m := by
      have hm := Nat.mul_le_mul_left w h
      rw [← Nat.mul_assoc, Nat.mul_comm w 2, Nat.mul_assoc, Nat.mul_comm 2 (w * p ^ m)] at hm
      exact hm
    exact Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.div_mul_le_self (w * p ^ m) (q ^ m))) h7
  exact Nat.le_trans hb hdiv

/-- 主定理：有理比例衰减的回复时间上界 p·(S+1)，且该时刻后强度为零。 -/
theorem rational_recover {p q S T : Nat} (hT : 0 < T) (hp : 0 < p) (hpq : p < q) :
    ∃ t, rstepIter p q t S < T ∧ t ≤ p * (S + 1) := by
  have hq : 0 < q := by omega
  have hm : 2 * p ^ p ≤ q ^ p := halving_cycle_exists p q hp hpq
  have hhalve_step : ∀ w, rstepIter p q p w ≤ w / 2 := by
    intro w
    exact mstep_halves (p := p) (q := q) (m := p) (w := w) hp hm
  have hblock : ∀ k, rstepIter p q (k * p) S ≤ S / 2 ^ k := by
    intro k
    induction k with
    | zero => simp [rstepIter]
    | succ j ihj =>
        rw [Nat.succ_mul, rstepIter_add, Nat.pow_succ]
        have hh : rstepIter p q p (rstepIter p q (j * p) S) ≤ (rstepIter p q (j * p) S) / 2 := hhalve_step (rstepIter p q (j * p) S)
        have hdiv : (rstepIter p q (j * p) S) / 2 ≤ (S / 2 ^ j) / 2 := by omega
        have hchain : (S / 2 ^ j) / 2 ≤ S / (2 ^ j * 2) := div_div_le_mul (x := S) (b := 2 ^ j) (d := 2) (pow_pos (by decide : 0 < 2)) (by decide : 0 < 2)
        have hfin : S / (2 ^ j * 2) ≤ S / 2 ^ (j + 1) := by
          have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
          rw [hpow]
          omega
        exact Nat.le_trans (Nat.le_trans hh hdiv) (Nat.le_trans hchain hfin)
  refine ⟨(S + 1) * p, ?_, ?_⟩
  · have hpow : S < 2 ^ (S + 1) := pow_two_gt S
    have hz : S / 2 ^ (S + 1) = 0 := Nat.div_eq_of_lt hpow
    have hb := hblock (S + 1)
    calc rstepIter p q ((S + 1) * p) S ≤ S / 2 ^ (S + 1) := hb
      _ = 0 := hz
      _ < T := hT
  · rw [Nat.mul_comm]
    omega
