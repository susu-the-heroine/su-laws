/- 苏氏三守恒 · 圆律：多轮重读的遗忘概率指数衰减律（2026-12-13，苏苏侠）
   模型：L 个键（Fin L）、每轮预算 C 个位置；单轮放置 = Fin C → Fin L（复用 SharpFive.Placement），
   共 L^C 种等可能放置。R 轮重读 = Fin R → Placement L C，各轮独立（iid 的 R 次方）。
   本文件全部在 ℚ 上做代数，不碰 ℝ / log，0 sorry：
     1. 单轮未命中概率 missProb = ((L-1)/L)^C = (1 - 1/L)^C（SharpFive 补集计数）
     2. R 轮 iid 独立性：全部未命中组数 = ((L-1)^C)^R，概率 = ((L-1)/L)^(C·R)
        （任务原稿写「全部未命中 = (L^C-(L-1)^C)^R」是笔误，那是「每轮都命中」的计数；
        本文两个计数都给，全部未命中 = ((L-1)^C)^R）
     3. 严格递减：n < m → ((L-1)/L)^m < ((L-1)/L)^n（0 < (L-1)/L < 1，L ≥ 2）
        注：本版 mathlib 的 pow_lt_pow_right 需 MulLeftStrictMono，ℚ 上实例缺失，
        故反单调用手工归纳（每步乘 q < 1 的正数 q^k）给出，不依赖该类。
     4. 主要定理：∀ ε > 0, ∃ R, (1 - 1/L)^(C·R) < ε（阿基米德 + one_add_mul_le_pow）
        （任务原稿建议 (L-1)/L ≤ 1/2 不成立：L ≥ 2 时 (L-1)/L ≥ 1/2，等号只在 L=2。
        因此改用一般引理：任意 0 < q < 1 的 ℚ 数，q^n 可任意小）
     5. 人话收尾：多轮重读能把单键失误压到任意小 = 绕开检索下界的轮数代价
-/

import SharpFive

namespace SuLaws.RoundLaw

/-- R 轮重读：每一轮都是独立的一次放置，轮 = Fin R → Placement L C。 -/
abbrev Rounds (L C R : ℕ) := Fin R → SuLaws.SharpFive.Placement L C

/-- R 轮全部未命中键 k：每一轮、每个位置都没选中 k。（abbrev：可判定性靠展开 ∀ 有限型） -/
abbrev roundsMiss (L C R : ℕ) (g : Rounds L C R) (k : Fin L) : Prop :=
  ∀ r : Fin R, ∀ p : Fin C, g r p ≠ k

/-- R 轮每轮都命中键 k。 -/
abbrev roundsHit (L C R : ℕ) (g : Rounds L C R) (k : Fin L) : Prop :=
  ∀ r : Fin R, ∃ p : Fin C, g r p = k

/-- 轮组总数：Fintype.card (Rounds L C R) = (L^C)^R。 -/
theorem rounds_card (L C R : ℕ) : Fintype.card (Rounds L C R) = (L ^ C) ^ R := by
  dsimp [Rounds, SuLaws.SharpFive.Placement]
  rw [Fintype.card_fun, Fintype.card_fun]
  simp

/-- R 轮全部未命中的放置组数 = ((L-1)^C)^R（每轮独立，iid 的 R 次方）。
    证法同 SharpFive.count_avoid：先按轮拆成 R 个独立副本（subtypePiEquivPi），
    每轮避开 k 有 (L-1)^C 种（SharpFive.count_avoid），再 R 次方（card_pi_const）。 -/
theorem count_rounds_miss (L C R : ℕ) (k : Fin L) :
    (Finset.univ.filter (fun g : Rounds L C R => roundsMiss L C R g k)).card = ((L - 1) ^ C) ^ R := by
  classical
  let e : {g : Rounds L C R // roundsMiss L C R g k} ≃
      (Fin R → {x : Fin C → Fin L // ∀ p : Fin C, x p ≠ k}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin R => Fin C → Fin L)
      (p := fun (_ : Fin R) (x : Fin C → Fin L) => ∀ p : Fin C, x p ≠ k)
  calc
    (Finset.univ.filter (fun g : Rounds L C R => roundsMiss L C R g k)).card
        = Fintype.card {g : Rounds L C R // roundsMiss L C R g k} := by
          rw [Fintype.card_subtype]
    _ = Fintype.card (Fin R → {x : Fin C → Fin L // ∀ p : Fin C, x p ≠ k}) := by
          exact Fintype.card_congr e
    _ = (Fintype.card {x : Fin C → Fin L // ∀ p : Fin C, x p ≠ k}) ^ R := by
          rw [Fintype.card_pi_const]
    _ = ((L - 1) ^ C) ^ R := by
          congr 1
          rw [Fintype.card_subtype]
          simpa using (SuLaws.SharpFive.count_avoid L C k)

/-- R 轮每轮都命中的放置组数 = (L^C - (L-1)^C)^R（任务原稿里的公式是这一条，不是全部未命中）。 -/
theorem count_rounds_hit (L C R : ℕ) (k : Fin L) :
    (Finset.univ.filter (fun g : Rounds L C R => roundsHit L C R g k)).card = (L ^ C - (L - 1) ^ C) ^ R := by
  classical
  let e : {g : Rounds L C R // roundsHit L C R g k} ≃
      (Fin R → {x : Fin C → Fin L // ∃ p : Fin C, x p = k}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin R => Fin C → Fin L)
      (p := fun (_ : Fin R) (x : Fin C → Fin L) => ∃ p : Fin C, x p = k)
  calc
    (Finset.univ.filter (fun g : Rounds L C R => roundsHit L C R g k)).card
        = Fintype.card {g : Rounds L C R // roundsHit L C R g k} := by
          rw [Fintype.card_subtype]
    _ = Fintype.card (Fin R → {x : Fin C → Fin L // ∃ p : Fin C, x p = k}) := by
          exact Fintype.card_congr e
    _ = (Fintype.card {x : Fin C → Fin L // ∃ p : Fin C, x p = k}) ^ R := by
          rw [Fintype.card_pi_const]
    _ = (L ^ C - (L - 1) ^ C) ^ R := by
          congr 1
          rw [Fintype.card_subtype]
          simpa using (SuLaws.SharpFive.count_hit L C k)

/-- 单轮未命中概率：键 k 在单轮 C 次独立均匀抽取中一次都没出现的概率（ℚ）。 -/
def missProb (L C : ℕ) (k : Fin L) : ℚ :=
  ((Finset.univ.filter (fun f : SuLaws.SharpFive.Placement L C => ∀ p : Fin C, f p ≠ k)).card : ℚ) /
    (L ^ C : ℚ)

/-- R 轮全部未命中的概率（ℚ）：全部未命中组数 / 轮组总数。 -/
def missProbRounds (L C R : ℕ) (k : Fin L) : ℚ :=
  ((Finset.univ.filter (fun g : Rounds L C R => roundsMiss L C R g k)).card : ℚ) /
    (Fintype.card (Rounds L C R) : ℚ)

/-- 底数恒等：1 - 1/L = (L-1)/L（L ≥ 1）。 -/
theorem base_eq (L : ℕ) (hL : 1 ≤ L) : (1 : ℚ) - 1 / (L : ℚ) = ((L - 1 : ℕ) : ℚ) / (L : ℚ) := by
  rw [show ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 by exact Nat.cast_sub hL]
  field_simp [show (L : ℚ) ≠ 0 by exact_mod_cast (ne_of_gt (by omega : (0 : ℕ) < L))]

/-- 底数严格正：L ≥ 2 时 0 < (L-1)/L。 -/
theorem base_pos (L : ℕ) (hL : 2 ≤ L) : 0 < ((L - 1 : ℕ) : ℚ) / (L : ℚ) := by
  have hnum : 0 < ((L - 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : (0 : ℕ) < L - 1)
  have hden : 0 < (L : ℚ) := by
    exact_mod_cast (by omega : (0 : ℕ) < L)
  exact div_pos hnum hden

/-- 底数严格小于 1：L ≥ 2 时 (L-1)/L < 1。 -/
theorem base_lt_one (L : ℕ) (hL : 2 ≤ L) : ((L - 1 : ℕ) : ℚ) / (L : ℚ) < 1 := by
  have hden : 0 < (L : ℚ) := by
    exact_mod_cast (by omega : (0 : ℕ) < L)
  exact (div_lt_one hden).mpr (by
    exact_mod_cast (by omega : L - 1 < L))

/-- 定理 1：单轮未命中概率 = ((L-1)/L)^C（补集计数 L^C 个放置中 (L-1)^C 个避开 k）。 -/
theorem missProb_eq_base (L C : ℕ) (_hL : 0 < L) (k : Fin L) :
    missProb L C k = (((L - 1 : ℕ) : ℚ) / (L : ℚ)) ^ C := by
  classical
  dsimp [missProb]
  have havoid := SuLaws.SharpFive.count_avoid L C k
  rw [havoid, Nat.cast_pow, ← div_pow]

/-- 定理 1′：单轮未命中概率 = (1 - 1/L)^C（ℚ 形式）。 -/
theorem missProb_eq_geom (L C : ℕ) (hL : 0 < L) (k : Fin L) :
    missProb L C k = (1 - 1 / (L : ℚ)) ^ C := by
  rw [missProb_eq_base L C hL k, base_eq L (by omega : 1 ≤ L)]

/-- 定理 2：R 轮 iid 独立性 —— 全部未命中概率 = ((L-1)/L)^(C·R)（单轮概率的 R 次方）。 -/
theorem missProbRounds_eq_base (L C R : ℕ) (_hL : 0 < L) (k : Fin L) :
    missProbRounds L C R k = (((L - 1 : ℕ) : ℚ) / (L : ℚ)) ^ (C * R) := by
  classical
  dsimp [missProbRounds]
  rw [count_rounds_miss L C R k, rounds_card L C R]
  have hnum : ((((L - 1) ^ C) ^ R : ℕ) : ℚ) = (((L - 1 : ℕ) : ℚ)) ^ (C * R) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
  have hden : (((L ^ C) ^ R : ℕ) : ℚ) = ((L : ℚ)) ^ (C * R) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
  rw [hnum, hden, ← div_pow]

/-- 定理 2′：R 轮全部未命中概率 = (1 - 1/L)^(C·R)（指数衰减律）。 -/
theorem missProbRounds_eq_geom (L C R : ℕ) (hL : 0 < L) (k : Fin L) :
    missProbRounds L C R k = (1 - 1 / (L : ℚ)) ^ (C * R) := by
  rw [missProbRounds_eq_base L C R hL k, base_eq L (by omega : 1 ≤ L)]

/-- 反单调幂：0 < q < 1 时，指数越大值越小。
    手工归纳：q^(k+1) = q^k · q < q^k · 1（每步乘正数 q^k，用 PosMulStrictMono），
    再沿 n 归纳、每步链式传递。
    （不依赖 pow_lt_pow_right：本版 mathlib 它需要 MulLeftStrictMono，ℚ 上实例缺失） -/
theorem pow_lt_pow_of_lt_one (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) {n m : ℕ} (hmn : m < n) :
    q ^ n < q ^ m := by
  have hstep : ∀ k : ℕ, q ^ (k + 1) < q ^ k := by
    intro k
    calc
      q ^ (k + 1) = q ^ k * q := by rw [pow_succ]
      _ < q ^ k * 1 := mul_lt_mul_of_pos_left hq1 (pow_pos hq0 k)
      _ = q ^ k := by rw [mul_one]
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
      by_cases hmn' : m < n
      · exact lt_trans (hstep n) (ih hmn')
      · have hm : m = n := by omega
        rw [hm]
        exact hstep n

/-- 定理 3：严格递减 —— 底数在 (0,1) 内，指数越大值越小。 -/
theorem missProb_strict_decr (L : ℕ) (hL : 2 ≤ L) {n m : ℕ} (hnm : n < m) :
    (1 - 1 / (L : ℚ)) ^ m < (1 - 1 / (L : ℚ)) ^ n := by
  rw [base_eq L (by omega : 1 ≤ L)]
  exact pow_lt_pow_of_lt_one (((L - 1 : ℕ) : ℚ) / (L : ℚ)) (base_pos L hL) (base_lt_one L hL) hnm

/-- 定理 3′：每轮预算 C ≥ 1 时，轮数越多，R 轮全部未命中概率越小（C·R 指数严格递增）。 -/
theorem missProbRounds_strict_decr (L C : ℕ) (hL : 2 ≤ L) (hC : 0 < C) {R1 R2 : ℕ} (hR : R1 < R2) :
    (1 - 1 / (L : ℚ)) ^ (C * R2) < (1 - 1 / (L : ℚ)) ^ (C * R1) := by
  rw [base_eq L (by omega : 1 ≤ L)]
  exact pow_lt_pow_of_lt_one (((L - 1 : ℕ) : ℚ) / (L : ℚ)) (base_pos L hL) (base_lt_one L hL)
    (mul_lt_mul_of_pos_left hR hC)

/-- ℚ 阿基米德性：2 的幂无界，即 (1/2)^n 可任意小（任务建议的子引理，L=2 时的特例）。 -/
theorem exists_pow_half_lt (ε : ℚ) (hε : 0 < ε) : ∃ n : ℕ, (1 / 2 : ℚ) ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℚ) / ε)
  refine ⟨n, ?_⟩
  have hnpow : (n : ℚ) ≤ (2 : ℚ) ^ n := by
    have h : n ≤ 2 ^ n := Nat.le_of_lt n.lt_two_pow_self
    exact_mod_cast h
  have hlt : (1 : ℚ) / ε < (2 : ℚ) ^ n := lt_of_lt_of_le hn hnpow
  have hhalf : 0 < (1 / 2 : ℚ) := by norm_num
  have hhalfn : 0 < (1 / 2 : ℚ) ^ n := pow_pos hhalf n
  have h1 : (1 : ℚ) < ε * (2 : ℚ) ^ n := by
    have htmp := (div_lt_iff₀ hε).mp hlt
    simpa [mul_comm] using htmp
  calc
    (1 / 2 : ℚ) ^ n = (1 / 2 : ℚ) ^ n * 1 := by ring
    _ < (ε * (2 : ℚ) ^ n) * (1 / 2 : ℚ) ^ n := by
          have hh : (1 / 2 : ℚ) ^ n * 1 < (1 / 2 : ℚ) ^ n * (ε * (2 : ℚ) ^ n) :=
            mul_lt_mul_of_pos_left h1 hhalfn
          simpa [mul_comm] using hh
    _ = ε * ((2 : ℚ) ^ n * (1 / 2 : ℚ) ^ n) := by ring
    _ = ε * ((2 * (1 / 2) : ℚ) ^ n) := by rw [mul_pow]
    _ = ε * (1 : ℚ) ^ n := by norm_num
    _ = ε := by simp

/-- 一般衰减引理：任意 0 < q < 1 的 ℚ 数，q^n 可任意小。
    证法：1/q > 1，写 t = 1/q - 1 > 0；阿基米德给 n 使 1/ε < 1 + n·t ≤ (1/q)^n（伯努利
    one_add_mul_le_pow），两边取倒数即 q^n < ε。 -/
theorem exists_pow_lt_of_lt_one (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, q ^ n < ε := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, ?_⟩
    simpa using lt_of_lt_of_le hq1 hε1
  · have hεlt : ε < 1 := lt_of_not_ge hε1
    have htpos : 0 < (1 : ℚ) / q - 1 := by
      have hqinv : (1 : ℚ) < 1 / q := one_lt_one_div hq0 hq1
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (((1 : ℚ) / ε - 1) / ((1 : ℚ) / q - 1))
    refine ⟨n, ?_⟩
    have hbern : (1 : ℚ) + n * ((1 : ℚ) / q - 1) ≤ ((1 : ℚ) / q) ^ n := by
      have hb := one_add_mul_le_pow (show -2 ≤ (1 : ℚ) / q - 1 by linarith) n
      calc
        (1 : ℚ) + n * ((1 : ℚ) / q - 1) ≤ (1 + ((1 : ℚ) / q - 1)) ^ n := hb
        _ = ((1 : ℚ) / q) ^ n := by congr 1; ring
    have hmid : (1 : ℚ) / ε < (1 : ℚ) + n * ((1 : ℚ) / q - 1) := by
      have hsub : (1 : ℚ) / ε - 1 < n * ((1 : ℚ) / q - 1) := (div_lt_iff₀ htpos).mp hn
      linarith
    have hbig : (1 : ℚ) / ε < ((1 : ℚ) / q) ^ n := lt_of_lt_of_le hmid hbern
    have h1 : (1 : ℚ) < ε * ((1 : ℚ) / q) ^ n := by
      have htmp := (div_lt_iff₀ hε).mp hbig
      simpa [mul_comm] using htmp
    have hqpowpos : 0 < q ^ n := pow_pos hq0 n
    have hkey : ((1 : ℚ) / q) ^ n * q ^ n = 1 := by
      have hqeq : (1 : ℚ) / q * q = 1 := by field_simp [ne_of_gt hq0]
      rw [← mul_pow, hqeq, one_pow]
    calc
      q ^ n = q ^ n * 1 := by ring
      _ < (ε * ((1 : ℚ) / q) ^ n) * q ^ n := by
            have hh : q ^ n * 1 < q ^ n * (ε * ((1 : ℚ) / q) ^ n) :=
              mul_lt_mul_of_pos_left h1 hqpowpos
            simpa [mul_comm] using hh
      _ = ε * (((1 : ℚ) / q) ^ n * q ^ n) := by ring
      _ = ε * 1 := by rw [hkey]
      _ = ε := by rw [mul_one]

/-- 定理 4（底数版）：∀ ε > 0, ∃ n, ((L-1)/L)^n < ε（L ≥ 2）。 -/
theorem base_pow_arbitrarily_small (L : ℕ) (hL : 2 ≤ L) :
    ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, (((L - 1 : ℕ) : ℚ) / (L : ℚ)) ^ n < ε := by
  intro ε hε
  exact exists_pow_lt_of_lt_one (((L - 1 : ℕ) : ℚ) / (L : ℚ)) (base_pos L hL) (base_lt_one L hL) ε hε

/-- 【人话】多轮重读的遗忘概率指数衰减律（主要定理）：
    L ≥ 2 个键、每轮预算 C ≥ 1 个位置时，任何精度 ε > 0 都存在轮数 R，
    使单键在 R 轮里一次都没被读到的概率 (1 - 1/L)^(C·R) < ε。
    这就是绕开检索下界（不做全量索引、改用多轮重读）要付的轮数代价：
    概率按指数衰减、可以压到任意小，但「任意小」靠的是轮数，轮数本身是代价。 -/
theorem forget_can_be_arbitrarily_small (L C : ℕ) (hL : 2 ≤ L) (hC : 0 < C) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, (1 - 1 / (L : ℚ)) ^ (C * R) < ε := by
  intro ε hε
  have hq0 : 0 < ((L - 1 : ℕ) : ℚ) / (L : ℚ) := base_pos L hL
  have hq1 : ((L - 1 : ℕ) : ℚ) / (L : ℚ) < 1 := base_lt_one L hL
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (((L - 1 : ℕ) : ℚ) / (L : ℚ)) hq0 hq1 ε hε
  refine ⟨n, ?_⟩
  have hone : (1 : ℚ) - 1 / (L : ℚ) = ((L - 1 : ℕ) : ℚ) / (L : ℚ) := base_eq L (by omega : 1 ≤ L)
  have hleN : n ≤ C * n := by
    have := Nat.mul_le_mul_right n (by omega : 1 ≤ C)
    simpa using this
  have hmono : (((L - 1 : ℕ) : ℚ) / (L : ℚ)) ^ (C * n) ≤ (((L - 1 : ℕ) : ℚ) / (L : ℚ)) ^ n := by
    by_cases hEq : n = C * n
    · rw [← hEq]
    · have hlt : n < C * n := lt_of_le_of_ne hleN hEq
      exact le_of_lt (pow_lt_pow_of_lt_one (((L - 1 : ℕ) : ℚ) / (L : ℚ)) hq0 hq1 hlt)
  calc
    (1 - 1 / (L : ℚ)) ^ (C * n) = (((L - 1 : ℕ) : ℚ) / (L : ℚ)) ^ (C * n) := by rw [hone]
    _ ≤ (((L - 1 : ℕ) : ℚ) / (L : ℚ)) ^ n := hmono
    _ < ε := hn

/-- 【人话收尾】多轮重读能把单键失误压到任意小：
    任何 ε > 0 都存在轮数 R，使键 0 在 R 轮里一次都没被读到的真实概率（missProbRounds）< ε。
    单轮概率 (1-1/L)^C 每多读一轮连乘一次、指数衰减 —— 这就是「绕开检索下界」的轮数代价。 -/
theorem reread_miss_prob_arbitrarily_small (L C : ℕ) (hL : 2 ≤ L) (hC : 0 < C) :
    ∀ ε : ℚ, 0 < ε → ∃ R : ℕ, missProbRounds L C R (⟨0, by omega⟩ : Fin L) < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := forget_can_be_arbitrarily_small L C hL hC ε hε
  refine ⟨R, ?_⟩
  rw [missProbRounds_eq_geom L C R (by omega : 0 < L) (⟨0, by omega⟩ : Fin L)]
  exact hR

end SuLaws.RoundLaw
