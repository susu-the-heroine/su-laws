import Mathlib
import O4Concentration

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! O6 · 四阶矩集中：P(|S̄| ≥ ε) ≤ 3/(n²·ε⁴)

  不借任何集中库。思路：中心化和的 4 阶矩可以精确闭式算出
  E[Sₙ⁴] = n·E[c⁴] + 3·n·(n−1)·E[c²]²，|c|≤1 时 ≤ 3n²，
  再套 Markov（4 阶矩版）即得 1/n² 速率的集中界。
  指数尾（e^(−2nt²)）需要 Topology.Instances.Real + Calculus.Deriv
  两个本机缺失的 olean，留 O7。 -/

namespace O6Concentration

noncomputable section

open scoped BigOperators
open O4Concentration

variable {m : ℕ}

/-- n 个样本上中心化和的四次方之和。 -/
def T4 (J : Fin m → ℝ) (n : ℕ) : ℝ := ∑ ω : Fin n → Fin m, (∑ i : Fin n, cen J (ω i)) ^ 4

/-- 样本和。 -/
def S (J : Fin m → ℝ) (n : ℕ) (ω : Fin n → Fin m) : ℝ := ∑ i : Fin n, cen J (ω i)

/-- T4 递推：T4(n+1) = m·T4(n) + 6·(Σc²)·T(n) + mⁿ·(Σc⁴)。 -/
theorem T4_succ (J : Fin m → ℝ) (hm : 0 < m) (n : ℕ) :
    T4 J (n + 1) = m * T4 J n + 6 * (∑ a, cen J a ^ 2) * T J n + (m : ℝ) ^ n * (∑ a, cen J a ^ 4) := by
  let e := omegaSplit (α := Fin m) n
  have hdecomp : ∀ p : Fin m × (Fin n → Fin m), S J (n + 1) (e.symm p) = cen J p.1 + S J n p.2 := by
    intro p
    unfold S
    have hsplit : (fun i : Fin (n + 1) => cen J ((e.symm p) i)) = Fin.cons (cen J p.1) (fun i => cen J (p.2 i)) := by
      funext i
      cases i using Fin.cases
      · rfl
      · rfl
    rw [hsplit, Fin.sum_univ_succ]
    simp
  have h1 : (∑ p : Fin m × (Fin n → Fin m), (S J n p.2) ^ 4) = m * T4 J n := by
    rw [Fintype.sum_prod_type]
    simp [T4, S, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      mul_comm, mul_left_comm, mul_assoc]
  have h2 : (∑ p : Fin m × (Fin n → Fin m), 4 * cen J p.1 * (S J n p.2) ^ 3) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Prod.fst, Prod.snd]
    rw [show (∑ x : Fin m, ∑ y : Fin n → Fin m, 4 * cen J x * S J n y ^ 3)
        = (∑ x : Fin m, 4 * cen J x) * (∑ y : Fin n → Fin m, S J n y ^ 3) by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.mul_sum]]
    rw [← Finset.mul_sum]
    rw [sumCentered J hm]
    ring
  have h3 : (∑ p : Fin m × (Fin n → Fin m), 6 * cen J p.1 ^ 2 * (S J n p.2) ^ 2)
      = 6 * (∑ a, cen J a ^ 2) * T J n := by
    rw [Fintype.sum_prod_type]
    simp only [Prod.fst, Prod.snd]
    rw [show (∑ x : Fin m, ∑ y : Fin n → Fin m, 6 * cen J x ^ 2 * S J n y ^ 2)
        = (∑ x : Fin m, 6 * cen J x ^ 2) * (∑ y : Fin n → Fin m, S J n y ^ 2) by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.mul_sum]]
    rw [show (∑ x : Fin m, 6 * cen J x ^ 2) = 6 * (∑ x : Fin m, cen J x ^ 2) by rw [Finset.mul_sum]]
    rw [show (∑ y : Fin n → Fin m, S J n y ^ 2) = T J n by rfl]
  have h4 : (∑ p : Fin m × (Fin n → Fin m), 4 * cen J p.1 ^ 3 * (S J n p.2)) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Prod.fst, Prod.snd]
    rw [show (∑ x : Fin m, ∑ y : Fin n → Fin m, 4 * cen J x ^ 3 * S J n y)
        = (∑ x : Fin m, 4 * cen J x ^ 3) * (∑ y : Fin n → Fin m, S J n y) by
          calc
            ∑ x : Fin m, ∑ y : Fin n → Fin m, 4 * cen J x ^ 3 * S J n y
                = ∑ x : Fin m, 4 * cen J x ^ 3 * (∑ y : Fin n → Fin m, S J n y) := by
                    refine Finset.sum_congr rfl ?_
                    intro x hx
                    rw [Finset.mul_sum]
            _ = (∑ x : Fin m, 4 * cen J x ^ 3) * (∑ y : Fin n → Fin m, S J n y) := by
                    rw [Finset.sum_mul]]
    rw [show (∑ y : Fin n → Fin m, S J n y) = 0 by
      exact sum_r_S J hm n]
    ring
  have h5 : (∑ p : Fin m × (Fin n → Fin m), cen J p.1 ^ 4) = (m : ℝ) ^ n * (∑ a, cen J a ^ 4) := by
    rw [Fintype.sum_prod_type]
    simp only [Prod.fst, Prod.snd]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.mul_sum]
  calc
    T4 J (n + 1) = ∑ ω : Fin (n + 1) → Fin m, (S J (n + 1) ω) ^ 4 := by rfl
    _ = ∑ p : Fin m × (Fin n → Fin m), (S J (n + 1) (e.symm p)) ^ 4 := by
          refine Fintype.sum_equiv e (fun ω => (S J (n + 1) ω) ^ 4) (fun p => (S J (n + 1) (e.symm p)) ^ 4) ?_
          intro ω
          congr 1
          exact (Equiv.symm_apply_apply e ω).symm
    _ = ∑ p : Fin m × (Fin n → Fin m), ((S J n p.2) ^ 4 + 4 * cen J p.1 * (S J n p.2) ^ 3 + 6 * cen J p.1 ^ 2 * (S J n p.2) ^ 2 + 4 * cen J p.1 ^ 3 * (S J n p.2) + cen J p.1 ^ 4) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [hdecomp p]
          ring
    _ = m * T4 J n + 6 * (∑ a, cen J a ^ 2) * T J n + (m : ℝ) ^ n * (∑ a, cen J a ^ 4) := by
          rw [Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib]
          rw [h1, h2, h3, h4, h5]
          ring

/-- 四阶矩闭式：T4 n = n·m^(n−1)·Σc⁴ + 3·n·(n−1)·m^(n−2)·(Σc²)²。 -/
theorem T4_closed (J : Fin m → ℝ) (hm : 0 < m) (n : ℕ) :
    T4 J n = (n : ℝ) * (m : ℝ) ^ (n - 1) * (∑ a, cen J a ^ 4)
      + 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ (n - 2) * (∑ a, cen J a ^ 2) ^ 2 := by
  induction n with
  | zero =>
      simp [T4, S]
  | succ n ih =>
      rw [T4_succ J hm n, ih, T_closed J hm n]
      simp only [Nat.add_sub_cancel]
      by_cases hn0 : n = 0
      · subst n
        simp [T4, T, S]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        have h1 : (m : ℝ) * (m : ℝ) ^ (n - 1) = (m : ℝ) ^ n := by
          have hnm1 : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hnpos
          calc
            (m : ℝ) * (m : ℝ) ^ (n - 1) = (m : ℝ) ^ (n - 1) * (m : ℝ) := by ring
            _ = (m : ℝ) ^ (n - 1 + 1) := by exact pow_succ (m : ℝ) (n - 1)
            _ = (m : ℝ) ^ n := by exact congrArg (fun k => (m : ℝ) ^ k) hnm1
        by_cases hn1 : n = 1
        · subst n
          simp [T4, T, S]
          ring
        · have hn1lt : 1 < n := Nat.lt_of_le_of_ne hnpos (Ne.symm hn1)
          have hn1pos : 0 < n - 1 := Nat.sub_pos_of_lt hn1lt
          have hnm2 : n - 2 + 1 = n - 1 := Nat.succ_pred_eq_of_pos hn1pos
          have h2 : (m : ℝ) * (m : ℝ) ^ (n - 2) = (m : ℝ) ^ (n - 1) := by
            calc
              (m : ℝ) * (m : ℝ) ^ (n - 2) = (m : ℝ) ^ (n - 2) * (m : ℝ) := by ring
              _ = (m : ℝ) ^ (n - 2 + 1) := by exact pow_succ (m : ℝ) (n - 2)
              _ = (m : ℝ) ^ (n - 1) := by exact congrArg (fun k => (m : ℝ) ^ k) hnm2
          have hnp1 : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by norm_num
          have hnm : n + 1 - 2 = n - 1 := by omega
          have hpow : (m : ℝ) ^ (n + 1 - 2) = (m : ℝ) ^ (n - 1) :=
            congrArg (fun k => (m : ℝ) ^ k) hnm
          rw [show (m : ℝ) * ((n : ℝ) * (m : ℝ) ^ (n - 1) * (∑ a, cen J a ^ 4)
              + 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ (n - 2) * (∑ a, cen J a ^ 2) ^ 2)
              = (n : ℝ) * ((m : ℝ) * (m : ℝ) ^ (n - 1)) * (∑ a, cen J a ^ 4)
              + 3 * (n : ℝ) * ((n : ℝ) - 1) * ((m : ℝ) * (m : ℝ) ^ (n - 2)) * (∑ a, cen J a ^ 2) ^ 2 by ring]
          rw [h1]
          rw [h2]
          rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by exact hnp1]
          rw [show (m : ℝ) ^ (n + 1 - 2) = (m : ℝ) ^ (n - 1) by exact hpow]
          rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num]
          ring_nf

/-- 中心化 |c| ≤ 1。 -/
theorem cen_abs_le_one {J : Fin m → ℝ} (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1) (a : Fin m) :
    |cen J a| ≤ 1 := by
  unfold cen
  -- μ ∈ [0,1] 且 J a ∈ [0,1] → |J a − μ| ≤ 1
  have hJ01 : 0 ≤ J a ∧ J a ≤ 1 := ⟨hJ0 a, hJ1 a⟩
  have hmu0 : 0 ≤ mu J := by
    unfold mu
    exact div_nonneg (Finset.sum_nonneg (fun i hi => hJ0 i)) (by positivity)
  have hmu1 : mu J ≤ 1 := by
    unfold mu
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hmpos]
    have hsum : (∑ i : Fin m, J i) ≤ m := by
      calc
        ∑ i : Fin m, J i ≤ ∑ i : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun i hi => hJ1 i)
        _ = m := by simp
    simpa using hsum
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- 四阶矩上界：|c|≤1 时 T4 n ≤ 3·n²·mⁿ。 -/
theorem T4_bound (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    T4 J n ≤ 3 * (n : ℝ) ^ 2 * (m : ℝ) ^ n := by
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  have hc2 : ∀ a, cen J a ^ 2 ≤ 1 := by
    intro a
    have habs := cen_abs_le_one hm hJ0 hJ1 a
    have hsq := mul_self_le_mul_self (abs_nonneg (cen J a)) habs
    simpa [sq_abs, pow_two] using hsq
  have hc4 : ∀ a, cen J a ^ 4 ≤ cen J a ^ 2 := by
    intro a
    have h2 : cen J a ^ 2 ≤ 1 := hc2 a
    have h0 : 0 ≤ cen J a ^ 2 := sq_nonneg _
    have h := mul_le_mul_of_nonneg_right h2 h0
    ring_nf at h ⊢
    exact h
  have hsum4 : (∑ a, cen J a ^ 4) ≤ ∑ a, cen J a ^ 2 := Finset.sum_le_sum (fun a ha => hc4 a)
  have hsum2 : (∑ a, cen J a ^ 2) ≤ m := by
    calc
      ∑ a, cen J a ^ 2 ≤ ∑ a, (1 : ℝ) := Finset.sum_le_sum (fun a ha => hc2 a)
      _ = m := by simp
  have hmnp : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm0
  have hmnp_pos : 0 < (m : ℝ) ^ n := pow_pos (by positivity) n
  have hdiv : T4 J n / (m : ℝ) ^ n ≤ 3 * (n : ℝ) ^ 2 := by
    rw [T4_closed J hm n]
    rw [div_le_iff₀ hmnp_pos]
    have hnm1 : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hn
    have hnm1id : (m : ℝ) ^ (n - 1) * (m : ℝ) = (m : ℝ) ^ n := by
      calc
        (m : ℝ) ^ (n - 1) * (m : ℝ) = (m : ℝ) ^ (n - 1 + 1) := by exact pow_succ (m : ℝ) (n - 1)
        _ = (m : ℝ) ^ n := by exact congrArg (fun k => (m : ℝ) ^ k) hnm1
    by_cases hn1 : n = 1
    · subst n
      norm_num
      nlinarith [hsum4, hsum2, (by positivity : 0 ≤ (m : ℝ))]
    · have hn1lt : 1 < n := Nat.lt_of_le_of_ne hn (Ne.symm hn1)
      have hn1pos : 0 < n - 1 := Nat.sub_pos_of_lt hn1lt
      have hnm2 : n - 2 + 1 = n - 1 := Nat.succ_pred_eq_of_pos hn1pos
      have hnm2id : (m : ℝ) ^ (n - 2) * (m : ℝ) = (m : ℝ) ^ (n - 1) := by
        calc
          (m : ℝ) ^ (n - 2) * (m : ℝ) = (m : ℝ) ^ (n - 2 + 1) := by exact pow_succ (m : ℝ) (n - 2)
          _ = (m : ℝ) ^ (n - 1) := by exact congrArg (fun k => (m : ℝ) ^ k) hnm2
      have hAm : (∑ a, cen J a ^ 4) ≤ m := le_trans hsum4 hsum2
      have hB0 : 0 ≤ ∑ a, cen J a ^ 2 := Finset.sum_nonneg (fun a ha => sq_nonneg _)
      have hB2m2 : (∑ a, cen J a ^ 2) ^ 2 ≤ m ^ 2 := by
        simpa [pow_two] using (mul_self_le_mul_self hB0 hsum2 : (∑ a, cen J a ^ 2) * (∑ a, cen J a ^ 2) ≤ m * m)
      have hpow1 : 0 ≤ (m : ℝ) ^ (n - 1) := by positivity
      have hpow2 : 0 ≤ (m : ℝ) ^ (n - 2) := by positivity
      have hn1R : 0 ≤ (n : ℝ) - 1 := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          simpa using (Nat.cast_sub (le_of_lt hn1lt) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - ((1 : ℕ) : ℝ))
        rw [← hsub]
        positivity
      have heq : (n : ℝ) * (m : ℝ) ^ (n - 1) * m + 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ (n - 2) * m ^ 2
          = (n : ℝ) * (m : ℝ) ^ n + 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ n := by
        rw [← hnm1id]
        rw [← hnm2id]
        ring_nf
      calc
        (n : ℝ) * (m : ℝ) ^ (n - 1) * (∑ a, cen J a ^ 4)
            + 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ (n - 2) * (∑ a, cen J a ^ 2) ^ 2
            ≤ (n : ℝ) * (m : ℝ) ^ (n - 1) * m
              + 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ (n - 2) * m ^ 2 := by
              have h1a : (n : ℝ) * (m : ℝ) ^ (n - 1) * (∑ a, cen J a ^ 4)
                  ≤ (n : ℝ) * (m : ℝ) ^ (n - 1) * m :=
                mul_le_mul_of_nonneg_left hAm (mul_nonneg (by positivity) hpow1)
              have h2a : 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ (n - 2) * (∑ a, cen J a ^ 2) ^ 2
                  ≤ 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ (n - 2) * m ^ 2 :=
                mul_le_mul_of_nonneg_left hB2m2 (mul_nonneg (mul_nonneg (by positivity) hn1R) hpow2)
              nlinarith [h1a, h2a]
        _ = (n : ℝ) * (m : ℝ) ^ n + 3 * (n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) ^ n := by
              rw [heq]
        _ ≤ 3 * (n : ℝ) ^ 2 * (m : ℝ) ^ n := by
              have hmn : 0 ≤ (m : ℝ) ^ n := by positivity
              nlinarith [(by positivity : 0 ≤ (n : ℝ)), hmn]
  have hmain : T4 J n ≤ 3 * (n : ℝ) ^ 2 * (m : ℝ) ^ n := by
    rwa [div_le_iff₀ hmnp_pos] at hdiv
  exact hmain

/-- O6 本体：四阶矩集中尾界。P(|S| ≥ t) ≤ 3n²/t⁴。 -/
theorem fourthMomentTail (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a)
    (hJ1 : ∀ a, J a ≤ 1) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ)
      / (m : ℝ) ^ n ≤ 3 * (n : ℝ) ^ 2 / t ^ 4 := by
  have ht4 : 0 < t ^ 4 := pow_pos ht 4
  have hsub : Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)
      ⊆ Finset.univ.filter (fun ω : Fin n → Fin m => t ^ 4 ≤ S J n ω ^ 4) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_univ ω
    · have h1 : t ^ 2 ≤ |S J n ω| ^ 2 := by
        simpa [pow_two] using (mul_self_le_mul_self (le_of_lt ht) hω.2 : t * t ≤ |S J n ω| * |S J n ω|)
      have h2 : t ^ 4 ≤ |S J n ω| ^ 4 := by
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg _
        have hs2 : 0 ≤ |S J n ω| ^ 2 := sq_nonneg _
        have hh := mul_self_le_mul_self ht2 h1
        ring_nf at hh ⊢
        exact hh
      have h3 : |S J n ω| ^ 4 = S J n ω ^ 4 := by
        rw [show |S J n ω| ^ 4 = (|S J n ω| ^ 2) ^ 2 by ring]
        rw [sq_abs]
        ring
      simpa [h3] using h2
  have hmarkov := markovAny (α := Fin n → Fin m) (X := fun ω => S J n ω ^ 4)
    (by intro ω; positivity) (t ^ 4) ht4
    (by rw [Fintype.card_fun]; simp only [Fintype.card_fin]; exact (pow_pos hm n : 0 < m ^ n))
  have hT4 := T4_bound J hm hJ0 hJ1 n hn
  calc
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ)
      / (m : ℝ) ^ n
        ≤ ((Finset.univ.filter (fun ω : Fin n → Fin m => t ^ 4 ≤ S J n ω ^ 4)).card : ℝ)
          / (m : ℝ) ^ n := by
          have hc := Finset.card_le_card hsub
          have hcast : (((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ))
              ≤ ((Finset.univ.filter (fun ω : Fin n → Fin m => t ^ 4 ≤ S J n ω ^ 4)).card : ℝ) := by
            have hsub' : ((((Finset.univ.filter (fun ω : Fin n → Fin m => t ^ 4 ≤ S J n ω ^ 4)).card)
              - (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℕ) : ℝ)
              = ((Finset.univ.filter (fun ω : Fin n → Fin m => t ^ 4 ≤ S J n ω ^ 4)).card : ℝ)
              - ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ) :=
                Nat.cast_sub hc
            have h0 : 0 ≤ ((((Finset.univ.filter (fun ω : Fin n → Fin m => t ^ 4 ≤ S J n ω ^ 4)).card)
              - (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℕ) : ℝ) := by
              positivity
            rw [hsub'] at h0
            linarith
          exact div_le_div_of_nonneg_right hcast (pow_nonneg (le_of_lt (Nat.cast_pos.mpr hm)) n)
    _ ≤ (∑ ω : Fin n → Fin m, S J n ω ^ 4) / ((m : ℝ) ^ n * t ^ 4) := by
          simpa [Fintype.card_fun, Nat.cast_pow] using hmarkov
    _ = T4 J n / ((m : ℝ) ^ n * t ^ 4) := by rfl
    _ ≤ 3 * (n : ℝ) ^ 2 / t ^ 4 := by
          have hm0 : (m : ℝ) ≠ 0 := by
            intro h
            exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
          have hmnp : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm0
          rw [show 3 * (n : ℝ) ^ 2 / t ^ 4 = (3 * (n : ℝ) ^ 2 * (m : ℝ) ^ n) / ((m : ℝ) ^ n * t ^ 4) by
            field_simp [hmnp, pow_ne_zero 4 ht.ne']
            ring]
          exact div_le_div_of_nonneg_right hT4 (le_of_lt (mul_pos (pow_pos (Nat.cast_pos.mpr hm) n) ht4))

end

end O6Concentration