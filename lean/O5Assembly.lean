import Mathlib
import O4Concentration
import O3Concentration

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）! O5 · 组装定理：三个经验频率联合集中 + 守恒缺陷总界

  O3（确定性连续模 C=14）+ O4（Chebyshev 尾界）在这里合龙：

  同一批 n 个样本上，三个频率估计 fm、f0、f1 同时落在真值 t 邻域内的
  概率 ≥ 1 − 3/(4·n·t²)；在此事件上守恒缺陷
  |DC(fm,f0,f1) − DC(mt,q0t,q1t)| ≤ 14·t·(1+|log t|)。

  结论就是完整闭环：经验守恒缺陷估计的误差，概率 1 − 3/(4nt²) 以内
  被 14t(1+|log t|) 控制。 -/

namespace O5Assembly

noncomputable section

open scoped BigOperators
open O4Concentration
open O3Concentration
open Real

variable {m : ℕ}

/-- 经验频率：n 个样本里 J 打中的比例。 -/
def fhat (J : Fin m → ℝ) (n : ℕ) (ω : Fin n → Fin m) : ℝ := (∑ i : Fin n, J (ω i)) / n

/-- 方差恒等式：(1/m)∑(J−μ)² = E[J²] − μ²。 -/
theorem var_eq {J : Fin m → ℝ} (hm : 0 < m) :
    (∑ a, cen J a ^ 2) / m = (∑ a, J a ^ 2) / m - mu J ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  unfold cen
  have hsq : (∑ a, (J a - mu J) ^ 2) = (∑ a, J a ^ 2) - 2 * mu J * (∑ a, J a) + m * mu J ^ 2 := by
    calc
      ∑ a, (J a - mu J) ^ 2
          = ∑ a, ((J a ^ 2 - 2 * mu J * J a) + mu J ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              ring
      _ = (∑ a, (J a ^ 2 - 2 * mu J * J a)) + (∑ a, mu J ^ 2) := by
              rw [Finset.sum_add_distrib]
      _ = (∑ a, J a ^ 2) - (∑ a, 2 * mu J * J a) + (∑ a, mu J ^ 2) := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ a, J a ^ 2) - 2 * mu J * (∑ a, J a) + m * mu J ^ 2 := by
              rw [← Finset.mul_sum]
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [hsq]
  unfold mu
  field_simp [hm0]
  ring_nf

/-- [0,1] 得分方差 ≤ 1/4。 -/
theorem var_le_quarter {J : Fin m → ℝ} (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (hm : 0 < m) :
    (∑ a, cen J a ^ 2) / m ≤ 1 / 4 := by
  have hsq : ∀ a, J a ^ 2 ≤ J a := by
    intro a
    have h := mul_le_mul_of_nonneg_left (hJ1 a) (hJ0 a)
    simpa [pow_two] using h
  have hsum : (∑ a, J a ^ 2) ≤ ∑ a, J a := by
    exact Finset.sum_le_sum (fun a ha => hsq a)
  have hmpos : (0 : ℝ) < m := by positivity
  have hdiv : (∑ a, J a ^ 2) / m ≤ (∑ a, J a) / m := by
    exact div_le_div_of_nonneg_right hsum (le_of_lt hmpos)
  calc
    (∑ a, cen J a ^ 2) / m = (∑ a, J a ^ 2) / m - mu J ^ 2 := var_eq (J := J) hm
    _ ≤ (∑ a, J a) / m - mu J ^ 2 := by linarith
    _ = mu J - mu J ^ 2 := by rfl
    _ ≤ 1 / 4 := by
          have hsqn : 0 ≤ (mu J - 1 / 2) ^ 2 := sq_nonneg _
          nlinarith

/-- 三个事件的并的计数 ≤ 各计数之和。 -/
theorem card_union3_le {α : Type*} [Fintype α] [DecidableEq α] (P1 P2 P3 : α → Prop)
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3] :
    (Finset.univ.filter (fun x => P1 x ∨ P2 x ∨ P3 x)).card ≤
      (Finset.univ.filter P1).card + (Finset.univ.filter P2).card + (Finset.univ.filter P3).card := by
  have hsub : Finset.univ.filter (fun x => P1 x ∨ P2 x ∨ P3 x)
      ⊆ Finset.univ.filter P1 ∪ Finset.univ.filter P2 ∪ Finset.univ.filter P3 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    rcases hx.2 with h | h | h
    · exact Or.inl (Or.inl ⟨Finset.mem_univ x, h⟩)
    · exact Or.inl (Or.inr ⟨Finset.mem_univ x, h⟩)
    · exact Or.inr ⟨Finset.mem_univ x, h⟩
  calc
    (Finset.univ.filter (fun x => P1 x ∨ P2 x ∨ P3 x)).card
        ≤ (Finset.univ.filter P1 ∪ Finset.univ.filter P2 ∪ Finset.univ.filter P3).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter P1 ∪ Finset.univ.filter P2).card + (Finset.univ.filter P3).card :=
          Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter P1).card + (Finset.univ.filter P2).card + (Finset.univ.filter P3).card := by
          exact add_le_add_left (Finset.card_union_le (Finset.univ.filter P1) (Finset.univ.filter P2))
            (Finset.univ.filter P3).card

/-- 频率估计 ∈ [0,1]。 -/
theorem fhat_range {J : Fin m → ℝ} (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (n : ℕ) (hn : 0 < n) (ω : Fin n → Fin m) :
    0 ≤ fhat J n ω ∧ fhat J n ω ≤ 1 := by
  have hnpos : (0 : ℝ) < n := by positivity
  constructor
  · unfold fhat
    exact div_nonneg (Finset.sum_nonneg (fun i hi => hJ0 (ω i))) (le_of_lt hnpos)
  · unfold fhat
    rw [div_le_iff₀ hnpos]
    have hsum : (∑ i : Fin n, J (ω i)) ≤ n := by
      calc
        ∑ i : Fin n, J (ω i) ≤ ∑ i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i hi => hJ1 (ω i))
        _ = n := by simp
    simpa using hsum

/-- 单估计尾界（换成真值形式）。 -/
theorem singleTail {J : Fin m → ℝ} {c : ℝ} (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (hmu : mu J = c) (hm : 0 < m) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J n ω - c|)).card : ℝ)
      / (m : ℝ) ^ n ≤ 1 / (4 * n * t ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hn) (Nat.cast_eq_zero.mp h)
  have hnpos : (0 : ℝ) < n := by positivity
  have hc := chebyshevTail J hm n hn t ht
  have hf : (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J n ω - c|))
      = Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |(∑ i : Fin n, J (ω i)) / n - mu J|) := by
    refine Finset.ext ?_
    intro ω
    unfold fhat
    rw [← hmu]
  calc
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J n ω - c|)).card : ℝ)
      / (m : ℝ) ^ n
        = ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |(∑ i : Fin n, J (ω i)) / n - mu J|)).card : ℝ)
          / (m : ℝ) ^ n := by rw [hf]
    _ ≤ (∑ a, cen J a ^ 2) / (m * n * t ^ 2) := hc
    _ ≤ 1 / (4 * n * t ^ 2) := by
          have hv := var_le_quarter (J := J) hJ0 hJ1 hm
          have hnt2 : 0 < n * t ^ 2 := mul_pos hnpos (pow_pos ht 2)
          rw [show (∑ a, cen J a ^ 2) / (m * n * t ^ 2) = ((∑ a, cen J a ^ 2) / m) / (n * t ^ 2) by
            field_simp [hm0, hnt2.ne']]
          rw [show 1 / (4 * n * t ^ 2) = (1 / 4) / (n * t ^ 2) by
            field_simp [hnt2.ne']]
          exact div_le_div_of_nonneg_right hv (le_of_lt hnt2)

/-- 三经验频率联合集中 + 守恒缺陷总界（组装定理本体）。 -/
theorem DCjointTail (Jm J0 J1 : Fin m → ℝ) (mt q0t q1t : ℝ)
    (hJm0 : ∀ a, 0 ≤ Jm a) (hJm1 : ∀ a, Jm a ≤ 1)
    (hJ00 : ∀ a, 0 ≤ J0 a) (hJ01 : ∀ a, J0 a ≤ 1)
    (hJ10 : ∀ a, 0 ≤ J1 a) (hJ11 : ∀ a, J1 a ≤ 1)
    (hmum : mu Jm = mt) (hmu0 : mu J0 = q0t) (hmu1 : mu J1 = q1t)
    (hmt0 : 0 ≤ mt) (hmt1 : mt ≤ 1) (hq0t0 : 0 ≤ q0t) (hq0t1 : q0t ≤ 1)
    (hq1t0 : 0 ≤ q1t) (hq1t1 : q1t ≤ 1)
    (hm : 0 < m) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m =>
        14 * t * (1 + |log t|) < |DC (fhat Jm n ω) (fhat J0 n ω) (fhat J1 n ω) - DC mt q0t q1t|)).card : ℝ)
      / (m : ℝ) ^ n ≤ 3 / (4 * n * t ^ 2) := by
  have hmnn : 0 ≤ (m : ℝ) ^ n := pow_nonneg (le_of_lt (by positivity : (0 : ℝ) < m)) n
  have hrJm : ∀ ω, 0 ≤ fhat Jm n ω ∧ fhat Jm n ω ≤ 1 := fun ω => fhat_range hJm0 hJm1 n hn ω
  have hrJ0 : ∀ ω, 0 ≤ fhat J0 n ω ∧ fhat J0 n ω ≤ 1 := fun ω => fhat_range hJ00 hJ01 n hn ω
  have hrJ1 : ∀ ω, 0 ≤ fhat J1 n ω ∧ fhat J1 n ω ≤ 1 := fun ω => fhat_range hJ10 hJ11 n hn ω
  have hEm := singleTail (J := Jm) (c := mt) hJm0 hJm1 hmum hm n hn t ht
  have hE0 := singleTail (J := J0) (c := q0t) hJ00 hJ01 hmu0 hm n hn t ht
  have hE1 := singleTail (J := J1) (c := q1t) hJ10 hJ11 hmu1 hm n hn t ht
  -- 坏事件 ⊆ 三个单事件之并（逆否用 O3 的 DC_cont）
  have hsub : Finset.univ.filter (fun ω : Fin n → Fin m =>
      14 * t * (1 + |log t|) < |DC (fhat Jm n ω) (fhat J0 n ω) (fhat J1 n ω) - DC mt q0t q1t|)
      ⊆ Finset.univ.filter (fun ω : Fin n → Fin m =>
        t ≤ |fhat Jm n ω - mt| ∨ t ≤ |fhat J0 n ω - q0t| ∨ t ≤ |fhat J1 n ω - q1t|) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    have hcontra : t ≤ |fhat Jm n ω - mt| ∨ t ≤ |fhat J0 n ω - q0t| ∨ t ≤ |fhat J1 n ω - q1t| := by
      by_contra h
      have h1 : ¬ t ≤ |fhat Jm n ω - mt| := fun hx => h (Or.inl hx)
      have h23 : ¬ (t ≤ |fhat J0 n ω - q0t| ∨ t ≤ |fhat J1 n ω - q1t|) := fun hx => h (Or.inr hx)
      have h2 : ¬ t ≤ |fhat J0 n ω - q0t| := fun hx => h23 (Or.inl hx)
      have h3 : ¬ t ≤ |fhat J1 n ω - q1t| := fun hx => h23 (Or.inr hx)
      have h1' : |fhat Jm n ω - mt| < t := lt_of_not_ge h1
      have h2' : |fhat J0 n ω - q0t| < t := lt_of_not_ge h2
      have h3' : |fhat J1 n ω - q1t| < t := lt_of_not_ge h3
      have hd := DC_cont mt (fhat Jm n ω) q0t (fhat J0 n ω) q1t (fhat J1 n ω) t
        hmt0 hmt1 (hrJm ω).1 (hrJm ω).2 hq0t0 hq0t1 (hrJ0 ω).1 (hrJ0 ω).2
        hq1t0 hq1t1 (hrJ1 ω).1 (hrJ1 ω).2 (le_of_lt ht) (le_of_lt h1') (le_of_lt h2') (le_of_lt h3')
      exact (not_lt.mpr hd) hω.2
    rw [Finset.mem_filter]
    exact ⟨hω.1, hcontra⟩
  -- 计数界：坏事件 ≤ 三单事件之和
  have hcard : ((Finset.univ.filter (fun ω : Fin n → Fin m =>
      14 * t * (1 + |log t|) < |DC (fhat Jm n ω) (fhat J0 n ω) (fhat J1 n ω) - DC mt q0t q1t|)).card : ℝ)
      ≤ ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat Jm n ω - mt|)).card : ℝ)
        + ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J0 n ω - q0t|)).card : ℝ)
        + ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J1 n ω - q1t|)).card : ℝ) := by
    have hu := card_union3_le (α := Fin n → Fin m)
      (fun ω => t ≤ |fhat Jm n ω - mt|) (fun ω => t ≤ |fhat J0 n ω - q0t|) (fun ω => t ≤ |fhat J1 n ω - q1t|)
    have hsub2 := Finset.card_le_card hsub
    have hnat : (Finset.univ.filter (fun ω : Fin n → Fin m =>
      14 * t * (1 + |log t|) < |DC (fhat Jm n ω) (fhat J0 n ω) (fhat J1 n ω) - DC mt q0t q1t|)).card
        ≤ (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat Jm n ω - mt|)).card
          + (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J0 n ω - q0t|)).card
          + (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J1 n ω - q1t|)).card := le_trans hsub2 hu
    let a := (Finset.univ.filter (fun ω : Fin n → Fin m =>
      14 * t * (1 + |log t|) < |DC (fhat Jm n ω) (fhat J0 n ω) (fhat J1 n ω) - DC mt q0t q1t|)).card
    let b := (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat Jm n ω - mt|)).card
      + (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J0 n ω - q0t|)).card
      + (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J1 n ω - q1t|)).card
    have hcast : (a : ℝ) ≤ (b : ℝ) := by
      have hsub' : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hnat
      have h0 : 0 ≤ ((b - a : ℕ) : ℝ) := by positivity
      rw [hsub'] at h0
      linarith
    simpa [a, b, hnat] using hcast
  calc
    ((Finset.univ.filter (fun ω : Fin n → Fin m =>
        14 * t * (1 + |log t|) < |DC (fhat Jm n ω) (fhat J0 n ω) (fhat J1 n ω) - DC mt q0t q1t|)).card : ℝ)
      / (m : ℝ) ^ n
        ≤ (((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat Jm n ω - mt|)).card : ℝ)
          + ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J0 n ω - q0t|)).card : ℝ)
          + ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J1 n ω - q1t|)).card : ℝ))
          / (m : ℝ) ^ n := div_le_div_of_nonneg_right hcard hmnn
    _ = ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat Jm n ω - mt|)).card : ℝ) / (m : ℝ) ^ n
          + ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J0 n ω - q0t|)).card : ℝ) / (m : ℝ) ^ n
          + ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J1 n ω - q1t|)).card : ℝ) / (m : ℝ) ^ n := by
            ring
    _ ≤ 1 / (4 * n * t ^ 2) + 1 / (4 * n * t ^ 2) + 1 / (4 * n * t ^ 2) := by
            exact add_le_add (add_le_add hEm hE0) hE1
    _ = 3 / (4 * n * t ^ 2) := by ring

end

end O5Assembly