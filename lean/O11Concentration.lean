import Mathlib
import O3Concentration
import O4Concentration
import O5Assembly
import O6Concentration
import O10Concentration

open Finset
open scoped BigOperators

namespace O11Concentration

open O3Concentration O4Concentration O5Assembly O6Concentration O10Concentration
open Real

variable {m : ℕ}

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 单估计尖尾：P(|f̂−c| ≥ t) ≤ 2e^{−n·t²/2}（Hoeffding 尖常数替代 Chebyshev）。 -/
theorem singleTailSharp {J : Fin m → ℝ} {c : ℝ} (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (hmu : mu J = c) (hm : 0 < m) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J n ω - c|)).card : ℝ)
      / (m : ℝ) ^ n ≤ 2 * Real.exp (-(n * t ^ 2 / 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hn) (Nat.cast_eq_zero.mp h)
  have hnpos : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnt : 0 < (n : ℝ) * t := mul_pos (by positivity : (0 : ℝ) < n) ht
  have hh := hoeffdingTwoSidedTail J hm hJ0 hJ1 n hn ((n : ℝ) * t) hnt
  have hf : Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J n ω - c|)
      = Finset.univ.filter (fun ω : Fin n → Fin m => (n : ℝ) * t ≤ |S J n ω|) := by
    refine Finset.ext ?_
    intro ω
    unfold fhat
    rw [← hmu]
    have hkey : |(∑ i : Fin n, J (ω i)) / n - mu J| = |S J n ω| / n := by
      rw [show (∑ i : Fin n, J (ω i)) / n - mu J = ((∑ i : Fin n, J (ω i)) - (n : ℝ) * mu J) / n by
        field_simp [hn0]]
      unfold S
      rw [show (∑ i : Fin n, cen J (ω i)) = (∑ i : Fin n, J (ω i)) - n * mu J by
        unfold cen
        rw [Finset.sum_sub_distrib]
        rw [show (∑ i : Fin n, (mu J)) = (n : ℝ) * mu J by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]]
      rw [abs_div]
      rw [abs_of_nonneg hnpos]
    simp [hkey, le_div_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm]
  calc
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |fhat J n ω - c|)).card : ℝ)
      / (m : ℝ) ^ n
        = ((Finset.univ.filter (fun ω : Fin n → Fin m => (n : ℝ) * t ≤ |S J n ω|)).card : ℝ)
          / (m : ℝ) ^ n := by rw [hf]
    _ ≤ 2 * Real.exp (-(((n : ℝ) * t) ^ 2 / (2 * (n : ℝ)))) := hh
    _ = 2 * Real.exp (-(n * t ^ 2 / 2)) := by
            rw [show (((n : ℝ) * t) ^ 2 / (2 * (n : ℝ))) = n * t ^ 2 / 2 by
              field_simp [hn0, mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn0]
              ring]

/-- 三经验频率联合集中 + 守恒缺陷总界（尖常数版）。 -/
theorem DCjointTailSharp (Jm J0 J1 : Fin m → ℝ) (mt q0t q1t : ℝ)
    (hJm0 : ∀ a, 0 ≤ Jm a) (hJm1 : ∀ a, Jm a ≤ 1)
    (hJ00 : ∀ a, 0 ≤ J0 a) (hJ01 : ∀ a, J0 a ≤ 1)
    (hJ10 : ∀ a, 0 ≤ J1 a) (hJ11 : ∀ a, J1 a ≤ 1)
    (hmum : mu Jm = mt) (hmu0 : mu J0 = q0t) (hmu1 : mu J1 = q1t)
    (hmt0 : 0 ≤ mt) (hmt1 : mt ≤ 1) (hq0t0 : 0 ≤ q0t) (hq0t1 : q0t ≤ 1)
    (hq1t0 : 0 ≤ q1t) (hq1t1 : q1t ≤ 1)
    (hm : 0 < m) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m =>
         14 * t * (1 + |log t|) < |DC (fhat Jm n ω) (fhat J0 n ω) (fhat J1 n ω) - DC mt q0t q1t|)).card : ℝ)
      / (m : ℝ) ^ n ≤ 6 * Real.exp (-(n * t ^ 2 / 2)) := by
  have hmnn : 0 ≤ (m : ℝ) ^ n := pow_nonneg (le_of_lt (by positivity : (0 : ℝ) < m)) n
  have hrJm : ∀ ω, 0 ≤ fhat Jm n ω ∧ fhat Jm n ω ≤ 1 := fun ω => fhat_range hJm0 hJm1 n hn ω
  have hrJ0 : ∀ ω, 0 ≤ fhat J0 n ω ∧ fhat J0 n ω ≤ 1 := fun ω => fhat_range hJ00 hJ01 n hn ω
  have hrJ1 : ∀ ω, 0 ≤ fhat J1 n ω ∧ fhat J1 n ω ≤ 1 := fun ω => fhat_range hJ10 hJ11 n hn ω
  have hEm := singleTailSharp (J := Jm) (c := mt) hJm0 hJm1 hmum hm n hn t ht
  have hE0 := singleTailSharp (J := J0) (c := q0t) hJ00 hJ01 hmu0 hm n hn t ht
  have hE1 := singleTailSharp (J := J1) (c := q1t) hJ10 hJ11 hmu1 hm n hn t ht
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
    _ ≤ 2 * Real.exp (-(n * t ^ 2 / 2)) + 2 * Real.exp (-(n * t ^ 2 / 2)) + 2 * Real.exp (-(n * t ^ 2 / 2)) := by
            exact add_le_add (add_le_add hEm hE0) hE1
    _ = 6 * Real.exp (-(n * t ^ 2 / 2)) := by ring

end O11Concentration