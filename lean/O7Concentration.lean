import Mathlib
import O4Concentration
import O6Concentration

open Finset
open scoped BigOperators

namespace O7Concentration

open O4Concentration O6Concentration

variable {m : ℕ}

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 关键代数：θ·c ≤ θ²/2 + c²/2。 -/
theorem half_sq_bound (θ c : ℝ) : θ * c ≤ θ ^ 2 / 2 + c ^ 2 / 2 := by
  nlinarith [sq_nonneg (θ - c)]

/-- 单坐标指数矩：|c|≤1 时 E[e^{θc}] ≤ e^{(θ²+1)/2}。 -/
theorem expMomentSingle (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (θ : ℝ) :
    (∑ a, Real.exp (θ * cen J a)) / m ≤ Real.exp ((θ ^ 2 + 1) / 2) := by
  have hc1 : ∀ a, |cen J a| ≤ 1 := cen_abs_le_one hm hJ0 hJ1
  have hc2 : ∀ a, cen J a ^ 2 ≤ 1 := by
    intro a
    have h := hc1 a
    have hsq := mul_self_le_mul_self (abs_nonneg (cen J a)) h
    simpa [sq_abs, pow_two] using hsq
  have hle1 : ∀ a, θ * cen J a ≤ θ ^ 2 / 2 + cen J a ^ 2 / 2 := fun a => half_sq_bound θ (cen J a)
  have hle2 : ∀ a, θ ^ 2 / 2 + cen J a ^ 2 / 2 ≤ θ ^ 2 / 2 + 1 / 2 := by
    intro a
    exact add_le_add_left (div_le_div_of_nonneg_right (hc2 a) (by norm_num)) (θ ^ 2 / 2)
  have hexp1 : ∀ a, Real.exp (θ * cen J a) ≤ Real.exp (θ ^ 2 / 2 + cen J a ^ 2 / 2) :=
    fun a => Real.exp_le_exp.mpr (hle1 a)
  have hexp2 : ∀ a, Real.exp (θ ^ 2 / 2 + cen J a ^ 2 / 2) ≤ Real.exp (θ ^ 2 / 2 + 1 / 2) :=
    fun a => Real.exp_le_exp.mpr (hle2 a)
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  calc
    (∑ a, Real.exp (θ * cen J a)) / m ≤ (∑ a : Fin m, Real.exp (θ ^ 2 / 2 + 1 / 2)) / m :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a ha => le_trans (hexp1 a) (hexp2 a)))
          (Nat.cast_nonneg _)
    _ = Real.exp (θ ^ 2 / 2 + 1 / 2) := by
        rw [show (∑ a : Fin m, Real.exp (θ ^ 2 / 2 + 1 / 2)) = (m : ℝ) * Real.exp (θ ^ 2 / 2 + 1 / 2) by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
        rw [show ((m : ℝ) * Real.exp (θ ^ 2 / 2 + 1 / 2)) / m = Real.exp (θ ^ 2 / 2 + 1 / 2) by
          exact mul_div_cancel_left₀ _ hm0]
    _ = Real.exp ((θ ^ 2 + 1) / 2) := by
        congr 1
        ring

/-- 指数矩：E[e^{θS}] ≤ (e^{(θ²+1)/2})ⁿ。 -/
theorem expMomentBound (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (n : ℕ) (θ : ℝ) :
    (∑ ω : Fin n → Fin m, Real.exp (θ * S J n ω)) / (m : ℝ) ^ n
      ≤ Real.exp ((θ ^ 2 + 1) / 2) ^ n := by
  induction n with
  | zero =>
      simp [S]
  | succ n ih =>
      let e : (Fin (n + 1) → Fin m) ≃ Fin m × (Fin n → Fin m) := omegaSplit n (Fin m)
      have hdecomp : ∀ (a : Fin m) (ω' : Fin n → Fin m),
          S J (n + 1) (e.symm (a, ω')) = cen J a + S J n ω' := by
        intro a ω'
        unfold S
        rw [show (e.symm (a, ω')) = Fin.cons a ω' by rfl]
        rw [Fin.sum_univ_succ]
        rw [Fin.cons_zero]
        congr 1
      have hsum : (∑ ω : Fin (n + 1) → Fin m, Real.exp (θ * S J (n + 1) ω))
          = (∑ a : Fin m, Real.exp (θ * cen J a)) * (∑ ω' : Fin n → Fin m, Real.exp (θ * S J n ω')) := by
        calc
          ∑ ω : Fin (n + 1) → Fin m, Real.exp (θ * S J (n + 1) ω)
              = ∑ p : Fin m × (Fin n → Fin m), Real.exp (θ * S J (n + 1) (e.symm p)) := by
                  refine Fintype.sum_equiv e (fun ω => Real.exp (θ * S J (n + 1) ω))
                    (fun p => Real.exp (θ * S J (n + 1) (e.symm p))) ?_
                  intro ω
                  congr 2
                  exact (Equiv.symm_apply_apply e ω).symm
          _ = ∑ p : Fin m × (Fin n → Fin m), Real.exp (θ * (cen J p.1 + S J n p.2)) := by
                  refine Finset.sum_congr rfl ?_
                  intro p hp
                  congr 1
                  rw [hdecomp p.1 p.2]
          _ = ∑ p : Fin m × (Fin n → Fin m), Real.exp (θ * cen J p.1) * Real.exp (θ * S J n p.2) := by
                  refine Finset.sum_congr rfl ?_
                  intro p hp
                  rw [mul_add, Real.exp_add]
          _ = (∑ a : Fin m, Real.exp (θ * cen J a)) * (∑ ω' : Fin n → Fin m, Real.exp (θ * S J n ω')) := by
                  rw [Fintype.sum_prod_type]
                  simp only [Prod.fst, Prod.snd]
                  rw [show (∑ x : Fin m, ∑ y : Fin n → Fin m, Real.exp (θ * cen J x) * Real.exp (θ * S J n y))
                      = (∑ x : Fin m, Real.exp (θ * cen J x)) * (∑ y : Fin n → Fin m, Real.exp (θ * S J n y)) by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl ?_
                    intro x hx
                    rw [Finset.mul_sum]]
      have hm0 : (m : ℝ) ≠ 0 := by
        intro h
        exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
      have hmnp : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm0
      have hpos1 : 0 ≤ (∑ a : Fin m, Real.exp (θ * cen J a)) / (m : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun a ha => le_of_lt (Real.exp_pos _))) (Nat.cast_nonneg _)
      have hpos1' : 0 ≤ (∑ ω' : Fin n → Fin m, Real.exp (θ * S J n ω')) / (m : ℝ) ^ n :=
        div_nonneg (Finset.sum_nonneg (fun a ha => le_of_lt (Real.exp_pos _))) (pow_nonneg (Nat.cast_nonneg _) n)
      have hpos2 : 0 ≤ Real.exp ((θ ^ 2 + 1) / 2) ^ n := pow_nonneg (le_of_lt (Real.exp_pos _)) n
      have hsingle := expMomentSingle J hm hJ0 hJ1 θ
      calc
        (∑ ω : Fin (n + 1) → Fin m, Real.exp (θ * S J (n + 1) ω)) / (m : ℝ) ^ (n + 1)
            = ((∑ a : Fin m, Real.exp (θ * cen J a)) * (∑ ω' : Fin n → Fin m, Real.exp (θ * S J n ω')))
                / ((m : ℝ) ^ n * (m : ℝ)) := by
                rw [hsum, pow_succ]
        _ = ((∑ a : Fin m, Real.exp (θ * cen J a)) / (m : ℝ))
              * ((∑ ω' : Fin n → Fin m, Real.exp (θ * S J n ω')) / (m : ℝ) ^ n) := by
                rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
                rw [show ((m : ℝ) ^ n * (m : ℝ))⁻¹ = (m : ℝ)⁻¹ * ((m : ℝ) ^ n)⁻¹ by
                  exact mul_inv_rev (a := (m : ℝ) ^ n) (b := (m : ℝ))]
                ring
        _ ≤ Real.exp ((θ ^ 2 + 1) / 2) * Real.exp ((θ ^ 2 + 1) / 2) ^ n := by
                exact mul_le_mul hsingle ih hpos1' (le_of_lt (Real.exp_pos _))
        _ = Real.exp ((θ ^ 2 + 1) / 2) ^ (n + 1) := by
                rw [pow_succ]
                ring

/-- 指数上尾：P(S ≥ t) ≤ e^{n/2}·e^{−t²/(2n)}。 -/
theorem expUpperTail (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℝ) / (m : ℝ) ^ n
      ≤ Real.exp ((n : ℝ) / 2) * Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
  let θ : ℝ := t / n
  have hθ : 0 ≤ θ := div_nonneg (le_of_lt ht) (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)
      ⊆ Finset.univ.filter (fun ω : Fin n → Fin m => Real.exp (θ * t) ≤ Real.exp (θ * S J n ω)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    constructor
    · exact Finset.mem_univ ω
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2 hθ)
  have hmarkov := markovAny (α := Fin n → Fin m) (X := fun ω => Real.exp (θ * S J n ω))
    (by intro ω; exact le_of_lt (Real.exp_pos _)) (Real.exp (θ * t)) (Real.exp_pos _)
    (by rw [Fintype.card_fun]; simp only [Fintype.card_fin]; exact pow_pos hm n)
  have hE := expMomentBound J hm hJ0 hJ1 n θ
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)
  have hmnp : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm0
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hn) (Nat.cast_eq_zero.mp h)
  have hcardle : ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℝ)
      ≤ (Finset.univ.filter (fun ω : Fin n → Fin m => Real.exp (θ * t) ≤ Real.exp (θ * S J n ω))).card := by
    have hc := Finset.card_le_card hsub
    have hsub' : ((((Finset.univ.filter (fun ω : Fin n → Fin m => Real.exp (θ * t) ≤ Real.exp (θ * S J n ω))).card)
      - (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℕ) : ℝ)
      = ((Finset.univ.filter (fun ω : Fin n → Fin m => Real.exp (θ * t) ≤ Real.exp (θ * S J n ω))).card : ℝ)
      - ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℝ) := Nat.cast_sub hc
    have h0 : 0 ≤ ((((Finset.univ.filter (fun ω : Fin n → Fin m => Real.exp (θ * t) ≤ Real.exp (θ * S J n ω))).card)
      - (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℕ) : ℝ) := by positivity
    rw [hsub'] at h0
    linarith
  calc
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℝ) / (m : ℝ) ^ n
        ≤ (Finset.univ.filter (fun ω : Fin n → Fin m => Real.exp (θ * t) ≤ Real.exp (θ * S J n ω))).card / (m : ℝ) ^ n :=
            div_le_div_of_nonneg_right hcardle (pow_nonneg (Nat.cast_nonneg _) n)
    _ ≤ (∑ ω : Fin n → Fin m, Real.exp (θ * S J n ω)) / ((m : ℝ) ^ n * Real.exp (θ * t)) := by
            simpa [Fintype.card_fun, Nat.cast_pow] using hmarkov
    _ = ((∑ ω : Fin n → Fin m, Real.exp (θ * S J n ω)) / (m : ℝ) ^ n) / Real.exp (θ * t) := by
            field_simp [hmnp, Real.exp_ne_zero _]
    _ ≤ Real.exp ((θ ^ 2 + 1) / 2) ^ n / Real.exp (θ * t) :=
            div_le_div_of_nonneg_right hE (le_of_lt (Real.exp_pos _))
    _ = Real.exp (n * ((θ ^ 2 + 1) / 2)) / Real.exp (θ * t) := by
            congr 1
            rw [← Real.exp_nat_mul]
    _ = Real.exp ((n : ℝ) / 2) * Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
            rw [← Real.exp_sub]
            rw [show n * ((θ ^ 2 + 1) / 2) - θ * t = (n : ℝ) / 2 + (-(t ^ 2 / (2 * (n : ℝ)))) by
              rw [show θ = t / n by rfl]
              field_simp [hn0, mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn0]
              ring]
            rw [Real.exp_add]

/-- 指数双侧尾：P(|S| ≥ t) ≤ 2·e^{n/2}·e^{−t²/(2n)}。 -/
theorem expTwoSidedTail (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ) / (m : ℝ) ^ n
      ≤ 2 * Real.exp ((n : ℝ) / 2) * Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
  let J' : Fin m → ℝ := fun a => 1 - J a
  have hJ0' : ∀ a, 0 ≤ J' a := fun a => sub_nonneg.mpr (hJ1 a)
  have hJ1' : ∀ a, J' a ≤ 1 := fun a => sub_le_self _ (hJ0 a)
  have hcneg : ∀ a, cen J' a = -cen J a := by
    intro a
    unfold cen J' mu
    rw [show (∑ x : Fin m, (1 - J x)) = (m : ℝ) - ∑ x : Fin m, J x by
      rw [Finset.sum_sub_distrib]
      simp]
    field_simp [show (m : ℝ) ≠ 0 by intro h; exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)]
    ring
  have hSneg : ∀ ω : Fin n → Fin m, S J' n ω = -S J n ω := by
    intro ω
    unfold S
    rw [show (∑ i : Fin n, cen J' (ω i)) = -∑ i : Fin n, cen J (ω i) by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hcneg]]
  have hu := expUpperTail J hm hJ0 hJ1 n hn t ht
  have hl := expUpperTail J' hm hJ0' hJ1' n hn t ht
  have hl' : ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ -S J n ω)).card : ℝ) / (m : ℝ) ^ n
      ≤ Real.exp ((n : ℝ) / 2) * Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
    simpa [hSneg] using hl
  have hboth : ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ)
      ≤ (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card
        + (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ -S J n ω)).card := by
    have hsub : Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)
        ⊆ (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω))
          ∪ (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ -S J n ω)) := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      rw [Finset.mem_union]
      have habs := le_abs.mp hω.2
      rcases habs with hpos | hneg
      · left
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ ω, hpos⟩
      · right
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ ω, hneg⟩
    have hc := Finset.card_le_card hsub
    have hcu := Finset.card_union_le
      (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω))
      (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ -S J n ω))
    have hstep : ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ)
        ≤ ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card
          + (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ -S J n ω)).card : ℕ) :=
      Nat.cast_le.mpr (le_trans hc hcu)
    norm_num at hstep
    exact hstep
  have hfinal : ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ) / (m : ℝ) ^ n
      ≤ 2 * Real.exp ((n : ℝ) / 2) * Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
    have hpow : 0 ≤ (m : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    calc
      ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ |S J n ω|)).card : ℝ) / (m : ℝ) ^ n
          ≤ (((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℝ)
              + (Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ -S J n ω)).card : ℝ) / (m : ℝ) ^ n :=
              div_le_div_of_nonneg_right hboth hpow
      _ = ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℝ) / (m : ℝ) ^ n
          + ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ -S J n ω)).card : ℝ) / (m : ℝ) ^ n := by
              rw [add_div]
      _ ≤ 2 * Real.exp ((n : ℝ) / 2) * Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
              nlinarith [hu, hl']
  exact hfinal

end O7Concentration