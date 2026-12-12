import Mathlib
import O4Concentration
import O6Concentration

open Finset
open scoped BigOperators

namespace O8Concentration

open O4Concentration O6Concentration

variable {m : ℕ}

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 段界：|c|≤1 时 exp(θc) ≤ ((1−c)/2)·exp(−θ) + ((1+c)/2)·exp θ。
这是凸性（exp 的弦）能给的最紧形式，右端恰为 cosh θ + c·sinh θ。 -/
theorem exp_segment_bound (c θ : ℝ) (hc : |c| ≤ 1) :
    Real.exp (θ * c) ≤ ((1 - c) / 2) * Real.exp (-θ) + ((1 + c) / 2) * Real.exp θ := by
  have habs := abs_le.mp hc
  have hx0 : 0 ≤ (1 - c) / 2 := div_nonneg (sub_nonneg.mpr habs.2) (by norm_num)
  have hy0 : 0 ≤ (1 + c) / 2 := div_nonneg (by nlinarith [habs.1, habs.2]) (by norm_num)
  have hxy : (1 - c) / 2 + (1 + c) / 2 = 1 := by ring
  have hseg0 := (convexOn_exp).2 (show (-θ) ∈ Set.univ by trivial) (show θ ∈ Set.univ by trivial) hx0 hy0 hxy
  convert hseg0 using 1
  · simp [smul_eq_mul]
    ring

/-- 单坐标弦矩：E[e^{θc}] ≤ (e^θ + e^{−θ})/2 = cosh θ。 -/
theorem expMomentCoshSingle (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (θ : ℝ) :
    (∑ a, Real.exp (θ * cen J a)) / m ≤ (Real.exp θ + Real.exp (-θ)) / 2 := by
  have hseg : ∀ a, Real.exp (θ * cen J a) ≤ ((1 - cen J a) / 2) * Real.exp (-θ) + ((1 + cen J a) / 2) * Real.exp θ :=
    fun a => exp_segment_bound (cen J a) θ (cen_abs_le_one hm hJ0 hJ1 a)
  have hc : ∑ a : Fin m, cen J a = 0 := sumCentered J hm
  let fsum : Fin m → ℝ := fun x => ((1 - cen J x) / 2) * Real.exp (-θ) + ((1 + cen J x) / 2) * Real.exp θ
  calc
    (∑ a, Real.exp (θ * cen J a)) / m
        ≤ (∑ x : Fin m, fsum x) / m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x hx => hseg x)) (Nat.cast_nonneg _)
    _ = (Real.exp θ + Real.exp (-θ)) / 2 := by
        unfold fsum
        rw [Finset.sum_add_distrib]
        rw [show (∑ a : Fin m, ((1 - cen J a) / 2) * Real.exp (-θ)) = (m / 2) * Real.exp (-θ) by
          rw [show (∑ a : Fin m, ((1 - cen J a) / 2) * Real.exp (-θ))
              = (∑ a : Fin m, Real.exp (-θ) * ((1 - cen J a) / 2)) by
            refine Finset.sum_congr rfl ?_
            intro a ha
            rw [mul_comm]]
          rw [← Finset.mul_sum]
          rw [show (∑ a : Fin m, ((1 - cen J a) / 2)) = (m : ℝ) / 2 by
            have hsumdiv : (∑ a : Fin m, ((1 - cen J a) / 2)) = (∑ a : Fin m, (1 - cen J a)) / 2 := by
              rw [div_eq_mul_inv]
              exact (sum_mul univ (fun a : Fin m => 1 - cen J a) (2 : ℝ)⁻¹).symm
            rw [hsumdiv]
            rw [show (∑ a : Fin m, (1 - cen J a)) = (m : ℝ) by
              rw [Finset.sum_sub_distrib]
              rw [show (∑ a : Fin m, (1 : ℝ)) = (m : ℝ) by
                simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
              rw [hc]
              ring]]
          ring]
        rw [show (∑ a : Fin m, ((1 + cen J a) / 2) * Real.exp θ) = (m / 2) * Real.exp θ by
          rw [show (∑ a : Fin m, ((1 + cen J a) / 2) * Real.exp θ)
              = (∑ a : Fin m, Real.exp θ * ((1 + cen J a) / 2)) by
            refine Finset.sum_congr rfl ?_
            intro a ha
            rw [mul_comm]]
          rw [← Finset.mul_sum]
          rw [show (∑ a : Fin m, ((1 + cen J a) / 2)) = (m : ℝ) / 2 by
            have hsumdiv : (∑ a : Fin m, ((1 + cen J a) / 2)) = (∑ a : Fin m, (1 + cen J a)) / 2 := by
              rw [div_eq_mul_inv]
              exact (sum_mul univ (fun a : Fin m => 1 + cen J a) (2 : ℝ)⁻¹).symm
            rw [hsumdiv]
            rw [show (∑ a : Fin m, (1 + cen J a)) = (m : ℝ) by
              rw [Finset.sum_add_distrib]
              rw [show (∑ a : Fin m, (1 : ℝ)) = (m : ℝ) by
                simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
              rw [hc]
              ring]]
          ring]
        rw [show ((m / 2) * Real.exp (-θ) + (m / 2) * Real.exp θ) / m
            = (Real.exp θ + Real.exp (-θ)) / 2 by
          field_simp [show (m : ℝ) ≠ 0 by intro h; exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h)]
          ring]

/-- 弦矩：E[e^{θS}] ≤ ((e^θ + e^{−θ})/2)ⁿ。 -/
theorem expMomentCosh (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (n : ℕ) (θ : ℝ) :
    (∑ ω : Fin n → Fin m, Real.exp (θ * S J n ω)) / (m : ℝ) ^ n
      ≤ ((Real.exp θ + Real.exp (-θ)) / 2) ^ n := by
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
      have hsingle := expMomentCoshSingle J hm hJ0 hJ1 θ
      have hcosh0 : 0 ≤ (Real.exp θ + Real.exp (-θ)) / 2 := div_nonneg (add_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))) (by norm_num)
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
        _ ≤ ((Real.exp θ + Real.exp (-θ)) / 2) * ((Real.exp θ + Real.exp (-θ)) / 2) ^ n := by
                exact mul_le_mul hsingle ih hpos1' hcosh0
        _ = ((Real.exp θ + Real.exp (-θ)) / 2) ^ (n + 1) := by
                rw [pow_succ]
                ring

/-- 弦尾：P(S ≥ t) ≤ ((e^θ+e^{−θ})/2)ⁿ·e^{−θt}。
凸性能给的最紧指数尾；θ 任取。 -/
theorem coshTail (J : Fin m → ℝ) (hm : 0 < m) (hJ0 : ∀ a, 0 ≤ J a) (hJ1 : ∀ a, J a ≤ 1)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (θ : ℝ) (hθ : 0 ≤ θ) :
    ((Finset.univ.filter (fun ω : Fin n → Fin m => t ≤ S J n ω)).card : ℝ) / (m : ℝ) ^ n
      ≤ ((Real.exp θ + Real.exp (-θ)) / 2) ^ n * Real.exp (-(θ * t)) := by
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
  have hE := expMomentCosh J hm hJ0 hJ1 n θ
  have hmnp : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (by intro h; exact (Nat.ne_of_gt hm) (Nat.cast_eq_zero.mp h))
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
    _ ≤ ((Real.exp θ + Real.exp (-θ)) / 2) ^ n / Real.exp (θ * t) :=
            div_le_div_of_nonneg_right hE (le_of_lt (Real.exp_pos _))
    _ = ((Real.exp θ + Real.exp (-θ)) / 2) ^ n * Real.exp (-(θ * t)) := by
            rw [show ((Real.exp θ + Real.exp (-θ)) / 2) ^ n / Real.exp (θ * t)
                = ((Real.exp θ + Real.exp (-θ)) / 2) ^ n * Real.exp (-(θ * t)) by
              rw [div_eq_mul_inv]
              congr 1
              exact (Real.exp_neg (θ * t)).symm]

end O8Concentration