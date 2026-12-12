import Mathlib
import O15Limit

open scoped BigOperators

namespace O17Cauchy

open O15Limit O13Multistep

/-
 苏氏三守恒定律 · 苏苏侠（susuxia）- 递减列的远步单调：任意距离 d，C(n+d) ≤ C n。 -/
theorem decreasing_far (C : ℕ → ℚ) (hdec : ∀ n, C (n + 1) ≤ C n) :
    ∀ n d : ℕ, C (n + d) ≤ C n := by
  intro n d
  induction d with
  | zero => simp
  | succ d ih =>
      calc
        C (n + (d + 1)) = C (n + d + 1) := by ring_nf
        _ ≤ C (n + d) := hdec (n + d)
        _ ≤ C n := ih

/-- 递减、非负、首项 ≤1 的 ℚ 列尾部宽度收敛：任意 ε>0，远步数两项差 ≤ ε。 -/
theorem decreasing_bounded_cauchy (C : ℕ → ℚ)
    (hdec : ∀ n, C (n + 1) ≤ C n) (hnonneg : ∀ n, 0 ≤ C n) (hC0 : C 0 ≤ 1) :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → |C n - C m| ≤ ε := by
  intro ε hε
  have hdecFar := decreasing_far C hdec
  -- 尾部收缩：∃ N, ∀ k, C N - C (N+k) ≤ ε
  have htail : ∃ N : ℕ, ∀ k : ℕ, C N - C (N + k) ≤ ε := by
    by_contra h
    push_neg at h
    let kf : ℕ → ℕ := fun N => Classical.choose (h N)
    have hk' : ∀ N : ℕ, ε < C N - C (N + kf N) := fun N => Classical.choose_spec (h N)
    let Ns : ℕ → ℕ := fun j => Nat.rec 0 (fun _ acc => acc + kf acc) j
    have hstep : ∀ j : ℕ, ε < C (Ns j) - C (Ns (j + 1)) := by
      intro j
      change ε < C (Ns j) - C (Ns j + kf (Ns j))
      exact hk' (Ns j)
    have hsum : ∀ j : ℕ, ((j + 1 : ℕ) : ℚ) * ε < C 0 - C (Ns (j + 1)) := by
      intro j
      induction j with
      | zero =>
          have hs0 : ε < C 0 - C (Ns 1) := by
            have hstep0 := hstep 0
            rw [show Ns 0 = 0 by rfl] at hstep0
            exact hstep0
          simpa using hs0
      | succ j ih =>
          have hs : ε < C (Ns (j + 1)) - C (Ns (j + 1 + 1)) := hstep (j + 1)
          have hc : ((j + 1 + 1 : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) + 1 := by
            norm_num [Nat.cast_add, Nat.cast_one]
          have hcast : ((j + 1 + 1 : ℕ) : ℚ) * ε = ((j + 1 : ℕ) : ℚ) * ε + ε := by
            rw [hc]
            ring
          rw [hcast]
          nlinarith
    -- 阿基米德：∃ M, 1 < M·ε
    have harch : ∃ M : ℕ, 1 < (M : ℚ) * ε := by
      have hgt : ∃ M : ℕ, 1 / ε < (M : ℚ) := exists_nat_gt (1 / ε)
      rcases hgt with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      have hmul : (1 / ε) * ε = 1 := by field_simp [ne_of_gt hε]
      have hle : (1 / ε) * ε < (M : ℚ) * ε := mul_lt_mul_of_pos_right hM hε
      rw [hmul] at hle
      exact hle
    rcases harch with ⟨M, hM⟩
    cases M with
    | zero => norm_num at hM
    | succ j =>
        have hsumM := hsum j
        have hCpos : 0 ≤ C (Ns (j + 1)) := hnonneg (Ns (j + 1))
        have hbound : C 0 - C (Ns (j + 1)) ≤ 1 := by linarith
        have hbad : 1 < C 0 - C (Ns (j + 1)) := by
          calc
            1 < ((j + 1 : ℕ) : ℚ) * ε := hM
            _ < C 0 - C (Ns (j + 1)) := hsumM
        linarith
  rcases htail with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n m hn hm
  have htailn : C N - C n ≤ ε := by
    rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
    exact hN d
  have htailm : C N - C m ≤ ε := by
    rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
    exact hN d
  have hCNn : C n ≤ C N := by
    rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
    exact hdecFar N d
  have hCNm : C m ≤ C N := by
    rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
    exact hdecFar N d
  rcases le_total (C n) (C m) with hnm | hmn
  · rw [abs_of_nonpos (sub_nonpos.mpr hnm)]
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hmn)]
    nlinarith

/-- 碰撞熵序列的强形式核心：任意 ε>0，足够远的两步碰撞熵差 ≤ ε。 -/
theorem collision_cauchy {A M : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
    (obs : M → A) (w : M → M → ℚ) (hw0 : ∀ x y, 0 ≤ w x y) (hw1 : ∀ x, ∑ y : M, w x y = 1)
    (x : M) :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      |nStepCollision obs w x n - nStepCollision obs w x m| ≤ ε := by
  apply decreasing_bounded_cauchy (fun n => nStepCollision obs w x n)
  · intro n
    exact O13Multistep.nStepCollision_mono obs w hw0 hw1 x n
  · intro n
    exact (nStepCollision_bounded obs w hw0 hw1 x n).1
  · unfold O13Multistep.nStepCollision O13Multistep.stepStateMass
    simp [Finset.sum_ite_eq]

end O17Cauchy