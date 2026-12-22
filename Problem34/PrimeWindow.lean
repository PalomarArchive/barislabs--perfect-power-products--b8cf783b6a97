module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Prime mass in a logarithmic interval

A unit interval in the log variable costs at most e log 4 by Chebyshev.
Split a longer interval into unit pieces. Its location is unrestricted.
-/

open Finset Real
namespace Problem34

/-- Chebyshev bounds one unit interval after scaling by its lower endpoint. -/
private theorem prime_window_unit {P : Finset ℕ} {a : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ a ≤ log p ∧ log p ≤ a + 1) :
    (∑ p ∈ P, log p / (p : ℝ)) ≤ exp 1 * log 4 := by
  have hs : P ⊆ Nat.primesLE ⌊exp (a + 1)⌋₊ := by
    intro p hp
    obtain ⟨h, _, hhi⟩ := hP p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((Real.log_le_iff_le_exp
      (by exact_mod_cast h.pos : (0 : ℝ) < p)).mp hhi), h⟩
  apply le_of_mul_le_mul_left _ (exp_pos a)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, log p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h, hlo, _⟩ := hP p hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast h.pos
      rw [← mul_div_assoc, div_le_iff₀ hp', mul_comm (log _)]
      exact mul_le_mul_of_nonneg_right ((Real.le_log_iff_exp_le hp').mp hlo)
        (Real.log_nonneg (by exact_mod_cast h.one_le))
    _ ≤ Chebyshev.theta (exp (a + 1)) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      exact sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    _ ≤ log 4 * exp (a + 1) := Chebyshev.theta_le_log4_mul_x (exp_pos _).le
    _ = _ := by rw [exp_add]; ring

/-- Split off the final unit interval at each induction step. -/
private theorem prime_window_nat (m : ℕ) {P : Finset ℕ} {a : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ a ≤ log p ∧ log p ≤ a + m) :
    (∑ p ∈ P, log p / (p : ℝ)) ≤ (m + 1 : ℝ) * (exp 1 * log 4) := by
  induction m generalizing P with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    apply prime_window_unit (a := a)
    intro p hp
    obtain ⟨h, hl, hu⟩ := hP p hp
    exact ⟨h, hl, by push_cast at hu; linarith⟩
  | succ m ih =>
    rw [← sum_filter_add_sum_filter_not P (fun p => log p ≤ a + m)]
    push_cast
    rw [add_mul, one_mul]
    refine add_le_add (ih ?_) (prime_window_unit (a := a + m) ?_)
    · intro p hp
      obtain ⟨hp, hu⟩ := mem_filter.mp hp
      exact ⟨(hP p hp).1, (hP p hp).2.1, hu⟩
    · intro p hp
      obtain ⟨hp, hl⟩ := mem_filter.mp hp
      obtain ⟨h, _, hu⟩ := hP p hp
      exact ⟨h, (lt_of_not_ge hl).le, by push_cast at hu; linarith⟩

/-- Uniform weighted prime bound for an interval of logarithms of length T. -/
theorem prime_window_le {P : Finset ℕ} {a T : ℝ} (hT : 0 ≤ T)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ a ≤ log p ∧ log p ≤ a + T) :
    (∑ p ∈ P, log p / (p : ℝ)) ≤ (T + 2) * (exp 1 * log 4) := by
  apply (prime_window_nat ⌈T⌉₊ (P := P) (a := a) ?_).trans
  · have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hT]) (by positivity)
  · intro p hp
    obtain ⟨h, hl, hu⟩ := hP p hp
    exact ⟨h, hl, hu.trans (add_le_add_right (Nat.le_ceil _) _)⟩

end Problem34
