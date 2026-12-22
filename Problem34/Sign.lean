module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise bounds for the Problem 34 threshold

For exponent gap `q`, compare the geometric sum raised to `k` with `2^k * y^q`.
For gap one and `k ≥ 3`, the test point `y = 1/2` gives a strict upper bound.
For larger gaps and `0 < k ≤ 3*q`, compare cubes using the first three terms
of the geometric sum and the inequality `y^(3*q) ≤ y^k` throughout `0 < y ≤ 1`.
-/

open scoped BigOperators

namespace Problem34

/-- Gap one is below the powered threshold at the test point `1/2` when `k ≥ 3`. -/
theorem poweredSum_below_two_q_one {k : ℕ} (hk : 3 ≤ k) :
    (∑ j ∈ Finset.range 2, (1 / 2 : ℝ) ^ j) ^ k < (2 : ℝ) ^ k * (1 / 2) := by
  have hsum : (∑ j ∈ Finset.range 2, (1 / 2 : ℝ) ^ j) = 2 * (3 / 4) := by
    norm_num [Finset.sum_range_succ]
  have hpow : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  rw [hsum, mul_pow]
  exact mul_lt_mul_of_pos_left (hpow.trans_lt (by norm_num)) (by positivity)

/-- The cubic of the first three geometric terms exceeds `8y` for nonnegative `y`. -/
theorem two_cube_mul_lt_trinomial_cube {y : ℝ} (hy : 0 ≤ y) :
    (2 : ℝ) ^ 3 * y < (1 + y + y ^ 2) ^ 3 := by
  apply sub_pos.mp
  calc
    0 < (5 : ℝ) / 27 := by norm_num
    _ ≤ 5 / 27 + (6 * (y - 2 / 9) ^ 2 + 7 * (y + 2 / 3) * (y - 1 / 3) ^ 2 +
        6 * y ^ 4 + 3 * y ^ 5 + y ^ 6) := le_add_of_nonneg_right (by positivity)
    _ = (1 + y + y ^ 2) ^ 3 - 2 ^ 3 * y := by ring

/-- For `q ≥ 2` and `0 < k ≤ 3*q` the powered threshold is exceeded at every point. -/
theorem poweredSum_above_two_le_three_mul {q k : ℕ} (hq : 2 ≤ q)
    (hk : 0 < k) (hkq : k ≤ 3 * q) {y : ℝ} (hy : 0 < y) (hy₁ : y ≤ 1) :
    (2 : ℝ) ^ k * y ^ q < (∑ j ∈ Finset.range (q + 1), y ^ j) ^ k := by
  let S := ∑ j ∈ Finset.range (q + 1), y ^ j
  have htriple : 1 + y + y ^ 2 ≤ S := by
    have hsubset : Finset.range 3 ⊆ Finset.range (q + 1) := Finset.range_mono (by omega)
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun j _ _ => pow_nonneg hy.le j)
    simpa [S, Finset.sum_range_succ] using h
  have hcube : (2 : ℝ) ^ 3 * y < S ^ 3 :=
    (two_cube_mul_lt_trinomial_cube hy.le).trans_le
      (pow_le_pow_left₀ (by positivity) htriple 3)
  have hratio : y < (S / 2) ^ 3 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    simpa only [mul_comm] using hcube
  have hnorm : y ^ q < (S / 2) ^ k := by
    apply lt_of_pow_lt_pow_left₀ 3 (by unfold S; positivity)
    calc
      (y ^ q) ^ 3 = y ^ (3 * q) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ y ^ k := pow_le_pow_of_le_one hy.le hy₁ hkq
      _ < ((S / 2) ^ 3) ^ k := pow_lt_pow_left₀ hratio hy.le hk.ne'
      _ = ((S / 2) ^ k) ^ 3 := pow_right_comm _ _ _
  rw [div_pow, lt_div_iff₀ (by positivity)] at hnorm
  simpa only [S, mul_comm] using hnorm

end Problem34
