module

public import Problem34.MinimalGap
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! Two rational comparisons restrict the least positive gap. The large-k
comparison uses the infinite geometric sum at 100/441. The other comparison
encloses the minimum for `(k,q) = (17,5)` between rational test points. -/

open Finset Real

namespace Problem34

set_option exponentiation.threshold 500 in
private theorem geometric_numerical_bound :
    (441 : ℕ) ^ 441 < 2 ^ 341 * 100 ^ 100 * 341 ^ 341 := by decide

/-- The threshold is below two when `k/q ≥ 341/100`. -/
theorem threshold_lt_two_of_341_mul_le {k q : ℕ} (hk : 0 < k) (h : 341 * q ≤ 100 * k) :
    threshold k q < 2 := by
  let y : ℝ := 100 / 441
  have hy : 0 < y := by norm_num [y]
  have hy₁ : y < 1 := by norm_num [y]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hratio : (q : ℝ) / k ≤ 100 / 341 := by
    have h' : (341 : ℝ) * q ≤ 100 * k := by exact_mod_cast h
    exact (div_le_div_iff₀ hk' (by norm_num : (0 : ℝ) < 341)).mpr (by linarith)
  have hgeom : geomSum q y ≤ 1 / (1 - y) := by
    rw [le_div_iff₀ (sub_pos.mpr hy₁), geomSum, geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hy.le _)
  have hbound : (1 / (1 - y)) * y ^ (-(100 : ℝ) / 341) < 2 := by
    have hp : (y ^ (-(100 : ℝ) / 341)) ^ (341 : ℕ) = (y ^ (100 : ℕ))⁻¹ := by
      rw [← rpow_mul_natCast hy.le, show -(100 : ℝ) / 341 * (↑(341 : ℕ) : ℝ) = -(100 : ℝ)
        by norm_num, rpow_neg hy.le]
      exact congrArg Inv.inv (rpow_natCast y 100)
    have hcert' : (441 : ℝ) ^ (441 : ℕ) < 2 ^ (341 : ℕ) * 100 ^ (100 : ℕ) * 341 ^ (341 : ℕ) :=
      by exact_mod_cast geometric_numerical_bound
    apply lt_of_pow_lt_pow_left₀ 341 (by norm_num)
    rw [mul_pow, hp, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hy _)]
    rw [show (1 : ℝ) / (1 - y) = 441 / 341 by norm_num [y]]
    change ((441 : ℝ) / 341) ^ (341 : ℕ) < 2 ^ (341 : ℕ) * ((100 : ℝ) / 441) ^ (100 : ℕ)
    rw [div_pow, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity),
      ← pow_add]
    exact hcert'
  have hrate : y ^ (-(q : ℝ) / k) ≤ y ^ (-(100 : ℝ) / 341) := by
    apply rpow_le_rpow_of_exponent_ge hy hy₁.le
    simpa only [neg_div] using neg_le_neg hratio
  apply (threshold_le_value (k := k) (q := q) ⟨hy, hy₁.le⟩).trans_lt
  exact (mul_le_mul hgeom hrate (rpow_nonneg hy.le _) (by positivity)).trans_lt hbound

/-- The mean polynomial is monotone on nonnegative arguments when the gap is at most `k`. -/
theorem meanValue_mono_of_gap_le {k q : ℕ} (hqk : q ≤ k) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : meanValue k q x ≤ meanValue k q y := by
  simp only [meanValue, sum_range_succ', Nat.cast_zero, mul_zero, zero_sub, pow_zero, mul_one]
  apply add_le_add_left
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) ?_
  have hki := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) by
    exact_mod_cast Nat.succ_pos i) (Nat.cast_nonneg (α := ℝ) k)
  linarith [show (q : ℝ) ≤ k by exact_mod_cast hqk]

/-- The threshold exceeds two for factor count 17 and gap 5. -/
theorem two_lt_threshold_17_5 : 2 < threshold 17 5 := by
  let l : ℝ := 2277 / 10000
  let u : ℝ := 2278 / 10000
  obtain ⟨y, hy, hmin, hmean⟩ := exists_threshold_mean_minimizer
    (by decide : 2 ≤ 17) (by decide : 0 < 5)
  have hl : 0 ≤ l := by norm_num [l]
  have hml : meanValue 17 5 l < 0 := by norm_num [meanValue, l, sum_range_succ]
  have hmu : 0 < meanValue 17 5 u := by norm_num [meanValue, u, sum_range_succ]
  have hyl : l ≤ y := by
    by_contra! hh
    have hm := meanValue_mono_of_gap_le (by decide : 5 ≤ 17) hy.1.le hh.le
    rw [hmean] at hm
    exact hml.not_ge hm
  have hyu : y ≤ u := by
    by_contra! hh
    have hm := meanValue_mono_of_gap_le (by decide : 5 ≤ 17) (by norm_num [u] : 0 ≤ u) hh.le
    rw [hmean] at hm
    exact hmu.not_ge hm
  have hg : geomSum 5 l ≤ geomSum 5 y := sum_le_sum fun j _ => pow_le_pow_left₀ hl hyl j
  have hgn : 0 ≤ geomSum 5 l := sum_nonneg fun j _ => pow_nonneg hl j
  have hcert : (2 : ℝ) ^ 17 * u ^ 5 < geomSum 5 l ^ 17 := by
    norm_num [geomSum, u, l, sum_range_succ]
  have hstrict : (2 : ℝ) ^ 17 * y ^ 5 < geomSum 5 y ^ 17 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hyu 5) (by positivity)).trans_lt
      (hcert.trans_le (pow_le_pow_left₀ hgn hg 17))
  rw [← thresholdValue_pow_mul (by decide : 0 < 17) hy.1, hmin] at hstrict
  have htn : 0 ≤ threshold 17 5 := by rw [← hmin, thresholdValue, geomSum]; positivity
  exact lt_of_pow_lt_pow_left₀ 17 htn (lt_of_mul_lt_mul_right hstrict (pow_nonneg hy.1.le _))

/-- Numerical bounds for the least positive gap. -/
theorem minimal_positive_gap_numeric_bounds {k q : ℕ} (hk : 3 ≤ k)
    (h : 2 < threshold k q) (hmin : ∀ s, 0 < s → s < q → threshold k s ≤ 2) :
    100 * k < 341 * q ∧ (6 ≤ q → 17 * (q - 1) < 5 * k) := by
  constructor
  · by_contra! hqk
    exact (threshold_lt_two_of_341_mul_le (by omega) hqk).not_gt h
  · intro hq
    by_contra! hqk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hcast : (5 : ℝ) * k ≤ 17 * (↑(q - 1 : ℕ) : ℝ) := by exact_mod_cast hqk
    have hr : (5 : ℝ) / 17 ≤ (↑(q - 1 : ℕ) : ℝ) / k := by
      exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 17) hk').mpr (by linarith)
    have hh := threshold_le_of_gap_div_le (k₁ := 17) (q₁ := 5) (by omega : 2 ≤ k)
      (by omega : 0 < q - 1) (by omega) hr
    exact (hmin (q - 1) (by omega) (by omega)).not_gt (two_lt_threshold_17_5.trans_le hh)

end Problem34
