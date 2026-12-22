module

public import Problem34.Sign
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! For `k ≥ 2` and `q > 0` the mean polynomial has a root in `(0,1]`.
The exponential tangent inequality proves that this root is the unique minimiser
of the threshold value. It is one for `k = 2` and interior for `k ≥ 3`. -/

open scoped BigOperators
open Set

namespace Problem34

/-- The geometric sum for exponent gap `q`. -/
def geomSum (q : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range (q + 1), y ^ j

/-- The quantity minimised to define the threshold. -/
noncomputable def thresholdValue (k q : ℕ) (y : ℝ) : ℝ :=
  geomSum q y * y ^ (-(q : ℝ) / (k : ℝ))

/-- The real threshold separating the two asymptotic regimes. -/
noncomputable def threshold (k q : ℕ) : ℝ :=
  sInf (thresholdValue k q '' Ioc 0 1)

/-- The polynomial equation for the target mean `q/k`. -/
def meanValue (k q : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), ((k : ℝ) * j - q) * y ^ j

/-- At one, the mean polynomial has the sign of `k - 2` for positive gaps. -/
private theorem meanValue_one (k q : ℕ) :
    meanValue k q 1 = ((k : ℝ) - 2) * q * (q + 1) / 2 := by
  have h := Finset.sum_range_id_mul_two (q + 1)
  simp only [Nat.add_sub_cancel] at h
  have hs := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at hs
  simp only [meanValue, one_pow, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (k : ℝ) / 2 * hs

/-- The mean polynomial has a zero in the feasible interval. -/
private theorem exists_meanValue_zero {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    ∃ y ∈ Ioc (0 : ℝ) 1, meanValue k q y = 0 := by
  have hc : Continuous (meanValue k q) := by unfold meanValue; fun_prop
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply intermediate_value_Ioc zero_le_one hc.continuousOn
  rw [mem_Ioc, meanValue_one]
  exact ⟨by simpa [meanValue, Finset.sum_range_succ'] using hq', by positivity⟩

/-- Write one summand in logarithmic coordinates. -/
private theorem thresholdTerm_as_exp (k q j : ℕ) {y : ℝ} (hy : 0 < y) :
    y ^ j * y ^ (-(q : ℝ) / k) = Real.exp (((j : ℝ) - (q : ℝ) / k) * Real.log y) := by
  rw [← Real.rpow_natCast y j, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hy,
    ← Real.exp_add]
  congr 1
  ring

/-- Write the whole threshold value in logarithmic coordinates. -/
private theorem thresholdValue_as_exp {k q : ℕ} {y : ℝ} (hy : 0 < y) :
    thresholdValue k q y =
      ∑ j ∈ Finset.range (q + 1), Real.exp (((j : ℝ) - (q : ℝ) / k) * Real.log y) := by
  simp only [thresholdValue, geomSum, Finset.sum_mul, thresholdTerm_as_exp k q _ hy]

/-- Every feasible value is positive. -/
private theorem thresholdValue_pos {k q : ℕ} {y : ℝ} (hy : 0 < y) :
    0 < thresholdValue k q y := by
  rw [thresholdValue_as_exp hy]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) (Finset.nonempty_range_add_one)

/-- At a mean root the tangent terms cancel, with strict convexity from index zero. -/
private theorem thresholdValue_strict_min {k q : ℕ} {y v : ℝ} (hk : 0 < k) (hq : 0 < q)
    (hy : 0 < y) (hv : 0 < v) (hne : y ≠ v) (hmean : meanValue k q y = 0) :
    thresholdValue k q y < thresholdValue k q v := by
  let a (j : ℕ) : ℝ := j - (q : ℝ) / k
  let t := Real.log v - Real.log y
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht : t ≠ 0 := sub_ne_zero.mpr fun h => hne ((Real.log_injOn_pos hv hy h).symm)
  have ha : a 0 ≠ 0 := by simp [a, hq', hk']
  have hsum : (∑ j ∈ Finset.range (q + 1), Real.exp (a j * Real.log y) * (a j * t)) = 0 := by
    calc
      _ = (y ^ (-(q : ℝ) / k) * t / k) * meanValue k q y := by
        rw [meanValue, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [a]
        rw [← thresholdTerm_as_exp k q j hy]
        field_simp
      _ = 0 := by rw [hmean, mul_zero]
  rw [thresholdValue_as_exp hy, thresholdValue_as_exp hv]
  change (∑ j ∈ Finset.range (q + 1), Real.exp (a j * Real.log y)) <
    ∑ j ∈ Finset.range (q + 1), Real.exp (a j * Real.log v)
  calc
    _ = ∑ j ∈ Finset.range (q + 1), Real.exp (a j * Real.log y) * (a j * t + 1) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum, zero_add]
    _ < _ := by
      have he (j : ℕ) : Real.exp (a j * Real.log v) =
          Real.exp (a j * Real.log y) * Real.exp (a j * t) := by
        rw [← Real.exp_add, ← mul_add, show Real.log y + t = Real.log v from add_sub_cancel _ _]
      apply Finset.sum_lt_sum
      · intro j _
        rw [he]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      · refine ⟨0, Finset.mem_range_succ_iff.mpr (Nat.zero_le q), ?_⟩
        rw [he]
        exact mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero ha ht)) (Real.exp_pos _)

/-- The threshold is no larger than its value at any feasible point. -/
theorem threshold_le_value {k q : ℕ} {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    threshold k q ≤ thresholdValue k q y := by
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (thresholdValue_pos hz.1).le

/-- A feasible root of the mean polynomial attains the infimum. -/
private theorem thresholdValue_eq_of_mean {k q : ℕ} (hk : 0 < k) (hq : 0 < q) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) (hmean : meanValue k q y = 0) :
    thresholdValue k q y = threshold k q := by
  refine le_antisymm ?_ (threshold_le_value hy)
  refine le_csInf ⟨thresholdValue k q y, y, hy, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  by_cases he : y = v
  · exact he ▸ le_rfl
  · exact (thresholdValue_strict_min hk hq hy.1 hv.1 he hmean).le

/-- The threshold is attained at a positive point satisfying the mean equation. -/
theorem exists_threshold_mean_minimizer {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    ∃ y ∈ Ioc (0 : ℝ) 1, thresholdValue k q y = threshold k q ∧ meanValue k q y = 0 := by
  obtain ⟨y, hy, hmean⟩ := exists_meanValue_zero hk hq
  exact ⟨y, hy, thresholdValue_eq_of_mean (by omega) hq hy hmean, hmean⟩

/-- The threshold is attained. -/
theorem exists_threshold_minimizer {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    ∃ y ∈ Ioc (0 : ℝ) 1, thresholdValue k q y = threshold k q := by
  obtain ⟨y, hy, hm, _⟩ := exists_threshold_mean_minimizer hk hq
  exact ⟨y, hy, hm⟩

/-- Every threshold minimiser satisfies the mean equation. -/
theorem mean_eq_of_threshold_minimizer {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) (hm : thresholdValue k q y = threshold k q) :
    meanValue k q y = 0 := by
  obtain ⟨z, hz, hmin, hmean⟩ := exists_threshold_mean_minimizer hk hq
  by_cases he : z = y
  · exact he ▸ hmean
  · have hlt := thresholdValue_strict_min (by omega : 0 < k) hq hz.1 hy.1 he hmean
    rw [hmin, hm] at hlt
    exact (lt_irrefl _ hlt).elim

/-- Every minimiser is interior when there are at least three factors. -/
theorem threshold_minimizer_lt_one {k q : ℕ} (hk : 3 ≤ k) (hq : 0 < q) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) (hm : thresholdValue k q y = threshold k q) : y < 1 := by
  have hmean := mean_eq_of_threshold_minimizer (by omega : 2 ≤ k) hq hy hm
  refine hy.2.lt_of_ne ?_
  intro he
  rw [he, meanValue_one] at hmean
  have hk' : (2 : ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact (by positivity : 0 < ((k : ℝ) - 2) * q * (q + 1) / 2).ne' hmean

/-- The two-factor threshold equals the geometric sum at one. -/
theorem threshold_two {q : ℕ} (hq : 0 < q) : threshold 2 q = (q : ℝ) + 1 := by
  have hm : meanValue 2 q 1 = 0 := by simp [meanValue_one]
  rw [← thresholdValue_eq_of_mean (by decide) hq ⟨one_pos, le_rfl⟩ hm]
  simp [thresholdValue, geomSum]

/-- The powered value, cleared of its denominator. -/
theorem thresholdValue_pow_mul {k q : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    thresholdValue k q y ^ k * y ^ q = geomSum q y ^ k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [thresholdValue, mul_pow, ← Real.rpow_mul_natCast hy.le, div_mul_cancel₀ _ hk',
    Real.rpow_neg hy.le, Real.rpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy.ne'),
    mul_one]

/-- A strict upper pointwise comparison gives a threshold below two. -/
theorem threshold_lt_two_of_poweredSum_lt {k q : ℕ} (hk : 0 < k) {y : ℝ}
    (hy : y ∈ Ioc (0 : ℝ) 1) (h : geomSum q y ^ k < (2 : ℝ) ^ k * y ^ q) :
    threshold k q < 2 := by
  apply (threshold_le_value hy).trans_lt
  rw [← thresholdValue_pow_mul hk hy.1] at h
  exact lt_of_pow_lt_pow_left₀ k (by norm_num) (lt_of_mul_lt_mul_right h (pow_nonneg hy.1.le _))

/-- A strict lower pointwise comparison gives a threshold above two. -/
theorem two_lt_threshold_of_lt_poweredSum {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q)
    (h : ∀ y ∈ Ioc (0 : ℝ) 1, (2 : ℝ) ^ k * y ^ q < geomSum q y ^ k) :
    2 < threshold k q := by
  obtain ⟨y, hy, hm⟩ := exists_threshold_minimizer hk hq
  have hk' : 0 < k := by omega
  have hlt := h y hy
  rw [← thresholdValue_pow_mul hk' hy.1] at hlt
  rw [← hm]
  exact lt_of_pow_lt_pow_left₀ k (thresholdValue_pos hy.1).le
    (lt_of_mul_lt_mul_right hlt (pow_nonneg hy.1.le _))

end Problem34
