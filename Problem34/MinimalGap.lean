module

public import Problem34.Threshold

@[expose] public section

/-! For fixed factor count the threshold increases strictly with the exponent
gap. The positive case therefore has a least positive gap, whose size can be
bounded by simple sign comparisons. -/

open Finset Set Real

namespace Problem34

private theorem geomSum_strictMono {y : ℝ} (hy : 0 < y) :
    StrictMono (fun q : ℕ => geomSum q y) := by
  refine strictMono_nat_of_lt_succ fun q => ?_
  simp only [geomSum, sum_range_succ (n := q + 1)]
  exact lt_add_of_pos_right _ (pow_pos hy _)

private theorem geomSum_nonneg (q : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ geomSum q y :=
  sum_nonneg fun j _ => pow_nonneg hy j

/-- Increasing the exponent gap strictly increases the threshold for each fixed factor count. -/
theorem threshold_strictMonoOn_gap {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (threshold k) (Ioi 0) := by
  intro q₁ _ q₂ hq₂ hq
  obtain ⟨y, hy, hm⟩ := exists_threshold_minimizer hk hq₂
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : -(q₂ : ℝ) / (k : ℝ) ≤ -(q₁ : ℝ) / (k : ℝ) := by
    exact div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast hq.le)) hk'.le
  apply (threshold_le_value (k := k) (q := q₁) hy).trans_lt
  rw [← hm]
  calc
    thresholdValue k q₁ y < geomSum q₂ y * y ^ (-(q₁ : ℝ) / (k : ℝ)) :=
      mul_lt_mul_of_pos_right (geomSum_strictMono hy.1 hq) (rpow_pos_of_pos hy.1 _)
    _ ≤ thresholdValue k q₂ y :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hy.1 hy.2 hh)
        (geomSum_nonneg _ hy.1.le)

/-- Comparison when both the gap and the gap per factor increase. -/
theorem threshold_le_of_gap_div_le {k₁ k₂ q₁ q₂ : ℕ} (hk₂ : 2 ≤ k₂) (hq₂ : 0 < q₂)
    (hgap : q₁ ≤ q₂) (hmean : (q₁ : ℝ) / k₁ ≤ (q₂ : ℝ) / k₂) :
    threshold k₁ q₁ ≤ threshold k₂ q₂ := by
  obtain ⟨y, hy, hm⟩ := exists_threshold_minimizer hk₂ hq₂
  apply (threshold_le_value (k := k₁) (q := q₁) hy).trans
  rw [← hm]
  have hh : -(q₂ : ℝ) / (k₂ : ℝ) ≤ -(q₁ : ℝ) / (k₁ : ℝ) := by
    simpa only [neg_div] using neg_le_neg hmean
  exact mul_le_mul ((geomSum_strictMono hy.1).monotone hgap)
    (rpow_le_rpow_of_exponent_ge hy.1 hy.2 hh) (rpow_nonneg hy.1.le _)
    (geomSum_nonneg _ hy.1.le)

/-- A positive threshold case has a least positive gap with threshold above two. -/
theorem exists_minimal_positive_gap {k q : ℕ} (hq : 0 < q) (h : 2 < threshold k q) :
    ∃ r ≤ q, 0 < r ∧ 2 < threshold k r ∧ ∀ s, 0 < s → s < r → threshold k s ≤ 2 := by
  classical
  have hex : ∃ r, 0 < r ∧ 2 < threshold k r := ⟨q, hq, h⟩
  obtain ⟨hpos, hgt⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨hq, h⟩, hpos, hgt, fun s hs hlt => ?_⟩
  exact le_of_not_gt (fun hh => Nat.find_min hex hlt ⟨hs, hh⟩)

/-- A least positive gap for `k ≥ 3` lies strictly between one and `k`. -/
theorem minimal_positive_gap_bounds {k q : ℕ} (hk : 3 ≤ k) (hq : 0 < q)
    (h : 2 < threshold k q) (hmin : ∀ s, 0 < s → s < q → threshold k s ≤ 2) :
    2 ≤ q ∧ q < k ∧ (3 ≤ q → 3 * (q - 1) < k) := by
  have hq₂ : 2 ≤ q := by
    by_contra! hq₁
    have he : q = 1 := by omega
    exact (threshold_q_one_lt_two hk).not_gt (by simpa only [he] using h)
  have hprev (hq₃ : 3 ≤ q) : 3 * (q - 1) < k := by
    by_contra! hkq
    exact (hmin (q - 1) (by omega) (by omega)).not_gt
      (two_lt_threshold_le_three_mul (by omega) (by omega) hkq)
  refine ⟨hq₂, ?_, hprev⟩
  by_cases hq₃ : 3 ≤ q
  · have := hprev hq₃
    omega
  · omega

end Problem34
