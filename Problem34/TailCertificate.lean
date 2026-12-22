module

public import Problem34.LogCertificate
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! The small, fixed rational certificate for the analytic tail. -/

open Finset Real

namespace Problem34

/-- The lower mean parameter. -/
def tailRatio : ℚ := 100 / 341

/-- The upper geometric ratio. -/
def tailY : ℚ := 228 / 1000

/-- The lower high-label multiplicity per coordinate. -/
def tailU (j : ℕ) : ℚ := tailRatio * (1 / (j : ℚ) - 1 / 400)

/-- The upper weight of a retained high-label orbit. -/
def tailB (j : ℕ) : ℚ := (775 / 1000 : ℚ) * tailY ^ j / tailU j

/-- The upper total weight of the orbits from label nine onwards. -/
def tailRest : ℚ := 2 * (341 / 100) * (775 / 1000) *
  tailY ^ 9 * (9 - 8 * tailY) / (1 - tailY) ^ 2

/-- The upper weight of all high-label orbits. -/
def tailTotal : ℚ := tailRest + ∑ j ∈ Icc 2 8, tailB j

/-- A rational lower bound for binary entropy. -/
def rationalBinEntropyLower (p : ℚ) : ℚ :=
  p * rationalLogLower p⁻¹ + (1 - p) * rationalLogLower (1 - p)⁻¹

private theorem rationalBinEntropyLower_le {p : ℚ} (hp : 0 < p) (hp' : p < 1) :
    (rationalBinEntropyLower p : ℝ) ≤ binEntropy (p : ℝ) := by
  have hp1 : (0 : ℚ) < 1 - p := sub_pos.mpr hp'
  have h₁ := rationalLogLower_le_log (one_le_inv₀ hp |>.mpr hp'.le)
  have h₂ := rationalLogLower_le_log (one_le_inv₀ hp1 |>.mpr (by linarith))
  push_cast at h₁ h₂
  unfold rationalBinEntropyLower
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  simp only [neg_mul, ← mul_neg, ← log_inv]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by exact_mod_cast hp.le))
    (mul_le_mul_of_nonneg_left h₂ (by exact_mod_cast hp1.le))

private theorem tail_parameters_rat :
    ∀ j ∈ Icc 2 8, 0 < tailU j ∧ tailU j < 1 ∧ 0 ≤ tailB j := by
  exact @of_decide_eq_true _ Finset.decidableDforallFinset (by decide +kernel)

/-- Each retained multiplicity and coefficient is in its probability range. -/
theorem tail_parameters_real {j : ℕ} (hj : j ∈ Icc 2 8) :
    (0 : ℝ) < tailU j ∧ (tailU j : ℝ) < 1 ∧ (0 : ℝ) ≤ tailB j := by
  obtain ⟨h₁, h₂, h₃⟩ := tail_parameters_rat j hj
  constructor
  · exact_mod_cast h₁
  constructor
  · exact_mod_cast h₂
  · exact_mod_cast h₃

/-- The high orbit weights have total mass below 0.412. -/
theorem tailTotal_lt : (tailTotal : ℝ) < 412 / 1000 := by
  have h : tailTotal < (412 / 1000 : ℚ) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h

private theorem tailEntropy_cert : (510 / 1000 : ℚ) <
    (1 - tailTotal) * rationalBinEntropyLower tailRatio +
      ∑ j ∈ Icc 2 8, tailB j * rationalBinEntropyLower (tailU j) := by decide +kernel

/-- The fixed lower combination of binary entropies exceeds 0.510. -/
theorem tailEntropy_gt : (510 / 1000 : ℝ) <
    (1 - (tailTotal : ℝ)) * binEntropy tailRatio +
      ∑ j ∈ Icc 2 8, (tailB j : ℝ) * binEntropy (tailU j : ℝ) := by
  have hc : (510 / 1000 : ℝ) <
      ((1 - tailTotal) * rationalBinEntropyLower tailRatio +
        ∑ j ∈ Icc 2 8, tailB j * rationalBinEntropyLower (tailU j) : ℚ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr tailEntropy_cert
  push_cast at hc
  refine hc.trans_le (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (rationalBinEntropyLower_le (by norm_num [tailRatio])
      (by norm_num [tailRatio])) (by linarith [tailTotal_lt])
  · refine sum_le_sum fun j hj => ?_
    obtain ⟨h₁, h₂, h₃⟩ := tail_parameters_rat j hj
    exact mul_le_mul_of_nonneg_left (rationalBinEntropyLower_le h₁ h₂) (by exact_mod_cast h₃)

/-- The modal-term correction is small throughout the tail. -/
theorem log_succ_div_le_of_1356_le {k : ℕ} (hk : 1356 ≤ k) :
    log ((k : ℝ) + 1) / k ≤ 6 / 1000 := by
  have hk' : (1356 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hlog : log (1357 : ℝ) ≤ 11 * log 2 := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 1357)
      (by norm_num : (1357 : ℝ) ≤ 2 ^ (11 : ℕ))
    simpa only [log_pow, Nat.cast_ofNat] using h
  have h := log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / 1357 by positivity)
  rw [log_div (by positivity) (by norm_num : (1357 : ℝ) ≠ 0)] at h
  apply (div_le_iff₀ hk₀).mpr
  linarith [log_two_lt_d9]

end Problem34
