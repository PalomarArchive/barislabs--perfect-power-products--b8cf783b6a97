module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! A rational lower bound for logarithms. Scale by a power of two, round
the mantissa down, and use the first four positive terms of the log-ratio
series. All certificate evaluations are in rational arithmetic. -/

open Finset Real

namespace Problem34

/-- Four terms of the log-ratio series applied to a positive mantissa. -/
def rationalLogUnit (x : ℚ) : ℚ :=
  2 * ∑ i ∈ range 4, ((x - 1) / (x + 1)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)

/-- A mantissa rounded down on a fixed rational grid. -/
def roundedLogMantissa (x : ℚ) (e : ℕ) : ℚ :=
  (↑⌊x / (2 : ℚ) ^ e * 1000000⌋₊ : ℚ) / 1000000

/-- Rational log lower bound for an argument at least one. -/
def rationalLogLower (x : ℚ) : ℚ :=
  let e := Nat.log2 ⌊x⌋₊
  e * (693147 / 1000000 : ℚ) + rationalLogUnit (roundedLogMantissa x e)

/-- A cheaper logarithm bound obtained from the largest power of two below the argument. -/
def rationalLogPow2Lower (x : ℚ) : ℚ :=
  (Nat.log2 ⌊x⌋₊ : ℚ) * (693147 / 1000000)

private theorem log2_power_le {x : ℚ} (hx : 1 ≤ x) :
    (2 : ℚ) ^ Nat.log2 ⌊x⌋₊ ≤ x := by
  let e := Nat.log2 ⌊x⌋₊
  have hfloor : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr (by exact_mod_cast hx)
  have hp : 2 ^ e ≤ ⌊x⌋₊ := (Nat.le_log2 (by omega : ⌊x⌋₊ ≠ 0)).mp le_rfl
  exact
    (show (2 : ℚ) ^ e ≤ (↑⌊x⌋₊ : ℚ) by exact_mod_cast hp).trans
      (Nat.floor_le (zero_le_one.trans hx))

private theorem log_two_lower : (693147 : ℝ) / 1000000 ≤ log 2 :=
  (show (693147 : ℝ) / 1000000 ≤ 0.6931471803 by norm_num).trans log_two_gt_d9.le

/-- The power-of-two logarithm bound is sound. -/
theorem rationalLogPow2Lower_le_log {x : ℚ} (hx : 1 ≤ x) :
    (rationalLogPow2Lower x : ℝ) ≤ log (x : ℝ) := by
  let e := Nat.log2 ⌊x⌋₊
  have he := log2_power_le hx
  unfold rationalLogPow2Lower
  push_cast
  refine (mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg e)).trans ?_
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast he)

private theorem rationalLogUnit_le {x : ℚ} (hx : 1 ≤ x) :
    (rationalLogUnit x : ℝ) ≤ log (x : ℝ) := by
  let z := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans_le hx'
  have hd : 0 < (x : ℝ) + 1 := by linarith
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx') hd.le
  have hz' : z < 1 := (div_lt_one hd).mpr (by linarith)
  have hratio : (1 + z) / (1 - z) = (x : ℝ) := by dsimp [z]; field_simp; ring
  have h := sum_range_le_log_div hz hz' 4
  rw [hratio] at h
  unfold rationalLogUnit
  push_cast
  change 2 * (∑ i ∈ range 4, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ log (x : ℝ)
  linarith

/-- The executable rational certificate gives a sound lower bound for `log`. -/
theorem rationalLogLower_le_log {x : ℚ} (hx : 1 ≤ x) :
    (rationalLogLower x : ℝ) ≤ log (x : ℝ) := by
  let e := Nat.log2 ⌊x⌋₊
  let z := x / (2 : ℚ) ^ e
  let m := roundedLogMantissa x e
  have hz : 1 ≤ z := (one_le_div (by positivity)).mpr (log2_power_le hx)
  have hm : 1 ≤ m := by
    have hnum : (1000000 : ℚ) ≤ z * 1000000 := by linarith
    have h : 1000000 ≤ ⌊z * 1000000⌋₊ := (Nat.le_floor_iff' (by decide)).mpr (by
      exact_mod_cast hnum)
    have h' : (1000000 : ℚ) ≤ (↑⌊z * 1000000⌋₊ : ℚ) := Nat.cast_le.mpr h
    exact (one_le_div (by norm_num)).mpr h'
  have hmz : m ≤ z := (div_le_iff₀ (by norm_num)).mpr
    (Nat.floor_le (show 0 ≤ z * 1000000 by linarith))
  have hm' : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans_le hm)
  have hz' : (0 : ℝ) < z := by exact_mod_cast (zero_lt_one.trans_le hz)
  have hx' : (0 : ℝ) < x := by exact_mod_cast (zero_lt_one.trans_le hx)
  have hlog : log (x : ℝ) = (e : ℝ) * log 2 + log (z : ℝ) := by
    dsimp only [z]
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, log_div hx'.ne' (by positivity), log_pow]
    ring
  have h₁ : (e : ℝ) * (693147 / 1000000) ≤ (e : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg _)
  have h₂ : (rationalLogUnit m : ℝ) ≤ log (z : ℝ) :=
    (rationalLogUnit_le hm).trans (log_le_log hm' (by exact_mod_cast hmz))
  rw [hlog]
  unfold rationalLogLower
  change ((e * (693147 / 1000000 : ℚ) + rationalLogUnit m : ℚ) : ℝ) ≤ _
  push_cast
  exact add_le_add h₁ h₂

end Problem34
