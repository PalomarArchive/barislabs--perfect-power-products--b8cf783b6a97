module

public import Problem34.Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A single deletion criterion for the small-deficit side

A prime with exponent from 1 through q+1 costs two units. Charge one further unit
for each copy above q+1. A root exponent v provides 2kv units across all rows.
The unused budget lets the weight decrease geometrically even at large exponents.
-/

open Finset Real
namespace Problem34

/-- Twice the base cost of a prime of exponent `e` for gap `q`. -/
def primeLoad (q e : ℕ) := if e = 0 then 0 else 2 + (e - (q + 1))

/-- Every exponent column of a perfect power fits the root's budget. -/
theorem sum_primeLoad_le {k q v : ℕ} (hq : q ≤ k) (e : Fin k → ℕ)
    (h : ∑ i, e i = (k + q) * v) :
    ∑ i, primeLoad q (e i) ≤ 2 * k * v := by
  by_cases hv : v = 0
  · simp [hv] at h
    simp [h, primeLoad]
  by_cases he : ∀ i, e i ≤ q + 1
  · have hle (i : Fin k) : primeLoad q (e i) ≤ 2 := by
      simp [primeLoad, Nat.sub_eq_zero_of_le (he i)]
      split <;> decide
    refine (sum_le_sum (fun i _ => hle i)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm k 2]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hv)
  push Not at he
  obtain ⟨j, hj⟩ := he
  have hle (i : Fin k) : primeLoad q (e i) + (if i = j then q else 0) ≤ e i + 1 := by
    unfold primeLoad
    split_ifs <;> subst_vars <;> omega
  have H := sum_le_sum (s := univ) fun i _ => hle i
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, h, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at H
  have hvq := Nat.mul_le_mul_left (k - q) (show 1 ≤ v by omega)
  have hid := congrArg (· * v) (Nat.sub_add_cancel hq)
  linarith [Nat.sub_add_cancel hq]

/-- The slope is capped only for small primes. -/
noncomputable def primeSlope (k q : ℕ) (B : ℝ) (p : ℕ) : ℝ :=
  min B (log p / (4 * k * (k + q : ℕ)))

/-- The negative logarithm of a single local weight. -/
noncomputable def primeCost (k q : ℕ) (B : ℝ) (p e : ℕ) : ℝ :=
  (primeLoad q e : ℝ) / 2 * (log p - (k + q : ℕ) * primeSlope k q B p) +
    e * (k : ℝ) * primeSlope k q B p

/-- The capped slope leaves the base coefficient nonnegative. -/
theorem slope_bound {k q p : ℕ} (hk : 0 < k) (hp : 0 < p) (B : ℝ) :
    (k + q : ℕ) * primeSlope k q B p ≤ log p := by
  have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast hp)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0 : ℝ) < (k + q : ℕ) := by positivity
  rw [mul_comm, ← le_div_iff₀ hd]
  exact (min_le_right _ _).trans
    (div_le_div_of_nonneg_left hlog hd (le_mul_of_one_le_left hd.le (by linarith)))

/-- Summing the costs in one column never exceeds k times the root's logarithm. -/
theorem sum_primeCost_le {k q p v : ℕ} (hk : 0 < k) (hq : q ≤ k) (hp : 0 < p)
    (B : ℝ) (e : Fin k → ℕ) (h : ∑ i, e i = (k + q) * v) :
    ∑ i, primeCost k q B p (e i) ≤ (k : ℝ) * v * log p := by
  have hl : (∑ i, (primeLoad q (e i) : ℝ)) ≤ 2 * k * v := by
    exact_mod_cast sum_primeLoad_le hq e h
  have he : (∑ i, (e i : ℝ)) = (↑(k + q) : ℝ) * v := by exact_mod_cast h
  simp only [primeCost, sum_add_distrib, ← sum_mul, div_eq_mul_inv, he]
  rw [← div_eq_mul_inv]
  have hb := sub_nonneg.mpr (slope_bound (q := q) hk hp B)
  linarith [mul_le_mul_of_nonneg_right hl hb]

end Problem34
