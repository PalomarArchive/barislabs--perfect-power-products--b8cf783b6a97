module

public import Problem34.Cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# High prime exponents

At exponents q+2+t the local weight is bounded by p^(-3/2) times (3/4)^t.
The same summable bound, with a constant depending on q, works after marking
an exponent by its size.
-/

open Finset Real
namespace Problem34

/-- Each extra exponent costs a factor of at most three quarters. -/
private theorem exp_half_log_le {p : ℕ} (hp : 2 ≤ p) : exp (-log p / 2) ≤ 3 / 4 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h : exp (-log p / 2) ^ 2 = (p : ℝ)⁻¹ := by
    rw [sq, ← exp_add, show -log p / 2 + -log p / 2 = -log p by ring,
      exp_neg, exp_log (by linarith : (0 : ℝ) < p)]
  nlinarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp']

/-- A geometrically decreasing bound beyond the regular exponent range. -/
theorem high_weight_le {k q p : ℕ} (hq : 0 < q) (hqk : q ≤ k) (hp : 2 ≤ p)
    {B : ℝ} (hB : 0 ≤ B) (t : ℕ) :
    exp (-primeCost k q B p (q + 2 + t)) ≤ (p : ℝ) ^ (-(3 : ℝ)/2) * (3/4 : ℝ)^t := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hl := log_nonneg hp'
  have hb : 0 ≤ primeSlope k q B p := le_min hB (by positivity)
  have hm : primeLoad q (q + 2 + t) = 3 + t := by
    unfold primeLoad
    split <;> omega
  have h₁ : (((3 : ℝ) + t) / 2) * (k + (q : ℝ)) ≤ (q + 2 + (t : ℝ)) * k := by
    have he : (3 : ℝ) + t ≤ q + 2 + (t : ℝ) := by
      linarith [show (1 : ℝ) ≤ q by exact_mod_cast hq]
    have hd : (k : ℝ) + q ≤ 2 * k := by linarith [show (q : ℝ) ≤ k by exact_mod_cast hqk]
    linarith [mul_le_mul he hd (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (exp_half_log_le hp) t) (by positivity))
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < p), ← exp_nat_mul, ← exp_add,
    exp_le_exp, primeCost, hm]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h₁ hb]

/-- The extra linear factor still gives a bounded geometric sum. -/
private theorem geometric_marked (m : ℕ) :
    ∑ t ∈ range m, ((t : ℝ) + 1) * (3/4 : ℝ)^t ≤ 16 := by
  have h : ∑ t ∈ range m, ((t : ℝ) + 1) * (3/4 : ℝ)^t =
      16 - (4 * (m : ℝ) + 16) * (3/4 : ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ, ih, pow_succ, Nat.cast_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

/-- The high-exponent contribution is summable over primes, even with an exponent mark. -/
theorem high_weight_sum_le {k q p : ℕ} (hq : 0 < q) (hqk : q ≤ k) (hp : 2 ≤ p)
    {B : ℝ} (hB : 0 ≤ B) (m : ℕ) :
    (∑ t ∈ range m, (↑(q + 2 + t) : ℝ) * exp (-primeCost k q B p (q + 2 + t))) ≤
      (q + 2 : ℝ) * (p : ℝ) ^ (-(3 : ℝ)/2) * 16 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (geometric_marked m) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have he : (↑(q + 2 + t) : ℝ) ≤ (q + 2 : ℝ) * (t + 1 : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) t]
  apply (mul_le_mul he (high_weight_le hq hqk hp hB t) (exp_pos _).le (by positivity)).trans
  exact le_of_eq (by ring)

end Problem34
