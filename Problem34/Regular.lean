module

public import Problem34.Erase
public import Problem34.PrimeWindow

@[expose] public section

/-!
# Cost windows for regular exponents

Up to exponent q+1 the cost differs from log p by at most kqB. A single cost
window bounds the first marked prime when the second one is fixed. Subtracting
the two window constraints bounds the second prime even as the first varies.
-/

open Finset Real
namespace Problem34
noncomputable section
open scoped Classical

/-- Maximum error in approximating a regular cost by a logarithm. -/
def costError (k q : ℕ) (B : ℝ) := (k : ℝ) * q * B

/-- A regular cost has bounded additive error uniformly in the prime. -/
theorem regular_cost {k q p e : ℕ} (hk : 0 < k) (hp : 0 < p) (he : 1 ≤ e)
    (he' : e ≤ q + 1) {B : ℝ} (hB : 0 ≤ B) :
    log p - costError k q B ≤ primeCost k q B p e ∧
    primeCost k q B p e ≤ log p + costError k q B := by
  have hm : primeLoad q e = 2 := by unfold primeLoad; split <;> omega
  have hl := log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
  have hsl : 0 ≤ primeSlope k q B p := le_min hB (by positivity)
  have hsu : primeSlope k q B p ≤ B := min_le_left _ _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he₂ : (e : ℝ) ≤ q + (1 : ℝ) := by exact_mod_cast he'
  have hb := mul_le_mul_of_nonneg_left hsu (show 0 ≤ (k : ℝ) * q by positivity)
  rw [primeCost, hm, costError]
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_right he₁ (show 0 ≤ (k : ℝ) * primeSlope k q B p by positivity),
      mul_le_mul_of_nonneg_right hk' (show 0 ≤ (q : ℝ) * primeSlope k q B p by positivity)]
  · linarith [mul_le_mul_of_nonneg_right he₂ (show 0 ≤ (k : ℝ) * primeSlope k q B p by positivity),
      show 0 ≤ (q : ℝ) * primeSlope k q B p by positivity]

/-- Uniform bound for the mass of one marked prime in a window. -/
def windowFactor (k q : ℕ) (B T : ℝ) :=
  exp (costError k q B) * ((3 * T + 4 * costError k q B + 2) * (exp 1 * log 4))

/-- Nonnegative widths give a nonnegative window estimate. -/
theorem windowFactor_nonneg (k q : ℕ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) :
    0 ≤ windowFactor k q B T := by
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold windowFactor costError
  positivity

/-- A set of regular primes of bounded logarithmic diameter has small marked mass. -/
theorem regular_window {k q e : ℕ} (hk : 0 < k) (he : 1 ≤ e) (he' : e ≤ q + 1)
    {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p)
    (h : ∀ p ∈ P, ∀ r ∈ P, log p - log r ≤ 3 * T + 4 * costError k q B) :
    (∑ p ∈ P, log p * exp (-primeCost k q B p e)) ≤ windowFactor k q B T := by
  obtain rfl | hs := P.eq_empty_or_nonempty
  · rw [sum_empty]
    exact windowFactor_nonneg _ _ hB hT
  · obtain ⟨r, hr, hrmin⟩ := exists_min_image P (fun p => log p) hs
    have ht : 0 ≤ 3 * T + 4 * costError k q B := by unfold costError; positivity
    have hw := prime_window_le (P := P) (a := log r) ht fun p hp =>
      ⟨hP p hp, hrmin p hp, by linarith [h p hp r hr]⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (exp_pos (costError k q B)).le)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpos := (hP p hp).pos
    have hl := log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ p)
    have hw' : exp (-primeCost k q B p e) ≤ exp (costError k q B - log p) :=
      exp_le_exp.mpr (by linarith [(regular_cost hk hpos he he' hB).1])
    rw [exp_sub, exp_log (by exact_mod_cast hpos : (0 : ℝ) < p)] at hw'
    exact (mul_le_mul_of_nonneg_left hw' hl).trans_eq (by ring)

end
end Problem34
