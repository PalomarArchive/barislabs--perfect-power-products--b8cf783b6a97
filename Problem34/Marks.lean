module

public import Problem34.Hit

@[expose] public section

/-!
# Two marked prime factors

Single primes and primes of higher exponent contribute fixed positive proportions
of the logarithm in the window near the deletion threshold. Multiplying by 4d
keeps both estimates free of denominators.
-/

open Finset Real
namespace Problem34

/-- Logarithmic mass supplied by a single prime. -/
noncomputable def singleMark (p e : ℕ) : ℝ := if e = 1 then log p else 0

/-- Logarithmic mass supplied by a prime of exponent at least two. -/
noncomputable def multiMark (p e : ℕ) : ℝ := if e = 1 then 0 else e * log p

/-- The two marks partition the logarithm. -/
theorem marks_add (P : Finset ℕ) (e : ℕ → ℕ) :
    (∑ p ∈ P, singleMark p (e p)) + (∑ p ∈ P, multiMark p (e p)) = vectorLog P e := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases he : e p = 1 <;> simp [singleMark, multiMark, he]

/-- The slope cap controls the departure from the base cost at each prime. -/
theorem cost_bounds {k q p : ℕ} (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ k)
    (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B) (e : ℕ) :
    let d : ℝ := ↑(k + q)
    (4 * d - 1) * singleMark p e ≤ 4 * d * primeCost k q B p e ∧
    4 * d * primeCost k q B p e ≤ 4 * d * singleMark p e + (2 * d + 1) * multiMark p e := by
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hp)
  have hb : 0 ≤ primeSlope k q B p := le_min hB (by positivity)
  have hc : primeSlope k q B p * (4 * k * (k + q : ℕ)) ≤ log p :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hd : (0 : ℝ) < (k + q : ℕ) := by positivity
  have hq' : (q : ℝ) ≤ k := by exact_mod_cast hqk
  have hu := sub_nonneg.mpr (slope_bound (q := q) hk hp B)
  dsimp only [singleMark, multiMark, primeCost]
  by_cases he : e = 1
  · subst e
    simp only [primeLoad, Nat.sub_eq_zero_of_le (show 1 ≤ q + 1 by omega), if_true,
      if_neg one_ne_zero, add_zero, Nat.cast_ofNat, Nat.cast_one, mul_zero]
    push_cast at *
    constructor
    · linarith [mul_le_mul_of_nonneg_right hq'
        (show 0 ≤ 4 * ((k : ℝ) + q) * primeSlope k q B p by positivity)]
    · linarith [show 0 ≤ (q : ℝ) * ((k : ℝ) + q) * primeSlope k q B p by positivity]
  simp only [if_neg he, mul_zero, zero_add]
  have hm : (primeLoad q e : ℝ) ≤ e := by
    exact_mod_cast (show primeLoad q e ≤ e by unfold primeLoad; split <;> omega)
  constructor
  · positivity
  · have hm' := mul_le_mul_of_nonneg_right hm (mul_nonneg hd.le hu)
    linarith [show 0 ≤ (e : ℝ) * (k + q : ℕ) ^ 2 * primeSlope k q B p by positivity,
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) e)]

/-- The window forces a large contribution from each of the two marks. -/
theorem marks_large {k q : ℕ} (hq : 0 < q) (hqk : q < k) {B : ℝ} (hB : 0 ≤ B)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) (e : ℕ → ℕ) {X T : ℝ}
    (hX : 0 ≤ X) (hT : 0 ≤ T) (hsmall : 8 * (k + q : ℕ) * T ≤ X)
    (hlo : (k : ℝ) * X - T ≤ vectorCost k q B P e)
    (hhi : vectorCost k q B P e ≤ (k : ℝ) * X)
    (hL : (k + q : ℕ) * X - 2 * T ≤ vectorLog P e)
    (hU : vectorLog P e ≤ (k + q : ℕ) * X) :
    X ≤ 8 * (∑ p ∈ P, singleMark p (e p)) ∧ X ≤ 8 * (∑ p ∈ P, multiMark p (e p)) := by
  have h (p : ℕ) (hpm : p ∈ P) := cost_bounds (by omega : 0 < k) hq hqk.le (hp p hpm) hB (e p)
  have h₁ := sum_le_sum fun p hpm => (h p hpm).1
  have h₂ := sum_le_sum fun p hpm => (h p hpm).2
  simp only [sum_add_distrib, ← mul_sum] at h₁ h₂
  have hm := marks_add P e
  unfold vectorCost at hlo hhi
  generalize (∑ p ∈ P, singleMark p (e p)) = U at *
  generalize (∑ p ∈ P, multiMark p (e p)) = V at *
  have hd : (↑(k + q) : ℝ) = k + (q : ℝ) := Nat.cast_add k q
  generalize (↑(k + q) : ℝ) = d at *
  have hdk : d ≤ 2 * k - 1 := by
    have : (q : ℝ) + 1 ≤ k := by exact_mod_cast hqk
    linarith
  have hkd : (k : ℝ) + 1 ≤ d := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hdpos : 1 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← hm] at hL hU
  have hdx := mul_le_mul_of_nonneg_right hdpos hX
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2 * d - 1 by linarith)
    linarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ d by linarith),
      mul_le_mul_of_nonneg_left hU (show 0 ≤ 2 * d + 1 by linarith),
      mul_le_mul_of_nonneg_right hdk (show 0 ≤ d * X by positivity)]
  · apply le_of_mul_le_mul_left _ (show 0 < 4 * d - 1 by linarith)
    linarith [mul_le_mul_of_nonneg_left hhi (show 0 ≤ d by linarith),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * d - 1 by linarith),
      mul_le_mul_of_nonneg_right hkd (show 0 ≤ d * X by positivity)]

end Problem34
