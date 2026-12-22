module

public import Problem34.HighWeight
public import Problem34.PrimeMass
public import Problem34.ThresholdBasic
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! The uncapped regular terms give exactly the threshold coefficient times
`1/p`. The capped error and the high terms are bounded by multiples of
`p^(-3/2)`. The reciprocal prime estimate then controls the product. -/

open Finset Real

namespace Problem34

/-- Evaluate the objective in terms of the slope parameter. -/
private theorem thresholdValue_exp_eq_sum {k q : ℕ} (hk : 0 < k) (B : ℝ) :
    thresholdValue k q (exp (-(k : ℝ) * B)) =
      ∑ j ∈ range (q + 1), exp (((q : ℝ) - k * j) * B) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [thresholdValue, geomSum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [rpow_def_of_pos (exp_pos _), log_exp, ← exp_nat_mul, ← exp_add]
  congr 1
  field_simp
  ring

/-- Each regular exponent supplies a coefficient times the reciprocal prime. -/
private theorem regular_weight_eq {k q p j : ℕ} {B : ℝ} (hp : 0 < p) (hj : j ≤ q) :
    exp (-primeCost k q B p (j + 1)) =
      exp (((q : ℝ) - k * j) * primeSlope k q B p) / p := by
  have hl : primeLoad q (j + 1) = 2 := by
    simp [primeLoad, Nat.sub_eq_zero_of_le (Nat.succ_le_succ hj)]
  conv_rhs => rw [← exp_log (by exact_mod_cast hp : (0 : ℝ) < p), ← exp_sub]
  rw [primeCost, hl]
  congr 1
  push_cast
  ring

private noncomputable def capError (k q : ℕ) (B : ℝ) : ℝ :=
  (q + 1 : ℝ) * exp ((q : ℝ) * B) * exp (4 * (k : ℝ) * (k + q : ℕ) * B / 2)

/-- The slope cap incurs only a summable error in the regular range. -/
private theorem regular_weight_sum_le {k q p : ℕ} (hk : 0 < k) (hp : 0 < p)
    {B : ℝ} (hB : 0 ≤ B) :
    (∑ j ∈ range (q + 1), exp (-primeCost k q B p (j + 1))) ≤
      thresholdValue k q (exp (-(k : ℝ) * B)) / p + capError k q B * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
  let T := 4 * (k : ℝ) * (↑(k + q) : ℝ)
  have hT : 0 < T := by dsimp [T]; positivity
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hp)
  let b := primeSlope k q B p
  have hb0 : 0 ≤ b := le_min hB (div_nonneg hlog hT.le)
  have hbB : b ≤ B := min_le_left _ _
  rw [thresholdValue_exp_eq_sum hk]
  calc
    _ = (∑ j ∈ range (q + 1), exp (((q : ℝ) - k * j) * b)) / p := by
      rw [sum_div]
      exact sum_congr rfl fun j hj => regular_weight_eq hp (mem_range_succ_iff.mp hj)
    _ ≤ _ := by
      by_cases hcap : B ≤ log (p : ℝ) / T
      · have hb : b = B := min_eq_left hcap
        rw [hb]
        exact le_add_of_nonneg_right (by unfold capError; positivity)
      · have hpbound : log (p : ℝ) ≤ T * B := by
          simpa [mul_comm] using ((div_lt_iff₀ hT).mp (lt_of_not_ge hcap)).le
        have hcoef : (∑ j ∈ range (q + 1), exp (((q : ℝ) - k * j) * b)) ≤
            (q + 1 : ℝ) * exp ((q : ℝ) * B) := by
          calc
            _ ≤ ∑ _ ∈ range (q + 1), exp ((q : ℝ) * B) := by
              refine sum_le_sum fun j _ => exp_le_exp.mpr ?_
              exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hb0).trans
                (mul_le_mul_of_nonneg_left hbB (by positivity))
            _ = _ := by simp
        have hdecay : (1 : ℝ) / p ≤ exp (T * B / 2) * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
          calc
            _ = exp (-log (p : ℝ)) := by rw [exp_neg, exp_log hp', one_div]
            _ ≤ _ := by rw [rpow_def_of_pos hp', ← exp_add, exp_le_exp]; linarith
        apply le_add_of_nonneg_of_le (by positivity)
        apply (div_le_div_of_nonneg_right hcoef hp'.le).trans
        rw [capError, mul_assoc ((q + 1 : ℝ) * exp ((q : ℝ) * B)), ← mul_one_div]
        exact mul_le_mul_of_nonneg_left hdecay (by positivity)

/-- Enlarge the truncation if necessary to separate the regular part from the tail. -/
private theorem local_weight_sum_le {k q p : ℕ} (hq : 0 < q) (hqk : q < k) (hp : 2 ≤ p)
    {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (∑ j ∈ range (n + 1), exp (-primeCost k q B p j)) ≤
      1 + (thresholdValue k q (exp (-(k : ℝ) * B)) / p +
        (capError k q B + 16 * (q + 2 : ℝ)) * (p : ℝ) ^ (-(3 : ℝ) / 2)) := by
  let w (j : ℕ) := exp (-primeCost k q B p j)
  have h0 : w 0 = 1 := by simp [w, primeCost, primeLoad]
  have hsum : (∑ j ∈ range (q + 2 + (n + 1)), w j) =
      1 + (∑ j ∈ range (q + 1), w (j + 1)) + ∑ j ∈ range (n + 1), w (q + 2 + j) := by
    rw [sum_range_add, sum_range_succ', h0]
    simp only [add_comm]
  have hhigh : (∑ j ∈ range (n + 1), w (q + 2 + j)) ≤
      16 * (q + 2 : ℝ) * (p : ℝ) ^ (-(3 : ℝ) / 2) := by
    refine (sum_le_sum (g := fun j => (↑(q + 2 + j) : ℝ) * w (q + 2 + j))
      (fun j _ => ?_)).trans ?_
    · exact le_mul_of_one_le_left (exp_pos _).le (by exact_mod_cast (by omega : 1 ≤ q + 2 + j))
    · simpa only [mul_comm, mul_left_comm, mul_assoc, w] using
        high_weight_sum_le hq hqk.le hp hB (n + 1)
  have hregular := regular_weight_sum_le (q := q) (hq.trans hqk) (by omega : 0 < p) hB
  change (∑ j ∈ range (n + 1), w j) ≤ _
  calc
    _ ≤ ∑ j ∈ range (q + 2 + (n + 1)), w j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => (exp_pos _).le)
    _ = _ := hsum
    _ ≤ _ := by
      dsimp only [w] at hhigh ⊢
      linarith only [hhigh, hregular]

/-- The finite Euler product grows at most as the log power at the chosen threshold point. -/
theorem primeWeight_eulerProduct_bound {k q : ℕ} (hq : 0 < q) (hqk : q < k) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∏ p ∈ Nat.primesLE n, ∑ j ∈ range (n + 1), exp (-primeCost k q B p j)) ≤
        C * (log (n : ℝ)) ^ thresholdValue k q (exp (-(k : ℝ) * B)) := by
  let A := thresholdValue k q (exp (-(k : ℝ) * B))
  let D := capError k q B + 16 * (q + 2 : ℝ)
  let r (p : ℕ) := (p : ℝ) ^ (-(3 : ℝ) / 2)
  let R := ∑' p : ℕ, r p
  have hA : 0 ≤ A := by
    dsimp only [A]
    rw [thresholdValue_exp_eq_sum (by omega : 0 < k)]
    positivity
  have hD : 0 ≤ D := by unfold D capError; positivity
  have hR : Summable r := summable_nat_rpow.mpr (by norm_num)
  obtain ⟨M, _, hmass⟩ := primeReciprocalMass_bound
  refine ⟨exp (A * M + D * R), exp_pos _, fun n hn => ?_⟩
  let P := Nat.primesLE n
  let u (p : ℕ) := A / p + D * r p
  have hu (p : ℕ) : 0 ≤ u p := by unfold u r; positivity
  have hprime : (∑ p ∈ P, 1 / (p : ℝ)) ≤ log (log (n : ℝ)) + M := by
    linarith [(abs_le.mp (hmass n hn)).2]
  have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have husum : ∑ p ∈ P, u p ≤ A * (log (log (n : ℝ)) + M) + D * R := by
    have he : ∑ p ∈ P, u p = A * (∑ p ∈ P, 1 / (p : ℝ)) + D * ∑ p ∈ P, r p := by
      simp only [u, sum_add_distrib, mul_sum, mul_one_div]
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left hprime hA)
      (mul_le_mul_of_nonneg_left (hR.sum_le_tsum P (fun p _ => rpow_nonneg (by positivity) _)) hD)
  calc
    _ ≤ ∏ p ∈ P, (1 + u p) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
      local_weight_sum_le hq hqk (Nat.two_le_of_mem_primesLE hp) hB n
    _ ≤ exp (∑ p ∈ P, u p) := prod_one_add_le_exp_sum P hu
    _ ≤ exp (A * (log (log (n : ℝ)) + M) + D * R) := exp_le_exp.mpr husum
    _ = exp (A * M + D * R) * (log (n : ℝ)) ^ A := by
      rw [rpow_def_of_pos hlog, ← exp_add]
      congr 1
      ring

end Problem34
