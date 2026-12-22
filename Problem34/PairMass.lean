module

public import Problem34.PairWindow
public import Problem34.HighWeight
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# A uniform estimate for the two marked primes

Sum the two-window estimate up to exponent q+1. At higher exponents retain
only one window and use geometric decay at the other prime. The total cost
of the marks is quadratic in the window width plus one.
-/

open Finset Real
namespace Problem34
noncomputable section

private def tailConstant (q : ℕ) :=
  ((q : ℝ) + 2) * 64 * ∑' p : ℕ, (p : ℝ) ^ (-(5 : ℝ) / 4)

/-- The tail majorant is nonnegative. -/
private theorem tailConstant_nonneg (q : ℕ) : 0 ≤ tailConstant q :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

/-- Logarithmic marking leaves a summable power of the prime. -/
private theorem tail_sum {k q : ℕ} (hq : 0 < q) (hqk : q < k) {B : ℝ} (hB : 0 ≤ B)
    (m : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ t ∈ range m, (↑(q + 2 + t) : ℝ) *
      ∑ p ∈ P, log p * exp (-primeCost k q B p (q + 2 + t))) ≤ tailConstant q := by
  have hs : Summable fun p : ℕ => (p : ℝ) ^ (-(5 : ℝ) / 4) :=
    summable_nat_rpow.mpr (by norm_num)
  unfold tailConstant
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum P (fun p _ => by positivity)) (by positivity))
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have hp' : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
  have hlog := log_le_rpow_div hp'.le (by norm_num : (0 : ℝ) < 1 / 4)
  calc
    _ = log p * ∑ t ∈ range m, (↑(q + 2 + t) : ℝ) *
        exp (-primeCost k q B p (q + 2 + t)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) * (((q : ℝ) + 2) *
        (p : ℝ) ^ (-(3 : ℝ) / 2) * 16) := by
      exact mul_le_mul hlog (high_weight_sum_le hq hqk.le (hP p hp).two_le hB m)
        (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by
      rw [show -(5 : ℝ) / 4 = 1 / 4 + -(3 : ℝ) / 2 by norm_num, rpow_add hp']
      ring

/-- The cost of a single marked prime grows at most linearly in the width. -/
private theorem windowFactor_le (k q : ℕ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) :
    windowFactor k q B T ≤ windowFactor k q B 1 * (T + 1) := by
  have hD : 0 ≤ costError k q B := by unfold costError; positivity
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold windowFactor
  rw [mul_assoc (exp _), mul_right_comm _ (exp 1 * log 4)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

/-- The two marked primes cost at most a constant times the squared window width. -/
theorem markPair_sum_bound {k q : ℕ} (hq : 0 < q) (hqk : q < k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (m : ℕ) (X T C L : ℝ), 0 ≤ T → ∀ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p) →
      (∑ j ∈ Icc 2 m, ∑ p ∈ P, ∑ r ∈ P, markPair k q B X T C L p r j) ≤ M * (T + 1)^2 := by
  let A := ∑ j ∈ Ico 2 (q + 2), (j : ℝ)
  let W := windowFactor k q B 1
  have ha : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have hw : 0 ≤ W := windowFactor_nonneg _ _ hB zero_le_one
  have ht := tailConstant_nonneg q
  refine ⟨A * W ^ 2 + W * tailConstant q + 1, by positivity, ?_⟩
  intro m X T C L hT P hP
  let F := fun j => ∑ p ∈ P, ∑ r ∈ P, markPair k q B X T C L p r j
  let w := windowFactor k q B T
  have hw₀ : 0 ≤ w := windowFactor_nonneg _ _ hB hT
  have hw₁ : w ≤ W * (T + 1) := windowFactor_le _ _ hB hT
  have hk := hq.trans hqk
  have hs : Icc 2 m ⊆ Ico 2 (q + 2 + m) := fun _ hj =>
    mem_Ico.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans_lt (by omega)⟩
  have hf (j : ℕ) : 0 ≤ F j := sum_nonneg fun p hp => sum_nonneg fun r hr =>
    markPair_nonneg _ _ _ _ _ _ _ (hP p hp).pos (hP r hr).pos j
  have hreg : ∑ j ∈ Ico 2 (q + 2), F j ≤ A * w ^ 2 := by
    unfold A
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hj
    exact (regular_pair_sum_le hk hB hT X C L hP h₁ (by omega : j ≤ q + 1)).trans_eq
      (by unfold w; ring)
  have hhigh : ∑ j ∈ Ico (q + 2) (q + 2 + m), F j ≤ w * tailConstant q := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left (tail_sum hq hqk hB m hP) hw₀)
    rw [mul_sum]
    exact sum_le_sum fun t _ => markPair_sum_le hk hB hT X C L hP (q + 2 + t)
  calc
    _ ≤ ∑ j ∈ Ico 2 (q + 2 + m), F j :=
      sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hf j)
    _ ≤ A * w ^ 2 + w * tailConstant q := by
      rw [← sum_Ico_consecutive F (show 2 ≤ q + 2 by omega) (by omega)]
      exact add_le_add hreg hhigh
    _ ≤ A * (W * (T + 1)) ^ 2 + W * (T + 1)^2 * tailConstant q := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀ hw₁ 2) ha)
        (mul_le_mul_of_nonneg_right (hw₁.trans (mul_le_mul_of_nonneg_left (by nlinarith) hw)) ht)
    _ ≤ _ := by linarith [sq_nonneg (T + 1)]

end
end Problem34
